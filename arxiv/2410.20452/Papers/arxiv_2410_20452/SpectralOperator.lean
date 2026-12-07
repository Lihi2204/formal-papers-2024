module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Spencer Locke and Dmitry E. Pelinovsky, "Peaked Stokes waves as solutions of Babenko's equation",
arXiv:2410.20452 (v1), https://arxiv.org/abs/2410.20452v1 (Applied Mathematics Letters, 2024).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Operators
public import Papers.arxiv_2410_20452.TrigonometricRoots

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Bernoulli Free-Surface Bound, Babenko Spectral Operators, and Fixed-Point Equivalence

This module formalizes the free-surface Bernoulli crest-height bound, the finite-depth and
deep-water Babenko spectral operators $K_h$ and $K_\infty$ on $2\pi$-periodic Sobolev Hilbert
spaces $H^m_{\mathrm{per}}([0, 2\pi])$, their Hilbert-space spectral theory and strong operator
convergence $K_h \to K_\infty$ as $h \to +\infty$, the physical zero-mean constraint in holomorphic
coordinates, and the operator-level algebraic equivalence between Babenko's water-wave equation and
its crest-deviation fixed-point formulation.

## Main declarations

* `bernoulliSurfaceEq`, `bernoulliSurfaceEq_def`, `bernoulliSurfaceEq_iff_eq_half_sq_sub`,
  `le_half_sq_of_bernoulliSurfaceEq`, `eq_half_sq_iff_stagnation_of_bernoulliSurfaceEq`,
  `isGreatest_range_of_bernoulliSurfaceEq`, `sSup_range_eq_half_sq_of_bernoulliSurfaceEq`:
  Bernoulli's free-surface equation $-c \varphi_x + \tfrac{1}{2} \varphi_x^2 +
  \tfrac{1}{2} \varphi_y^2 + \eta = 0$, upper bound $\eta \le c^2 / 2$, stagnation-point
  characterization $\eta = c^2 / 2 \iff (\varphi_x = c \land \varphi_y = 0)$, and maximal crest
  elevation $\max \eta = c^2 / 2$ in the presence of a stagnation crest.
* `babenkoSymbol_le_one_div_add_abs`, `babenkoFiniteDepthCLM`, `babenkoDeepWaterCLM`,
  `torusCosCoeff_babenkoFiniteDepthCLM`, `torusSinCoeff_babenkoFiniteDepthCLM`,
  `torusCosCoeff_babenkoDeepWaterCLM`, `torusSinCoeff_babenkoDeepWaterCLM`,
  `periodicMean_babenkoFiniteDepthCLM`, `isPeriodicZeroMean_babenkoFiniteDepthCLM`,
  `periodicMean_babenkoDeepWaterCLM`, `isPeriodicZeroMean_babenkoDeepWaterCLM`,
  `inner_toL2_babenkoFiniteDepthCLM_symm`, `inner_toL2_babenkoDeepWaterCLM_symm`,
  `inner_toL2_babenkoFiniteDepthCLM_nonneg`, `inner_toL2_babenkoDeepWaterCLM_nonneg`,
  `inner_toL2_babenkoFiniteDepthCLM_pos_of_zeroMean`,
  `inner_toL2_babenkoDeepWaterCLM_pos_of_zeroMean`,
  `inner_toL2_babenkoDeepWaterCLM_le_finiteDepth`, `tendsto_babenkoFiniteDepthCLM_atTop`:
  sharp linear growth bound $n \coth(h n) \le 1 / h + |n|$, bounded linear operators
  $K_h, K_\infty : H^{m+1}_{\mathrm{per}}([0, 2\pi]) \to H^m_{\mathrm{per}}([0, 2\pi])$, Fourier
  coefficient formulas, zero spatial mean, $L^2$ self-adjointness, positivity and strict positivity
  on nonzero zero-mean functions, quadratic-form monotonicity $K_\infty \le K_h$, and strong
  operator convergence $K_h u \to K_\infty u$ in $H^m_{\mathrm{per}}([0, 2\pi])$ as $h \to +\infty$.
* `holomorphicZeroMeanConstraint`, `holomorphicZeroMeanConstraint_def`,
  `periodicMean_nonpos_of_holomorphicZeroMeanConstraint`:
  physical zero-mean constraint $\oint \eta (1 + K_h \eta)\,\mathrm{d}u = 0$ in holomorphic
  coordinates and nonpositivity of the holomorphic mean elevation.
* `babenkoDeviation`, `babenkoDeviation_def`, `babenkoDeviation_apply`,
  `babenkoDeviation_involutive`, `babenkoResidual_eq_deviationFixedPoint_sub`,
  `babenkoEq_iff_deviationFixedPoint`:
  crest-deviation coordinate $\tilde{\eta} = c^2 / 2 - \eta$, involutivity, and exact algebraic
  equivalence between $(c^2 K - 1)\eta - \eta K \eta - \tfrac{1}{2} K(\eta^2) = 0$ and the
  fixed-point equation $\tilde{\eta} = \tfrac{c^2}{2} + \tfrac{1}{2} K(\tilde{\eta}^2) +
  \tilde{\eta} K \tilde{\eta}$.
* `firstCosineMode`, `exists_nontrivial_babenko_spectral_witness`:
  concrete non-vacuity witness on the first cosine mode in $H^1_{\mathrm{per}}([0, 2\pi])$.

## Source correspondence

* `main.tex` (`arXiv:2410.20452v1`):
  - Eq. (1): `bernoulliSurfaceEq`,
    `bernoulliSurfaceEq_iff_eq_half_sq_sub`,
    `le_half_sq_of_bernoulliSurfaceEq`,
    `eq_half_sq_iff_stagnation_of_bernoulliSurfaceEq`.
  - Eq. (2): `isGreatest_range_of_bernoulliSurfaceEq`,
    `sSup_range_eq_half_sq_of_bernoulliSurfaceEq`.
  - Eq. (5) and deep-water limit $K_\infty = \lim_{h \to \infty} K_h$:
    `babenkoSymbol_le_one_div_add_abs`,
    `babenkoFiniteDepthCLM`, `babenkoDeepWaterCLM`,
    `inner_toL2_babenkoFiniteDepthCLM_symm`,
    `inner_toL2_babenkoFiniteDepthCLM_pos_of_zeroMean`,
    `inner_toL2_babenkoDeepWaterCLM_symm`,
    `inner_toL2_babenkoDeepWaterCLM_pos_of_zeroMean`,
    `inner_toL2_babenkoDeepWaterCLM_le_finiteDepth`,
    `tendsto_babenkoFiniteDepthCLM_atTop`.
  - Eq. (6): `holomorphicZeroMeanConstraint`,
    `periodicMean_nonpos_of_holomorphicZeroMeanConstraint`.
  - Eq. (4) and Eq. (13):
    `babenkoDeviation`, `babenkoDeviation_involutive`,
    `babenkoResidual_eq_deviationFixedPoint_sub`,
    `babenkoEq_iff_deviationFixedPoint`.

## Formalization Notes

- The Sobolev Fourier-multiplier operator `babenkoDeepWaterCLM` (for which deep-water
  convergence $K_h \to K_\infty$ is proved here in `tendsto_babenkoFiniteDepthCLM_atTop`) is
  formally bridged to the pointwise principal-value operator `periodicDtN` (used in Theorems 1–2)
  in `Papers.arxiv_2410_20452.DeepWaterBridge`.
-/

public section

open Filter MeasureTheory Set UnitAddTorus
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2410_20452

/-! ### 1. Bernoulli Free-Surface Equation and Stagnation Crest Height -/

section Bernoulli

/-- Bernoulli's free-surface dynamic boundary relation
`-c * φx + (1 / 2) * φx ^ 2 + (1 / 2) * φy ^ 2 + ηVal = 0` for a steady traveling gravity water wave
of wave speed `c` with normalized gravitational acceleration `g = 1` and zero atmospheric surface
pressure. -/
@[expose] def bernoulliSurfaceEq (c φx φy ηVal : ℝ) : Prop :=
  -c * φx + (1 / 2) * φx ^ 2 + (1 / 2) * φy ^ 2 + ηVal = 0

/-- Definitional unfolding of `Papers.arxiv_2410_20452.bernoulliSurfaceEq`. -/
theorem bernoulliSurfaceEq_def (c φx φy ηVal : ℝ) :
    bernoulliSurfaceEq c φx φy ηVal ↔
      -c * φx + (1 / 2) * φx ^ 2 + (1 / 2) * φy ^ 2 + ηVal = 0 :=
  Iff.rfl

/-- Completing the square in `bernoulliSurfaceEq` expresses the free-surface elevation `ηVal` as
`c ^ 2 / 2 - (1 / 2) * ((φx - c) ^ 2 + φy ^ 2)`. -/
theorem bernoulliSurfaceEq_iff_eq_half_sq_sub (c φx φy ηVal : ℝ) :
    bernoulliSurfaceEq c φx φy ηVal ↔
      ηVal = c ^ 2 / 2 - (1 / 2) * ((φx - c) ^ 2 + φy ^ 2) := by
  rw [bernoulliSurfaceEq_def]
  constructor <;> intro h <;> linarith

/-- Any point satisfying Bernoulli's free-surface equation obeys the universal elevation bound
`ηVal ≤ c ^ 2 / 2`. -/
theorem le_half_sq_of_bernoulliSurfaceEq {c φx φy ηVal : ℝ}
    (h : bernoulliSurfaceEq c φx φy ηVal) : ηVal ≤ c ^ 2 / 2 := by
  rw [bernoulliSurfaceEq_iff_eq_half_sq_sub] at h
  nlinarith [sq_nonneg (φx - c), sq_nonneg φy]

/-- Under Bernoulli's free-surface equation, the maximal elevation `ηVal = c ^ 2 / 2` is attained
if and only if `(φx, φy) = (c, 0)` is a stagnation point in the moving frame. -/
theorem eq_half_sq_iff_stagnation_of_bernoulliSurfaceEq {c φx φy ηVal : ℝ}
    (h : bernoulliSurfaceEq c φx φy ηVal) :
    ηVal = c ^ 2 / 2 ↔ φx = c ∧ φy = 0 := by
  rw [bernoulliSurfaceEq_iff_eq_half_sq_sub] at h
  constructor
  · intro hη
    have hsq : (φx - c) ^ 2 + φy ^ 2 = 0 := by linarith
    exact ⟨by nlinarith [sq_nonneg (φx - c), sq_nonneg φy],
      by nlinarith [sq_nonneg (φx - c), sq_nonneg φy]⟩
  · rintro ⟨rfl, rfl⟩
    linarith

/-- If Bernoulli's free-surface equation holds everywhere on a nonempty domain `α` and a stagnation
point `φx x₀ = c`, `φy x₀ = 0` exists, then `c ^ 2 / 2` is the greatest element of `Set.range η`. -/
theorem isGreatest_range_of_bernoulliSurfaceEq {α : Type*} {c : ℝ} {φx φy η : α → ℝ}
    (hBern : ∀ x, bernoulliSurfaceEq c (φx x) (φy x) (η x))
    (hStag : ∃ x₀, φx x₀ = c ∧ φy x₀ = 0) :
    IsGreatest (Set.range η) (c ^ 2 / 2) := by
  rcases hStag with ⟨x₀, hx₀⟩
  refine ⟨⟨x₀, (eq_half_sq_iff_stagnation_of_bernoulliSurfaceEq (hBern x₀)).mpr hx₀⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact le_half_sq_of_bernoulliSurfaceEq (hBern x)

/-- Under Bernoulli's free-surface equation everywhere and existence of a stagnation crest point,
the supremum `sSup (Set.range η)` equals `c ^ 2 / 2`. -/
theorem sSup_range_eq_half_sq_of_bernoulliSurfaceEq {α : Type*} {c : ℝ} {φx φy η : α → ℝ}
    (hBern : ∀ x, bernoulliSurfaceEq c (φx x) (φy x) (η x))
    (hStag : ∃ x₀, φx x₀ = c ∧ φy x₀ = 0) :
    sSup (Set.range η) = c ^ 2 / 2 := by
  have hGreat := isGreatest_range_of_bernoulliSurfaceEq hBern hStag
  exact hGreat.isLUB.csSup_eq ⟨c ^ 2 / 2, hGreat.1⟩

end Bernoulli

/-! ### 2. Finite-Depth and Deep-Water Babenko Operators on $H^m_{\mathrm{per}}([0, 2\pi])$ -/

section SpectralOperators

/-- Canonical positivity instance `0 < 2 * π` for $2\pi$-periodic Sobolev spaces. -/
local instance instFactTwoMulPiPos : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

/-- Sharp linear upper bound `babenkoSymbol h n ≤ 1 / h + |(n : ℝ)|` for every positive depth
`0 < h` and integer frequency `n : ℤ`. -/
theorem babenkoSymbol_le_one_div_add_abs {h : ℝ} (hh : 0 < h) (n : ℤ) :
    babenkoSymbol h n ≤ 1 / h + |(n : ℝ)| := by
  by_cases hn : n = 0
  · subst hn
    simp only [babenkoSymbol_zero, Int.cast_zero, abs_zero, add_zero]
    positivity
  · wlog hn_pos : 0 < n generalizing n
    · have hlt : n < 0 := lt_of_le_of_ne (not_lt.mp hn_pos) hn
      have hres := this (-n) (neg_ne_zero.mpr hn) (neg_pos.mpr hlt)
      simpa only [babenkoSymbol_neg, Int.cast_neg, abs_neg] using hres
    have hnR : (0 : ℝ) < (n : ℝ) := Int.cast_pos.mpr hn_pos
    let y : ℝ := h * (n : ℝ)
    have hy : 0 < y := mul_pos hh hnR
    have hsinh_pos : 0 < Real.sinh y := Real.sinh_pos_iff.mpr hy
    have hexp_le : y * Real.exp (-y) ≤ Real.sinh y := by
      have h2y : 1 + 2 * y ≤ Real.exp (2 * y) := by
        simpa only [add_comm] using Real.add_one_le_exp (2 * y)
      have hprod : Real.exp (-y) * Real.exp y = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hprod2 : Real.exp y * Real.exp y = Real.exp (2 * y) := by
        rw [← Real.exp_add, two_mul]
      have hsinh_mul : Real.sinh y * Real.exp y = (Real.exp (2 * y) - 1) / 2 := by
        rw [Real.sinh_eq]
        linarith
      have hy_le : y ≤ Real.sinh y * Real.exp y := by linarith
      calc
        y * Real.exp (-y) ≤ (Real.sinh y * Real.exp y) * Real.exp (-y) :=
          mul_le_mul_of_nonneg_right hy_le (Real.exp_pos (-y)).le
        _ = Real.sinh y * (Real.exp (-y) * Real.exp y) := by ring
        _ = Real.sinh y := by rw [hprod, mul_one]
    have hycosh : y * Real.cosh y ≤ (1 + y) * Real.sinh y := by
      have hcs : Real.cosh y = Real.sinh y + Real.exp (-y) := by linarith [Real.cosh_sub_sinh y]
      rw [hcs]
      linarith
    have hcoth : (n : ℝ) * Real.coth y ≤ 1 / h + (n : ℝ) := by
      rw [Real.coth_def, mul_div_assoc', div_le_iff₀ hsinh_pos]
      have hmul : h * ((n : ℝ) * Real.cosh y) ≤ h * ((1 / h + (n : ℝ)) * Real.sinh y) := by
        have h1 : h * ((n : ℝ) * Real.cosh y) = y * Real.cosh y := by
          dsimp [y]; ring
        have h2 : h * ((1 / h + (n : ℝ)) * Real.sinh y) = (1 + y) * Real.sinh y := by
          dsimp [y]; field_simp [hh.ne']
        rw [h1, h2]
        exact hycosh
      exact le_of_mul_le_mul_left hmul hh
    rw [babenkoSymbol_of_ne_zero h hn, abs_of_pos hnR]
    exact hcoth

/-- Squared frequency identity `periodicFreqSq (2 * π) k = (k 0 : ℝ) ^ 2` on the 1D $2\pi$-periodic
torus. -/
private theorem periodicFreqSq_two_pi_fin_one (k : Fin 1 → ℤ) :
    periodicFreqSq (2 * Real.pi) k = (k 0 : ℝ) ^ 2 := by
  rw [periodicFreqSq_def, Fin.sum_univ_one]
  field_simp [Real.pi_ne_zero]

/-- Elementary inequality `(|a| + b) ^ 2 ≤ 2 * (b ^ 2 + 1) * (1 + a ^ 2)` for real `a, b`. -/
private theorem add_abs_sq_le_two_mul_one_add_sq (a b : ℝ) :
    (b + |a|) ^ 2 ≤ 2 * (b ^ 2 + 1) * (1 + a ^ 2) := by
  have h1 : (b + |a|) ^ 2 ≤ 2 * (b ^ 2 + |a| ^ 2) := by
    nlinarith [sq_nonneg (b - |a|)]
  rw [sq_abs] at h1
  nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a * b)]

/-- Internal first-order real even Fourier multiplier constructor on
`PeriodicSobolev 1 (2 * Real.pi)`. -/
private noncomputable def mkOrderOneTorusCLM (m : ℕ) (σ : ℤ → ℝ) (hEven : ∀ n, σ (-n) = σ n)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hBound : ∀ k : Fin 1 → ℤ, σ (k 0) ^ 2 ≤ C ^ 2 * (1 + periodicFreqSq (2 * Real.pi) k)) :
    PeriodicSobolev 1 (2 * Real.pi) (m + 1) →L[ℝ] PeriodicSobolev 1 (2 * Real.pi) m :=
  have hterm (u : PeriodicSobolev 1 (2 * Real.pi) (m + 1)) (k : Fin 1 → ℤ) :
      (1 + periodicFreqSq (2 * Real.pi) k) ^ m *
          ((σ (k 0) * torusCosCoeff u.val k) ^ 2 +
            (σ (k 0) * torusSinCoeff u.val k) ^ 2) ≤
        C ^ 2 * ((1 + periodicFreqSq (2 * Real.pi) k) ^ (m + 1) *
          (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) := by
    have hw : 0 ≤ (1 + periodicFreqSq (2 * Real.pi) k) ^ m :=
      (one_add_periodicFreqSq_pow_pos (2 * Real.pi) m k).le
    have hcs : 0 ≤ torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2 := by positivity
    calc
      (1 + periodicFreqSq (2 * Real.pi) k) ^ m *
          ((σ (k 0) * torusCosCoeff u.val k) ^ 2 +
            (σ (k 0) * torusSinCoeff u.val k) ^ 2)
          = (1 + periodicFreqSq (2 * Real.pi) k) ^ m * σ (k 0) ^ 2 *
              (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by ring
      _ ≤ (1 + periodicFreqSq (2 * Real.pi) k) ^ m *
            (C ^ 2 * (1 + periodicFreqSq (2 * Real.pi) k)) *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hBound k) hw) hcs
      _ = C ^ 2 * ((1 + periodicFreqSq (2 * Real.pi) k) ^ (m + 1) *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) := by
          rw [pow_succ]; ring
  have hsum_u (u : PeriodicSobolev 1 (2 * Real.pi) (m + 1)) :
      Summable fun k : Fin 1 → ℤ ↦
        (1 + periodicFreqSq (2 * Real.pi) k) ^ m *
          ((σ (k 0) * torusCosCoeff u.val k) ^ 2 +
            (σ (k 0) * torusSinCoeff u.val k) ^ 2) :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (one_add_periodicFreqSq_pow_pos (2 * Real.pi) m k).le (by positivity))
      (hterm u) (((memPeriodicSobolev_iff (2 * Real.pi) (m + 1) u.val).1 u.mem).mul_left (C ^ 2))
  let f : PeriodicSobolev 1 (2 * Real.pi) (m + 1) → PeriodicSobolev 1 (2 * Real.pi) m := fun u ↦
    PeriodicSobolev.ofRealFourierCoeffs
      (fun k ↦ σ (k 0) * torusCosCoeff u.val k)
      (fun k ↦ σ (k 0) * torusSinCoeff u.val k)
      (fun k ↦ by simp only [Pi.neg_apply, hEven (k 0), torusCosCoeff_neg])
      (fun k ↦ by simp only [Pi.neg_apply, hEven (k 0), torusSinCoeff_neg, mul_neg])
      (hsum_u u)
  LinearMap.mkContinuous
    { toFun := f
      map_add' := fun u v ↦ by
        apply PeriodicSobolev.ext
        refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
        · simp only [f, PeriodicSobolev.val_add, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
            torusCosCoeff_add_periodic Real.two_pi_pos, mul_add]
        · simp only [f, PeriodicSobolev.val_add, PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs,
            torusSinCoeff_add_periodic Real.two_pi_pos, mul_add]
      map_smul' := fun r u ↦ by
        apply PeriodicSobolev.ext
        refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
        · simp only [f, RingHom.id_apply, PeriodicSobolev.val_smul,
            PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
            torusCosCoeff_smul_periodic Real.two_pi_pos]
          ring
        · simp only [f, RingHom.id_apply, PeriodicSobolev.val_smul,
            PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs,
            torusSinCoeff_smul_periodic Real.two_pi_pos]
          ring }
    C fun u ↦ by
      change ‖f u‖ ≤ C * ‖u‖
      have hsq : ‖f u‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
        rw [mul_pow]
        have hhs := (PeriodicSobolev.hasSum_norm_sq u).mul_left (C ^ 2)
        refine hasSum_le (fun k ↦ ?_) (PeriodicSobolev.hasSum_norm_sq (f u)) hhs
        simp only [f, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
          PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs]
        have hL : 0 ≤ (2 * Real.pi) ^ 1 := by positivity
        calc
          (2 * Real.pi) ^ 1 * (1 + periodicFreqSq (2 * Real.pi) k) ^ m *
              ((σ (k 0) * torusCosCoeff u.val k) ^ 2 +
                (σ (k 0) * torusSinCoeff u.val k) ^ 2)
              = (2 * Real.pi) ^ 1 * ((1 + periodicFreqSq (2 * Real.pi) k) ^ m *
                  ((σ (k 0) * torusCosCoeff u.val k) ^ 2 +
                    (σ (k 0) * torusSinCoeff u.val k) ^ 2)) := by ring
          _ ≤ (2 * Real.pi) ^ 1 * (C ^ 2 * ((1 + periodicFreqSq (2 * Real.pi) k) ^ (m + 1) *
                (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2))) :=
              mul_le_mul_of_nonneg_left (hterm u k) hL
          _ = C ^ 2 * ((2 * Real.pi) ^ 1 * (1 + periodicFreqSq (2 * Real.pi) k) ^ (m + 1) *
                (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) := by ring
      nlinarith [norm_nonneg (f u), mul_nonneg hC0 (norm_nonneg u)]

private theorem torusCosCoeff_mkOrderOneTorusCLM (m : ℕ) (σ : ℤ → ℝ) (hEven : ∀ n, σ (-n) = σ n)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hBound : ∀ k : Fin 1 → ℤ, σ (k 0) ^ 2 ≤ C ^ 2 * (1 + periodicFreqSq (2 * Real.pi) k))
    (u : PeriodicSobolev 1 (2 * Real.pi) (m + 1)) (k : Fin 1 → ℤ) :
    torusCosCoeff (mkOrderOneTorusCLM m σ hEven hC0 hBound u).val k =
      σ (k 0) * torusCosCoeff u.val k := by
  unfold mkOrderOneTorusCLM
  exact PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k

private theorem torusSinCoeff_mkOrderOneTorusCLM (m : ℕ) (σ : ℤ → ℝ) (hEven : ∀ n, σ (-n) = σ n)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hBound : ∀ k : Fin 1 → ℤ, σ (k 0) ^ 2 ≤ C ^ 2 * (1 + periodicFreqSq (2 * Real.pi) k))
    (u : PeriodicSobolev 1 (2 * Real.pi) (m + 1)) (k : Fin 1 → ℤ) :
    torusSinCoeff (mkOrderOneTorusCLM m σ hEven hC0 hBound u).val k =
      σ (k 0) * torusSinCoeff u.val k := by
  unfold mkOrderOneTorusCLM
  exact PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- The finite-depth Babenko operator
`K_h : H^{m+1}_per([0, 2π]) →L[ℝ] H^m_per([0, 2π])` for depth `0 < h`, acting on each Fourier
wavevector `k : Fin 1 → ℤ` by the multiplier `babenkoSymbol h (k 0)`. -/
noncomputable def babenkoFiniteDepthCLM (h : ℝ) (hh : 0 < h) (m : ℕ) :
    PeriodicSobolev 1 (2 * Real.pi) (m + 1) →L[ℝ] PeriodicSobolev 1 (2 * Real.pi) m :=
  let C : ℝ := Real.sqrt (2 * ((1 / h) ^ 2 + 1))
  mkOrderOneTorusCLM m (babenkoSymbol h) (babenkoSymbol_neg h) (Real.sqrt_nonneg _) fun k ↦ by
    have hCsq : C ^ 2 = 2 * ((1 / h) ^ 2 + 1) := Real.sq_sqrt (by positivity)
    rw [hCsq, periodicFreqSq_two_pi_fin_one]
    have h0 : 0 ≤ babenkoSymbol h (k 0) := babenkoSymbol_nonneg hh (k 0)
    have hlin : babenkoSymbol h (k 0) ≤ 1 / h + |(k 0 : ℝ)| :=
      babenkoSymbol_le_one_div_add_abs hh (k 0)
    exact (pow_le_pow_left₀ h0 hlin 2).trans (add_abs_sq_le_two_mul_one_add_sq (k 0 : ℝ) (1 / h))

/-- The deep-water Babenko spectral operator
`K_∞ = -ℋ ∂_u : H^{m+1}_per([0, 2π]) →L[ℝ] H^m_per([0, 2π])`, acting on each Fourier wavevector
`k : Fin 1 → ℤ` by multiplication by `|(k 0 : ℝ)|`. -/
noncomputable def babenkoDeepWaterCLM (m : ℕ) :
    PeriodicSobolev 1 (2 * Real.pi) (m + 1) →L[ℝ] PeriodicSobolev 1 (2 * Real.pi) m :=
  mkOrderOneTorusCLM m (fun n : ℤ ↦ |(n : ℝ)|) (fun n ↦ by simp) zero_le_one fun k ↦ by
    rw [one_pow, one_mul, sq_abs, periodicFreqSq_two_pi_fin_one]
    linarith

/-- Cosine Fourier coefficients of `babenkoFiniteDepthCLM h hh m u`. -/
@[simp]
theorem torusCosCoeff_babenkoFiniteDepthCLM {h : ℝ} (hh : 0 < h) {m : ℕ}
    (u : PeriodicSobolev 1 (2 * Real.pi) (m + 1)) (k : Fin 1 → ℤ) :
    torusCosCoeff (babenkoFiniteDepthCLM h hh m u).val k =
      babenkoSymbol h (k 0) * torusCosCoeff u.val k := by
  unfold babenkoFiniteDepthCLM
  exact torusCosCoeff_mkOrderOneTorusCLM _ _ _ _ _ u k

/-- Sine Fourier coefficients of `babenkoFiniteDepthCLM h hh m u`. -/
@[simp]
theorem torusSinCoeff_babenkoFiniteDepthCLM {h : ℝ} (hh : 0 < h) {m : ℕ}
    (u : PeriodicSobolev 1 (2 * Real.pi) (m + 1)) (k : Fin 1 → ℤ) :
    torusSinCoeff (babenkoFiniteDepthCLM h hh m u).val k =
      babenkoSymbol h (k 0) * torusSinCoeff u.val k := by
  unfold babenkoFiniteDepthCLM
  exact torusSinCoeff_mkOrderOneTorusCLM _ _ _ _ _ u k

/-- Cosine Fourier coefficients of `babenkoDeepWaterCLM m u`. -/
@[simp]
theorem torusCosCoeff_babenkoDeepWaterCLM {m : ℕ}
    (u : PeriodicSobolev 1 (2 * Real.pi) (m + 1)) (k : Fin 1 → ℤ) :
    torusCosCoeff (babenkoDeepWaterCLM m u).val k =
      |(k 0 : ℝ)| * torusCosCoeff u.val k := by
  unfold babenkoDeepWaterCLM
  exact torusCosCoeff_mkOrderOneTorusCLM _ _ _ _ _ u k

/-- Sine Fourier coefficients of `babenkoDeepWaterCLM m u`. -/
@[simp]
theorem torusSinCoeff_babenkoDeepWaterCLM {m : ℕ}
    (u : PeriodicSobolev 1 (2 * Real.pi) (m + 1)) (k : Fin 1 → ℤ) :
    torusSinCoeff (babenkoDeepWaterCLM m u).val k =
      |(k 0 : ℝ)| * torusSinCoeff u.val k := by
  unfold babenkoDeepWaterCLM
  exact torusSinCoeff_mkOrderOneTorusCLM _ _ _ _ _ u k

/-- Every element in the range of `babenkoFiniteDepthCLM` has zero spatial mean. -/
@[simp]
theorem periodicMean_babenkoFiniteDepthCLM {h : ℝ} (hh : 0 < h) {m : ℕ}
    (u : PeriodicSobolev 1 (2 * Real.pi) (m + 1)) :
    periodicMean (babenkoFiniteDepthCLM h hh m u).val = 0 := by
  rw [periodicMean_def, torusCosCoeff_babenkoFiniteDepthCLM]
  simp

/-- `babenkoFiniteDepthCLM` maps into zero-mean periodic functions. -/
theorem isPeriodicZeroMean_babenkoFiniteDepthCLM {h : ℝ} (hh : 0 < h) {m : ℕ}
    (u : PeriodicSobolev 1 (2 * Real.pi) (m + 1)) :
    IsPeriodicZeroMean (babenkoFiniteDepthCLM h hh m u).toL2 := by
  rw [isPeriodicZeroMean_def, PeriodicSobolev.toL2_apply, periodicMean_babenkoFiniteDepthCLM]

/-- Every element in the range of `babenkoDeepWaterCLM` has zero spatial mean. -/
@[simp]
theorem periodicMean_babenkoDeepWaterCLM {m : ℕ}
    (u : PeriodicSobolev 1 (2 * Real.pi) (m + 1)) :
    periodicMean (babenkoDeepWaterCLM m u).val = 0 := by
  rw [periodicMean_def, torusCosCoeff_babenkoDeepWaterCLM]
  simp

/-- `babenkoDeepWaterCLM` maps into zero-mean periodic functions. -/
theorem isPeriodicZeroMean_babenkoDeepWaterCLM {m : ℕ}
    (u : PeriodicSobolev 1 (2 * Real.pi) (m + 1)) :
    IsPeriodicZeroMean (babenkoDeepWaterCLM m u).toL2 := by
  rw [isPeriodicZeroMean_def, PeriodicSobolev.toL2_apply, periodicMean_babenkoDeepWaterCLM]

/-- Symmetry (self-adjointness in $L^2([0, 2\pi])$) of the finite-depth Babenko operator `K_h`. -/
theorem inner_toL2_babenkoFiniteDepthCLM_symm {h : ℝ} (hh : 0 < h)
    (u v : PeriodicSobolev 1 (2 * Real.pi) 1) :
    ⟪(babenkoFiniteDepthCLM h hh 0 u).toL2, v.toL2⟫_ℝ =
      ⟪u.toL2, (babenkoFiniteDepthCLM h hh 0 v).toL2⟫_ℝ := by
  simp only [PeriodicSobolev.toL2_apply]
  have h1 := hasSum_inner_periodicBoxMeasure Real.two_pi_pos (babenkoFiniteDepthCLM h hh 0 u).val
    v.val
  have h2 := hasSum_inner_periodicBoxMeasure Real.two_pi_pos u.val
    (babenkoFiniteDepthCLM h hh 0 v).val
  refine (h1.congr_fun fun k ↦ ?_).unique h2
  simp only [torusCosCoeff_babenkoFiniteDepthCLM, torusSinCoeff_babenkoFiniteDepthCLM]
  ring

/-- Symmetry (self-adjointness in $L^2([0, 2\pi])$) of the deep-water Babenko operator `K_∞`. -/
theorem inner_toL2_babenkoDeepWaterCLM_symm
    (u v : PeriodicSobolev 1 (2 * Real.pi) 1) :
    ⟪(babenkoDeepWaterCLM 0 u).toL2, v.toL2⟫_ℝ =
      ⟪u.toL2, (babenkoDeepWaterCLM 0 v).toL2⟫_ℝ := by
  simp only [PeriodicSobolev.toL2_apply]
  have h1 := hasSum_inner_periodicBoxMeasure Real.two_pi_pos (babenkoDeepWaterCLM 0 u).val v.val
  have h2 := hasSum_inner_periodicBoxMeasure Real.two_pi_pos u.val (babenkoDeepWaterCLM 0 v).val
  refine (h1.congr_fun fun k ↦ ?_).unique h2
  simp only [torusCosCoeff_babenkoDeepWaterCLM, torusSinCoeff_babenkoDeepWaterCLM]
  ring

/-- Parseval series representation for the $L^2([0, 2\pi])$ quadratic form of `K_h`. -/
theorem hasSum_inner_toL2_babenkoFiniteDepthCLM {h : ℝ} (hh : 0 < h)
    (u : PeriodicSobolev 1 (2 * Real.pi) 1) :
    HasSum (fun k : Fin 1 → ℤ ↦
        (2 * Real.pi) * babenkoSymbol h (k 0) *
          (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2))
      ⟪(babenkoFiniteDepthCLM h hh 0 u).toL2, u.toL2⟫_ℝ := by
  simp only [PeriodicSobolev.toL2_apply]
  refine (hasSum_inner_periodicBoxMeasure Real.two_pi_pos
    (babenkoFiniteDepthCLM h hh 0 u).val u.val).congr_fun fun k ↦ ?_
  rw [pow_one, torusCosCoeff_babenkoFiniteDepthCLM, torusSinCoeff_babenkoFiniteDepthCLM]
  ring

/-- Parseval series representation for the $L^2([0, 2\pi])$ quadratic form of `K_∞`. -/
theorem hasSum_inner_toL2_babenkoDeepWaterCLM
    (u : PeriodicSobolev 1 (2 * Real.pi) 1) :
    HasSum (fun k : Fin 1 → ℤ ↦
        (2 * Real.pi) * |(k 0 : ℝ)| *
          (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2))
      ⟪(babenkoDeepWaterCLM 0 u).toL2, u.toL2⟫_ℝ := by
  simp only [PeriodicSobolev.toL2_apply]
  refine (hasSum_inner_periodicBoxMeasure Real.two_pi_pos
    (babenkoDeepWaterCLM 0 u).val u.val).congr_fun fun k ↦ ?_
  rw [pow_one, torusCosCoeff_babenkoDeepWaterCLM, torusSinCoeff_babenkoDeepWaterCLM]
  ring

/-- Nonnegativity `0 ≤ ⟪K_h u, u⟫_{L²([0, 2π])}` of the finite-depth Babenko operator. -/
theorem inner_toL2_babenkoFiniteDepthCLM_nonneg {h : ℝ} (hh : 0 < h)
    (u : PeriodicSobolev 1 (2 * Real.pi) 1) :
    0 ≤ ⟪(babenkoFiniteDepthCLM h hh 0 u).toL2, u.toL2⟫_ℝ := by
  rw [← (hasSum_inner_toL2_babenkoFiniteDepthCLM hh u).tsum_eq]
  refine tsum_nonneg fun k ↦ ?_
  exact mul_nonneg (mul_nonneg Real.two_pi_pos.le (babenkoSymbol_nonneg hh (k 0))) (by positivity)

/-- Nonnegativity `0 ≤ ⟪K_∞ u, u⟫_{L²([0, 2π])}` of the deep-water Babenko operator. -/
theorem inner_toL2_babenkoDeepWaterCLM_nonneg
    (u : PeriodicSobolev 1 (2 * Real.pi) 1) :
    0 ≤ ⟪(babenkoDeepWaterCLM 0 u).toL2, u.toL2⟫_ℝ := by
  rw [← (hasSum_inner_toL2_babenkoDeepWaterCLM u).tsum_eq]
  refine tsum_nonneg fun k ↦ ?_
  exact mul_nonneg (mul_nonneg Real.two_pi_pos.le (abs_nonneg _)) (by positivity)

/-- Helper extracting a nonzero Fourier mode from a nonzero zero-mean element of
`PeriodicSobolev 1 (2 * Real.pi) 1`. -/
private theorem exists_nonzero_mode_of_zeroMean_ne_zero {u : PeriodicSobolev 1 (2 * Real.pi) 1}
    (hmean : IsPeriodicZeroMean u.toL2) (hne : u ≠ 0) :
    ∃ k : Fin 1 → ℤ, k 0 ≠ 0 ∧ 0 < torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2 := by
  by_contra hall
  push Not at hall
  apply hne
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [PeriodicSobolev.val_zero, torusCosCoeff_zero_periodic Real.two_pi_pos]
    by_cases hk0 : k 0 = 0
    · have hk : k = 0 := funext fun i ↦ by rw [Subsingleton.elim i 0, hk0]; rfl
      subst hk
      simpa only [PeriodicSobolev.toL2_apply, isPeriodicZeroMean_iff] using hmean
    · have hle := hall k hk0
      nlinarith [sq_nonneg (torusCosCoeff u.val k), sq_nonneg (torusSinCoeff u.val k)]
  · rw [PeriodicSobolev.val_zero, torusSinCoeff_zero_periodic Real.two_pi_pos]
    by_cases hk0 : k 0 = 0
    · have hk : k = 0 := funext fun i ↦ by rw [Subsingleton.elim i 0, hk0]; rfl
      subst hk
      exact torusSinCoeff_zero u.val
    · have hle := hall k hk0
      nlinarith [sq_nonneg (torusCosCoeff u.val k), sq_nonneg (torusSinCoeff u.val k)]

/-- Quadratic-form comparison `⟪K_∞ u, u⟫_{L²} ≤ ⟪K_h u, u⟫_{L²}` for every `0 < h` and
`u ∈ H^1_per([0, 2π])`. -/
theorem inner_toL2_babenkoDeepWaterCLM_le_finiteDepth {h : ℝ} (hh : 0 < h)
    (u : PeriodicSobolev 1 (2 * Real.pi) 1) :
    ⟪(babenkoDeepWaterCLM 0 u).toL2, u.toL2⟫_ℝ ≤
      ⟪(babenkoFiniteDepthCLM h hh 0 u).toL2, u.toL2⟫_ℝ := by
  refine hasSum_le (fun k ↦ ?_) (hasSum_inner_toL2_babenkoDeepWaterCLM u)
    (hasSum_inner_toL2_babenkoFiniteDepthCLM hh u)
  have hsym : |(k 0 : ℝ)| ≤ babenkoSymbol h (k 0) := abs_le_babenkoSymbol hh (k 0)
  have hcs : 0 ≤ torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2 := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsym Real.two_pi_pos.le) hcs

/-- Strict positivity `0 < ⟪K_∞ u, u⟫_{L²([0, 2π])}` on nonzero zero-mean elements of
`H^1_per([0, 2π])`. -/
theorem inner_toL2_babenkoDeepWaterCLM_pos_of_zeroMean {u : PeriodicSobolev 1 (2 * Real.pi) 1}
    (hmean : IsPeriodicZeroMean u.toL2) (hne : u ≠ 0) :
    0 < ⟪(babenkoDeepWaterCLM 0 u).toL2, u.toL2⟫_ℝ := by
  obtain ⟨k₀, hk₀, hcs₀⟩ := exists_nonzero_mode_of_zeroMean_ne_zero hmean hne
  have hts := hasSum_inner_toL2_babenkoDeepWaterCLM u
  rw [← hts.tsum_eq]
  have habs_pos : 0 < |(k₀ 0 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk₀)
  have hterm_pos :
      0 < (2 * Real.pi) * |(k₀ 0 : ℝ)| *
        (torusCosCoeff u.val k₀ ^ 2 + torusSinCoeff u.val k₀ ^ 2) :=
    mul_pos (mul_pos Real.two_pi_pos habs_pos) hcs₀
  exact lt_of_lt_of_le hterm_pos (hts.summable.le_tsum k₀ fun k _ ↦
    mul_nonneg (mul_nonneg Real.two_pi_pos.le (abs_nonneg _)) (by positivity))

/-- Strict positivity `0 < ⟪K_h u, u⟫_{L²([0, 2π])}` on nonzero zero-mean elements of
`H^1_per([0, 2π])` for every positive depth `0 < h`. -/
theorem inner_toL2_babenkoFiniteDepthCLM_pos_of_zeroMean {h : ℝ} (hh : 0 < h)
    {u : PeriodicSobolev 1 (2 * Real.pi) 1}
    (hmean : IsPeriodicZeroMean u.toL2) (hne : u ≠ 0) :
    0 < ⟪(babenkoFiniteDepthCLM h hh 0 u).toL2, u.toL2⟫_ℝ :=
  lt_of_lt_of_le (inner_toL2_babenkoDeepWaterCLM_pos_of_zeroMean hmean hne)
    (inner_toL2_babenkoDeepWaterCLM_le_finiteDepth hh u)

/-- Strong operator convergence `K_h u → K_∞ u` in `H^m_per([0, 2π])` in the deep-water limit
`h → +∞`, for every Sobolev order `m : ℕ` and every `u ∈ H^{m+1}_per([0, 2π])`. -/
theorem tendsto_babenkoFiniteDepthCLM_atTop (m : ℕ)
    (u : PeriodicSobolev 1 (2 * Real.pi) (m + 1)) :
    Tendsto (fun h : ℝ ↦ if hh : 0 < h then babenkoFiniteDepthCLM h hh m u else 0)
      atTop (𝓝 (babenkoDeepWaterCLM m u)) := by
  let F : ℝ → (Fin 1 → ℤ) → ℝ := fun h k ↦
    if hh : 0 < h then
      (2 * Real.pi) ^ 1 * (1 + periodicFreqSq (2 * Real.pi) k) ^ m *
        (babenkoSymbol h (k 0) - |(k 0 : ℝ)|) ^ 2 *
        (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)
    else 0
  let B : (Fin 1 → ℤ) → ℝ := fun k ↦
    (2 * Real.pi) ^ 1 * (1 + periodicFreqSq (2 * Real.pi) k) ^ (m + 1) *
      (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)
  have hB_sum : Summable B := (PeriodicSobolev.hasSum_norm_sq u).summable
  have hF_lim (k : Fin 1 → ℤ) : Tendsto (fun h : ℝ ↦ F h k) atTop (𝓝 0) := by
    have hdiff : Tendsto (fun h : ℝ ↦ babenkoSymbol h (k 0) - |(k 0 : ℝ)|) atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_babenkoSymbol_atTop (k 0)).sub (tendsto_const_nhds (x := |(k 0 : ℝ)|))
    have hsq : Tendsto (fun h : ℝ ↦ (babenkoSymbol h (k 0) - |(k 0 : ℝ)|) ^ 2) atTop (𝓝 0) := by
      simpa using hdiff.pow 2
    have hmul : Tendsto (fun h : ℝ ↦
        (2 * Real.pi) ^ 1 * (1 + periodicFreqSq (2 * Real.pi) k) ^ m *
          (babenkoSymbol h (k 0) - |(k 0 : ℝ)|) ^ 2 *
          (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) atTop (𝓝 0) := by
      have h1 := (hsq.const_mul
        ((2 * Real.pi) ^ 1 * (1 + periodicFreqSq (2 * Real.pi) k) ^ m)).mul_const
        (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)
      simpa only [mul_zero, zero_mul] using h1
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
    simp only [F, hh, ↓reduceDIte]
  have hF_bound : ∀ᶠ h : ℝ in atTop, ∀ k : Fin 1 → ℤ, ‖F h k‖ ≤ B k := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with h hh1 k
    have hh : 0 < h := lt_of_lt_of_le zero_lt_one hh1
    have hlo : 0 ≤ babenkoSymbol h (k 0) - |(k 0 : ℝ)| :=
      sub_nonneg.mpr (abs_le_babenkoSymbol hh (k 0))
    have hhi : babenkoSymbol h (k 0) - |(k 0 : ℝ)| ≤ 1 := by
      have h1 := babenkoSymbol_le_one_div_add_abs hh (k 0)
      have hinv : 1 / h ≤ 1 := div_le_one_of_le₀ hh1 hh.le
      linarith
    have hsq_le : (babenkoSymbol h (k 0) - |(k 0 : ℝ)|) ^ 2 ≤ 1 := by
      nlinarith
    have h1_le : (1 : ℝ) ≤ 1 + periodicFreqSq (2 * Real.pi) k :=
      one_le_one_add_periodicFreqSq (2 * Real.pi) k
    have hF_nonneg : 0 ≤ F h k := by
      simp only [F, hh, ↓reduceDIte]
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (by positivity)
          (one_add_periodicFreqSq_pow_pos (2 * Real.pi) m k).le) (sq_nonneg _))
        (by positivity)
    rw [Real.norm_of_nonneg hF_nonneg]
    simp only [F, B, hh, ↓reduceDIte]
    have hw : 0 ≤ (2 * Real.pi) ^ 1 * (1 + periodicFreqSq (2 * Real.pi) k) ^ m :=
      mul_nonneg (by positivity) (one_add_periodicFreqSq_pow_pos (2 * Real.pi) m k).le
    have hcs : 0 ≤ torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2 := by positivity
    have hmid : (babenkoSymbol h (k 0) - |(k 0 : ℝ)|) ^ 2 ≤
        1 + periodicFreqSq (2 * Real.pi) k := hsq_le.trans h1_le
    calc
      (2 * Real.pi) ^ 1 * (1 + periodicFreqSq (2 * Real.pi) k) ^ m *
          (babenkoSymbol h (k 0) - |(k 0 : ℝ)|) ^ 2 *
          (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)
          ≤ (2 * Real.pi) ^ 1 * (1 + periodicFreqSq (2 * Real.pi) k) ^ m *
              (1 + periodicFreqSq (2 * Real.pi) k) *
              (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmid hw) hcs
      _ = (2 * Real.pi) ^ 1 * (1 + periodicFreqSq (2 * Real.pi) k) ^ (m + 1) *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by
          rw [pow_succ]; ring
  have htsum_tendsto : Tendsto (fun h : ℝ ↦ ∑' k : Fin 1 → ℤ, F h k) atTop (𝓝 0) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hB_sum hF_lim hF_bound
  have hnorm_sq_tendsto : Tendsto
      (fun h : ℝ ↦ ‖(if hh : 0 < h then babenkoFiniteDepthCLM h hh m u else 0) -
        babenkoDeepWaterCLM m u‖ ^ 2) atTop (𝓝 0) := by
    refine htsum_tendsto.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
    simp only [hh, ↓reduceDIte]
    have hhs : HasSum (fun k : Fin 1 → ℤ ↦ F h k)
        (‖babenkoFiniteDepthCLM h hh m u - babenkoDeepWaterCLM m u‖ ^ 2) := by
      refine (PeriodicSobolev.hasSum_norm_sq
        (babenkoFiniteDepthCLM h hh m u - babenkoDeepWaterCLM m u)).congr_fun fun k ↦ ?_
      simp only [F, hh, ↓reduceDIte, PeriodicSobolev.val_sub,
        torusCosCoeff_sub_periodic Real.two_pi_pos, torusSinCoeff_sub_periodic Real.two_pi_pos,
        torusCosCoeff_babenkoFiniteDepthCLM, torusSinCoeff_babenkoFiniteDepthCLM,
        torusCosCoeff_babenkoDeepWaterCLM, torusSinCoeff_babenkoDeepWaterCLM]
      ring
    exact hhs.tsum_eq
  have hnorm_tendsto : Tendsto
      (fun h : ℝ ↦ ‖(if hh : 0 < h then babenkoFiniteDepthCLM h hh m u else 0) -
        babenkoDeepWaterCLM m u‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq_tendsto
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun h ↦ ?_
    simp only [Function.comp_apply, Real.sqrt_sq (norm_nonneg _)]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tendsto

/-! ### 3. Physical Zero-Mean Constraint in Holomorphic Coordinates -/

/-- The physical zero-mean constraint $\oint \eta (1 + K_h \eta)\,\mathrm{d}u = 0$ in holomorphic
coordinates for a $2\pi$-periodic profile `η ∈ H^1_per([0, 2π])` at depth `0 < h`:
`(2 * π) * periodicMean η.toL2 + ⟪η.toL2, (babenkoFiniteDepthCLM h hh 0 η).toL2⟫_ℝ = 0`. -/
@[expose] def holomorphicZeroMeanConstraint (h : ℝ) (hh : 0 < h)
    (η : PeriodicSobolev 1 (2 * Real.pi) 1) : Prop :=
  (2 * Real.pi) * periodicMean η.toL2 +
    ⟪η.toL2, (babenkoFiniteDepthCLM h hh 0 η).toL2⟫_ℝ = 0

/-- Definitional unfolding of `Papers.arxiv_2410_20452.holomorphicZeroMeanConstraint`. -/
theorem holomorphicZeroMeanConstraint_def (h : ℝ) (hh : 0 < h)
    (η : PeriodicSobolev 1 (2 * Real.pi) 1) :
    holomorphicZeroMeanConstraint h hh η ↔
      (2 * Real.pi) * periodicMean η.toL2 +
        ⟪η.toL2, (babenkoFiniteDepthCLM h hh 0 η).toL2⟫_ℝ = 0 :=
  Iff.rfl

/-- Equivalent integral formulation `∫ u, η u ∂(periodicBoxMeasure 1 (2 * π)) + ⟪η, K_h η⟫_{L²} = 0`
of `holomorphicZeroMeanConstraint`. -/
theorem holomorphicZeroMeanConstraint_iff_integral_add_inner {h : ℝ} (hh : 0 < h)
    (η : PeriodicSobolev 1 (2 * Real.pi) 1) :
    holomorphicZeroMeanConstraint h hh η ↔
      (∫ u, η.toL2 u ∂(periodicBoxMeasure 1 (2 * Real.pi))) +
        ⟪η.toL2, (babenkoFiniteDepthCLM h hh 0 η).toL2⟫_ℝ = 0 := by
  rw [holomorphicZeroMeanConstraint_def,
    periodicMean_eq_inv_mul_integral Real.two_pi_pos η.toL2, pow_one,
    mul_inv_cancel_left₀ Real.two_pi_pos.ne']

/-- Because `K_h` is symmetric and positive semidefinite on $L^2([0, 2\pi])$, any profile `η`
satisfying `holomorphicZeroMeanConstraint h hh η` has nonpositive spatial mean in the holomorphic
coordinate: `periodicMean η.toL2 ≤ 0`. -/
theorem periodicMean_nonpos_of_holomorphicZeroMeanConstraint {h : ℝ} (hh : 0 < h)
    {η : PeriodicSobolev 1 (2 * Real.pi) 1}
    (hmean : holomorphicZeroMeanConstraint h hh η) :
    periodicMean η.toL2 ≤ 0 := by
  rw [holomorphicZeroMeanConstraint_def, ← inner_toL2_babenkoFiniteDepthCLM_symm hh η η] at hmean
  have hnn : 0 ≤ ⟪(babenkoFiniteDepthCLM h hh 0 η).toL2, η.toL2⟫_ℝ :=
    inner_toL2_babenkoFiniteDepthCLM_nonneg hh η
  have hprod : (2 * Real.pi) * periodicMean η.toL2 ≤ 0 := by linarith
  exact nonpos_of_mul_nonpos_right hprod Real.two_pi_pos

end SpectralOperators

/-! ### 4. Algebraic Equivalence of Babenko's Equation and Deviation Fixed-Point Form -/

section DeviationFixedPoint

/-- Deviation of a surface elevation `η : ℝ → ℝ` below the stagnation crest height `c ^ 2 / 2`:
`babenkoDeviation c η u = c ^ 2 / 2 - η u`. -/
@[expose] noncomputable def babenkoDeviation (c : ℝ) (η : ℝ → ℝ) (u : ℝ) : ℝ :=
  c ^ 2 / 2 - η u

/-- Definitional unfolding of `Papers.arxiv_2410_20452.babenkoDeviation`. -/
theorem babenkoDeviation_def (c : ℝ) (η : ℝ → ℝ) :
    babenkoDeviation c η = fun u ↦ c ^ 2 / 2 - η u :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2410_20452.babenkoDeviation`. -/
@[simp, grind =]
theorem babenkoDeviation_apply (c : ℝ) (η : ℝ → ℝ) (u : ℝ) :
    babenkoDeviation c η u = c ^ 2 / 2 - η u :=
  rfl

/-- `babenkoDeviation c` is an involution on functions `ℝ → ℝ`. -/
@[simp]
theorem babenkoDeviation_involutive (c : ℝ) (η : ℝ → ℝ) :
    babenkoDeviation c (babenkoDeviation c η) = η := by
  funext u
  simp only [babenkoDeviation_apply]
  ring

/-- Pointwise square expansion `(η x) ^ 2 = c ^ 4 / 4 - c ^ 2 * ηTilde x + (ηTilde x) ^ 2` for
`ηTilde = babenkoDeviation c η`, explaining why any linear operator annihilating constants maps
`η ^ 2` to `-c ^ 2 * K ηTilde + K (ηTilde ^ 2)`. -/
theorem sq_eq_of_babenkoDeviation (c : ℝ) (η : ℝ → ℝ) (x : ℝ) :
    η x ^ 2 = c ^ 4 / 4 - c ^ 2 * babenkoDeviation c η x + babenkoDeviation c η x ^ 2 := by
  simp only [babenkoDeviation_apply]
  ring

/-- Exact operator-level algebraic identity transforming the Babenko residual
`c ^ 2 * K η u - η u - η u * K η u - (1 / 2) * K (fun x ↦ η x ^ 2) u` into the crest-deviation
fixed-point residual
`ηTilde u - (c ^ 2 / 2 + (1 / 2) * K (fun x ↦ ηTilde x ^ 2) u + ηTilde u * K ηTilde u)`
for `ηTilde = babenkoDeviation c η`, whenever `K` annihilates constants linearly along `η` and
`η ^ 2` (so `K η u = -K ηTilde u` and
`K (fun x ↦ η x ^ 2) u = -c ^ 2 * K ηTilde u + K (fun x ↦ ηTilde x ^ 2) u`). -/
theorem babenkoResidual_eq_deviationFixedPoint_sub (c : ℝ) (K : (ℝ → ℝ) → (ℝ → ℝ))
    (η : ℝ → ℝ) (u : ℝ)
    (hK_lin : K η u = -K (babenkoDeviation c η) u)
    (hK_sq : K (fun x ↦ η x ^ 2) u =
      -c ^ 2 * K (babenkoDeviation c η) u + K (fun x ↦ babenkoDeviation c η x ^ 2) u) :
    c ^ 2 * K η u - η u - η u * K η u - (1 / 2) * K (fun x ↦ η x ^ 2) u =
      babenkoDeviation c η u -
        (c ^ 2 / 2 + (1 / 2) * K (fun x ↦ babenkoDeviation c η x ^ 2) u +
          babenkoDeviation c η u * K (babenkoDeviation c η) u) := by
  have hη : η u = c ^ 2 / 2 - babenkoDeviation c η u := by
    simp only [babenkoDeviation_apply]; ring
  rw [hK_lin, hK_sq, hη]
  ring

/-- Equivalence between Babenko's water-wave equation
`c ^ 2 * K η u - η u - η u * K η u - (1 / 2) * K (fun x ↦ η x ^ 2) u = 0` and the crest-deviation
fixed-point equation
`ηTilde u = c ^ 2 / 2 + (1 / 2) * K (fun x ↦ ηTilde x ^ 2) u + ηTilde u * K ηTilde u`
at a point `u : ℝ`, where `ηTilde = babenkoDeviation c η`. -/
theorem babenkoEq_iff_deviationFixedPoint (c : ℝ) (K : (ℝ → ℝ) → (ℝ → ℝ))
    (η : ℝ → ℝ) (u : ℝ)
    (hK_lin : K η u = -K (babenkoDeviation c η) u)
    (hK_sq : K (fun x ↦ η x ^ 2) u =
      -c ^ 2 * K (babenkoDeviation c η) u + K (fun x ↦ babenkoDeviation c η x ^ 2) u) :
    c ^ 2 * K η u - η u - η u * K η u - (1 / 2) * K (fun x ↦ η x ^ 2) u = 0 ↔
      babenkoDeviation c η u =
        c ^ 2 / 2 + (1 / 2) * K (fun x ↦ babenkoDeviation c η x ^ 2) u +
          babenkoDeviation c η u * K (babenkoDeviation c η) u := by
  rw [babenkoResidual_eq_deviationFixedPoint_sub c K η u hK_lin hK_sq, sub_eq_zero]

end DeviationFixedPoint

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section Witnesses

local instance instFactTwoMulPiPosWitness : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

/-- The pure first cosine Fourier mode `2 cos u` in `PeriodicSobolev 1 (2 * Real.pi) m`, with unit
cosine coefficients at wavevectors `± 1` and zero coefficients elsewhere. -/
noncomputable def firstCosineMode (m : ℕ) : PeriodicSobolev 1 (2 * Real.pi) m :=
  let k1 : Fin 1 → ℤ := fun _ ↦ 1
  PeriodicSobolev.ofRealFourierCoeffs
    (fun k ↦ if k = k1 ∨ k = -k1 then (1 : ℝ) else 0)
    (fun _ ↦ 0)
    (fun k ↦ by
      by_cases h1 : k = k1
      · subst h1; simp
      · by_cases h2 : k = -k1
        · subst h2; simp
        · simp [h1, h2, show -k ≠ k1 from fun h ↦ h2 (by rw [← h, neg_neg]),
            show -k ≠ -k1 from fun h ↦ h1 (neg_inj.1 h)])
    (fun _ ↦ by simp)
    (summable_of_ne_finset_zero (s := {k1, -k1}) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, hk.2])

/-- Concrete non-vacuity witness for `babenkoFiniteDepthCLM` and `babenkoDeepWaterCLM`: on
`firstCosineMode 1 ∈ H^1_per([0, 2π])`, the profile is nonzero and zero-mean, both `K_h` (for every
`0 < h`) and `K_∞` have strictly positive $L^2([0, 2\pi])$ quadratic forms, and both operators map
`firstCosineMode 1` to nonzero elements of `H^0_per([0, 2π])`. -/
theorem exists_nontrivial_babenko_spectral_witness {h : ℝ} (hh : 0 < h) :
    ∃ u : PeriodicSobolev 1 (2 * Real.pi) 1,
      u ≠ 0 ∧
      IsPeriodicZeroMean u.toL2 ∧
      0 < ⟪(babenkoDeepWaterCLM 0 u).toL2, u.toL2⟫_ℝ ∧
      0 < ⟪(babenkoFiniteDepthCLM h hh 0 u).toL2, u.toL2⟫_ℝ ∧
      babenkoDeepWaterCLM 0 u ≠ 0 ∧
      babenkoFiniteDepthCLM h hh 0 u ≠ 0 := by
  let k1 : Fin 1 → ℤ := fun _ ↦ 1
  have hk1_ne0 : k1 ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 0
    simp [k1] at h1
  let u := firstCosineMode 1
  have hu_k1 : torusCosCoeff u.val k1 = 1 := by
    unfold u firstCosineMode
    simpa only [true_or, ↓reduceIte] using
      PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs (d := 1) (L := 2 * Real.pi) (m := 1)
        (fun k ↦ if k = k1 ∨ k = -k1 then (1 : ℝ) else 0) (fun _ ↦ 0) _ _ _ k1
  have hu_0 : torusCosCoeff u.val 0 = 0 := by
    unfold u firstCosineMode
    simpa only [hk1_ne0.symm, (neg_ne_zero.2 hk1_ne0).symm, or_self, ↓reduceIte] using
      PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs (d := 1) (L := 2 * Real.pi) (m := 1)
        (fun k ↦ if k = k1 ∨ k = -k1 then (1 : ℝ) else 0) (fun _ ↦ 0) _ _ _ 0
  have hu_ne : u ≠ 0 := by
    intro h0
    have hc := congrArg (fun w : PeriodicSobolev 1 (2 * Real.pi) 1 ↦ torusCosCoeff w.val k1) h0
    rw [PeriodicSobolev.val_zero, torusCosCoeff_zero_periodic Real.two_pi_pos, hu_k1] at hc
    linarith
  have hu_mean : IsPeriodicZeroMean u.toL2 := by
    rw [PeriodicSobolev.toL2_apply, isPeriodicZeroMean_iff]
    exact hu_0
  have hpos_inf : 0 < ⟪(babenkoDeepWaterCLM 0 u).toL2, u.toL2⟫_ℝ :=
    inner_toL2_babenkoDeepWaterCLM_pos_of_zeroMean hu_mean hu_ne
  have hpos_h : 0 < ⟪(babenkoFiniteDepthCLM h hh 0 u).toL2, u.toL2⟫_ℝ :=
    inner_toL2_babenkoFiniteDepthCLM_pos_of_zeroMean hh hu_mean hu_ne
  refine ⟨u, hu_ne, hu_mean, hpos_inf, hpos_h, ?_, ?_⟩
  · intro h0
    rw [h0, map_zero, inner_zero_left] at hpos_inf
    exact lt_irrefl 0 hpos_inf
  · intro h0
    rw [h0, map_zero, inner_zero_left] at hpos_h
    exact lt_irrefl 0 hpos_h

end Witnesses

end Papers.arxiv_2410_20452
