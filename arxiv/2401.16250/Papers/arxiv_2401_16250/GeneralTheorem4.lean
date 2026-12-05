module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Griebel, Tim Jahn, "Efficient
   solution of ill-posed integral equations through averaging", arXiv:2401.16250,
   https://arxiv.org/abs/2401.16250, DOI: https://doi.org/10.1093/imanum/draf038. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16250.Deriv2Estimators
public import Papers.arxiv_2401_16250.GramianProjection

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact

/-!
# General Quadrature Spectral Cut-Off Estimator and Theorem 4

This module defines the discrete quadrature spectral cut-off estimator `\tilde{f}^\delta_{k,m}`
(`\eqref{est1}`, `\eqref{est1:disc}`) and its block-averaged counterpart
`\overline{\tilde{f}}^\delta_{k,m_o}` (`\eqref{t6e0}`), establishes the four-term error
decomposition `\eqref{s4e0}` together with the noise, residual, upper-block, and tail bounds,
and proves Theorem `\ref{t4}` of Griebel and Jahn (2025), `arXiv:2401.16250` (unconditionally
with the explicit kernel projection component, on `(\ker K)^\perp`, for injective `K`, and under
a spectral gap `\psi_+(k) = k`).

## Main declarations

- `generalExactData`, `toLp_generalExactData_eq_sqrt_smul_normSemiDiscreteOp`
- `generalSpectralCutoff`, `generalSpectralCutoff_eq_sum_kernelRowSlice`,
  `generalSpectralCutoff_generalExactData`
- `generalEstimator`, `generalEstimator_eq_sum_kernelRowSlice`, `generalEstimator_zero`
- `generalAveragedEstimator`, `generalAveragedEstimator_eq_sum_kernelRowSlice`,
  `generalAveragedEstimator_one`
- `generalEstimator_sub_eq`, `integrable_norm_sq_generalEstimator_sub`,
  `general_noise_term_bound`, `general_residTerm1_bound`, `general_residTerm2_bound`,
  `general_upper_block_bound`, `fredholmKerProj`, `general_tail_projection_decomp`
- `generalDiscretizationBound`, `general_deterministic_error_bound_mem_ker_orthogonal`
- `general_estimator_error_bound_unconditional`,
  `general_estimator_error_bound_mem_ker_orthogonal`,
  `general_estimator_error_bound_of_injective`,
  `general_estimator_error_bound_of_spectral_gap`

## Source correspondence

- `\eqref{est1}`, `\eqref{est1:disc}`: `generalSpectralCutoff`, `generalEstimator`,
  `generalSpectralCutoff_eq_sum_kernelRowSlice`, `generalEstimator_eq_sum_kernelRowSlice`
- `\eqref{s4e0}`: `generalEstimator_sub_eq`
- `\label{t4}`: `general_estimator_error_bound_mem_ker_orthogonal`,
  `general_estimator_error_bound_unconditional`, `general_estimator_error_bound_of_injective`,
  `general_estimator_error_bound_of_spectral_gap`
- `\eqref{t6e0}`: `generalAveragedEstimator`, `generalAveragedEstimator_eq_sum_kernelRowSlice`,
  `generalAveragedEstimator_one`

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16250

open MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped BigOperators InnerProductSpace Matrix NNReal

/-! ### Discrete Quadrature Spectral Cut-Off and Averaged Estimators -/

section Estimators

/-- Exact point data `g_m(l) = ∫_0^1 κ(ξ_{lm}, y) f(y) dy` at the midpoint nodes. -/
def generalExactData (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K) (m : ℕ)
    (f : Lp ℝ 2 unitIccMeasure) (l : Fin m) : ℝ :=
  (Real.sqrt (m : ℝ) • normSemiDiscreteOp κ hκ m f) l

theorem generalExactData_def (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K) (m : ℕ)
    (f : Lp ℝ 2 unitIccMeasure) :
    generalExactData κ hκ m f = fun l ↦ ∫ y in (0 : ℝ)..1, κ (midpointGrid m l) y * f y :=
  funext fun l ↦ sqrt_smul_normSemiDiscreteOp_apply κ hκ f l

@[simp] theorem generalExactData_apply (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    (m : ℕ) (f : Lp ℝ 2 unitIccMeasure) (l : Fin m) :
    generalExactData κ hκ m f l = ∫ y in (0 : ℝ)..1, κ (midpointGrid m l) y * f y :=
  sqrt_smul_normSemiDiscreteOp_apply κ hκ f l

/-- Vector representation `WithLp.toLp 2 (generalExactData κ hκ m f) = √m • K_m f`. -/
theorem toLp_generalExactData_eq_sqrt_smul_normSemiDiscreteOp (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) (m : ℕ) (f : Lp ℝ 2 unitIccMeasure) :
    WithLp.toLp 2 (generalExactData κ hκ m f) = Real.sqrt (m : ℝ) • normSemiDiscreteOp κ hκ m f :=
  by rfl

/-- Discrete quadrature spectral cut-off reconstruction operator (`\eqref{est1}`). -/
def generalSpectralCutoff (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K) (k m : ℕ)
    (g : EuclideanSpace ℝ (Fin m)) : Lp ℝ 2 unitIccMeasure :=
  ∑ j ∈ Finset.range k,
    if hj : j < m then
      (⟪g, quadLeftSingVec κ m ⟨j, hj⟩⟫_ℝ / (Real.sqrt (m : ℝ) * quadSingVal κ m j)) •
        approxSingFun κ hκ m j
    else 0

theorem generalSpectralCutoff_def (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    (k m : ℕ) (g : EuclideanSpace ℝ (Fin m)) :
    generalSpectralCutoff κ hκ k m g =
      ∑ j ∈ Finset.range k,
        if hj : j < m then
          (⟪g, quadLeftSingVec κ m ⟨j, hj⟩⟫_ℝ / (Real.sqrt (m : ℝ) * quadSingVal κ m j)) •
            approxSingFun κ hκ m j
        else 0 := by rfl

@[simp] theorem generalSpectralCutoff_zero (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    (m : ℕ) (g : EuclideanSpace ℝ (Fin m)) : generalSpectralCutoff κ hκ 0 m g = 0 := by
  rw [generalSpectralCutoff_def, Finset.range_zero, Finset.sum_empty]

theorem generalSpectralCutoff_add (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    (k m : ℕ) (g₁ g₂ : EuclideanSpace ℝ (Fin m)) :
    generalSpectralCutoff κ hκ k m (g₁ + g₂) =
      generalSpectralCutoff κ hκ k m g₁ + generalSpectralCutoff κ hκ k m g₂ := by
  simp only [generalSpectralCutoff_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · rw [inner_add_left, add_div, add_smul]
  · rw [add_zero]

theorem generalSpectralCutoff_sub (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    (k m : ℕ) (g₁ g₂ : EuclideanSpace ℝ (Fin m)) :
    generalSpectralCutoff κ hκ k m (g₁ - g₂) =
      generalSpectralCutoff κ hκ k m g₁ - generalSpectralCutoff κ hκ k m g₂ := by
  simp only [generalSpectralCutoff_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · rw [inner_sub_left, sub_div, sub_smul]
  · rw [sub_zero]

private lemma coeFn_finset_sum_smul_lp {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (u : ι → Lp ℝ 2 unitIccMeasure) :
    ((∑ l ∈ s, c l • u l : Lp ℝ 2 unitIccMeasure) : ℝ → ℝ) =ᵐ[unitIccMeasure]
      fun y ↦ ∑ l ∈ s, c l * u l y := by
  classical
  induction s using Finset.induction with
  | empty =>
      rw [Finset.sum_empty]
      exact (Lp.coeFn_zero ℝ 2 unitIccMeasure).mono fun _ h ↦ h
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (c a • u a) (∑ l ∈ s, c l • u l),
        Lp.coeFn_smul (c a) (u a), ih] with y hadd hsm hs
      simp only [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hs]

private lemma sum_range_dite_eq_sum_filter {H : Type*} [AddCommMonoid H] (k m : ℕ)
    (F : Fin m → H) :
    (∑ j ∈ Finset.range k, if hj : j < m then F ⟨j, hj⟩ else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k), F j := by
  rw [show (∑ j ∈ Finset.range k, if hj : j < m then F ⟨j, hj⟩ else 0) =
        ∑ j ∈ (Finset.range k).filter (· < m), if hj : j < m then F ⟨j, hj⟩ else 0 by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_
      have hge : ¬ j < m := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hj, h⟩)
      exact dite_eq_right_iff.mpr fun h ↦ (hge h).elim]
  refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩
  · intro _ _ _ _ h; exact congrArg Fin.val h
  · intro j hj
    exact ⟨j.1, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Finset.mem_filter.mp hj).2, j.isLt⟩, Fin.ext rfl⟩
  · intro j hj
    split_ifs with h
    · rfl
    · exact (h (Finset.mem_filter.mp hj).2).elim

/-- Expansion of an approximate singular function `\tilde{v}_{jm}` in the kernel row-slice basis
`{\kappa(\xi_{lm}, \cdot)}`. -/
theorem approxSingFun_eq_sum_kernelRowSlice (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {m j : ℕ} (hj : j < m) :
    approxSingFun κ hκ m j =
      ((quadSingVal κ m j)⁻¹ * (Real.sqrt (m : ℝ))⁻¹) •
        ∑ l : Fin m, quadLeftSingVec κ m ⟨j, hj⟩ l • kernelRowSlice κ hκ m l := by
  refine Lp.ext ?_
  filter_upwards [coeFn_approxSingFun κ hκ m j,
    Lp.coeFn_smul ((quadSingVal κ m j)⁻¹ * (Real.sqrt (m : ℝ))⁻¹)
      (∑ l : Fin m, quadLeftSingVec κ m ⟨j, hj⟩ l • kernelRowSlice κ hκ m l),
    coeFn_finset_sum_smul_lp Finset.univ (fun l : Fin m ↦ quadLeftSingVec κ m ⟨j, hj⟩ l)
      (kernelRowSlice κ hκ m),
    Filter.eventually_all.mpr fun l : Fin m ↦ coeFn_kernelRowSlice κ hκ m l]
    with y hv hsm hsum hrow
  rw [hv, hsm, Pi.smul_apply, smul_eq_mul, hsum, approxSingFunFun_of_lt κ hj]
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦ by rw [hrow l]

/-- Kernel row-slice basis representation (`\eqref{est1:disc}`) of `generalSpectralCutoff`. -/
theorem generalSpectralCutoff_eq_sum_kernelRowSlice (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) (k m : ℕ) (g : EuclideanSpace ℝ (Fin m)) :
    generalSpectralCutoff κ hκ k m g =
      ∑ l : Fin m,
        (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k),
          (⟪g, quadLeftSingVec κ m j⟫_ℝ / ((m : ℝ) * quadSingVal κ m j.1 ^ 2)) *
            quadLeftSingVec κ m j l) • kernelRowSlice κ hκ m l := by
  rw [generalSpectralCutoff_def, sum_range_dite_eq_sum_filter k m (fun j : Fin m ↦
    (⟪g, quadLeftSingVec κ m j⟫_ℝ / (Real.sqrt (m : ℝ) * quadSingVal κ m j.1)) •
      approxSingFun κ hκ m j.1)]
  have hterm : ∀ j : Fin m,
      (⟪g, quadLeftSingVec κ m j⟫_ℝ / (Real.sqrt (m : ℝ) * quadSingVal κ m j.1)) •
          approxSingFun κ hκ m j.1 =
        ∑ l : Fin m,
          ((⟪g, quadLeftSingVec κ m j⟫_ℝ / ((m : ℝ) * quadSingVal κ m j.1 ^ 2)) *
            quadLeftSingVec κ m j l) • kernelRowSlice κ hκ m l := fun j ↦ by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
    rw [approxSingFun_eq_sum_kernelRowSlice κ hκ j.isLt, smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_smul]; congr 1
    by_cases hs : quadSingVal κ m j.1 = 0
    · simp [hs]
    · have hsqrt_ne : Real.sqrt (m : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hm_pos
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      field_simp [hs, hsqrt_ne, hm_ne]
      rw [Real.sq_sqrt hm_pos.le]; ring
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_smul.symm

/-- Exact-data identity (`coarse.tex` L1046): applying `generalSpectralCutoff` to exact midpoint
data recovers `∑_{j < k} ⟪f, \tilde{v}_{jm}⟫ \tilde{v}_{jm}` whenever `k ≤ m`. -/
theorem generalSpectralCutoff_generalExactData (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {k m : ℕ} (hkm : k ≤ m) (f : Lp ℝ 2 unitIccMeasure) :
    generalSpectralCutoff κ hκ k m (WithLp.toLp 2 (generalExactData κ hκ m f)) =
      ∑ j ∈ Finset.range k, ⟪f, approxSingFun κ hκ m j⟫_ℝ • approxSingFun κ hκ m j := by
  rw [generalSpectralCutoff_def, toLp_generalExactData_eq_sqrt_smul_normSemiDiscreteOp]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < m := (Finset.mem_range.mp hj).trans_le hkm
  split_ifs
  rw [inner_sqrt_smul_div_eq_inner_approxSingFun κ hκ hj_lt f]

/-- Unaveraged discrete quadrature spectral cut-off estimator `\tilde{f}^\delta_{k,m}`
(`\eqref{est1}`). -/
def generalEstimator {Ω : Type*} (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    (k m : ℕ) (f : Lp ℝ 2 unitIccMeasure) (δ : ℝ) (Z : Fin m → Ω → ℝ) (ω : Ω) :
    Lp ℝ 2 unitIccMeasure :=
  generalSpectralCutoff κ hκ k m (noisyData (generalExactData κ hκ m f) δ Z ω)

theorem generalEstimator_def {Ω : Type*} (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    (k m : ℕ) (f : Lp ℝ 2 unitIccMeasure) (δ : ℝ) (Z : Fin m → Ω → ℝ) (ω : Ω) :
    generalEstimator κ hκ k m f δ Z ω =
      generalSpectralCutoff κ hκ k m (noisyData (generalExactData κ hκ m f) δ Z ω) := by rfl

@[simp] theorem generalEstimator_zero {Ω : Type*} (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) (m : ℕ) (f : Lp ℝ 2 unitIccMeasure) (δ : ℝ)
    (Z : Fin m → Ω → ℝ) (ω : Ω) : generalEstimator κ hκ 0 m f δ Z ω = 0 := by
  rw [generalEstimator_def, generalSpectralCutoff_zero]

/-- Kernel row-slice basis representation (`\eqref{est1:disc}`) of `generalEstimator`. -/
theorem generalEstimator_eq_sum_kernelRowSlice {Ω : Type*} (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) (k m : ℕ) (f : Lp ℝ 2 unitIccMeasure) (δ : ℝ)
    (Z : Fin m → Ω → ℝ) (ω : Ω) :
    generalEstimator κ hκ k m f δ Z ω =
      ∑ l : Fin m,
        (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k),
          (⟪noisyData (generalExactData κ hκ m f) δ Z ω, quadLeftSingVec κ m j⟫_ℝ /
            ((m : ℝ) * quadSingVal κ m j.1 ^ 2)) *
            quadLeftSingVec κ m j l) • kernelRowSlice κ hκ m l := by
  rw [generalEstimator_def, generalSpectralCutoff_eq_sum_kernelRowSlice]

/-- Block-averaged coarse-grid quadrature spectral cut-off estimator
`\overline{\tilde{f}}^\delta_{k, m_o}` (`\eqref{t6e0}`, with `m_o = m / o`). -/
def generalAveragedEstimator {Ω : Type*} (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    (o k m : ℕ) (f : Lp ℝ 2 unitIccMeasure) (δ : ℝ) (Z : Fin m → Ω → ℝ) (ω : Ω) :
    Lp ℝ 2 unitIccMeasure :=
  generalSpectralCutoff κ hκ k (m / o)
    (fineGridBlockAverage m o (noisyData (generalExactData κ hκ m f) δ Z ω))

theorem generalAveragedEstimator_def {Ω : Type*} (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) (o k m : ℕ) (f : Lp ℝ 2 unitIccMeasure) (δ : ℝ)
    (Z : Fin m → Ω → ℝ) (ω : Ω) :
    generalAveragedEstimator κ hκ o k m f δ Z ω =
      generalSpectralCutoff κ hκ k (m / o)
        (fineGridBlockAverage m o (noisyData (generalExactData κ hκ m f) δ Z ω)) := by rfl

/-- Coarse kernel row-slice basis representation (`\eqref{t6e0}`) of `generalAveragedEstimator`. -/
theorem generalAveragedEstimator_eq_sum_kernelRowSlice {Ω : Type*} (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) (o k m : ℕ) (f : Lp ℝ 2 unitIccMeasure) (δ : ℝ)
    (Z : Fin m → Ω → ℝ) (ω : Ω) :
    generalAveragedEstimator κ hκ o k m f δ Z ω =
      ∑ l : Fin (m / o),
        (∑ j ∈ Finset.univ.filter (fun j : Fin (m / o) ↦ j.1 < k),
          (⟪fineGridBlockAverage m o (noisyData (generalExactData κ hκ m f) δ Z ω),
              quadLeftSingVec κ (m / o) j⟫_ℝ /
            (((m / o : ℕ) : ℝ) * quadSingVal κ (m / o) j.1 ^ 2)) *
            quadLeftSingVec κ (m / o) j l) • kernelRowSlice κ hκ (m / o) l := by
  rw [generalAveragedEstimator_def, generalSpectralCutoff_eq_sum_kernelRowSlice]

private lemma generalSpectralCutoff_congr (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    {m₁ m₂ : ℕ} (h : m₁ = m₂) (k : ℕ) (g₁ : EuclideanSpace ℝ (Fin m₁))
    (g₂ : EuclideanSpace ℝ (Fin m₂)) (hg : ∀ i : Fin m₁, g₁ i = g₂ (finCongr h i)) :
    generalSpectralCutoff κ hκ k m₁ g₁ = generalSpectralCutoff κ hκ k m₂ g₂ := by
  subst h; congr 1; ext i; exact hg i

/-- For `o = 1`, `generalAveragedEstimator` coincides identically with `generalEstimator`. -/
@[simp] theorem generalAveragedEstimator_one {Ω : Type*} (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) (k m : ℕ) (f : Lp ℝ 2 unitIccMeasure) (δ : ℝ)
    (Z : Fin m → Ω → ℝ) (ω : Ω) :
    generalAveragedEstimator κ hκ 1 k m f δ Z ω = generalEstimator κ hκ k m f δ Z ω := by
  rw [generalAveragedEstimator_def, generalEstimator_def]
  refine generalSpectralCutoff_congr κ hκ (Nat.div_one m) k _ _ fun i ↦ ?_
  rw [fineGridBlockAverage_apply, Fin.sum_univ_one]
  simp only [Nat.cast_one, one_div_one, one_mul]
  exact congrArg (noisyData (generalExactData κ hκ m f) δ Z ω) (Fin.ext (by simp))

end Estimators

/-! ### Error Decomposition (`\eqref{s4e0}`) and Termwise Estimates -/

section TermBounds

/-- Four-term error decomposition (`\eqref{s4e0}`) for the general spectral cut-off estimator
with `k + 1` retained modes below the spectral cutoff. -/
theorem generalEstimator_sub_eq {Ω : Type*} (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) (v : ℕ → Lp ℝ 2 unitIccMeasure) {m k : ℕ} (hm : 1 ≤ m)
    (hcut : BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K m k)
    (f : Lp ℝ 2 unitIccMeasure) (δ : ℝ) (Z : Fin m → Ω → ℝ) (ω : Ω) :
    generalEstimator κ hκ (k + 1) m f δ Z ω - f =
      generalSpectralCutoff κ hκ (k + 1) m (noisyData 0 δ Z ω) +
      (∑ j ∈ Finset.range (k + 1),
        ⟪f, approxSingFun κ hκ m j - projApproxSingFun κ hκ v m j⟫_ℝ •
          approxSingFun κ hκ m j) +
      (∑ j ∈ Finset.range (k + 1),
        ⟪f, projApproxSingFun κ hκ v m j⟫_ℝ •
          (approxSingFun κ hκ m j - projApproxSingFun κ hκ v m j)) +
      ((∑ j ∈ Finset.range (k + 1),
        ⟪f, projApproxSingFun κ hκ v m j⟫_ℝ • projApproxSingFun κ hκ v m j) - f) := by
  have hkm : k + 1 ≤ m := Nat.succ_le_of_lt (lt_of_belowSpectralCutoff hκ hm hcut)
  rw [generalEstimator_def, noisyData_eq_toLp_add, generalSpectralCutoff_add,
    generalSpectralCutoff_generalExactData κ hκ hkm f]
  have hsplit : ∑ j ∈ Finset.range (k + 1),
        ⟪f, approxSingFun κ hκ m j⟫_ℝ • approxSingFun κ hκ m j =
      (∑ j ∈ Finset.range (k + 1),
        ⟪f, approxSingFun κ hκ m j - projApproxSingFun κ hκ v m j⟫_ℝ •
          approxSingFun κ hκ m j) +
      (∑ j ∈ Finset.range (k + 1),
        ⟪f, projApproxSingFun κ hκ v m j⟫_ℝ •
          (approxSingFun κ hκ m j - projApproxSingFun κ hκ v m j)) +
      ∑ j ∈ Finset.range (k + 1),
        ⟪f, projApproxSingFun κ hκ v m j⟫_ℝ • projApproxSingFun κ hκ v m j := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sub_right, sub_smul, smul_sub]; abel
  rw [hsplit]; abel

private lemma generalSpectralCutoff_noise_eq_finset_sum {Ω : Type*} (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) (k m : ℕ) (δ : ℝ) (Z : Fin m → Ω → ℝ) (ω : Ω) :
    generalSpectralCutoff κ hκ k m (noisyData 0 δ Z ω) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k),
        ⟪noisyData 0 δ Z ω, quadLeftSingVec κ m j⟫_ℝ •
          ((Real.sqrt (m : ℝ) * quadSingVal κ m j.1)⁻¹ • approxSingFun κ hκ m j.1) := by
  rw [generalSpectralCutoff_def, sum_range_dite_eq_sum_filter k m (fun j : Fin m ↦
    (⟪noisyData 0 δ Z ω, quadLeftSingVec κ m j⟫_ℝ / (Real.sqrt (m : ℝ) * quadSingVal κ m j.1)) •
      approxSingFun κ hκ m j.1)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [div_eq_mul_inv, mul_smul]

/-- Integrability of the squared estimation error `ω ↦ ‖\tilde{f}^\delta_{k,m}(ω) - f‖²`. -/
theorem integrable_norm_sq_generalEstimator_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    (k m : ℕ) (f : Lp ℝ 2 unitIccMeasure) (δ : ℝ) {Z : Fin m → Ω → ℝ}
    (hZ : IsStandardWhiteNoise μ Z) :
    Integrable (fun ω ↦ ‖generalEstimator κ hκ k m f δ Z ω - f‖ ^ 2) μ := by
  let s : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.1 < k
  let y : Fin m → Lp ℝ 2 unitIccMeasure := fun j ↦
    (Real.sqrt (m : ℝ) * quadSingVal κ m j.1)⁻¹ • approxSingFun κ hκ m j.1
  let r : Lp ℝ 2 unitIccMeasure :=
    generalSpectralCutoff κ hκ k m (WithLp.toLp 2 (generalExactData κ hκ m f)) - f
  have hrew : (fun ω ↦ ‖generalEstimator κ hκ k m f δ Z ω - f‖ ^ 2) =
      fun ω ↦ ‖(∑ j ∈ s, ⟪noisyData 0 δ Z ω, quadLeftSingVec κ m j⟫_ℝ • y j) + r‖ ^ 2 := by
    ext ω
    rw [generalEstimator_def, noisyData_eq_toLp_add, generalSpectralCutoff_add,
      generalSpectralCutoff_noise_eq_finset_sum]
    dsimp only [s, y, r]; congr 1; abel_nf
  rw [hrew]
  exact integrable_norm_sq_random_sum_finset_add_det hZ δ s (quadLeftSingVec κ m) y r

/-- Variance-term expectation bound (`coarse.tex` L1050–1051):
`𝔼‖noiseTerm‖² ≤ (4 δ² / m) ∑_{j=0}^k σ_j⁻²`. -/
theorem general_noise_term_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    {m k : ℕ} (hm : 1 ≤ m)
    (hcut : BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K m k)
    (δ : ℝ) {Z : Fin m → Ω → ℝ} (hZ : IsStandardWhiteNoise μ Z) :
    let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
    ∫ ω, ‖generalSpectralCutoff κ hκ (k + 1) m (noisyData 0 δ Z ω)‖ ^ 2 ∂μ ≤
      (4 * δ ^ 2 / (m : ℝ)) * ∑ j ∈ Finset.range (k + 1), 1 / σ j ^ 2 := by
  intro σ
  let s : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.1 < k + 1
  let y : Fin m → Lp ℝ 2 unitIccMeasure := fun j ↦
    (Real.sqrt (m : ℝ) * quadSingVal κ m j.1)⁻¹ • approxSingFun κ hκ m j.1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hkm : k + 1 ≤ m := Nat.succ_le_of_lt (lt_of_belowSpectralCutoff hκ hm hcut)
  have hrew : (fun ω ↦ ‖generalSpectralCutoff κ hκ (k + 1) m (noisyData 0 δ Z ω)‖ ^ 2) =
      fun ω ↦ ‖(∑ j ∈ s, ⟪noisyData 0 δ Z ω, quadLeftSingVec κ m j⟫_ℝ • y j) + 0‖ ^ 2 := by
    ext ω; rw [add_zero, generalSpectralCutoff_noise_eq_finset_sum]
  rw [hrew, integral_norm_sq_random_sum_finset_add_det_of_orthonormal hZ δ s
    (orthonormal_quadLeftSingVec κ m) y 0, norm_zero, zero_pow two_ne_zero, add_zero]
  have hsum_le : ∑ j ∈ s, ‖y j‖ ^ 2 ≤ (4 / (m : ℝ)) * ∑ j ∈ Finset.range (k + 1), 1 / σ j ^ 2 := by
    have hterm : ∀ j ∈ s, ‖y j‖ ^ 2 ≤ (4 / (m : ℝ)) * (1 / σ j.1 ^ 2) := fun j hj ↦ by
      have hcj := belowSpectralCutoff_mono (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hj).2) hcut
      have hσ_pos : 0 < σ j.1 := (hcj.apply j.1 le_rfl).1
      have hqt_sq := sq_quadratureSingularValue_gt_half_sq hκ hm hcj
      have hqt_pos := quadratureSingularValue_pos_of_belowSpectralCutoff hκ hm hcj
      have hv_norm := norm_sq_approxSingFun_le_two κ hκ hm hcj
      dsimp only [y]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, mul_pow, Real.sq_sqrt hm_pos.le]
      have hinv_le : ((m : ℝ) * quadSingVal κ m j.1 ^ 2)⁻¹ ≤ 2 / ((m : ℝ) * σ j.1 ^ 2) := by
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_pos_of_pos hσ_pos, sq_pos_of_pos hqt_pos]
      calc ((m : ℝ) * quadSingVal κ m j.1 ^ 2)⁻¹ * ‖approxSingFun κ hκ m j.1‖ ^ 2
          ≤ (2 / ((m : ℝ) * σ j.1 ^ 2)) * 2 :=
            mul_le_mul hinv_le hv_norm (sq_nonneg _) (by positivity)
        _ = (4 / (m : ℝ)) * (1 / σ j.1 ^ 2) := by ring
    calc ∑ j ∈ s, ‖y j‖ ^ 2
        ≤ ∑ j ∈ s, (4 / (m : ℝ)) * (1 / σ j.1 ^ 2) := Finset.sum_le_sum hterm
      _ = ∑ j ∈ Finset.range (k + 1), (4 / (m : ℝ)) * (1 / σ j ^ 2) := by
          refine Finset.sum_bij (fun j _ ↦ j.1) ?_ ?_ ?_ ?_
          · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
          · intro _ _ _ _ h; exact Fin.ext h
          · intro n hn
            exact ⟨⟨n, (Finset.mem_range.mp hn).trans_le hkm⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩
          · intro _ _; rfl
      _ = (4 / (m : ℝ)) * ∑ j ∈ Finset.range (k + 1), 1 / σ j ^ 2 := by rw [← Finset.mul_sum]
  calc δ ^ 2 * ∑ j ∈ s, ‖y j‖ ^ 2
      ≤ δ ^ 2 * ((4 / (m : ℝ)) * ∑ j ∈ Finset.range (k + 1), 1 / σ j ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (sq_nonneg δ)
    _ = (4 * δ ^ 2 / (m : ℝ)) * ∑ j ∈ Finset.range (k + 1), 1 / σ j ^ 2 := by ring

/-- First residual squared-norm bound (`coarse.tex` L1058–1065), obtaining the exact paper
constant `1` on the diagonal sum via `norm_sq_approxSingFun_le_three_halves` and
`norm_approxSingFun_sub_proj_sq_le_sharp`. -/
theorem general_residTerm1_bound (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    {v : ℕ → Lp ℝ 2 unitIccMeasure} (hv : IsRightSingularFamily (fredholmOp κ hκ) v)
    {m k : ℕ} (hm : 1 ≤ m)
    (hcut : BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K m k)
    (f : Lp ℝ 2 unitIccMeasure) :
    let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
    ‖∑ j ∈ Finset.range (k + 1),
        ⟪f, approxSingFun κ hκ m j - projApproxSingFun κ hκ v m j⟫_ℝ •
          approxSingFun κ hκ m j‖ ^ 2 ≤
      (C_K ^ 6 * ‖f‖ ^ 2 / (m : ℝ) ^ 4) *
        (∑ j ∈ Finset.range (k + 1), 1 / (specGap σ j ^ 2 * σ j ^ 2)) +
      (2 * C_K ^ 8 * ‖f‖ ^ 2 / (3 * (m : ℝ) ^ 6)) *
        (∑ j ∈ Finset.range (k + 1), 1 / (specGap σ j * σ j ^ 2)) ^ 2 := by
  intro σ
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hC := hκ.nonneg
  let a : ℕ → ℝ := fun j ↦ ⟪f, approxSingFun κ hκ m j - projApproxSingFun κ hκ v m j⟫_ℝ
  let w : ℕ → Lp ℝ 2 unitIccMeasure := fun j ↦ approxSingFun κ hκ m j
  have hexpand : ‖∑ j ∈ Finset.range (k + 1), a j • w j‖ ^ 2 =
      (∑ j ∈ Finset.range (k + 1), a j ^ 2 * ‖w j‖ ^ 2) +
      ∑ j ∈ Finset.range (k + 1), ∑ j' ∈ (Finset.range (k + 1)).erase j,
        a j * a j' * ⟪w j, w j'⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [inner_sum, ← Finset.add_sum_erase _ _ hj]
    congr 1
    · rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        real_inner_self_eq_norm_sq]; ring
    · exact Finset.sum_congr rfl fun j' _ ↦ by
        rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]; ring
  have hdiag : ∑ j ∈ Finset.range (k + 1), a j ^ 2 * ‖w j‖ ^ 2 ≤
      (C_K ^ 6 * ‖f‖ ^ 2 / (m : ℝ) ^ 4) *
        ∑ j ∈ Finset.range (k + 1), 1 / (specGap σ j ^ 2 * σ j ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hcj := belowSpectralCutoff_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hcut
    have ha_sq : a j ^ 2 ≤ ‖f‖ ^ 2 * ‖w j - projApproxSingFun κ hκ v m j‖ ^ 2 := by
      rw [← sq_abs (a j), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    have hres : ‖w j - projApproxSingFun κ hκ v m j‖ ^ 2 ≤
        (2 / 3 : ℝ) * (C_K ^ 6 / (specGap σ j ^ 2 * σ j ^ 2 * (m : ℝ) ^ 4)) := by
      simpa only [w, projApproxSingFun_def] using
        norm_approxSingFun_sub_proj_sq_le_sharp κ hκ hv hm hcj
    have hw_sq : ‖w j‖ ^ 2 ≤ 3 / 2 := norm_sq_approxSingFun_le_three_halves κ hκ hm hcj
    calc a j ^ 2 * ‖w j‖ ^ 2
        ≤ (‖f‖ ^ 2 * ((2 / 3 : ℝ) * (C_K ^ 6 / (specGap σ j ^ 2 * σ j ^ 2 * (m : ℝ) ^ 4)))) *
            (3 / 2 : ℝ) :=
          mul_le_mul (ha_sq.trans (mul_le_mul_of_nonneg_left hres (sq_nonneg _)))
            hw_sq (sq_nonneg _) (by positivity)
      _ = (C_K ^ 6 * ‖f‖ ^ 2 / (m : ℝ) ^ 4) * (1 / (specGap σ j ^ 2 * σ j ^ 2)) := by ring
  have hoff : ∑ j ∈ Finset.range (k + 1), ∑ j' ∈ (Finset.range (k + 1)).erase j,
        a j * a j' * ⟪w j, w j'⟫_ℝ ≤
      (2 * C_K ^ 8 * ‖f‖ ^ 2 / (3 * (m : ℝ) ^ 6)) *
        (∑ j ∈ Finset.range (k + 1), 1 / (specGap σ j * σ j ^ 2)) ^ 2 := by
    have hpair : ∀ j ∈ Finset.range (k + 1), ∀ j' ∈ (Finset.range (k + 1)).erase j,
        a j * a j' * ⟪w j, w j'⟫_ℝ ≤
          (C_K ^ 2 / (3 * (m : ℝ) ^ 2)) * ((|a j| / σ j) * (|a j'| / σ j')) := fun j hj j' hj' ↦ by
      have hj_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hj'_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hj'))
      have hne : j' ≠ j := (Finset.mem_erase.mp hj').1
      have hinner := abs_inner_approxSingFun_sub_ite_le κ hκ hm (i := j') (j := j)
        (belowSpectralCutoff_mono (max_le hj'_le hj_le) hcut)
      rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, sub_zero] at hinner
      calc a j * a j' * ⟪w j, w j'⟫_ℝ
          ≤ |a j * a j' * ⟪w j, w j'⟫_ℝ| := le_abs_self _
        _ = |a j| * |a j'| * |⟪w j, w j'⟫_ℝ| := by rw [abs_mul, abs_mul]
        _ ≤ |a j| * |a j'| * (C_K ^ 2 / (3 * σ j * σ j' * (m : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = (C_K ^ 2 / (3 * (m : ℝ) ^ 2)) * ((|a j| / σ j) * (|a j'| / σ j')) := by ring
    have ha_div : ∀ j ∈ Finset.range (k + 1),
        |a j| / σ j ≤ (C_K ^ 3 * ‖f‖ / (m : ℝ) ^ 2) * (1 / (specGap σ j * σ j ^ 2)) := fun j hj ↦ by
      have hcj := belowSpectralCutoff_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hcut
      have hσ_pos : 0 < σ j := (hcj.apply j le_rfl).1
      have hgap_pos : 0 < specGap σ j := (hcj.apply j le_rfl).2.1
      have hres_sq : ‖w j - projApproxSingFun κ hκ v m j‖ ^ 2 ≤
          (C_K ^ 3 / (specGap σ j * σ j * (m : ℝ) ^ 2)) ^ 2 := by
        have h : ‖w j - projApproxSingFun κ hκ v m j‖ ^ 2 ≤
            C_K ^ 6 / (specGap σ j ^ 2 * σ j ^ 2 * (m : ℝ) ^ 4) := by
          simpa only [w, projApproxSingFun_def] using
            norm_approxSingFun_sub_proj_sq_le κ hκ hv hm hcj
        exact h.trans_eq (by ring)
      have hres : ‖w j - projApproxSingFun κ hκ v m j‖ ≤
          C_K ^ 3 / (specGap σ j * σ j * (m : ℝ) ^ 2) :=
        (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hres_sq
      have ha_le : |a j| ≤ ‖f‖ * (C_K ^ 3 / (specGap σ j * σ j * (m : ℝ) ^ 2)) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hres (norm_nonneg f))
      calc |a j| / σ j
          ≤ ‖f‖ * (C_K ^ 3 / (specGap σ j * σ j * (m : ℝ) ^ 2)) / σ j :=
            div_le_div_of_nonneg_right ha_le hσ_pos.le
        _ = (C_K ^ 3 * ‖f‖ / (m : ℝ) ^ 2) * (1 / (specGap σ j * σ j ^ 2)) := by ring
    have hsum_le : ∑ j ∈ Finset.range (k + 1), |a j| / σ j ≤
        (C_K ^ 3 * ‖f‖ / (m : ℝ) ^ 2) *
          ∑ j ∈ Finset.range (k + 1), 1 / (specGap σ j * σ j ^ 2) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum ha_div
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (k + 1), |a j| / σ j :=
      Finset.sum_nonneg fun j hj ↦
        div_nonneg (abs_nonneg _) (hcut.apply j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).1.le
    calc ∑ j ∈ Finset.range (k + 1), ∑ j' ∈ (Finset.range (k + 1)).erase j,
            a j * a j' * ⟪w j, w j'⟫_ℝ
        ≤ ∑ j ∈ Finset.range (k + 1), ∑ j' ∈ (Finset.range (k + 1)).erase j,
            (C_K ^ 2 / (3 * (m : ℝ) ^ 2)) * ((|a j| / σ j) * (|a j'| / σ j')) :=
          Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun j' hj' ↦ hpair j hj j' hj'
      _ ≤ ∑ j ∈ Finset.range (k + 1), ∑ j' ∈ Finset.range (k + 1),
            (C_K ^ 2 / (3 * (m : ℝ) ^ 2)) * ((|a j| / σ j) * (|a j'| / σ j')) := by
          refine Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.erase_subset j _) fun j' hj' _ ↦ ?_
          have hσj := (hcut.apply j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).1.le
          have hσj' := (hcut.apply j' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj'))).1.le
          positivity
      _ = (C_K ^ 2 / (3 * (m : ℝ) ^ 2)) * (∑ j ∈ Finset.range (k + 1), |a j| / σ j) ^ 2 := by
          simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]; ring
      _ ≤ (C_K ^ 2 / (3 * (m : ℝ) ^ 2)) *
            ((C_K ^ 3 * ‖f‖ / (m : ℝ) ^ 2) *
              ∑ j ∈ Finset.range (k + 1), 1 / (specGap σ j * σ j ^ 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsum_nn hsum_le 2) (by positivity)
      _ = (C_K ^ 8 * ‖f‖ ^ 2 / (3 * (m : ℝ) ^ 6)) *
            (∑ j ∈ Finset.range (k + 1), 1 / (specGap σ j * σ j ^ 2)) ^ 2 := by ring
      _ ≤ (2 * C_K ^ 8 * ‖f‖ ^ 2 / (3 * (m : ℝ) ^ 6)) *
            (∑ j ∈ Finset.range (k + 1), 1 / (specGap σ j * σ j ^ 2)) ^ 2 := by
          have hnn : 0 ≤ C_K ^ 8 * ‖f‖ ^ 2 / (3 * (m : ℝ) ^ 6) := by positivity
          have h2 : 2 * C_K ^ 8 * ‖f‖ ^ 2 / (3 * (m : ℝ) ^ 6) =
              2 * (C_K ^ 8 * ‖f‖ ^ 2 / (3 * (m : ℝ) ^ 6)) := by ring
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  rw [hexpand]; exact add_le_add hdiag hoff

/-- Second residual norm bound (`coarse.tex` L1068–1075). -/
theorem general_residTerm2_bound (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    {v : ℕ → Lp ℝ 2 unitIccMeasure} (hv : IsRightSingularFamily (fredholmOp κ hκ) v)
    {m k : ℕ} (hm : 1 ≤ m)
    (hcut : BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K m k)
    (f : Lp ℝ 2 unitIccMeasure) :
    let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
    ‖∑ j ∈ Finset.range (k + 1),
        ⟪f, projApproxSingFun κ hκ v m j⟫_ℝ •
          (approxSingFun κ hκ m j - projApproxSingFun κ hκ v m j)‖ ≤
      (Real.sqrt (2 * (specMaxMult σ k : ℝ)) * C_K ^ 3 * ‖f‖ / (m : ℝ) ^ 2) *
        Real.sqrt (∑ j ∈ Finset.range (k + 1), 1 / (specGap σ j ^ 2 * σ j ^ 2)) := by
  intro σ
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hC := hκ.nonneg
  have hS_nn : 0 ≤ ∑ j ∈ Finset.range (k + 1), 1 / (specGap σ j ^ 2 * σ j ^ 2) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have htri : ‖∑ j ∈ Finset.range (k + 1),
        ⟪f, projApproxSingFun κ hκ v m j⟫_ℝ •
          (approxSingFun κ hκ m j - projApproxSingFun κ hκ v m j)‖ ≤
      ∑ j ∈ Finset.range (k + 1),
        |⟪f, projApproxSingFun κ hκ v m j⟫_ℝ| *
          ‖approxSingFun κ hκ m j - projApproxSingFun κ hκ v m j‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by rw [norm_smul, Real.norm_eq_abs])
  have hres_sum : ∑ j ∈ Finset.range (k + 1),
        ‖approxSingFun κ hκ m j - projApproxSingFun κ hκ v m j‖ ^ 2 ≤
      (C_K ^ 6 / (m : ℝ) ^ 4) *
        ∑ j ∈ Finset.range (k + 1), 1 / (specGap σ j ^ 2 * σ j ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hcj := belowSpectralCutoff_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hcut
    have h : ‖approxSingFun κ hκ m j - projApproxSingFun κ hκ v m j‖ ^ 2 ≤
        C_K ^ 6 / (specGap σ j ^ 2 * σ j ^ 2 * (m : ℝ) ^ 4) := by
      simpa only [projApproxSingFun_def] using norm_approxSingFun_sub_proj_sq_le κ hκ hv hm hcj
    exact h.trans_eq (by ring)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (k + 1))
    (fun j ↦ |⟪f, projApproxSingFun κ hκ v m j⟫_ℝ|)
    (fun j ↦ ‖approxSingFun κ hκ m j - projApproxSingFun κ hκ v m j‖)
  simp_rw [sq_abs] at hcs
  have hsq : ‖∑ j ∈ Finset.range (k + 1),
        ⟪f, projApproxSingFun κ hκ v m j⟫_ℝ •
          (approxSingFun κ hκ m j - projApproxSingFun κ hκ v m j)‖ ^ 2 ≤
      ((Real.sqrt (2 * (specMaxMult σ k : ℝ)) * C_K ^ 3 * ‖f‖ / (m : ℝ) ^ 2) *
        Real.sqrt (∑ j ∈ Finset.range (k + 1), 1 / (specGap σ j ^ 2 * σ j ^ 2))) ^ 2 :=
    calc _ ≤ (∑ j ∈ Finset.range (k + 1), |⟪f, projApproxSingFun κ hκ v m j⟫_ℝ| *
              ‖approxSingFun κ hκ m j - projApproxSingFun κ hκ v m j‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ j ∈ Finset.range (k + 1), ⟪f, projApproxSingFun κ hκ v m j⟫_ℝ ^ 2) *
            (∑ j ∈ Finset.range (k + 1),
              ‖approxSingFun κ hκ m j - projApproxSingFun κ hκ v m j‖ ^ 2) := hcs
      _ ≤ (2 * (specMaxMult σ k : ℝ) * ‖f‖ ^ 2) *
            ((C_K ^ 6 / (m : ℝ) ^ 4) *
              ∑ j ∈ Finset.range (k + 1), 1 / (specGap σ j ^ 2 * σ j ^ 2)) :=
          mul_le_mul (sum_inner_projApproxSingFun_sq_le κ hκ hv.orthonormal hm hcut f)
            hres_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = _ := by
          rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
            Real.sq_sqrt hS_nn]
          ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- Upper-block norm bound (`coarse.tex` L1120):
`‖∑_{j = k + 1}^{ψ_+(k)} ⟪f, P \tilde{v}_{jm}⟫ P \tilde{v}_{jm}‖ ≤
2 M_k √(∑_{j = ψ_-(k)}^{ψ_+(k)} ⟪f, v_j⟫²)`. -/
theorem general_upper_block_bound (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    {v : ℕ → Lp ℝ 2 unitIccMeasure} (hv : Orthonormal ℝ v) {m k : ℕ} (hm : 1 ≤ m)
    (hcut : BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K m k)
    (f : Lp ℝ 2 unitIccMeasure) :
    let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
    ‖∑ j ∈ Finset.Icc (k + 1) (specGroupMax σ k),
        ⟪f, projApproxSingFun κ hκ v m j⟫_ℝ • projApproxSingFun κ hκ v m j‖ ≤
      2 * (specMaxMult σ k : ℝ) *
        Real.sqrt (∑ j ∈ Finset.Icc (specGroupMin σ k) (specGroupMax σ k), ⟪f, v j⟫_ℝ ^ 2) := by
  intro σ
  have hanti : Antitone σ := fun _ _ hab ↦ NNReal.coe_le_coe.mpr
    ((fredholmOp κ hκ).antitone_singularValue hab)
  have hlim : Filter.Tendsto σ Filter.atTop (nhds 0) := NNReal.tendsto_coe.mpr
    (IsCompactOperator.tendsto_singularValue (isCompactOperator_fredholmOp κ hκ))
  have hcut' := belowSpectralCutoff_specGroupMax hanti hlim hcut
  have hS_nn : 0 ≤ ∑ j ∈ Finset.Icc (specGroupMin σ k) (specGroupMax σ k), ⟪f, v j⟫_ℝ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have htri : ‖∑ j ∈ Finset.Icc (k + 1) (specGroupMax σ k),
        ⟪f, projApproxSingFun κ hκ v m j⟫_ℝ • projApproxSingFun κ hκ v m j‖ ≤
      ∑ j ∈ Finset.Icc (k + 1) (specGroupMax σ k),
        |⟪f, projApproxSingFun κ hκ v m j⟫_ℝ| * ‖projApproxSingFun κ hκ v m j‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by rw [norm_smul, Real.norm_eq_abs])
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc (k + 1) (specGroupMax σ k))
    (fun j ↦ |⟪f, projApproxSingFun κ hκ v m j⟫_ℝ|) (fun j ↦ ‖projApproxSingFun κ hκ v m j‖)
  simp_rw [sq_abs] at hcs
  have hcard : (Finset.Icc (k + 1) (specGroupMax σ k)).card ≤ specMaxMult σ k := by
    have hmin := specGroupMin_le σ k
    have h1 : (Finset.Icc (k + 1) (specGroupMax σ k)).card = specGroupMax σ k - k := by
      rw [Nat.card_Icc]; omega
    have h2 : 1 + (specGroupMax σ k - specGroupMin σ k) ≤ specMaxMult σ k := by
      rw [specMaxMult_def]
      exact Nat.add_le_add_left
        (Finset.le_sup (f := fun l ↦ specGroupMax σ l - specGroupMin σ l)
          (Finset.mem_range.mpr (Nat.lt_succ_self k))) 1
    omega
  have hnorm_sum : ∑ j ∈ Finset.Icc (k + 1) (specGroupMax σ k),
        ‖projApproxSingFun κ hκ v m j‖ ^ 2 ≤ 2 * (specMaxMult σ k : ℝ) := by
    calc _ ≤ ∑ _j ∈ Finset.Icc (k + 1) (specGroupMax σ k), (2 : ℝ) :=
          Finset.sum_le_sum fun j hj ↦ norm_projApproxSingFun_sq_le_two κ hκ v hm
            (belowSpectralCutoff_mono (Finset.mem_Icc.mp hj).2 hcut')
      _ = ((Finset.Icc (k + 1) (specGroupMax σ k)).card : ℝ) * 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (specMaxMult σ k : ℝ) * 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) zero_le_two
      _ = 2 * (specMaxMult σ k : ℝ) := mul_comm _ _
  have hsq : ‖∑ j ∈ Finset.Icc (k + 1) (specGroupMax σ k),
        ⟪f, projApproxSingFun κ hκ v m j⟫_ℝ • projApproxSingFun κ hκ v m j‖ ^ 2 ≤
      (2 * (specMaxMult σ k : ℝ) *
        Real.sqrt (∑ j ∈ Finset.Icc (specGroupMin σ k) (specGroupMax σ k), ⟪f, v j⟫_ℝ ^ 2)) ^ 2 :=
    calc _ ≤ (∑ j ∈ Finset.Icc (k + 1) (specGroupMax σ k),
              |⟪f, projApproxSingFun κ hκ v m j⟫_ℝ| * ‖projApproxSingFun κ hκ v m j‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ j ∈ Finset.Icc (k + 1) (specGroupMax σ k), ⟪f, projApproxSingFun κ hκ v m j⟫_ℝ ^ 2) *
            (∑ j ∈ Finset.Icc (k + 1) (specGroupMax σ k),
              ‖projApproxSingFun κ hκ v m j‖ ^ 2) := hcs
      _ ≤ (2 * (specMaxMult σ k : ℝ) *
            ∑ j ∈ Finset.Icc (specGroupMin σ k) (specGroupMax σ k), ⟪f, v j⟫_ℝ ^ 2) *
            (2 * (specMaxMult σ k : ℝ)) :=
          mul_le_mul (sum_Icc_inner_projApproxSingFun_sq_le κ hκ hv hm hcut f)
            hnorm_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = _ := by rw [mul_pow, Real.sq_sqrt hS_nn]; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- When there is a spectral gap right after `\sigma_k` (`\psi_+(k) = k`), the upper-block sum
is identically `0`. -/
theorem general_upper_block_eq_zero_of_spectral_gap (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) (v : ℕ → Lp ℝ 2 unitIccMeasure) {m k : ℕ}
    (hgap : specGroupMax (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) k = k)
    (f : Lp ℝ 2 unitIccMeasure) :
    let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
    ∑ j ∈ Finset.Icc (k + 1) (specGroupMax σ k),
      ⟪f, projApproxSingFun κ hκ v m j⟫_ℝ • projApproxSingFun κ hκ v m j = 0 := by
  intro σ
  rw [hgap, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

end TermBounds

/-! ### Kernel Orthogonal Projection and Tail Expansion -/

section KernelAndTail

/-- Orthogonal projection onto `\ker(K)` for the continuous Fredholm operator
`K = fredholmOp κ hκ`. -/
def fredholmKerProj (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K) :
    Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure :=
  have : CompleteSpace
      (LinearMap.ker (fredholmOp κ hκ : Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure)) :=
    (isClosed_eq (fredholmOp κ hκ).continuous continuous_const).completeSpace_coe
  (LinearMap.ker
    (fredholmOp κ hκ : Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure)).starProjection

theorem fredholmKerProj_apply_mem (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    (f : Lp ℝ 2 unitIccMeasure) :
    fredholmKerProj κ hκ f ∈
      LinearMap.ker (fredholmOp κ hκ : Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure) := by
  have : CompleteSpace
      (LinearMap.ker (fredholmOp κ hκ : Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure)) :=
    (isClosed_eq (fredholmOp κ hκ).continuous continuous_const).completeSpace_coe
  exact Submodule.starProjection_apply_mem _ f

theorem sub_fredholmKerProj_mem_ker_orthogonal (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) (f : Lp ℝ 2 unitIccMeasure) :
    f - fredholmKerProj κ hκ f ∈
      (LinearMap.ker (fredholmOp κ hκ : Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure))ᗮ := by
  have : CompleteSpace
      (LinearMap.ker (fredholmOp κ hκ : Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure)) :=
    (isClosed_eq (fredholmOp κ hκ).continuous continuous_const).completeSpace_coe
  rw [Submodule.mem_orthogonal]
  intro u hu
  rw [real_inner_comm]
  exact Submodule.starProjection_inner_eq_zero f u hu

theorem fredholmKerProj_eq_zero_of_mem_ker_orthogonal (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {f : Lp ℝ 2 unitIccMeasure}
    (hf : f ∈ (LinearMap.ker (fredholmOp κ hκ :
      Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure))ᗮ) :
    fredholmKerProj κ hκ f = 0 := by
  have hp_mem := fredholmKerProj_apply_mem κ hκ f
  have h1 : ⟪fredholmKerProj κ hκ f, f⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).mp hf _ hp_mem
  have h2 : ⟪fredholmKerProj κ hκ f, f - fredholmKerProj κ hκ f⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp (sub_fredholmKerProj_mem_ker_orthogonal κ hκ f) _ hp_mem
  rw [inner_sub_right, h1, zero_sub, neg_eq_zero, real_inner_self_eq_norm_sq, sq_eq_zero_iff,
    norm_eq_zero] at h2
  exact h2

/-- Exact tail-norm identity for `f ∈ (\ker K)^\perp`. -/
theorem norm_sub_sum_basis_eq_sqrt_tsum_of_mem_ker_orthogonal (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {v : ℕ → Lp ℝ 2 unitIccMeasure}
    (hv : IsRightSingularFamily (fredholmOp κ hκ) v) {f : Lp ℝ 2 unitIccMeasure}
    (hf : f ∈ (LinearMap.ker (fredholmOp κ hκ :
      Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure))ᗮ) (N : ℕ) :
    ‖f - ∑ j : Fin N, ⟪f, v j.1⟫_ℝ • v j.1‖ =
      Real.sqrt (∑' j : ℕ, ⟪f, v (N + j)⟫_ℝ ^ 2) := by
  have htail := (hv.hasSum_tail_of_mem_ker_orthogonal hf N).2
  have htsum : ∑' j : ℕ, ⟪f, v (N + j)⟫_ℝ ^ 2 =
      ‖f - ∑ i ∈ Finset.range N, ⟪v i, f⟫_ℝ • v i‖ ^ 2 := by
    have hcomm : (fun j : ℕ ↦ ⟪f, v (N + j)⟫_ℝ ^ 2) = fun j : ℕ ↦ ⟪f, v (j + N)⟫_ℝ ^ 2 :=
      funext fun j ↦ by rw [Nat.add_comm]
    rw [hcomm, htail.tsum_eq]
  have hsum_eq : (∑ j : Fin N, ⟪f, v j.1⟫_ℝ • v j.1) =
      ∑ i ∈ Finset.range N, ⟪v i, f⟫_ℝ • v i := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ ⟪f, v i⟫_ℝ • v i)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm]
  rw [htsum, ← hsum_eq, Real.sqrt_sq (norm_nonneg _)]

/-- Unconditional tail projection bound separating the kernel component `‖P_{\ker K} f‖` from
the `(\ker K)^\perp` spectral tail for every `f : Lp ℝ 2 unitIccMeasure`. -/
theorem general_tail_projection_decomp (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    {v : ℕ → Lp ℝ 2 unitIccMeasure} (hv : IsRightSingularFamily (fredholmOp κ hκ) v)
    {N : ℕ} (hpos : ∀ j < N, 0 < ((fredholmOp κ hκ).singularValue j : ℝ))
    (f : Lp ℝ 2 unitIccMeasure) :
    ‖f - ∑ j : Fin N, ⟪f, v j.1⟫_ℝ • v j.1‖ ≤
      ‖fredholmKerProj κ hκ f‖ +
        Real.sqrt (∑' j : ℕ, ⟪f - fredholmKerProj κ hκ f, v (N + j)⟫_ℝ ^ 2) := by
  let f_orth := f - fredholmKerProj κ hκ f
  have hf_orth := sub_fredholmKerProj_mem_ker_orthogonal κ hκ f
  have hsum_eq : (∑ j : Fin N, ⟪f, v j.1⟫_ℝ • v j.1) =
      ∑ j : Fin N, ⟪f_orth, v j.1⟫_ℝ • v j.1 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hvj := hv.mem_ker_orthogonal_of_singularValue_pos (hpos j.1 j.isLt)
    have hker0 : ⟪fredholmKerProj κ hκ f, v j.1⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hvj _ (fredholmKerProj_apply_mem κ hκ f)
    dsimp only [f_orth]; rw [inner_sub_left, hker0, sub_zero]
  have hdecomp : f - ∑ j : Fin N, ⟪f, v j.1⟫_ℝ • v j.1 =
      fredholmKerProj κ hκ f + (f_orth - ∑ j : Fin N, ⟪f_orth, v j.1⟫_ℝ • v j.1) := by
    rw [hsum_eq]; dsimp only [f_orth]; abel
  rw [hdecomp]
  exact (norm_add_le _ _).trans_eq (by
    rw [norm_sub_sum_basis_eq_sqrt_tsum_of_mem_ker_orthogonal κ hκ hv hf_orth N])

end KernelAndTail

/-! ### Deterministic Error Bounds and Main Theorem `\ref{t4}` -/

section Theorem4

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
  Real.sqrt_le_iff.2 ⟨by positivity, by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩

/-- Quadrature discretization error bound in Theorem `\ref{t4}` (`coarse.tex` L409, L417). -/
def generalDiscretizationBound (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    (m k : ℕ) (f : Lp ℝ 2 unitIccMeasure) : ℝ :=
  let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
  ((1 + Real.sqrt (2 * (specMaxMult σ k : ℝ))) * C_K ^ 3 * ‖f‖ / (m : ℝ) ^ 2) *
    Real.sqrt (∑ j ∈ Finset.range (k + 1), 1 / (specGap σ j ^ 2 * σ j ^ 2)) +
  (Real.sqrt 2 * C_K ^ 4 * ‖f‖ / (Real.sqrt 3 * (m : ℝ) ^ 3)) *
    (∑ j ∈ Finset.range (k + 1), 1 / (specGap σ j * σ j ^ 2)) +
  (specMaxMult σ k : ℝ) *
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (specGroupMax σ k + 1) ↦
      20 * (specMaxMult σ i.1 : ℝ) * C_K ^ 3 * ‖f‖ /
        (specGap σ i.1 * σ i.1 * (m : ℝ) ^ 2))

theorem generalDiscretizationBound_def (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    (m k : ℕ) (f : Lp ℝ 2 unitIccMeasure) :
    generalDiscretizationBound κ hκ m k f =
      let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
      ((1 + Real.sqrt (2 * (specMaxMult σ k : ℝ))) * C_K ^ 3 * ‖f‖ / (m : ℝ) ^ 2) *
        Real.sqrt (∑ j ∈ Finset.range (k + 1), 1 / (specGap σ j ^ 2 * σ j ^ 2)) +
      (Real.sqrt 2 * C_K ^ 4 * ‖f‖ / (Real.sqrt 3 * (m : ℝ) ^ 3)) *
        (∑ j ∈ Finset.range (k + 1), 1 / (specGap σ j * σ j ^ 2)) +
      (specMaxMult σ k : ℝ) *
        Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (specGroupMax σ k + 1) ↦
          20 * (specMaxMult σ i.1 : ℝ) * C_K ^ 3 * ‖f‖ /
            (specGap σ i.1 * σ i.1 * (m : ℝ) ^ 2)) := by rfl

private lemma general_deterministic_error_bound_with_upperBlock (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {v : ℕ → Lp ℝ 2 unitIccMeasure}
    (hv : IsRightSingularFamily (fredholmOp κ hκ) v) {m k : ℕ} (hm : 1 ≤ m)
    (hcut : BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K m k)
    (f : Lp ℝ 2 unitIccMeasure) :
    let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
    ‖generalSpectralCutoff κ hκ (k + 1) m (WithLp.toLp 2 (generalExactData κ hκ m f)) - f‖ ≤
      ‖fredholmKerProj κ hκ f‖ +
      Real.sqrt (∑' j : ℕ, ⟪f - fredholmKerProj κ hκ f, v (specGroupMax σ k + 1 + j)⟫_ℝ ^ 2) +
      ‖∑ j ∈ Finset.Icc (k + 1) (specGroupMax σ k),
        ⟪f, projApproxSingFun κ hκ v m j⟫_ℝ • projApproxSingFun κ hκ v m j‖ +
      generalDiscretizationBound κ hκ m k f := by
  intro σ
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hC := hκ.nonneg
  have hanti : Antitone σ := fun _ _ hab ↦ NNReal.coe_le_coe.mpr
    ((fredholmOp κ hκ).antitone_singularValue hab)
  have hlim : Filter.Tendsto σ Filter.atTop (nhds 0) := NNReal.tendsto_coe.mpr
    (IsCompactOperator.tendsto_singularValue (isCompactOperator_fredholmOp κ hκ))
  have hk_pos : 0 < σ k := (hcut.apply k le_rfl).1
  have hkm : k + 1 ≤ m := Nat.succ_le_of_lt (lt_of_belowSpectralCutoff hκ hm hcut)
  have hcut' := belowSpectralCutoff_specGroupMax hanti hlim hcut
  let k' : ℕ := specGroupMax σ k
  have hk_le_k' : k ≤ k' := le_specGroupMax hlim hk_pos
  let resid1 : Lp ℝ 2 unitIccMeasure :=
    ∑ j ∈ Finset.range (k + 1),
      ⟪f, approxSingFun κ hκ m j - projApproxSingFun κ hκ v m j⟫_ℝ • approxSingFun κ hκ m j
  let resid2 : Lp ℝ 2 unitIccMeasure :=
    ∑ j ∈ Finset.range (k + 1),
      ⟪f, projApproxSingFun κ hκ v m j⟫_ℝ •
        (approxSingFun κ hκ m j - projApproxSingFun κ hκ v m j)
  let gramDiff : Lp ℝ 2 unitIccMeasure :=
    (∑ j : Fin (k' + 1), ⟪f, projApproxSingFun κ hκ v m j.1⟫_ℝ •
        projApproxSingFun κ hκ v m j.1) -
      ∑ j : Fin (k' + 1), ⟪f, v j.1⟫_ℝ • v j.1
  let tailDiff : Lp ℝ 2 unitIccMeasure := f - ∑ j : Fin (k' + 1), ⟪f, v j.1⟫_ℝ • v j.1
  let upperBlock : Lp ℝ 2 unitIccMeasure :=
    ∑ j ∈ Finset.Icc (k + 1) k',
      ⟪f, projApproxSingFun κ hκ v m j⟫_ℝ • projApproxSingFun κ hκ v m j
  have hrange_split : ∑ j ∈ Finset.range (k + 1),
        ⟪f, projApproxSingFun κ hκ v m j⟫_ℝ • projApproxSingFun κ hκ v m j =
      (∑ j : Fin (k' + 1),
        ⟪f, projApproxSingFun κ hκ v m j.1⟫_ℝ • projApproxSingFun κ hκ v m j.1) - upperBlock := by
    rw [Fin.sum_univ_eq_sum_range
      (fun j ↦ ⟪f, projApproxSingFun κ hκ v m j⟫_ℝ • projApproxSingFun κ hκ v m j)]
    have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Icc (k + 1) k') := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      have := Finset.mem_range.mp hj1; have := (Finset.mem_Icc.mp hj2).1; omega
    have hunion : Finset.range (k + 1) ∪ Finset.Icc (k + 1) k' = Finset.range (k' + 1) := by
      ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
    rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_right]
  have hdecomp :
      generalSpectralCutoff κ hκ (k + 1) m (WithLp.toLp 2 (generalExactData κ hκ m f)) - f =
        resid1 + resid2 + gramDiff - tailDiff - upperBlock := by
    rw [generalSpectralCutoff_generalExactData κ hκ hkm f]
    have hsplit : ∑ j ∈ Finset.range (k + 1),
          ⟪f, approxSingFun κ hκ m j⟫_ℝ • approxSingFun κ hκ m j =
        resid1 + resid2 + ∑ j ∈ Finset.range (k + 1),
          ⟪f, projApproxSingFun κ hκ v m j⟫_ℝ • projApproxSingFun κ hκ v m j := by
      dsimp only [resid1, resid2]; simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_sub_right, sub_smul, smul_sub]; abel
    rw [hsplit, hrange_split]; dsimp only [gramDiff, tailDiff]; abel
  have hnorm_tri :
      ‖generalSpectralCutoff κ hκ (k + 1) m (WithLp.toLp 2 (generalExactData κ hκ m f)) - f‖ ≤
        ‖resid1‖ + ‖resid2‖ + ‖gramDiff‖ + ‖tailDiff‖ + ‖upperBlock‖ := by
    rw [hdecomp]
    linarith [norm_sub_le (resid1 + resid2 + gramDiff - tailDiff) upperBlock,
      norm_sub_le (resid1 + resid2 + gramDiff) tailDiff,
      norm_add_le (resid1 + resid2) gramDiff, norm_add_le resid1 resid2]
  have hS1_nn : 0 ≤ ∑ j ∈ Finset.range (k + 1), 1 / (specGap σ j ^ 2 * σ j ^ 2) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hS2_nn : 0 ≤ ∑ j ∈ Finset.range (k + 1), 1 / (specGap σ j * σ j ^ 2) :=
    Finset.sum_nonneg fun j hj ↦ by
      have hgap := (hcut.apply j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).2.1; positivity
  have hR1 : ‖resid1‖ ≤
      (C_K ^ 3 * ‖f‖ / (m : ℝ) ^ 2) *
        Real.sqrt (∑ j ∈ Finset.range (k + 1), 1 / (specGap σ j ^ 2 * σ j ^ 2)) +
      (Real.sqrt 2 * C_K ^ 4 * ‖f‖ / (Real.sqrt 3 * (m : ℝ) ^ 3)) *
        (∑ j ∈ Finset.range (k + 1), 1 / (specGap σ j * σ j ^ 2)) := by
    let A := (C_K ^ 3 * ‖f‖ / (m : ℝ) ^ 2) *
      Real.sqrt (∑ j ∈ Finset.range (k + 1), 1 / (specGap σ j ^ 2 * σ j ^ 2))
    let B := (Real.sqrt 2 * C_K ^ 4 * ‖f‖ / (Real.sqrt 3 * (m : ℝ) ^ 3)) *
      (∑ j ∈ Finset.range (k + 1), 1 / (specGap σ j * σ j ^ 2))
    have hsq : ‖resid1‖ ^ 2 ≤ A ^ 2 + B ^ 2 := by
      refine (general_residTerm1_bound κ hκ hv hm hcut f).trans_eq ?_
      dsimp only [A, B]
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hS1_nn, mul_pow, div_pow, mul_pow, mul_pow,
        mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ring
    calc ‖resid1‖ = Real.sqrt (‖resid1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (A ^ 2 + B ^ 2) := Real.sqrt_le_sqrt hsq
      _ ≤ Real.sqrt (A ^ 2) + Real.sqrt (B ^ 2) :=
          sqrt_add_le_sqrt_add_sqrt (sq_nonneg A) (sq_nonneg B)
      _ = A + B := by rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
  have hR2 := general_residTerm2_bound κ hκ hv hm hcut f
  have hG := norm_sum_projApproxSingFun_sub_sum_basis_le κ hκ hv hm hcut f
  have hT := general_tail_projection_decomp κ hκ hv (N := k' + 1)
    (fun j hj ↦ (hcut'.apply j (Nat.lt_succ_iff.mp hj)).1) f
  have hR12 : (C_K ^ 3 * ‖f‖ / (m : ℝ) ^ 2) *
        Real.sqrt (∑ j ∈ Finset.range (k + 1), 1 / (specGap σ j ^ 2 * σ j ^ 2)) +
      (Real.sqrt (2 * (specMaxMult σ k : ℝ)) * C_K ^ 3 * ‖f‖ / (m : ℝ) ^ 2) *
        Real.sqrt (∑ j ∈ Finset.range (k + 1), 1 / (specGap σ j ^ 2 * σ j ^ 2)) =
      ((1 + Real.sqrt (2 * (specMaxMult σ k : ℝ))) * C_K ^ 3 * ‖f‖ / (m : ℝ) ^ 2) *
        Real.sqrt (∑ j ∈ Finset.range (k + 1), 1 / (specGap σ j ^ 2 * σ j ^ 2)) := by ring
  rw [generalDiscretizationBound_def]
  dsimp only
  linarith [hnorm_tri, hR1, hR2, hG, hT, hR12]

/-- Deterministic error bound for `f ∈ (\ker K)^\perp` (the last five terms of Theorem `\ref{t4}`,
reused directly in the proof of Theorem `\ref{t6}`). -/
theorem general_deterministic_error_bound_mem_ker_orthogonal (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {v : ℕ → Lp ℝ 2 unitIccMeasure}
    (hv : IsRightSingularFamily (fredholmOp κ hκ) v) {m k : ℕ} (hm : 1 ≤ m)
    (hcut : BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K m k)
    {f : Lp ℝ 2 unitIccMeasure}
    (hf : f ∈ (LinearMap.ker (fredholmOp κ hκ :
      Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure))ᗮ) :
    let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
    ‖generalSpectralCutoff κ hκ (k + 1) m (WithLp.toLp 2 (generalExactData κ hκ m f)) - f‖ ≤
      Real.sqrt (∑' j : ℕ, ⟪f, v (specGroupMax σ k + 1 + j)⟫_ℝ ^ 2) +
      2 * (specMaxMult σ k : ℝ) *
        Real.sqrt (∑ j ∈ Finset.Icc (specGroupMin σ k) (specGroupMax σ k), ⟪f, v j⟫_ℝ ^ 2) +
      generalDiscretizationBound κ hκ m k f := by
  intro σ
  have h := general_deterministic_error_bound_with_upperBlock κ hκ hv hm hcut f
  have hu := general_upper_block_bound κ hκ hv.orthonormal hm hcut f
  have h0 := fredholmKerProj_eq_zero_of_mem_ker_orthogonal κ hκ hf
  dsimp only at h hu
  rw [h0, norm_zero, zero_add, sub_zero] at h
  linarith

private lemma sqrt_integral_generalEstimator_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {m k : ℕ} (hm : 1 ≤ m)
    (hcut : BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K m k)
    (f : Lp ℝ 2 unitIccMeasure) {δ : ℝ} (hδ : 0 ≤ δ) {Z : Fin m → Ω → ℝ}
    (hZ : IsStandardWhiteNoise μ Z) :
    let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
    Real.sqrt (∫ ω, ‖generalEstimator κ hκ (k + 1) m f δ Z ω - f‖ ^ 2 ∂μ) ≤
      (2 * δ / Real.sqrt (m : ℝ)) * Real.sqrt (∑ j ∈ Finset.range (k + 1), 1 / σ j ^ 2) +
      ‖generalSpectralCutoff κ hκ (k + 1) m (WithLp.toLp 2 (generalExactData κ hκ m f)) - f‖ := by
  intro σ
  let s : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.1 < k + 1
  let y : Fin m → Lp ℝ 2 unitIccMeasure := fun j ↦
    (Real.sqrt (m : ℝ) * quadSingVal κ m j.1)⁻¹ • approxSingFun κ hκ m j.1
  let r : Lp ℝ 2 unitIccMeasure :=
    generalSpectralCutoff κ hκ (k + 1) m (WithLp.toLp 2 (generalExactData κ hκ m f)) - f
  have hrew : (fun ω ↦ ‖generalEstimator κ hκ (k + 1) m f δ Z ω - f‖ ^ 2) =
      fun ω ↦ ‖(∑ j ∈ s, ⟪noisyData 0 δ Z ω, quadLeftSingVec κ m j⟫_ℝ • y j) + r‖ ^ 2 := by
    ext ω
    rw [generalEstimator_def, noisyData_eq_toLp_add, generalSpectralCutoff_add,
      generalSpectralCutoff_noise_eq_finset_sum]
    dsimp only [s, y, r]; congr 1; abel_nf
  have hnoise_eq : ∫ ω, ‖generalSpectralCutoff κ hκ (k + 1) m (noisyData 0 δ Z ω)‖ ^ 2 ∂μ =
      δ ^ 2 * ∑ j ∈ s, ‖y j‖ ^ 2 := by
    have h0 : (fun ω ↦ ‖generalSpectralCutoff κ hκ (k + 1) m (noisyData 0 δ Z ω)‖ ^ 2) =
        fun ω ↦ ‖(∑ j ∈ s, ⟪noisyData 0 δ Z ω, quadLeftSingVec κ m j⟫_ℝ • y j) + 0‖ ^ 2 := by
      ext ω; rw [add_zero, generalSpectralCutoff_noise_eq_finset_sum]
    rw [h0, integral_norm_sq_random_sum_finset_add_det_of_orthonormal hZ δ s
      (orthonormal_quadLeftSingVec κ m) y 0, norm_zero, zero_pow two_ne_zero, add_zero]
  have hpyth : ∫ ω, ‖generalEstimator κ hκ (k + 1) m f δ Z ω - f‖ ^ 2 ∂μ =
      ∫ ω, ‖generalSpectralCutoff κ hκ (k + 1) m (noisyData 0 δ Z ω)‖ ^ 2 ∂μ + ‖r‖ ^ 2 := by
    rw [hrew, integral_norm_sq_random_sum_finset_add_det_of_orthonormal hZ δ s
      (orthonormal_quadLeftSingVec κ m) y r, ← hnoise_eq]
  have hsqrt_noise :
      Real.sqrt (∫ ω, ‖generalSpectralCutoff κ hκ (k + 1) m (noisyData 0 δ Z ω)‖ ^ 2 ∂μ) ≤
        (2 * δ / Real.sqrt (m : ℝ)) * Real.sqrt (∑ j ∈ Finset.range (k + 1), 1 / σ j ^ 2) := by
    refine (Real.sqrt_le_sqrt (general_noise_term_bound κ hκ hm hcut δ hZ)).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
      show (4 * δ ^ 2 : ℝ) = (2 * δ) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hpyth]
  have hnn : 0 ≤ ∫ ω, ‖generalSpectralCutoff κ hκ (k + 1) m (noisyData 0 δ Z ω)‖ ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have htri := sqrt_add_le_sqrt_add_sqrt hnn (sq_nonneg ‖r‖)
  rw [Real.sqrt_sq (norm_nonneg _)] at htri
  linarith

/-- **Unconditional Theorem `\ref{t4}`**: root-mean-square error bound valid for every
`f : Lp ℝ 2 unitIccMeasure`, exposing the kernel projection contribution `‖fredholmKerProj κ hκ f‖`
and the discretization error `generalDiscretizationBound κ hκ m k f`. -/
theorem general_estimator_error_bound_unconditional {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {v : ℕ → Lp ℝ 2 unitIccMeasure}
    (hv : IsRightSingularFamily (fredholmOp κ hκ) v) {m k : ℕ} (hm : 1 ≤ m)
    (hcut : BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K m k)
    (f : Lp ℝ 2 unitIccMeasure) {δ : ℝ} (hδ : 0 ≤ δ) {Z : Fin m → Ω → ℝ}
    (hZ : IsStandardWhiteNoise μ Z) :
    let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
    Real.sqrt (∫ ω, ‖generalEstimator κ hκ (k + 1) m f δ Z ω - f‖ ^ 2 ∂μ) ≤
      (2 * δ / Real.sqrt (m : ℝ)) * Real.sqrt (∑ j ∈ Finset.range (k + 1), 1 / σ j ^ 2) +
      ‖fredholmKerProj κ hκ f‖ +
      Real.sqrt (∑' j : ℕ, ⟪f - fredholmKerProj κ hκ f, v (specGroupMax σ k + 1 + j)⟫_ℝ ^ 2) +
      2 * (specMaxMult σ k : ℝ) *
        Real.sqrt (∑ j ∈ Finset.Icc (specGroupMin σ k) (specGroupMax σ k), ⟪f, v j⟫_ℝ ^ 2) +
      generalDiscretizationBound κ hκ m k f := by
  intro σ
  have h1 := sqrt_integral_generalEstimator_sub_le κ hκ hm hcut f hδ hZ
  have h2 := general_deterministic_error_bound_with_upperBlock κ hκ hv hm hcut f
  have hu := general_upper_block_bound κ hκ hv.orthonormal hm hcut f
  linarith

/-- **Theorem `\ref{t4}`** (`coarse.tex` L405–412): exact root-mean-square error bound for the
discrete quadrature spectral cut-off estimator `\tilde{f}^\delta_{k,m}` on `(\ker K)^\perp`. -/
theorem general_estimator_error_bound_mem_ker_orthogonal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {v : ℕ → Lp ℝ 2 unitIccMeasure}
    (hv : IsRightSingularFamily (fredholmOp κ hκ) v) {m k : ℕ} (hm : 1 ≤ m)
    (hcut : BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K m k)
    {f : Lp ℝ 2 unitIccMeasure}
    (hf : f ∈ (LinearMap.ker (fredholmOp κ hκ :
      Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure))ᗮ)
    {δ : ℝ} (hδ : 0 ≤ δ) {Z : Fin m → Ω → ℝ} (hZ : IsStandardWhiteNoise μ Z) :
    let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
    Real.sqrt (∫ ω, ‖generalEstimator κ hκ (k + 1) m f δ Z ω - f‖ ^ 2 ∂μ) ≤
      (2 * δ / Real.sqrt (m : ℝ)) * Real.sqrt (∑ j ∈ Finset.range (k + 1), 1 / σ j ^ 2) +
      Real.sqrt (∑' j : ℕ, ⟪f, v (specGroupMax σ k + 1 + j)⟫_ℝ ^ 2) +
      2 * (specMaxMult σ k : ℝ) *
        Real.sqrt (∑ j ∈ Finset.Icc (specGroupMin σ k) (specGroupMax σ k), ⟪f, v j⟫_ℝ ^ 2) +
      ((1 + Real.sqrt (2 * (specMaxMult σ k : ℝ))) * C_K ^ 3 * ‖f‖ / (m : ℝ) ^ 2) *
        Real.sqrt (∑ j ∈ Finset.range (k + 1), 1 / (specGap σ j ^ 2 * σ j ^ 2)) +
      (Real.sqrt 2 * C_K ^ 4 * ‖f‖ / (Real.sqrt 3 * (m : ℝ) ^ 3)) *
        (∑ j ∈ Finset.range (k + 1), 1 / (specGap σ j * σ j ^ 2)) +
      (specMaxMult σ k : ℝ) *
        Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (specGroupMax σ k + 1) ↦
          20 * (specMaxMult σ i.1 : ℝ) * C_K ^ 3 * ‖f‖ /
            (specGap σ i.1 * σ i.1 * (m : ℝ) ^ 2)) := by
  intro σ
  have h1 := sqrt_integral_generalEstimator_sub_le κ hκ hm hcut f hδ hZ
  have h2 := general_deterministic_error_bound_mem_ker_orthogonal κ hκ hv hm hcut hf
  rw [generalDiscretizationBound_def] at h2
  dsimp only at h2
  linarith

/-- Corollary of Theorem `\ref{t4}` for injective Fredholm operators (`\ker K = {0}`), holding
for every `f : Lp ℝ 2 unitIccMeasure`. -/
theorem general_estimator_error_bound_of_injective {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K)
    (hker : LinearMap.ker (fredholmOp κ hκ :
      Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure) = ⊥)
    {v : ℕ → Lp ℝ 2 unitIccMeasure} (hv : IsRightSingularFamily (fredholmOp κ hκ) v)
    {m k : ℕ} (hm : 1 ≤ m)
    (hcut : BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K m k)
    (f : Lp ℝ 2 unitIccMeasure) {δ : ℝ} (hδ : 0 ≤ δ) {Z : Fin m → Ω → ℝ}
    (hZ : IsStandardWhiteNoise μ Z) :
    let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
    Real.sqrt (∫ ω, ‖generalEstimator κ hκ (k + 1) m f δ Z ω - f‖ ^ 2 ∂μ) ≤
      (2 * δ / Real.sqrt (m : ℝ)) * Real.sqrt (∑ j ∈ Finset.range (k + 1), 1 / σ j ^ 2) +
      Real.sqrt (∑' j : ℕ, ⟪f, v (specGroupMax σ k + 1 + j)⟫_ℝ ^ 2) +
      2 * (specMaxMult σ k : ℝ) *
        Real.sqrt (∑ j ∈ Finset.Icc (specGroupMin σ k) (specGroupMax σ k), ⟪f, v j⟫_ℝ ^ 2) +
      generalDiscretizationBound κ hκ m k f := by
  intro σ
  have h := general_estimator_error_bound_mem_ker_orthogonal κ hκ hv hm hcut
    (f := f) (by rw [hker, Submodule.bot_orthogonal_eq_top]; exact Submodule.mem_top) hδ hZ
  rw [generalDiscretizationBound_def]; dsimp only at h ⊢; linarith

/-- Spectral-gap specialization of Theorem `\ref{t4}` (`coarse.tex` L413): when `\psi_+(k) = k`,
the third term `2 M_k √(∑_{j = \psi_-(k)}^{\psi_+(k)} (f, v_j)²)` vanishes identically. -/
theorem general_estimator_error_bound_of_spectral_gap {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {v : ℕ → Lp ℝ 2 unitIccMeasure}
    (hv : IsRightSingularFamily (fredholmOp κ hκ) v) {m k : ℕ} (hm : 1 ≤ m)
    (hcut : BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K m k)
    (hgap : specGroupMax (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) k = k)
    {f : Lp ℝ 2 unitIccMeasure}
    (hf : f ∈ (LinearMap.ker (fredholmOp κ hκ :
      Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure))ᗮ)
    {δ : ℝ} (hδ : 0 ≤ δ) {Z : Fin m → Ω → ℝ} (hZ : IsStandardWhiteNoise μ Z) :
    let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
    Real.sqrt (∫ ω, ‖generalEstimator κ hκ (k + 1) m f δ Z ω - f‖ ^ 2 ∂μ) ≤
      (2 * δ / Real.sqrt (m : ℝ)) * Real.sqrt (∑ j ∈ Finset.range (k + 1), 1 / σ j ^ 2) +
      Real.sqrt (∑' j : ℕ, ⟪f, v (k + 1 + j)⟫_ℝ ^ 2) +
      generalDiscretizationBound κ hκ m k f := by
  intro σ
  have h1 := sqrt_integral_generalEstimator_sub_le κ hκ hm hcut f hδ hZ
  have h2 := general_deterministic_error_bound_with_upperBlock κ hκ hv hm hcut f
  have h0 := fredholmKerProj_eq_zero_of_mem_ker_orthogonal κ hκ hf
  have hu := general_upper_block_eq_zero_of_spectral_gap κ hκ v (m := m) hgap f
  dsimp only at h2 hu
  rw [h0, hu, norm_zero, zero_add, add_zero, sub_zero, hgap] at h2
  linarith

end Theorem4

end Papers.arxiv_2401_16250
