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

public import Papers.arxiv_2401_16250.GeneralTheorem4
public import Papers.arxiv_2401_16250.GeneralTheorem6
public import Papers.arxiv_2401_16250.SmoothKernelExamples

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Counterexamples for Literal Theorems 4 & 6 and Joint Non-Vacuity Witnesses

This module establishes two genuine-carrier counterexamples and two intended-domain joint
non-vacuity witnesses for Section `\ref{s5}` of Griebel and Jahn (`arXiv:2401.16250`):

1. **Counterexamples to literal Theorems `\ref{t4}` and `\ref{t6}`**: Under Assumption `\ref{a1}`
   alone (without restricting $f \in (\ker K)^\perp$ or requiring $\ker K = \{0\}$), the smooth
   infinite-rank full-rank kernel `nonInjectiveC2Kernel` satisfies `IsFullRankC2Kernel` for every
   $m \ge 1$ and $J_m \ge 1$ for every $m \ge 30000$, yet for the unit-norm kernel vector
   $f = \text{sinBasisL2 } 0 \in \ker K$, every spectral cut-off estimator lies in $(\ker K)^\perp$
   and hence has root-mean-square error at least $\|f\| = 1$, whereas the literal right-hand sides
   of Theorems `\ref{t4}` and `\ref{t6}` are strictly smaller than $1$ (at $m = 10^6$, resp.
   $m = 2 \cdot 10^6, o = 2$, with $\delta = 1 > 0$ and standard Rademacher white noise).
2. **Joint non-vacuity witnesses**: On the injective $C^\infty$ full-rank kernel
   `injectiveC2Kernel` with the non-monomial target $f = v_0 + \frac{1}{2} v_1 \neq 0$, all
   hypotheses of the repaired Theorems `\ref{t4}` and `\ref{t6}` hold jointly and instantiate
   their conclusions explicitly.

## Main declarations

- `generalSpectralCutoff_mem_ker_orthogonal`
- `norm_le_sqrt_integral_generalEstimator_sub_of_mem_ker`
- `norm_le_sqrt_integral_generalAveragedEstimator_sub_of_mem_ker`
- `counterexample_literal_theorem4`
- `counterexample_literal_theorem6`
- `theorem4_injective_nonvacuity_witness`
- `theorem6_injective_nonvacuity_witness`

## Source correspondence

- Theorem `\ref{t4}` (`coarse.tex` L405–412) and proof (`coarse.tex` L1078):
  `counterexample_literal_theorem4`, `theorem4_injective_nonvacuity_witness`
- Theorem `\ref{t6}` (`coarse.tex` L426–433):
  `counterexample_literal_theorem6`, `theorem6_injective_nonvacuity_witness`

## Formalization notes

Documents and formalizes the missing $f \in (\ker K)^\perp$ (or $\ker K = \{0\}$) hypothesis in
Theorems `\ref{t4}` and `\ref{t6}`; see `Papers/arxiv-2401.16250/README.md`
(`## Formalization Notes`).
-/

public section
noncomputable section

namespace Papers.arxiv_2401_16250

open MeasureTheory ContinuousLinearMap
open scoped BigOperators InnerProductSpace NNReal Matrix Real Topology

/-! ### Orthogonality of Spectral Cut-Off Estimators to `\ker K` -/

section KerOrthogonality

/-- Every discrete spectral cut-off reconstruction `generalSpectralCutoff κ hκ k m g` lies in
`(\ker K)ᗮ`. -/
theorem generalSpectralCutoff_mem_ker_orthogonal (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) (k m : ℕ) (g : EuclideanSpace ℝ (Fin m)) :
    generalSpectralCutoff κ hκ k m g ∈
      (LinearMap.ker (fredholmOp κ hκ :
        Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure))ᗮ := by
  rw [generalSpectralCutoff_def]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  split_ifs
  · exact Submodule.smul_mem _ _ (approxSingFun_mem_ker_orthogonal κ hκ m j)
  · exact Submodule.zero_mem _

/-- For any `f ∈ \ker K`, every realization of `generalEstimator` has squared error at least
`‖f‖²`. -/
theorem norm_sq_le_norm_sq_generalEstimator_sub_of_mem_ker {Ω : Type*} (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) (k m : ℕ) {f : Lp ℝ 2 unitIccMeasure}
    (hf : f ∈ LinearMap.ker (fredholmOp κ hκ :
      Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure))
    (δ : ℝ) (Z : Fin m → Ω → ℝ) (ω : Ω) :
    ‖f‖ ^ 2 ≤ ‖generalEstimator κ hκ k m f δ Z ω - f‖ ^ 2 := by
  have horth : ⟪generalEstimator κ hκ k m f δ Z ω, f⟫_ℝ = 0 := by
    rw [generalEstimator_def, real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp
      (generalSpectralCutoff_mem_ker_orthogonal κ hκ k m _) f hf
  rw [norm_sub_sq_real, horth, mul_zero, sub_zero]
  linarith [sq_nonneg ‖generalEstimator κ hκ k m f δ Z ω‖]

/-- For any `f ∈ \ker K`, every realization of `generalAveragedEstimator` has squared error at
least `‖f‖²`. -/
theorem norm_sq_le_norm_sq_generalAveragedEstimator_sub_of_mem_ker {Ω : Type*} (κ : ℝ → ℝ → ℝ)
    {C_K : ℝ} (hκ : IsC2KernelBound κ C_K) (o k m : ℕ) {f : Lp ℝ 2 unitIccMeasure}
    (hf : f ∈ LinearMap.ker (fredholmOp κ hκ :
      Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure))
    (δ : ℝ) (Z : Fin m → Ω → ℝ) (ω : Ω) :
    ‖f‖ ^ 2 ≤ ‖generalAveragedEstimator κ hκ o k m f δ Z ω - f‖ ^ 2 := by
  have horth : ⟪generalAveragedEstimator κ hκ o k m f δ Z ω, f⟫_ℝ = 0 := by
    rw [generalAveragedEstimator_def, real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp
      (generalSpectralCutoff_mem_ker_orthogonal κ hκ k (m / o) _) f hf
  rw [norm_sub_sq_real, horth, mul_zero, sub_zero]
  linarith [sq_nonneg ‖generalAveragedEstimator κ hκ o k m f δ Z ω‖]

/-- Root-mean-square error lower bound `‖f‖ ≤ √(E‖\tilde{f}^\delta_{k,m} - f‖²)` for
`f ∈ \ker K`. -/
theorem norm_le_sqrt_integral_generalEstimator_sub_of_mem_ker {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) (k m : ℕ) {f : Lp ℝ 2 unitIccMeasure}
    (hf : f ∈ LinearMap.ker (fredholmOp κ hκ :
      Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure))
    (δ : ℝ) {Z : Fin m → Ω → ℝ} (hZ : IsStandardWhiteNoise μ Z) :
    ‖f‖ ≤ Real.sqrt (∫ ω, ‖generalEstimator κ hκ k m f δ Z ω - f‖ ^ 2 ∂μ) := by
  have hle : ‖f‖ ^ 2 ≤ ∫ ω, ‖generalEstimator κ hκ k m f δ Z ω - f‖ ^ 2 ∂μ := by
    calc ‖f‖ ^ 2 = ∫ _ : Ω, ‖f‖ ^ 2 ∂μ := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ ≤ ∫ ω, ‖generalEstimator κ hκ k m f δ Z ω - f‖ ^ 2 ∂μ :=
          integral_mono (integrable_const _)
            (integrable_norm_sq_generalEstimator_sub κ hκ k m f δ hZ)
            (fun ω ↦ norm_sq_le_norm_sq_generalEstimator_sub_of_mem_ker κ hκ k m hf δ Z ω)
  calc ‖f‖ = Real.sqrt (‖f‖ ^ 2) := (Real.sqrt_sq (norm_nonneg f)).symm
    _ ≤ Real.sqrt (∫ ω, ‖generalEstimator κ hκ k m f δ Z ω - f‖ ^ 2 ∂μ) := Real.sqrt_le_sqrt hle

/-- Root-mean-square error lower bound `‖f‖ ≤ √(E‖\overline{\tilde{f}}^\delta_{k,m_o} - f‖²)` for
`f ∈ \ker K`. -/
theorem norm_le_sqrt_integral_generalAveragedEstimator_sub_of_mem_ker {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {m o : ℕ} (ho : 1 ≤ o) (hdvd : o ∣ m) (k : ℕ)
    {f : Lp ℝ 2 unitIccMeasure}
    (hf : f ∈ LinearMap.ker (fredholmOp κ hκ :
      Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure))
    (δ : ℝ) {Z : Fin m → Ω → ℝ} (hZ : IsStandardWhiteNoise μ Z) :
    ‖f‖ ≤ Real.sqrt (∫ ω, ‖generalAveragedEstimator κ hκ o k m f δ Z ω - f‖ ^ 2 ∂μ) := by
  have hle : ‖f‖ ^ 2 ≤ ∫ ω, ‖generalAveragedEstimator κ hκ o k m f δ Z ω - f‖ ^ 2 ∂μ := by
    calc ‖f‖ ^ 2 = ∫ _ : Ω, ‖f‖ ^ 2 ∂μ := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ ≤ ∫ ω, ‖generalAveragedEstimator κ hκ o k m f δ Z ω - f‖ ^ 2 ∂μ :=
          integral_mono (integrable_const _)
            (integrable_norm_sq_generalAveragedEstimator_sub κ hκ ho hdvd k f δ hZ)
            (fun ω ↦ norm_sq_le_norm_sq_generalAveragedEstimator_sub_of_mem_ker κ hκ o k m hf δ Z ω)
  calc ‖f‖ = Real.sqrt (‖f‖ ^ 2) := (Real.sqrt_sq (norm_nonneg f)).symm
    _ ≤ Real.sqrt (∫ ω, ‖generalAveragedEstimator κ hκ o k m f δ Z ω - f‖ ^ 2 ∂μ) :=
        Real.sqrt_le_sqrt hle

end KerOrthogonality

/-! ### Spectral Parameters for Geometric Spectrum `\sigma_n = 100^{-n}` -/

section GeometricSpectrum

private lemma geom_hundredth_strictAnti : StrictAnti (fun n : ℕ ↦ (1 / 100 : ℝ) ^ n) :=
  fun _ _ h ↦ pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) h

private lemma specGroupMin_zero (σ : ℕ → ℝ) : specGroupMin σ 0 = 0 :=
  Nat.eq_zero_of_le_zero (specGroupMin_le σ 0)

private lemma specGroupMax_geom_zero {σ : ℕ → ℝ} (hσ : ∀ n, σ n = (1 / 100 : ℝ) ^ n) :
    specGroupMax σ 0 = 0 := by
  have hset : {i : ℕ | σ i = σ 0} = {0} := by
    ext i; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hσ]
    exact ⟨fun h ↦ geom_hundredth_strictAnti.injective h, fun h ↦ h ▸ rfl⟩
  rw [specGroupMax_def, hset, csSup_singleton]

private lemma specMaxMult_geom_zero {σ : ℕ → ℝ} (hσ : ∀ n, σ n = (1 / 100 : ℝ) ^ n) :
    specMaxMult σ 0 = 1 := by
  rw [specMaxMult_def, Finset.range_one, Finset.sup_singleton,
    specGroupMax_geom_zero hσ, specGroupMin_zero σ]

private lemma specGap_geom_zero {σ : ℕ → ℝ} (hσ : ∀ n, σ n = (1 / 100 : ℝ) ^ n) :
    specGap σ 0 = 1 - (1 / 100 : ℝ) ^ 2 := by
  rw [specGap_def, specGroupMin_zero σ]
  simp only [↓reduceIte, specGroupMax_geom_zero hσ, zero_add, hσ 0, hσ 1]
  norm_num

private lemma generalDiscretizationBound_geom_zero_lt {κ : ℝ → ℝ → ℝ} {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) (hCK_le : C_K ≤ 300)
    (hσ : ∀ n, ((fredholmOp κ hκ).singularValue n : ℝ) = (1 / 100 : ℝ) ^ n)
    {f : Lp ℝ 2 unitIccMeasure} (hf_norm : ‖f‖ = 1) :
    generalDiscretizationBound κ hκ 1000000 0 f < (1 / 10 : ℝ) := by
  set σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
  have hCK_nn : 0 ≤ C_K := hκ.nonneg
  have hσ0 : σ 0 = 1 := by simpa [σ] using hσ 0
  have hgap0 : specGap σ 0 = 9999 / 10000 := by rw [specGap_geom_zero hσ]; norm_num
  have hM0 : specMaxMult σ 0 = 1 := specMaxMult_geom_zero hσ
  have hmax0 : specGroupMax σ 0 = 0 := specGroupMax_geom_zero hσ
  have hsup_eq :
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (specGroupMax σ 0 + 1) ↦
        20 * (specMaxMult σ i.1 : ℝ) * C_K ^ 3 * ‖f‖ /
          (specGap σ i.1 * σ i.1 * (1000000 : ℝ) ^ 2)) =
      20 * C_K ^ 3 / ((9999 / 10000 : ℝ) * (1000000 : ℝ) ^ 2) := by
    have hfun : ∀ i : Fin (specGroupMax σ 0 + 1),
        20 * (specMaxMult σ i.1 : ℝ) * C_K ^ 3 * ‖f‖ /
          (specGap σ i.1 * σ i.1 * (1000000 : ℝ) ^ 2) =
        20 * C_K ^ 3 / ((9999 / 10000 : ℝ) * (1000000 : ℝ) ^ 2) := fun i ↦ by
      have hi0 : i.1 = 0 := by have := i.2; omega
      rw [hi0, hM0, hgap0, hσ0, hf_norm]; norm_num
    simp_rw [hfun]
    exact Finset.sup'_const _ _
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_iff]; norm_num
  have hsqrt3 : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hCK3 : C_K ^ 3 ≤ 300 ^ 3 := pow_le_pow_left₀ hCK_nn hCK_le 3
  have hCK4 : C_K ^ 4 ≤ 300 ^ 4 := pow_le_pow_left₀ hCK_nn hCK_le 4
  rw [generalDiscretizationBound_def]
  change ((1 + Real.sqrt (2 * (specMaxMult σ 0 : ℝ))) * C_K ^ 3 * ‖f‖ / (1000000 : ℝ) ^ 2) *
        Real.sqrt (∑ j ∈ Finset.range 1, 1 / (specGap σ j ^ 2 * σ j ^ 2)) +
      (Real.sqrt 2 * C_K ^ 4 * ‖f‖ / (Real.sqrt 3 * (1000000 : ℝ) ^ 3)) *
        (∑ j ∈ Finset.range 1, 1 / (specGap σ j * σ j ^ 2)) +
      (specMaxMult σ 0 : ℝ) *
        Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (specGroupMax σ 0 + 1) ↦
          20 * (specMaxMult σ i.1 : ℝ) * C_K ^ 3 * ‖f‖ /
            (specGap σ i.1 * σ i.1 * (1000000 : ℝ) ^ 2)) < 1 / 10
  rw [hsup_eq, Finset.sum_range_one, Finset.sum_range_one, hM0, hgap0, hσ0, hf_norm]
  have hsqrt_gap : Real.sqrt (1 / ((9999 / 10000 : ℝ) ^ 2 * (1 : ℝ) ^ 2)) = 10000 / 9999 := by
    rw [show (1 / ((9999 / 10000 : ℝ) ^ 2 * (1 : ℝ) ^ 2)) = (10000 / 9999 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsqrt_gap]
  have ht1 : ((1 + Real.sqrt (2 * ((1 : ℕ) : ℝ))) * C_K ^ 3 * 1 / (1000000 : ℝ) ^ 2) *
      (10000 / 9999 : ℝ) ≤ (3 * (300 : ℝ) ^ 3 / (1000000 : ℝ) ^ 2) * (10000 / 9999 : ℝ) := by
    have h1 : 1 + Real.sqrt (2 * ((1 : ℕ) : ℝ)) ≤ 3 := by
      simp only [Nat.cast_one, mul_one]; linarith
    have h2 : (1 + Real.sqrt (2 * ((1 : ℕ) : ℝ))) * C_K ^ 3 ≤ 3 * (300 : ℝ) ^ 3 :=
      mul_le_mul h1 hCK3 (by positivity) (by norm_num)
    rw [mul_one]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2 (by positivity)) (by norm_num)
  have ht2 : (Real.sqrt 2 * C_K ^ 4 * 1 / (Real.sqrt 3 * (1000000 : ℝ) ^ 3)) *
      (1 / ((9999 / 10000 : ℝ) * (1 : ℝ) ^ 2)) ≤
      (2 * (300 : ℝ) ^ 4 / (1 * (1000000 : ℝ) ^ 3)) * (10000 / 9999 : ℝ) := by
    have hnum : Real.sqrt 2 * C_K ^ 4 * 1 ≤ 2 * (300 : ℝ) ^ 4 := by
      rw [mul_one]; exact mul_le_mul hsqrt2 hCK4 (by positivity) (by norm_num)
    have hden : (1 : ℝ) * (1000000 : ℝ) ^ 3 ≤ Real.sqrt 3 * (1000000 : ℝ) ^ 3 := by gcongr
    have hdiv : Real.sqrt 2 * C_K ^ 4 * 1 / (Real.sqrt 3 * (1000000 : ℝ) ^ 3) ≤
        2 * (300 : ℝ) ^ 4 / (1 * (1000000 : ℝ) ^ 3) :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    have hfac : 1 / ((9999 / 10000 : ℝ) * (1 : ℝ) ^ 2) = 10000 / 9999 := by norm_num
    rw [hfac]
    exact mul_le_mul_of_nonneg_right hdiv (by norm_num)
  have ht3 : ((1 : ℕ) : ℝ) * (20 * C_K ^ 3 / ((9999 / 10000 : ℝ) * (1000000 : ℝ) ^ 2)) ≤
      20 * (300 : ℝ) ^ 3 / ((9999 / 10000 : ℝ) * (1000000 : ℝ) ^ 2) := by
    simp only [Nat.cast_one, one_mul]; gcongr
  linarith

end GeometricSpectrum

/-! ### Counterexamples to Literal Theorems `\ref{t4}` and `\ref{t6}` -/

section Counterexamples

/-- **Counterexample to literal Theorem `\ref{t4}`** (`coarse.tex` L405–412, `arXiv:2401.16250`):
Under all hypotheses of Theorem `\ref{t4}` (including Assumption `\ref{a1}`, strictly positive
noise `\delta = 1 > 0`, standard white noise `Z`, infinite-rank `C^2` full-rank kernel
`nonInjectiveC2Kernel`, and `1 ≤ J_m`), taking `f = sinBasisL2 0 ∈ \ker K` violates the literal
inequality of Theorem `\ref{t4}` strictly (`RHS < 1 ≤ LHS`). -/
theorem counterexample_literal_theorem4 :
    let κ := nonInjectiveC2Kernel
    let C_K := kernelC2Const κ
    let hκ := isC2KernelBound_kernelC2Const contDiffOn_nonInjectiveC2Kernel
    let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
    let v : ℕ → Lp ℝ 2 unitIccMeasure := fun n ↦ sinBasisL2 (2 * n + 1)
    let m : ℕ := 1000000
    let k : ℕ := 0
    let f : Lp ℝ 2 unitIccMeasure := sinBasisL2 0
    let δ : ℝ := 1
    let μ := rademacherProductMeasure m
    let Z := rademacherWhiteNoise m
    IsFullRankC2Kernel κ m ∧
      IsRightSingularFamily (fredholmOp κ hκ) v ∧
      BelowSpectralCutoff σ C_K m k ∧
      1 ≤ approxCutoffCount σ C_K m ∧
      0 < δ ∧
      IsStandardWhiteNoise μ Z ∧
      ((2 * δ / Real.sqrt (m : ℝ)) * Real.sqrt (∑ j ∈ Finset.range (k + 1), 1 / σ j ^ 2) +
        Real.sqrt (∑' j : ℕ, ⟪f, v (specGroupMax σ k + 1 + j)⟫_ℝ ^ 2) +
        2 * (specMaxMult σ k : ℝ) *
          Real.sqrt (∑ j ∈ Finset.Icc (specGroupMin σ k) (specGroupMax σ k), ⟪f, v j⟫_ℝ ^ 2) +
        generalDiscretizationBound κ hκ m k f) <
      Real.sqrt (∫ ω, ‖generalEstimator κ hκ (k + 1) m f δ Z ω - f‖ ^ 2 ∂μ) := by
  intro κ C_K hκ σ v m k f δ μ Z
  have hfull : IsFullRankC2Kernel κ m := isFullRankC2Kernel_nonInjectiveC2Kernel (by omega)
  have hv : IsRightSingularFamily (fredholmOp κ hκ) v :=
    isRightSingularFamily_nonInjectiveC2Kernel hκ
  have hcut : BelowSpectralCutoff σ C_K m k :=
    belowSpectralCutoff_nonInjectiveC2Kernel hκ (by omega)
  have hJm : 1 ≤ approxCutoffCount σ C_K m :=
    one_le_approxCutoffCount_nonInjectiveC2Kernel hκ (by omega)
  have hZ : IsStandardWhiteNoise μ Z := isStandardWhiteNoise_rademacherWhiteNoise m
  have hf_ker : f ∈ LinearMap.ker (fredholmOp κ hκ :
      Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure) :=
    sinBasisL2_zero_mem_ker_nonInjectiveC2Kernel hκ
  have hf_norm : ‖f‖ = 1 := sinBasisL2.orthonormal.1 0
  have hlhs : 1 ≤ Real.sqrt (∫ ω, ‖generalEstimator κ hκ (k + 1) m f δ Z ω - f‖ ^ 2 ∂μ) := by
    rw [← hf_norm]
    exact norm_le_sqrt_integral_generalEstimator_sub_of_mem_ker κ hκ (k + 1) m hf_ker δ hZ
  have hσ : ∀ n, σ n = (1 / 100 : ℝ) ^ n := singularValue_nonInjectiveC2Kernel hκ
  have hσ0 : σ 0 = 1 := by simpa using hσ 0
  have htail : Real.sqrt (∑' j : ℕ, ⟪f, v (specGroupMax σ k + 1 + j)⟫_ℝ ^ 2) = 0 := by
    have h0 : ∀ j : ℕ, ⟪f, v (specGroupMax σ k + 1 + j)⟫_ℝ = 0 := fun j ↦
      inner_sinBasisL2_zero_nonInjective_rightSing _
    simp_rw [h0]; simp
  have hblock :
      Real.sqrt (∑ j ∈ Finset.Icc (specGroupMin σ k) (specGroupMax σ k), ⟪f, v j⟫_ℝ ^ 2) = 0 := by
    have h0 : ∀ j : ℕ, ⟪f, v j⟫_ℝ = 0 := fun j ↦ inner_sinBasisL2_zero_nonInjective_rightSing j
    simp_rw [h0]; simp
  have hnoise :
      (2 * δ / Real.sqrt (m : ℝ)) * Real.sqrt (∑ j ∈ Finset.range (k + 1), 1 / σ j ^ 2) =
        2 / 1000 := by
    rw [show k + 1 = 1 from rfl, Finset.sum_range_one, hσ0]
    have hsqm : Real.sqrt (m : ℝ) = 1000 := by
      dsimp only [m]; push_cast
      rw [show (1000000 : ℝ) = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqm]; dsimp only [δ]; norm_num
  have hdisc : generalDiscretizationBound κ hκ m k f < 1 / 10 :=
    generalDiscretizationBound_geom_zero_lt hκ kernelC2Const_nonInjectiveC2Kernel_le hσ hf_norm
  refine ⟨hfull, hv, hcut, hJm, zero_lt_one, hZ, ?_⟩
  rw [hnoise, htail, hblock]; linarith

/-- **Counterexample to literal Theorem `\ref{t6}`** (`coarse.tex` L426–433, `arXiv:2401.16250`):
Under all hypotheses of Theorem `\ref{t6}` (including Assumption `\ref{a1}`, `o = 2`,
`m = 2000000`, `m_o = m / o = 1000000`, `1 ≤ J_{m_o}`, strictly positive noise `\delta = 1 > 0`,
and standard white noise `Z`), taking `f = sinBasisL2 0 ∈ \ker K` violates the literal inequality
of Theorem `\ref{t6}` strictly (`RHS < 1 ≤ LHS`). -/
theorem counterexample_literal_theorem6 :
    let κ := nonInjectiveC2Kernel
    let C_K := kernelC2Const κ
    let hκ := isC2KernelBound_kernelC2Const contDiffOn_nonInjectiveC2Kernel
    let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
    let v : ℕ → Lp ℝ 2 unitIccMeasure := fun n ↦ sinBasisL2 (2 * n + 1)
    let m : ℕ := 2000000
    let o : ℕ := 2
    let k : ℕ := 0
    let f : Lp ℝ 2 unitIccMeasure := sinBasisL2 0
    let δ : ℝ := 1
    let μ := rademacherProductMeasure m
    let Z := rademacherWhiteNoise m
    IsFullRankC2Kernel κ m ∧
      IsFullRankC2Kernel κ (m / o) ∧
      1 ≤ o ∧
      o ∣ m ∧
      IsRightSingularFamily (fredholmOp κ hκ) v ∧
      BelowSpectralCutoff σ C_K (m / o) k ∧
      1 ≤ approxCutoffCount σ C_K (m / o) ∧
      0 < δ ∧
      IsStandardWhiteNoise μ Z ∧
      (generalAveragedDataPropBound κ hκ m o k f δ +
        Real.sqrt (∑' j : ℕ, ⟪f, v (specGroupMax σ k + 1 + j)⟫_ℝ ^ 2) +
        2 * (specMaxMult σ k : ℝ) *
          Real.sqrt (∑ j ∈ Finset.Icc (specGroupMin σ k) (specGroupMax σ k), ⟪f, v j⟫_ℝ ^ 2) +
        generalDiscretizationBound κ hκ (m / o) k f) <
      Real.sqrt (∫ ω, ‖generalAveragedEstimator κ hκ o (k + 1) m f δ Z ω - f‖ ^ 2 ∂μ) := by
  intro κ C_K hκ σ v m o k f δ μ Z
  have hmo : m / o = 1000000 := by decide
  have hdvd : o ∣ m := ⟨1000000, by decide⟩
  have hfull_m : IsFullRankC2Kernel κ m := isFullRankC2Kernel_nonInjectiveC2Kernel (by omega)
  have hfull_mo : IsFullRankC2Kernel κ (m / o) :=
    isFullRankC2Kernel_nonInjectiveC2Kernel (by omega)
  have hv : IsRightSingularFamily (fredholmOp κ hκ) v :=
    isRightSingularFamily_nonInjectiveC2Kernel hκ
  have hcut : BelowSpectralCutoff σ C_K (m / o) k :=
    belowSpectralCutoff_nonInjectiveC2Kernel hκ (by omega)
  have hJm : 1 ≤ approxCutoffCount σ C_K (m / o) :=
    one_le_approxCutoffCount_nonInjectiveC2Kernel hκ (by omega)
  have hZ : IsStandardWhiteNoise μ Z := isStandardWhiteNoise_rademacherWhiteNoise m
  have hf_ker : f ∈ LinearMap.ker (fredholmOp κ hκ :
      Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure) :=
    sinBasisL2_zero_mem_ker_nonInjectiveC2Kernel hκ
  have hf_norm : ‖f‖ = 1 := sinBasisL2.orthonormal.1 0
  have hlhs :
      1 ≤ Real.sqrt (∫ ω, ‖generalAveragedEstimator κ hκ o (k + 1) m f δ Z ω - f‖ ^ 2 ∂μ) := by
    rw [← hf_norm]
    exact norm_le_sqrt_integral_generalAveragedEstimator_sub_of_mem_ker κ hκ (by omega) hdvd
      (k + 1) hf_ker δ hZ
  have hσ : ∀ n, σ n = (1 / 100 : ℝ) ^ n := singularValue_nonInjectiveC2Kernel hκ
  have hσ0 : σ 0 = 1 := by simpa using hσ 0
  have htail : Real.sqrt (∑' j : ℕ, ⟪f, v (specGroupMax σ k + 1 + j)⟫_ℝ ^ 2) = 0 := by
    have h0 : ∀ j : ℕ, ⟪f, v (specGroupMax σ k + 1 + j)⟫_ℝ = 0 := fun j ↦
      inner_sinBasisL2_zero_nonInjective_rightSing _
    simp_rw [h0]; simp
  have hblock :
      Real.sqrt (∑ j ∈ Finset.Icc (specGroupMin σ k) (specGroupMax σ k), ⟪f, v j⟫_ℝ ^ 2) = 0 := by
    have h0 : ∀ j : ℕ, ⟪f, v j⟫_ℝ = 0 := fun j ↦ inner_sinBasisL2_zero_nonInjective_rightSing j
    simp_rw [h0]; simp
  have hdisc : generalDiscretizationBound κ hκ (m / o) k f < 1 / 10 := by
    rw [hmo]
    exact generalDiscretizationBound_geom_zero_lt hκ
      kernelC2Const_nonInjectiveC2Kernel_le hσ hf_norm
  have hCK_le : C_K ≤ 300 := kernelC2Const_nonInjectiveC2Kernel_le
  have hCK_nn : 0 ≤ C_K := hκ.nonneg
  have hg2_le : fredholmEvalSecondDerivSup κ f ≤ 300 := by
    calc fredholmEvalSecondDerivSup κ f ≤ C_K * ‖f‖ := fredholmEvalSecondDerivSup_le hκ f
      _ = C_K := by rw [hf_norm, mul_one]
      _ ≤ 300 := hCK_le
  have hprop : generalAveragedDataPropBound κ hκ m o k f δ < 1 / 10 := by
    rw [generalAveragedDataPropBound_def]
    change (2 * δ / Real.sqrt (m : ℝ)) * Real.sqrt (∑ j ∈ Finset.range 1, 1 / σ j ^ 2) +
      fredholmEvalSecondDerivSup κ f / (12 * ((m / o : ℕ) : ℝ) ^ 2 * σ 0) +
      (C_K * fredholmEvalSecondDerivSup κ f /
          (12 * Real.sqrt 6 * ((m / o : ℕ) : ℝ) ^ 3)) *
        Real.sqrt (∑ j ∈ Finset.range 1, 1 / σ j ^ 4) < 1 / 10
    rw [Finset.sum_range_one, Finset.sum_range_one, hσ0, hmo]
    have hsqm : (1000 : ℝ) ≤ Real.sqrt (m : ℝ) := by
      dsimp only [m]; rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hsq6 : (1 : ℝ) ≤ Real.sqrt 6 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have ht1 : (2 * δ / Real.sqrt (m : ℝ)) * Real.sqrt (1 / (1 : ℝ) ^ 2) ≤ 2 / 1000 := by
      rw [show δ = 1 from rfl, show Real.sqrt (1 / (1 : ℝ) ^ 2) = 1 by norm_num,
        mul_one, mul_one]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqm
    have ht2 : fredholmEvalSecondDerivSup κ f / (12 * ((1000000 : ℕ) : ℝ) ^ 2 * 1) ≤
        300 / (12 * (1000000 : ℝ) ^ 2) := by
      push_cast; rw [mul_one]; exact div_le_div_of_nonneg_right hg2_le (by positivity)
    have ht3 :
        (C_K * fredholmEvalSecondDerivSup κ f /
            (12 * Real.sqrt 6 * ((1000000 : ℕ) : ℝ) ^ 3)) * Real.sqrt (1 / (1 : ℝ) ^ 4) ≤
        300 * 300 / (12 * 1 * (1000000 : ℝ) ^ 3) := by
      have hnum : C_K * fredholmEvalSecondDerivSup κ f ≤ 300 * 300 :=
        mul_le_mul hCK_le hg2_le (fredholmEvalSecondDerivSup_nonneg κ f) (by norm_num)
      have hden : 12 * (1 : ℝ) * (1000000 : ℝ) ^ 3 ≤ 12 * Real.sqrt 6 * (1000000 : ℝ) ^ 3 := by
        gcongr
      rw [show Real.sqrt (1 / (1 : ℝ) ^ 4) = 1 by norm_num, mul_one]
      push_cast
      exact div_le_div₀ (by positivity) hnum (by positivity) hden
    linarith
  refine ⟨hfull_m, hfull_mo, by omega, hdvd, hv, hcut, hJm, zero_lt_one, hZ, ?_⟩
  rw [htail, hblock]; linarith

end Counterexamples

/-! ### Joint Non-Vacuity Witnesses for Theorems `\ref{t4}` and `\ref{t6}` -/

section NonVacuityWitnesses

/-- Joint intended-domain non-vacuity witness for Theorem `\ref{t4}` on the injective $C^\infty$
full-rank kernel `injectiveC2Kernel` with the non-monomial target
`f = sinBasisL2 0 + (1 / 2) • sinBasisL2 1`, `m = 1000000`, `k = 0` (1-indexed `1 ≤ J_m`),
`\delta = 1 > 0`, and standard Rademacher white noise. -/
theorem theorem4_injective_nonvacuity_witness :
    let κ := injectiveC2Kernel
    let C_K := kernelC2Const κ
    let hκ := isC2KernelBound_kernelC2Const contDiffOn_injectiveC2Kernel
    let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
    let v : ℕ → Lp ℝ 2 unitIccMeasure := fun n ↦ sinBasisL2 n
    let m : ℕ := 1000000
    let k : ℕ := 0
    let f : Lp ℝ 2 unitIccMeasure := sinBasisL2 0 + (1 / 2 : ℝ) • sinBasisL2 1
    let δ : ℝ := 1
    let μ := rademacherProductMeasure m
    let Z := rademacherWhiteNoise m
    IsFullRankC2Kernel κ m ∧
      LinearMap.ker (fredholmOp κ hκ :
        Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure) = ⊥ ∧
      IsRightSingularFamily (fredholmOp κ hκ) v ∧
      BelowSpectralCutoff σ C_K m k ∧
      1 ≤ approxCutoffCount σ C_K m ∧
      0 < δ ∧
      IsStandardWhiteNoise μ Z ∧
      f ≠ 0 ∧
      Real.sqrt (∫ ω, ‖generalEstimator κ hκ (k + 1) m f δ Z ω - f‖ ^ 2 ∂μ) ≤
        (2 * δ / Real.sqrt (m : ℝ)) * Real.sqrt (∑ j ∈ Finset.range (k + 1), 1 / σ j ^ 2) +
        Real.sqrt (∑' j : ℕ, ⟪f, v (specGroupMax σ k + 1 + j)⟫_ℝ ^ 2) +
        2 * (specMaxMult σ k : ℝ) *
          Real.sqrt (∑ j ∈ Finset.Icc (specGroupMin σ k) (specGroupMax σ k), ⟪f, v j⟫_ℝ ^ 2) +
        generalDiscretizationBound κ hκ m k f := by
  intro κ C_K hκ σ v m k f δ μ Z
  have hfull := isFullRankC2Kernel_injectiveC2Kernel (m := m) (by omega)
  have hker := ker_injectiveC2Kernel_eq_bot hκ
  have hv := isRightSingularFamily_injectiveC2Kernel hκ
  have hcut := belowSpectralCutoff_injectiveC2Kernel hκ (m := m) (by omega)
  have hJm := one_le_approxCutoffCount_injectiveC2Kernel hκ (m := m) (by omega)
  have hZ := isStandardWhiteNoise_rademacherWhiteNoise m
  have hf_ne : f ≠ 0 := by
    intro h0
    have h1 : ⟪f, sinBasisL2 0⟫_ℝ = 1 := by
      dsimp only [f]
      rw [inner_add_left, inner_smul_left, conj_trivial,
        real_inner_self_eq_norm_sq, sinBasisL2.orthonormal.1 0,
        sinBasisL2.orthonormal.inner_eq_zero (by omega)]
      norm_num
    rw [h0, inner_zero_left] at h1
    norm_num at h1
  exact ⟨hfull, hker, hv, hcut, hJm, zero_lt_one, hZ, hf_ne,
    general_estimator_error_bound_of_injective κ hκ hker hv (by omega) hcut f zero_le_one hZ⟩

/-- Joint intended-domain non-vacuity witness for Theorem `\ref{t6}` on the injective $C^\infty$
full-rank kernel `injectiveC2Kernel` with `m = 2000000`, `o = 2`, `m_o = 1000000`, `k = 0`,
`f = sinBasisL2 0 + (1 / 2) • sinBasisL2 1`, `\delta = 1 > 0`, and standard Rademacher white
noise. -/
theorem theorem6_injective_nonvacuity_witness :
    let κ := injectiveC2Kernel
    let C_K := kernelC2Const κ
    let hκ := isC2KernelBound_kernelC2Const contDiffOn_injectiveC2Kernel
    let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
    let v : ℕ → Lp ℝ 2 unitIccMeasure := fun n ↦ sinBasisL2 n
    let m : ℕ := 2000000
    let o : ℕ := 2
    let k : ℕ := 0
    let f : Lp ℝ 2 unitIccMeasure := sinBasisL2 0 + (1 / 2 : ℝ) • sinBasisL2 1
    let δ : ℝ := 1
    let μ := rademacherProductMeasure m
    let Z := rademacherWhiteNoise m
    IsFullRankC2Kernel κ m ∧
      IsFullRankC2Kernel κ (m / o) ∧
      1 ≤ o ∧
      o ∣ m ∧
      LinearMap.ker (fredholmOp κ hκ :
        Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure) = ⊥ ∧
      IsRightSingularFamily (fredholmOp κ hκ) v ∧
      BelowSpectralCutoff σ C_K (m / o) k ∧
      1 ≤ approxCutoffCount σ C_K (m / o) ∧
      0 < δ ∧
      IsStandardWhiteNoise μ Z ∧
      f ≠ 0 ∧
      Real.sqrt (∫ ω, ‖generalAveragedEstimator κ hκ o (k + 1) m f δ Z ω - f‖ ^ 2 ∂μ) ≤
        generalAveragedDataPropBound κ hκ m o k f δ +
        Real.sqrt (∑' j : ℕ, ⟪f, v (specGroupMax σ k + 1 + j)⟫_ℝ ^ 2) +
        2 * (specMaxMult σ k : ℝ) *
          Real.sqrt (∑ j ∈ Finset.Icc (specGroupMin σ k) (specGroupMax σ k), ⟪f, v j⟫_ℝ ^ 2) +
        generalDiscretizationBound κ hκ (m / o) k f := by
  intro κ C_K hκ σ v m o k f δ μ Z
  have hmo : m / o = 1000000 := by decide
  have hdvd : o ∣ m := ⟨1000000, by decide⟩
  have hfull_m := isFullRankC2Kernel_injectiveC2Kernel (m := m) (by omega)
  have hfull_mo := isFullRankC2Kernel_injectiveC2Kernel (m := m / o) (by rw [hmo]; omega)
  have hker := ker_injectiveC2Kernel_eq_bot hκ
  have hv := isRightSingularFamily_injectiveC2Kernel hκ
  have hcut := belowSpectralCutoff_injectiveC2Kernel hκ (m := m / o) (by rw [hmo]; omega)
  have hJm := one_le_approxCutoffCount_injectiveC2Kernel hκ (m := m / o) (by rw [hmo]; omega)
  have hZ := isStandardWhiteNoise_rademacherWhiteNoise m
  have hf_ne : f ≠ 0 := by
    intro h0
    have h1 : ⟪f, sinBasisL2 0⟫_ℝ = 1 := by
      dsimp only [f]
      rw [inner_add_left, inner_smul_left, conj_trivial,
        real_inner_self_eq_norm_sq, sinBasisL2.orthonormal.1 0,
        sinBasisL2.orthonormal.inner_eq_zero (by omega)]
      norm_num
    rw [h0, inner_zero_left] at h1
    norm_num at h1
  exact ⟨hfull_m, hfull_mo, by omega, hdvd, hker, hv, hcut, hJm, zero_lt_one, hZ, hf_ne,
    general_averaged_estimator_error_bound_of_injective κ hκ hker hv (by omega) (by omega) hdvd
      hcut f zero_le_one hZ⟩

end NonVacuityWitnesses

end Papers.arxiv_2401_16250
