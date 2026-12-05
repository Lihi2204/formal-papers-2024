module

public import Papers.arxiv_2409_10817.TwoComponentEstimate

import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Moment Blocks `Δ_{j-1}^k g` and Spectral Disjointness (`arXiv:2409.10817v1`, Section 3)

This module constructs the moment blocks $\Delta_{j-1}^k g$ used in Section 3 (`lmm:R` and
`mainthm`) of Masato Hoshino's *"A note on the Taylor estimates of iterated paraproducts"*
(`arXiv:2409.10817v1`), establishes their inverse Fourier representation and pointwise integral
formula, and proves spectral localization and disjointness against Littlewood–Paley blocks:

* `momentSymbol`: the scaled Fourier-side derivative symbol
  $(k!)^{-1} (2\pi i)^{-|k|} \partial^k \sigma \in \mathcal{S}(\mathbb{R}^d, \mathbb{C})$.
* `fourierInv_momentSymbol`: identity
  $\mathcal{F}^{-1}(\mathrm{momentSymbol}\, k\, \sigma)(z) = \frac{(-z)^k}{k!}
  (\mathcal{F}^{-1}\sigma)(z)$.
* `momentBlock`, `momentBlock_eq_integral`: moment blocks $\Delta_j^k g$ satisfying
  $\Delta_j^k g(x) = \int (\mathcal{F}^{-1} \rho_j)(x - y) \frac{(y - x)^k}{k!} g(y)\,dy$.
* `momentBlockDistr`, `momentBlockDistr_compL_lpBlock_eq_zero`: spectral disjointness for
  $|i - j| \ge 2$.
-/

@[expose] public section

noncomputable section

open Distribution Filter FourierTransform MeasureTheory Metric ProbabilityTheory
open SchwartzMap TauCeti TemperedDistribution Topology
open scoped ContDiff Convolution ENNReal LineDeriv NNReal SchwartzMap

namespace Papers.arxiv_2409_10817

section MomentSymbolAndKernel

variable {d : ℕ}

/-- Zeroth Schwartz partial derivative is the identity. -/
@[simp]
theorem partialDerivSchwartz_zero (σ : 𝓢(CoordinateSpace d, ℂ)) :
    partialDerivSchwartz (0 : MultiIndex d) σ = σ := by
  ext x
  rw [coe_partialDerivSchwartz, partialDeriv_zero]

/-- Moment symbol `(k!)⁻¹ * (2πi)⁻¹ ^ |k| • ∂^k σ` whose inverse Fourier transform multiplies
`(𝓕⁻ σ)(z)` by `(-z)^k / k!`. -/
def momentSymbol (k : MultiIndex d) (σ : 𝓢(CoordinateSpace d, ℂ)) :
    𝓢(CoordinateSpace d, ℂ) :=
  ((k.factorial : ℂ)⁻¹ * (2 * Real.pi * Complex.I)⁻¹ ^ k.degree) • partialDerivSchwartz k σ

/-- Pointwise evaluation of `momentSymbol k σ`. -/
theorem momentSymbol_apply (k : MultiIndex d) (σ : 𝓢(CoordinateSpace d, ℂ))
    (ξ : CoordinateSpace d) :
    (momentSymbol k σ : CoordinateSpace d → ℂ) ξ =
      ((k.factorial : ℂ)⁻¹ * (2 * Real.pi * Complex.I)⁻¹ ^ k.degree) *
        (partialDerivSchwartz k σ : CoordinateSpace d → ℂ) ξ :=
  rfl

/-- Linearity of `momentSymbol k` over finite sums. -/
theorem momentSymbol_sum {ι : Type*} (k : MultiIndex d) (s : Finset ι)
    (σ : ι → 𝓢(CoordinateSpace d, ℂ)) :
    momentSymbol k (∑ i ∈ s, σ i) = ∑ i ∈ s, momentSymbol k (σ i) := by
  simp only [momentSymbol, map_sum, Finset.smul_sum]

/-- At `k = 0`, `momentSymbol 0 σ = σ`. -/
@[simp]
theorem momentSymbol_zero (σ : 𝓢(CoordinateSpace d, ℂ)) :
    momentSymbol (0 : MultiIndex d) σ = σ := by
  simp [momentSymbol]

private theorem list_prod_map_eq_prod_count (L : List (Fin d)) (f : Fin d → ℂ) :
    (L.map f).prod = ∏ i : Fin d, f i ^ L.count i := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.prod_cons, ih]
    have hsplit : ∏ i : Fin d, f i ^ (a :: as).count i =
        f a * ∏ i : Fin d, f i ^ as.count i := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
        List.count_cons_self, pow_succ', mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [List.count_cons_of_ne (Finset.ne_of_mem_erase hj).symm]
    exact hsplit.symm

private theorem fourierInv_partialDerivWordSchwartz (L : List (Fin d))
    (σ : 𝓢(CoordinateSpace d, ℂ)) (z : CoordinateSpace d) :
    (𝓕⁻ (partialDerivWordSchwartz L σ) : 𝓢(CoordinateSpace d, ℂ)) z =
      (-(2 * Real.pi * Complex.I)) ^ L.length *
        (L.map fun i : Fin d ↦ (z.ofLp i : ℂ)).prod *
        (𝓕⁻ σ : 𝓢(CoordinateSpace d, ℂ)) z := by
  induction L with
  | nil =>
    have hnil : partialDerivWordSchwartz ([] : List (Fin d)) σ = σ := rfl
    rw [hnil]
    simp
  | cons i is ih =>
    change (𝓕⁻ (∂_{EuclideanSpace.single i (1 : ℝ)} (partialDerivWordSchwartz is σ)) :
      𝓢(CoordinateSpace d, ℂ)) z = _
    rw [SchwartzMap.fourierInv_lineDerivOp_eq]
    have hm : (inner ℝ · (EuclideanSpace.single i (1 : ℝ))).HasTemperateGrowth :=
      ((innerSL ℝ).flip (EuclideanSpace.single i (1 : ℝ))).hasTemperateGrowth
    rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul,
      Complex.real_smul, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply,
      star_trivial, ih, List.length_cons, pow_succ', List.map_cons, List.prod_cons]
    change (-(2 * Real.pi * Complex.I)) * ((z.ofLp i : ℂ) * _) = _
    ring

/-- **Inverse Fourier transform of `momentSymbol`**:
`(𝓕⁻ (momentSymbol k σ)) z = ((-z)^k / k!) * (𝓕⁻ σ) z`. -/
theorem fourierInv_momentSymbol (k : MultiIndex d) (σ : 𝓢(CoordinateSpace d, ℂ))
    (z : CoordinateSpace d) :
    (𝓕⁻ (momentSymbol k σ) : 𝓢(CoordinateSpace d, ℂ)) z =
      ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (-z).ofLp k : ℂ) *
        (𝓕⁻ σ : 𝓢(CoordinateSpace d, ℂ)) z := by
  have hps : partialDerivSchwartz k σ = partialDerivWordSchwartz (multiIndexToWord k) σ := rfl
  rw [momentSymbol, hps, FourierTransform.fourierInv_smul, smul_apply, smul_eq_mul,
    fourierInv_partialDerivWordSchwartz, length_multiIndexToWord,
    list_prod_map_eq_prod_count]
  have hmon : (∏ i : Fin d, (z.ofLp i : ℂ) ^ (multiIndexToWord k).count i) =
      ((MultiIndex.monomial z.ofLp k : ℝ) : ℂ) := by
    rw [MultiIndex.monomial_def, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [count_multiIndexToWord, Complex.ofReal_pow]
  have hneg : ((MultiIndex.monomial (-z).ofLp k : ℝ) : ℂ) =
      (-1 : ℂ) ^ k.degree * ((MultiIndex.monomial z.ofLp k : ℝ) : ℂ) := by
    have hsm : (-z).ofLp = (-1 : ℝ) • z.ofLp := by
      ext i; simp
    rw [hsm, MultiIndex.monomial_smul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_one]
  have hpi : (2 * Real.pi * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
  have hpow : (-(2 * Real.pi * Complex.I)) ^ k.degree * (2 * Real.pi * Complex.I)⁻¹ ^ k.degree =
      (-1 : ℂ) ^ k.degree := by
    rw [show -(2 * Real.pi * Complex.I) = (-1 : ℂ) * (2 * Real.pi * Complex.I) by ring,
      mul_pow, mul_assoc, ← mul_pow, mul_inv_cancel₀ hpi, one_pow, mul_one]
  simp only [Complex.ofReal_inv, Complex.ofReal_natCast, hmon, hneg]
  calc ((k.factorial : ℂ)⁻¹ * (2 * Real.pi * Complex.I)⁻¹ ^ k.degree) *
        ((-(2 * Real.pi * Complex.I)) ^ k.degree * ((MultiIndex.monomial z.ofLp k : ℝ) : ℂ) *
          (𝓕⁻ σ : 𝓢(CoordinateSpace d, ℂ)) z)
      = (k.factorial : ℂ)⁻¹ *
          (((-(2 * Real.pi * Complex.I)) ^ k.degree * (2 * Real.pi * Complex.I)⁻¹ ^ k.degree) *
            ((MultiIndex.monomial z.ofLp k : ℝ) : ℂ)) *
          (𝓕⁻ σ : 𝓢(CoordinateSpace d, ℂ)) z := by ring
    _ = _ := by rw [hpow]

private theorem tsupport_lineDerivOp_schwartz_subset (m : CoordinateSpace d)
    (φ : 𝓢(CoordinateSpace d, ℂ)) :
    tsupport ((∂_{m} φ : 𝓢(CoordinateSpace d, ℂ)) : CoordinateSpace d → ℂ) ⊆
      tsupport (φ : CoordinateSpace d → ℂ) := by
  intro ξ hξ
  by_contra hnot
  have h0 : (φ : CoordinateSpace d → ℂ) =ᶠ[𝓝 ξ] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
  have hdf : fderiv ℝ (φ : CoordinateSpace d → ℂ) =ᶠ[𝓝 ξ] 0 := by
    simpa [fderiv_zero] using (h0.fderiv : fderiv ℝ (φ : CoordinateSpace d → ℂ) =ᶠ[𝓝 ξ] fderiv ℝ 0)
  have hd : ((∂_{m} φ : 𝓢(CoordinateSpace d, ℂ)) : CoordinateSpace d → ℂ) =ᶠ[𝓝 ξ] 0 := by
    filter_upwards [hdf] with y hy
    change ∂_{m} φ y = 0
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hy, Pi.zero_apply, zero_apply]
  exact (notMem_tsupport_iff_eventuallyEq.2 hd) hξ

/-- Topological support of `momentSymbol k σ` stays inside `tsupport σ`. -/
theorem tsupport_momentSymbol_subset (k : MultiIndex d) (σ : 𝓢(CoordinateSpace d, ℂ)) :
    tsupport (momentSymbol k σ : CoordinateSpace d → ℂ) ⊆
      tsupport (σ : CoordinateSpace d → ℂ) := by
  have hcoe : (momentSymbol k σ : CoordinateSpace d → ℂ) =
      (fun _ : CoordinateSpace d ↦
        ((k.factorial : ℂ)⁻¹ * (2 * Real.pi * Complex.I)⁻¹ ^ k.degree)) *
        (partialDerivWordSchwartz (multiIndexToWord k) σ : CoordinateSpace d → ℂ) :=
    rfl
  rw [hcoe]
  refine Set.Subset.trans (closure_minimal (fun ξ hξ ↦
    subset_tsupport _ (right_ne_zero_of_mul hξ)) (isClosed_tsupport _)) ?_
  induction multiIndexToWord k with
  | nil => exact le_rfl
  | cons i is ih =>
    change tsupport ((∂_{EuclideanSpace.single i (1 : ℝ)}
        (partialDerivWordSchwartz is σ) : 𝓢(CoordinateSpace d, ℂ)) :
        CoordinateSpace d → ℂ) ⊆ _
    exact (tsupport_lineDerivOp_schwartz_subset _ _).trans ih

end MomentSymbolAndKernel

section MomentBlocksAndDisjointness

variable {d : ℕ}

/-- Smooth moment block $\Delta_j^k g$ defined by Schwartz convolution with
`𝓕⁻ (momentSymbol k (lpSymbolSchwartz hLP j))`. -/
def momentBlock {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ) (j : ℤ)
    (k : MultiIndex d) (g : CoordinateSpace d → ℂ) : CoordinateSpace d → ℂ :=
  ((𝓕⁻ (momentSymbol k (lpSymbolSchwartz hLP j)) : 𝓢(CoordinateSpace d, ℂ)) :
    CoordinateSpace d → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] g

/-- Definition unfolding of `momentBlock`. -/
theorem momentBlock_def {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ) (j : ℤ)
    (k : MultiIndex d) (g : CoordinateSpace d → ℂ) :
    momentBlock hLP j k g =
      ((𝓕⁻ (momentSymbol k (lpSymbolSchwartz hLP j)) : 𝓢(CoordinateSpace d, ℂ)) :
        CoordinateSpace d → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] g :=
  rfl

/-- Pointwise integral formula:
$\Delta_j^k g(x) = \int (\mathcal{F}^{-1} \rho_j)(x - y) \frac{(y - x)^k}{k!} g(y)\,dy$. -/
theorem momentBlock_eq_integral {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    (j : ℤ) (k : MultiIndex d) (g : CoordinateSpace d → ℂ) (x : CoordinateSpace d) :
    momentBlock hLP j k g x =
      ∫ y : CoordinateSpace d,
        (𝓕⁻ (lpSymbolSchwartz hLP j) : 𝓢(CoordinateSpace d, ℂ)) (x - y) *
          (((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k : ℂ) * g y) := by
  rw [momentBlock, MeasureTheory.convolution_def,
    ← MeasureTheory.integral_sub_left_eq_self _ volume x]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, sub_sub_cancel]
  rw [fourierInv_momentSymbol, show -(x - y) = y - x by abel]
  ring

/-- Shifted dyadic sequence `Δ_{j-1}^k g` (`j : ℕ`). -/
def momentBlockSeq {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    (k : MultiIndex d) (g : CoordinateSpace d → ℂ) : ℕ → CoordinateSpace d → ℂ :=
  fun j ↦ momentBlock hLP ((j : ℤ) - 1) k g

/-- Pointwise evaluation of `momentBlockSeq`. -/
theorem momentBlockSeq_apply {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    (k : MultiIndex d) (g : CoordinateSpace d → ℂ) (j : ℕ) :
    momentBlockSeq hLP k g j = momentBlock hLP ((j : ℤ) - 1) k g :=
  rfl

/-- Distributional moment block operator `Δ_j^k` on `𝓢'(CoordinateSpace d, ℂ)`. -/
def momentBlockDistr {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    (j : ℤ) (k : MultiIndex d) : 𝓢'(CoordinateSpace d, ℂ) →L[ℂ] 𝓢'(CoordinateSpace d, ℂ) :=
  TemperedDistribution.fourierMultiplierCLM ℂ (momentSymbol k (lpSymbolSchwartz hLP j))

/-- Definition unfolding of `momentBlockDistr`. -/
theorem momentBlockDistr_def {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    (j : ℤ) (k : MultiIndex d) :
    momentBlockDistr hLP j k =
      TemperedDistribution.fourierMultiplierCLM ℂ (momentSymbol k (lpSymbolSchwartz hLP j)) :=
  rfl

/-- At `k = 0`, `momentBlockDistr hLP j 0 = lpBlock χ ϱ j`. -/
@[simp]
theorem momentBlockDistr_zero {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    (j : ℤ) : momentBlockDistr hLP j (0 : MultiIndex d) = lpBlock χ ϱ j := by
  rw [momentBlockDistr, momentSymbol_zero, lpBlock_def]
  congr 1

private theorem tsupport_lpSymbol_subset_ball {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) :
    tsupport (lpSymbolSchwartz hLP (-1) : CoordinateSpace d → ℂ) ⊆
      ball (0 : CoordinateSpace d) (4 / 3) := by
  have hcoe : (lpSymbolSchwartz hLP (-1) : CoordinateSpace d → ℂ) = fun ξ ↦ (χ ξ : ℂ) := by
    ext ξ; simp [coe_lpSymbolSchwartz, lpSymbol_neg_one]
  rw [hcoe]
  exact (tsupport_comp_subset Complex.ofReal_zero χ).trans hLP.2.2.2.2.2.2.1

private theorem tsupport_lpSymbol_subset_annulus {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {j : ℤ} (hj : 0 ≤ j) :
    tsupport (lpSymbolSchwartz hLP j : CoordinateSpace d → ℂ) ⊆
      {ξ : CoordinateSpace d | (3 / 4 : ℝ) * 2 ^ j < ‖ξ‖ ∧ ‖ξ‖ < (8 / 3 : ℝ) * 2 ^ j} := by
  have hcoe : (lpSymbolSchwartz hLP j : CoordinateSpace d → ℂ) =
      fun ξ ↦ (ϱ (((2 : ℝ) ^ (-j)) • ξ) : ℂ) := by
    ext ξ; simp [coe_lpSymbolSchwartz, lpSymbol_of_nonneg χ ϱ hj]
  rw [hcoe]
  let e : CoordinateSpace d → CoordinateSpace d := fun ξ ↦ ((2 : ℝ) ^ (-j)) • ξ
  have he_cont : Continuous e := continuous_const_smul _
  have hts : tsupport (fun ξ : CoordinateSpace d ↦ (ϱ (e ξ) : ℂ)) ⊆ e ⁻¹' tsupport ϱ := by
    refine closure_minimal (fun ξ hξ ↦ ?_) ((isClosed_tsupport ϱ).preimage he_cont)
    rw [Function.mem_support, ne_eq, Complex.ofReal_eq_zero] at hξ
    exact subset_tsupport ϱ hξ
  intro ξ hξ
  have hm : 3 / 4 < ‖e ξ‖ ∧ ‖e ξ‖ < 8 / 3 := hLP.2.2.2.2.2.2.2.1 (hts hξ)
  rw [show e ξ = ((2 : ℝ) ^ (-j)) • ξ from rfl, norm_smul,
    Real.norm_of_nonneg (by positivity), zpow_neg] at hm
  exact ⟨by linarith [(lt_inv_mul_iff₀ (zpow_pos two_pos j)).1 hm.1],
    by linarith [(inv_mul_lt_iff₀ (zpow_pos two_pos j)).1 hm.2]⟩

/-- Spectral localization of `momentBlockDistr hLP ((j : ℤ) - 1) k u` in
`closedBall 0 ((4 / 3) * 2 ^ j)`. -/
theorem isVanishingOn_fourier_momentBlockDistr_shifted {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) (j : ℕ) (k : MultiIndex d) (u : 𝓢'(CoordinateSpace d, ℂ)) :
    IsVanishingOn (𝓕 (momentBlockDistr hLP ((j : ℤ) - 1) k u) : 𝓢'(CoordinateSpace d, ℂ))
      (closedBall (0 : CoordinateSpace d) ((4 / 3 : ℝ) * 2 ^ j))ᶜ := by
  rw [momentBlockDistr]
  refine TemperedDistribution.isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ ?_) u
  by_contra hne
  have hmem := tsupport_momentSymbol_subset k (lpSymbolSchwartz hLP ((j : ℤ) - 1))
    (subset_tsupport _ hne)
  rcases j with _ | m
  · have hb := tsupport_lpSymbol_subset_ball hLP hmem
    simp only [pow_zero, mul_one, Set.mem_compl_iff, mem_closedBall_zero_iff, not_le] at hξ
    rw [mem_ball_zero_iff] at hb
    linarith
  · have hm : (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) - 1 := by omega
    have ha := (tsupport_lpSymbol_subset_annulus hLP hm hmem).2
    have hpow : (2 : ℝ) ^ ((((m + 1 : ℕ) : ℤ) - 1 : ℤ)) = (2 : ℝ) ^ m := by
      rw [show ((((m + 1 : ℕ) : ℤ) - 1 : ℤ)) = (m : ℤ) by omega, zpow_natCast]
    simp only [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le] at hξ
    rw [hpow] at ha
    rw [pow_succ] at hξ
    linarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) m]

/-- Annular spectral localization of `momentBlockDistr hLP ((j : ℤ) - 1) k u` for `1 ≤ j`. -/
theorem isVanishingOn_fourier_momentBlockDistr_annulus {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {j : ℕ} (hj : 1 ≤ j) (k : MultiIndex d)
    (u : 𝓢'(CoordinateSpace d, ℂ)) :
    IsVanishingOn (𝓕 (momentBlockDistr hLP ((j : ℤ) - 1) k u) : 𝓢'(CoordinateSpace d, ℂ))
      (ball (0 : CoordinateSpace d) ((3 / 4 : ℝ) * 2 ^ (j - 1)) ∪
        (closedBall (0 : CoordinateSpace d) ((8 / 3 : ℝ) * 2 ^ (j - 1)))ᶜ) := by
  rw [momentBlockDistr]
  refine TemperedDistribution.isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ ?_) u
  by_contra hne
  have hm : (0 : ℤ) ≤ (j : ℤ) - 1 := by omega
  have hmem := (tsupport_lpSymbol_subset_annulus hLP hm)
    (tsupport_momentSymbol_subset k (lpSymbolSchwartz hLP ((j : ℤ) - 1)) (subset_tsupport _ hne))
  have hpow : (2 : ℝ) ^ ((j : ℤ) - 1) = (2 : ℝ) ^ (j - 1) := by
    rw [show (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  rw [hpow] at hmem
  rcases hξ with hb | hc
  · rw [mem_ball_zero_iff] at hb; linarith [hmem.1]
  · simp only [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le] at hc; linarith [hmem.2]

/-- Spectral disjointness `Δ_j^k ∘ Δ_i = 0` and `Δ_i ∘ Δ_j^k = 0` whenever `|i - j| ≥ 2`. -/
theorem momentBlockDistr_compL_lpBlock_eq_zero {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {i j : ℤ} (hij : 2 ≤ |i - j|) (k : MultiIndex d) :
    momentBlockDistr hLP j k ∘L lpBlock χ ϱ i = 0 ∧
      lpBlock χ ϱ i ∘L momentBlockDistr hLP j k = 0 := by
  have hi_tg := (hasCompactSupport_lpSymbol hLP i).hasTemperateGrowth (contDiff_lpSymbol hLP i)
  have hj_tg := (momentSymbol k (lpSymbolSchwartz hLP j)).hasTemperateGrowth
  have hz : ((fun ξ : CoordinateSpace d ↦ (lpSymbol χ ϱ i ξ : ℂ)) *
      (momentSymbol k (lpSymbolSchwartz hLP j) : CoordinateSpace d → ℂ)) = 0 := by
    ext ξ
    rw [Pi.mul_apply, Pi.zero_apply]
    by_cases hmi : (lpSymbol χ ϱ i ξ : ℂ) = 0
    · rw [hmi, zero_mul]
    · by_cases hmj : (momentSymbol k (lpSymbolSchwartz hLP j) : CoordinateSpace d → ℂ) ξ = 0
      · rw [hmj, mul_zero]
      · exfalso
        have hξj := tsupport_momentSymbol_subset k _ (subset_tsupport _ hmj)
        rcases lt_trichotomy i (-1) with hi | rfl | hi
        · exact hmi (by simp [lpSymbol_of_lt_neg_one χ ϱ hi])
        · have hj0 : 0 ≤ j := by
            rcases lt_trichotomy j (-1) with hj_lt | rfl | hj_gt
            · exfalso
              have hnil : (lpSymbolSchwartz hLP j : CoordinateSpace d → ℂ) = 0 := by
                ext y; simp [coe_lpSymbolSchwartz, lpSymbol_of_lt_neg_one χ ϱ hj_lt]
              have hmem0 : ξ ∈ tsupport (0 : CoordinateSpace d → ℂ) := hnil ▸ hξj
              simp at hmem0
            · simp at hij
            · omega
          have hi_norm : ‖ξ‖ < 4 / 3 := by
            by_contra! hle
            exact hmi (by simp [lpSymbol_neg_one_eq_zero_of_le_norm hLP hle])
          have hj_norm := (tsupport_lpSymbol_subset_annulus hLP hj0 hξj).1
          have hj1 : (1 : ℤ) ≤ j := by
            rcases eq_or_lt_of_le hj0 with rfl | hpos
            · norm_num at hij
            · omega
          have h2 : (2 : ℝ) ^ (1 : ℤ) ≤ (2 : ℝ) ^ j := zpow_le_zpow_right₀ one_le_two hj1
          nlinarith [show (4 / 3 : ℝ) ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ (1 : ℤ) by norm_num]
        · have hi0 : 0 ≤ i := by omega
          rcases lt_trichotomy j (-1) with hj_lt | rfl | hj_gt
          · have hnil : (lpSymbolSchwartz hLP j : CoordinateSpace d → ℂ) = 0 := by
              ext y; simp [coe_lpSymbolSchwartz, lpSymbol_of_lt_neg_one χ ϱ hj_lt]
            have hmem0 : ξ ∈ tsupport (0 : CoordinateSpace d → ℂ) := hnil ▸ hξj
            simp at hmem0
          · have hj_norm : ‖ξ‖ < 4 / 3 :=
              mem_ball_zero_iff.1 (tsupport_lpSymbol_subset_ball hLP hξj)
            have hi_norm : (3 / 4 : ℝ) * (2 : ℝ) ^ i < ‖ξ‖ := by
              by_contra! hle
              exact hmi (by simp [lpSymbol_nonneg_eq_zero_of_norm_le hLP hi0 hle])
            have hi1 : (1 : ℤ) ≤ i := by
              rcases eq_or_lt_of_le hi0 with rfl | hpos
              · norm_num at hij
              · omega
            have h2 : (2 : ℝ) ^ (1 : ℤ) ≤ (2 : ℝ) ^ i := zpow_le_zpow_right₀ one_le_two hi1
            nlinarith [show (4 / 3 : ℝ) ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ (1 : ℤ) by norm_num]
          · have hj0 : 0 ≤ j := by omega
            have hj_norm := tsupport_lpSymbol_subset_annulus hLP hj0 hξj
            rcases le_or_gt (i + 2) j with hij2 | hji2
            · have hle : ‖ξ‖ < (8 / 3 : ℝ) * (2 : ℝ) ^ i := by
                by_contra! h
                exact hmi (by simp [lpSymbol_nonneg_eq_zero_of_le_norm hLP hi0 h])
              have hpow : (2 : ℝ) ^ (i + 2) ≤ (2 : ℝ) ^ j := zpow_le_zpow_right₀ one_le_two hij2
              rw [zpow_add₀ two_ne_zero] at hpow
              have hi_pos : (0 : ℝ) < (2 : ℝ) ^ i := zpow_pos two_pos i
              nlinarith [hj_norm.1]
            · have hji2' : j + 2 ≤ i := by
                rcases le_total i j with hij_le | hji_le
                · exfalso; have := abs_of_nonpos (sub_nonpos.2 hij_le); omega
                · have := abs_of_nonneg (sub_nonneg.2 hji_le); omega
              have hle : (3 / 4 : ℝ) * (2 : ℝ) ^ i < ‖ξ‖ := by
                by_contra! h
                exact hmi (by simp [lpSymbol_nonneg_eq_zero_of_norm_le hLP hi0 h])
              have hpow : (2 : ℝ) ^ (j + 2) ≤ (2 : ℝ) ^ i := zpow_le_zpow_right₀ one_le_two hji2'
              rw [zpow_add₀ two_ne_zero] at hpow
              have hj_pos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos two_pos j
              nlinarith [hj_norm.2]
  have hz' : ((momentSymbol k (lpSymbolSchwartz hLP j) : CoordinateSpace d → ℂ) *
      fun ξ : CoordinateSpace d ↦ (lpSymbol χ ϱ i ξ : ℂ)) = 0 := by
    rw [mul_comm]; exact hz
  refine ⟨?_, ?_⟩
  · rw [momentBlockDistr, lpBlock_def,
      TemperedDistribution.fourierMultiplierCLM_compL_fourierMultiplierCLM hi_tg hj_tg,
      hz, show (0 : CoordinateSpace d → ℂ) = fun _ ↦ 0 from rfl,
      TemperedDistribution.fourierMultiplierCLM_const, zero_smul]
  · rw [momentBlockDistr, lpBlock_def,
      TemperedDistribution.fourierMultiplierCLM_compL_fourierMultiplierCLM hj_tg hi_tg,
      hz', show (0 : CoordinateSpace d → ℂ) = fun _ ↦ 0 from rfl,
      TemperedDistribution.fourierMultiplierCLM_const, zero_smul]

end MomentBlocksAndDisjointness

end Papers.arxiv_2409_10817
