module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark K. Transtrum, Gus L. W. Hart, Tyler J.
   Jarvis, Jared P. Whitehead, "eGAD! double descent is explained by Generalized Aliasing
   Decomposition", arXiv:2408.08294, https://arxiv.org/abs/2408.08294. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
public import PaperLib.Probability.RandomMatrix.WishartSpectralTail
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2408_08294.DimensionMonotonicity
public import Papers.arxiv_2408_08294.InterlacingAndMain

import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SampleSecondMoment
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Asymptotic Decay and Gaussian Rates of Generalized Aliasing

In Lean with standard Lean axioms, formalizes the asymptotic guarantees of Theorem `thm:main`
and Section `methods:limit-of-A` (`arXiv:2408.08294`, `main.tex` lines 565, 580, 674–696):

1. **Strong Law of Large Numbers and `O(m^{-1/2})` almost-sure decay**: for i.i.d. random
   column vectors `φ_i ∈ ℝⁿ` with integrable positive-definite second moment `Σ₀ = 𝔼[φ₀ φ₀ᵀ]`,
   `(m : ℝ)⁻¹ • (M_TM(m) M_TM(m)ᵀ) → Σ₀` a.s., `λ_min(M_TM(m) M_TM(m)ᵀ) ≥ m * (λ_min(Σ₀) / 2)`
   eventually a.s. (and diverges to `+∞` a.s.), `‖M_TM(m)⁺‖ ≤ √(2 / λ_min(Σ₀)) * m^(-1/2)`
   eventually a.s., `‖M_TM(m)⁺‖ → 0` a.s., and for antitone or uniformly bounded unmodeled blocks,
   `‖M_TM(m)⁺ M_TU(m)‖ → 0` a.s. at rate `O(m^{-1/2})`.
2. **Standard Gaussian `O(m^{-1/2})` expectation and `L²` rates**: for standard real Gaussian
   `n × (n + p)` design matrices (`1 ≤ n`, `2 ≤ p`), `‖M⁺‖² = λ_min(M Mᵀ)⁻¹` a.s., giving
   integrability, explicit `O((n + p) / p²)` and `O(m^{-1/2})` bounds, and asymptotic `=O[atTop]`
   decay on `𝔼[‖M⁺‖²]`, `𝔼[‖M⁺‖]`, and `𝔼[‖M⁺ M_TU‖]`.
3. **Non-vacuity witnesses**: an explicit i.i.d. Rademacher column process in `ℝ²` with `Σ₀ = I₂`,
   and the concrete `n = 1, p = 2` (`m = 3`) standard Gaussian witness.

## Main declarations

- `Papers.«arxiv-2408.08294».tendsto_sampleCovariance_prefixMatrix_ae`,
  `Papers.«arxiv-2408.08294».eventually_minEigenvalue_prefixMatrix_ge_ae`,
  `Papers.«arxiv-2408.08294».tendsto_minEigenvalue_prefixMatrix_ae`,
  `Papers.«arxiv-2408.08294».eventually_l2_opNorm_pinv_prefixMatrix_le_rate_ae`,
  `Papers.«arxiv-2408.08294».tendsto_l2_opNorm_pinv_prefixMatrix_ae`,
  `Papers.«arxiv-2408.08294».tendsto_l2_opNorm_aliasing_ae`,
  `Papers.«arxiv-2408.08294».tendsto_l2_opNorm_aliasing_of_antitone_ae`,
  `Papers.«arxiv-2408.08294».eventually_l2_opNorm_aliasing_le_rate_ae`: SLLN convergence and
  almost-sure `O(m^{-1/2})` rate.
- `Papers.«arxiv-2408.08294».ae_l2_opNorm_pinv_sq_eq_inv_wishartMinEigenvalue`,
  `Papers.«arxiv-2408.08294».integrable_sq_l2_opNorm_pinv_stdGaussianMatrix`,
  `Papers.«arxiv-2408.08294».integrable_l2_opNorm_pinv_stdGaussianMatrix`,
  `Papers.«arxiv-2408.08294».integral_sq_l2_opNorm_pinv_stdGaussianMatrix_le`,
  `Papers.«arxiv-2408.08294».integral_l2_opNorm_pinv_stdGaussianMatrix_le`,
  `Papers.«arxiv-2408.08294».isBigO_integral_l2_opNorm_pinv_stdGaussianMatrix`,
  `Papers.«arxiv-2408.08294».integral_l2_opNorm_aliasing_stdGaussianMatrix_le`: standard
  Gaussian `L²` and expectation bounds.
- `Papers.«arxiv-2408.08294».exists_iid_rademacher_columns_posDef`,
  `Papers.«arxiv-2408.08294».exists_stdGaussianMatrix_rate_witness`: non-vacuity witnesses.

## Source correspondence

- Theorem `\label{thm:main}` (asymptotic part) and Section `\label{methods:limit-of-A}`
  (`main.tex` lines 565, 580, 674–694):
  `Papers.«arxiv-2408.08294».tendsto_sampleCovariance_prefixMatrix_ae`,
  `Papers.«arxiv-2408.08294».eventually_minEigenvalue_prefixMatrix_ge_ae`,
  `Papers.«arxiv-2408.08294».tendsto_minEigenvalue_prefixMatrix_ae`,
  `Papers.«arxiv-2408.08294».eventually_l2_opNorm_pinv_prefixMatrix_le_rate_ae`,
  `Papers.«arxiv-2408.08294».tendsto_l2_opNorm_pinv_prefixMatrix_ae`,
  `Papers.«arxiv-2408.08294».tendsto_l2_opNorm_aliasing_ae`,
  `Papers.«arxiv-2408.08294».tendsto_l2_opNorm_aliasing_of_antitone_ae`,
  `Papers.«arxiv-2408.08294».eventually_l2_opNorm_aliasing_le_rate_ae`.
- Standard normal `O(m^{-1/2})` rate (`main.tex` line 695):
  `Papers.«arxiv-2408.08294».ae_l2_opNorm_pinv_sq_eq_inv_wishartMinEigenvalue`,
  `Papers.«arxiv-2408.08294».integrable_sq_l2_opNorm_pinv_stdGaussianMatrix`,
  `Papers.«arxiv-2408.08294».integrable_l2_opNorm_pinv_stdGaussianMatrix`,
  `Papers.«arxiv-2408.08294».integral_sq_l2_opNorm_pinv_stdGaussianMatrix_le`,
  `Papers.«arxiv-2408.08294».integral_l2_opNorm_pinv_stdGaussianMatrix_le`,
  `Papers.«arxiv-2408.08294».isBigO_integral_l2_opNorm_pinv_stdGaussianMatrix`,
  `Papers.«arxiv-2408.08294».integral_l2_opNorm_aliasing_stdGaussianMatrix_le`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder
  Topology

namespace Papers.arxiv_2408_08294

/-! ### 1. Strong Law Convergence and `O(m^{-1/2})` Almost-Sure Rate -/

section StrongLawAsymptotics

private lemma prefixMatrix_mul_transpose_eq_sum {n : ℕ} (φ : ℕ → Fin n → ℝ) (m : ℕ) :
    prefixMatrix n φ m * (prefixMatrix n φ m)ᵀ =
      ∑ k ∈ Finset.range m, Matrix.vecMulVec (φ k) (φ k) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, prefixMatrix_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply]
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ φ k i * φ k j)]

/-- **Strong Law for `M_TM(m) M_TM(m)ᵀ / m`**: for i.i.d. random column vectors `φ_i ∈ ℝⁿ`
with integrable second moment `Σ₀ = 𝔼[φ₀ φ₀ᵀ]`, the sample second-moment matrix converges almost
surely to `Σ₀`. -/
theorem tendsto_sampleCovariance_prefixMatrix_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {n : ℕ} (φ : ℕ → Ω → (Fin n → ℝ))
    (hint : Integrable (fun ω ↦ Matrix.vecMulVec (φ 0 ω) (φ 0 ω)) μ)
    (hindep : Pairwise fun i j ↦ φ i ⟂ᵢ[μ] φ j)
    (hident : ∀ i, IdentDistrib (φ i) (φ 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun m : ℕ ↦ (m : ℝ)⁻¹ •
        (prefixMatrix n (fun k ↦ φ k ω) m * (prefixMatrix n (fun k ↦ φ k ω) m)ᵀ))
      atTop (𝓝 (∫ ω', Matrix.vecMulVec (φ 0 ω') (φ 0 ω') ∂μ)) := by
  let X : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ := fun i ω ↦ Matrix.vecMulVec (φ i ω) (φ i ω)
  let g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun v ↦ Matrix.vecMulVec v v
  have hg_meas : Measurable g :=
    Measurable.of_eval_matrix g fun i j ↦ (measurable_pi_apply i).mul (measurable_pi_apply j)
  have hX_indep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j :=
    fun i j hij ↦ (hindep hij).comp hg_meas hg_meas
  have hX_ident : ∀ i, IdentDistrib (X i) (X 0) μ μ :=
    fun i ↦ (hident i).comp hg_meas
  have hslln := ProbabilityTheory.strong_law_ae X hint hX_indep hX_ident
  filter_upwards [hslln] with ω hω
  refine hω.congr (fun m ↦ ?_)
  rw [prefixMatrix_mul_transpose_eq_sum]

private lemma posDef_last_eigenvalues₀_pos {n : ℕ} (hn : 0 < n)
    {Sigma0 : Matrix (Fin n) (Fin n) ℝ} (hS : Sigma0.PosDef) :
    0 < hS.isHermitian.eigenvalues₀ ⟨n - 1, by simp only [Fintype.card_fin]; omega⟩ := by
  let last : Fin (Fintype.card (Fin n)) := ⟨n - 1, by simp only [Fintype.card_fin]; omega⟩
  have hmem : hS.isHermitian.eigenvalues₀ last ∈ Set.range hS.isHermitian.eigenvalues := by
    rw [← hS.isHermitian.eigenvalues_apply_equivOfCardEq last]
    exact ⟨_, rfl⟩
  obtain ⟨j, hj⟩ := hmem
  rw [← hj]
  exact hS.eigenvalues_pos j

/-- **Linear lower bound on smallest eigenvalue a.s.**: when `0 < n` and `Σ₀ = 𝔼[φ₀ φ₀ᵀ]` is
positive definite, almost surely eventually `m * (λ_min(Σ₀) / 2) ≤ λ_min(M_TM(m) M_TM(m)ᵀ)`. -/
theorem eventually_minEigenvalue_prefixMatrix_ge_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {n : ℕ} (hn : 0 < n) (φ : ℕ → Ω → (Fin n → ℝ))
    (hint : Integrable (fun ω ↦ Matrix.vecMulVec (φ 0 ω) (φ 0 ω)) μ)
    (hindep : Pairwise fun i j ↦ φ i ⟂ᵢ[μ] φ j)
    (hident : ∀ i, IdentDistrib (φ i) (φ 0) μ μ)
    (hSigma : (∫ ω', Matrix.vecMulVec (φ 0 ω') (φ 0 ω') ∂μ).PosDef) :
    ∀ᵐ ω ∂μ, ∀ᶠ m : ℕ in atTop,
      (m : ℝ) * (hSigma.isHermitian.eigenvalues₀
          ⟨n - 1, by simp only [Fintype.card_fin]; omega⟩ / 2) ≤
        (Matrix.isHermitian_mul_conjTranspose_self
          (prefixMatrix n (fun k ↦ φ k ω) m)).eigenvalues₀
          ⟨n - 1, by simp only [Fintype.card_fin]; omega⟩ := by
  let Sigma0 := ∫ ω', Matrix.vecMulVec (φ 0 ω') (φ 0 ω') ∂μ
  let last : Fin (Fintype.card (Fin n)) := ⟨n - 1, by simp only [Fintype.card_fin]; omega⟩
  have hlmin_pos : 0 < hSigma.isHermitian.eigenvalues₀ last :=
    posDef_last_eigenvalues₀_pos hn hSigma
  filter_upwards [tendsto_sampleCovariance_prefixMatrix_ae φ hint hindep hident] with ω hω
  have hscale : Tendsto
      (fun m : ℕ ↦ ((m : ℝ)⁻¹ •
        (prefixMatrix n (fun k ↦ φ k ω) m * (prefixMatrix n (fun k ↦ φ k ω) m)ᵀ)))
      atTop (𝓝 Sigma0) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hω
  have heig_conv : Tendsto
      (fun m : ℕ ↦ ((Matrix.isHermitian_mul_conjTranspose_self
        (prefixMatrix n (fun k ↦ φ k ω) m)).smul
          (isSelfAdjoint_iff.mpr rfl : IsSelfAdjoint (m : ℝ)⁻¹)).eigenvalues₀ last)
      atTop (𝓝 (hSigma.isHermitian.eigenvalues₀ last)) := by
    rw [Metric.tendsto_atTop] at hscale ⊢
    intro ε hε
    obtain ⟨M, hM⟩ := hscale ε hε
    refine ⟨M, fun m hm ↦ ?_⟩
    have hweyl := (((Matrix.isHermitian_mul_conjTranspose_self
      (prefixMatrix n (fun k ↦ φ k ω) m)).smul
        (isSelfAdjoint_iff.mpr rfl : IsSelfAdjoint (m : ℝ)⁻¹)).abs_eigenvalues₀_sub_le_norm
      hSigma.isHermitian last)
    have hnorm := hM m hm
    rw [dist_eq_norm] at hnorm
    have hsm : ((m : ℝ)⁻¹ •
        (prefixMatrix n (fun k ↦ φ k ω) m * (prefixMatrix n (fun k ↦ φ k ω) m)ᵀ)) - Sigma0 =
        (m : ℝ)⁻¹ • (prefixMatrix n (fun k ↦ φ k ω) m *
          (prefixMatrix n (fun k ↦ φ k ω) m)ᴴ) - Sigma0 := by
      simp [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hsm] at hnorm
    exact hweyl.trans_lt hnorm
  have hevent : ∀ᶠ m : ℕ in atTop,
      hSigma.isHermitian.eigenvalues₀ last / 2 ≤
        ((Matrix.isHermitian_mul_conjTranspose_self
          (prefixMatrix n (fun k ↦ φ k ω) m)).smul
            (isSelfAdjoint_iff.mpr rfl : IsSelfAdjoint (m : ℝ)⁻¹)).eigenvalues₀ last := by
    have hhalf : hSigma.isHermitian.eigenvalues₀ last / 2 <
        hSigma.isHermitian.eigenvalues₀ last := by linarith
    exact heig_conv.eventually (eventually_ge_nhds hhalf)
  filter_upwards [hevent, eventually_ge_atTop 1] with m hcov hm1
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hsmul_eig :
      ((Matrix.isHermitian_mul_conjTranspose_self
        (prefixMatrix n (fun k ↦ φ k ω) m)).smul
          (isSelfAdjoint_iff.mpr rfl : IsSelfAdjoint (m : ℝ)⁻¹)).eigenvalues₀ last =
      (m : ℝ)⁻¹ * (Matrix.isHermitian_mul_conjTranspose_self
        (prefixMatrix n (fun k ↦ φ k ω) m)).eigenvalues₀ last := by
    have hA := Matrix.isHermitian_mul_conjTranspose_self (prefixMatrix n (fun k ↦ φ k ω) m)
    have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    set w := hsym.eigenvectorBasis finrank_euclideanSpace
    set μval := fun k ↦ (m : ℝ)⁻¹ * hA.eigenvalues₀ k
    have hanti : Antitone μval := fun a b hab ↦
      mul_le_mul_of_nonneg_left (hA.eigenvalues₀_antitone hab) (inv_nonneg.mpr hm_pos.le)
    have hw : ∀ k, ((m : ℝ)⁻¹ •
        (prefixMatrix n (fun k ↦ φ k ω) m * (prefixMatrix n (fun k ↦ φ k ω) m)ᴴ)).toEuclideanLin
        (w k) = (μval k : ℝ) • w k := fun k ↦ by
      rw [map_smul, LinearMap.smul_apply, hsym.apply_eigenvectorBasis finrank_euclideanSpace k,
        smul_smul]
      rfl
    have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (hA.smul (isSelfAdjoint_iff.mpr rfl : IsSelfAdjoint (m : ℝ)⁻¹)))
      finrank_euclideanSpace w hanti hw
    exact congrFun heq last
  rw [hsmul_eig] at hcov
  calc (m : ℝ) * (hSigma.isHermitian.eigenvalues₀ last / 2)
      ≤ (m : ℝ) * ((m : ℝ)⁻¹ * (Matrix.isHermitian_mul_conjTranspose_self
          (prefixMatrix n (fun k ↦ φ k ω) m)).eigenvalues₀ last) :=
        mul_le_mul_of_nonneg_left hcov hm_pos.le
    _ = _ := by field_simp [hm_pos.ne']; rfl

/-- **Smallest eigenvalue diverges a.s.**: when `0 < n` and `Σ₀ = 𝔼[φ₀ φ₀ᵀ]` is positive
definite, the smallest eigenvalue of `M_TM(m) M_TM(m)ᵀ` tends to `+∞` almost surely as
`m → ∞`. -/
theorem tendsto_minEigenvalue_prefixMatrix_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {n : ℕ} (hn : 0 < n) (φ : ℕ → Ω → (Fin n → ℝ))
    (hint : Integrable (fun ω ↦ Matrix.vecMulVec (φ 0 ω) (φ 0 ω)) μ)
    (hindep : Pairwise fun i j ↦ φ i ⟂ᵢ[μ] φ j)
    (hident : ∀ i, IdentDistrib (φ i) (φ 0) μ μ)
    (hSigma : (∫ ω', Matrix.vecMulVec (φ 0 ω') (φ 0 ω') ∂μ).PosDef) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun m : ℕ ↦ (Matrix.isHermitian_mul_conjTranspose_self
          (prefixMatrix n (fun k ↦ φ k ω) m)).eigenvalues₀
        ⟨n - 1, by simp only [Fintype.card_fin]; omega⟩)
      atTop atTop := by
  let last : Fin (Fintype.card (Fin n)) := ⟨n - 1, by simp only [Fintype.card_fin]; omega⟩
  have hlmin_pos : 0 < hSigma.isHermitian.eigenvalues₀ last :=
    posDef_last_eigenvalues₀_pos hn hSigma
  have hlin : Tendsto
      (fun m : ℕ ↦ (m : ℝ) * (hSigma.isHermitian.eigenvalues₀ last / 2)) atTop atTop :=
    Tendsto.atTop_mul_const (by linarith) tendsto_natCast_atTop_atTop
  filter_upwards [eventually_minEigenvalue_prefixMatrix_ge_ae hn φ hint hindep hident hSigma]
    with ω hω
  exact tendsto_atTop_mono' atTop hω hlin

private lemma l2_opNorm_pinv_le_of_minEigenvalue_ge {n m : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin m) ℝ) {c : ℝ} (hc : 0 < c)
    (hle : c ≤ (Matrix.isHermitian_mul_conjTranspose_self A).eigenvalues₀
      ⟨n - 1, by simp only [Fintype.card_fin]; omega⟩) :
    ‖A.pinv‖ ≤ (Real.sqrt c)⁻¹ := by
  let last : Fin (Fintype.card (Fin n)) := ⟨n - 1, by simp only [Fintype.card_fin]; omega⟩
  have hpos_all : ∀ i : Fin (Fintype.card (Fin n)),
      0 < (Matrix.isHermitian_mul_conjTranspose_self A).eigenvalues₀ i := fun i ↦ by
    have hi_le : i ≤ last := by
      rw [Fin.le_def]
      change i.1 ≤ n - 1
      have hi := i.2
      simp only [Fintype.card_fin] at hi
      omega
    exact lt_of_lt_of_le hc (hle.trans ((Matrix.isHermitian_mul_conjTranspose_self
      A).eigenvalues₀_antitone hi_le))
  have hr_full : A.rank = n := by
    have hcard : (A * Aᴴ).rank = n := by
      rw [(Matrix.isHermitian_mul_conjTranspose_self A).rank_eq_card_non_zero_eigenvalues₀]
      have hfin_eq :
          Fintype.card {x : Fin (Fintype.card (Fin n)) //
            (Matrix.isHermitian_mul_conjTranspose_self A).eigenvalues₀ x ≠ 0} =
          Fintype.card (Fin (Fintype.card (Fin n))) :=
        Fintype.card_congr (Equiv.subtypeUnivEquiv fun i ↦ (hpos_all i).ne')
      simpa only [Fintype.card_fin] using hfin_eq
    have hle1 : (A * Aᴴ).rank ≤ A.rank := Matrix.rank_mul_le_left A Aᴴ
    have hle2 : A.rank ≤ n := by simpa only [Fintype.card_fin] using A.rank_le_card_height
    omega
  have hr_pos : 0 < A.rank := hr_full.symm ▸ hn
  have hσ_sq : A.toEuclideanLin.singularValues (A.rank - 1) ^ 2 =
      (Matrix.isHermitian_mul_conjTranspose_self A).eigenvalues₀ last := by
    have hadj : A.toEuclideanLin.comp (LinearMap.adjoint A.toEuclideanLin) =
        (A * Aᴴ).toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    have h1 := A.toEuclideanLin.sq_singularValues_eq_eigenvalues_self_comp_adjoint
      finrank_euclideanSpace (i := n - 1) (by simp only [Fintype.card_fin]; omega)
    rw [hr_full, h1, LinearMap.IsSymmetric.eigenvalues_congr hadj _
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_mul_conjTranspose_self A))]
    rfl
  rw [l2_opNorm_pinv_eq_inv_smallest_singularValue hr_pos]
  have hσ_pos : 0 < A.toEuclideanLin.singularValues (A.rank - 1) := by
    rw [LinearMap.singularValues_pos_iff_lt_finrank_range,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin]
    omega
  have hsq : ((A.toEuclideanLin.singularValues (A.rank - 1))⁻¹) ^ 2 ≤ ((Real.sqrt c)⁻¹) ^ 2 := by
    rw [inv_pow, inv_pow, Real.sq_sqrt hc.le, hσ_sq]
    exact inv_anti₀ hc hle
  exact le_of_sq_le_sq hsq (inv_nonneg.mpr (Real.sqrt_nonneg c))

/-- **Explicit `O(m^{-1/2})` almost-sure rate for `‖M_TM(m)⁺‖`**: when `0 < n` and
`Σ₀ = 𝔼[φ₀ φ₀ᵀ]` is positive definite, almost surely eventually
`‖M_TM(m)⁺‖ ≤ √(2 / λ_min(Σ₀)) * m^(-1/2)`. -/
theorem eventually_l2_opNorm_pinv_prefixMatrix_le_rate_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {n : ℕ} (hn : 0 < n) (φ : ℕ → Ω → (Fin n → ℝ))
    (hint : Integrable (fun ω ↦ Matrix.vecMulVec (φ 0 ω) (φ 0 ω)) μ)
    (hindep : Pairwise fun i j ↦ φ i ⟂ᵢ[μ] φ j)
    (hident : ∀ i, IdentDistrib (φ i) (φ 0) μ μ)
    (hSigma : (∫ ω', Matrix.vecMulVec (φ 0 ω') (φ 0 ω') ∂μ).PosDef) :
    ∀ᵐ ω ∂μ, ∀ᶠ m : ℕ in atTop,
      ‖(prefixMatrix n (fun k ↦ φ k ω) m).pinv‖ ≤
        Real.sqrt (2 / hSigma.isHermitian.eigenvalues₀
          ⟨n - 1, by simp only [Fintype.card_fin]; omega⟩) * (m : ℝ) ^ (-1 / 2 : ℝ) := by
  let last : Fin (Fintype.card (Fin n)) := ⟨n - 1, by simp only [Fintype.card_fin]; omega⟩
  have hlmin_pos : 0 < hSigma.isHermitian.eigenvalues₀ last :=
    posDef_last_eigenvalues₀_pos hn hSigma
  filter_upwards [eventually_minEigenvalue_prefixMatrix_ge_ae hn φ hint hindep hident hSigma]
    with ω hω
  filter_upwards [hω, eventually_ge_atTop 1] with m hm hm1
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hc_pos : 0 < (m : ℝ) * (hSigma.isHermitian.eigenvalues₀ last / 2) := by positivity
  refine (l2_opNorm_pinv_le_of_minEigenvalue_ge hn _ hc_pos hm).trans_eq ?_
  rw [Real.sqrt_mul hm_pos.le, mul_inv, mul_comm, ← Real.sqrt_inv, inv_div,
    Real.sqrt_eq_rpow (m : ℝ), ← Real.rpow_neg hm_pos.le, ← neg_div]

/-- Under i.i.d. columns `φ_i` with integrable positive-definite second moment `Σ₀ = 𝔼[φ₀ φ₀ᵀ]`,
`‖M_TM(m)⁺‖ → 0` almost surely as `m → ∞`. -/
theorem tendsto_l2_opNorm_pinv_prefixMatrix_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {n : ℕ} (φ : ℕ → Ω → (Fin n → ℝ))
    (hint : Integrable (fun ω ↦ Matrix.vecMulVec (φ 0 ω) (φ 0 ω)) μ)
    (hindep : Pairwise fun i j ↦ φ i ⟂ᵢ[μ] φ j)
    (hident : ∀ i, IdentDistrib (φ i) (φ 0) μ μ)
    (hSigma : (∫ ω', Matrix.vecMulVec (φ 0 ω') (φ 0 ω') ∂μ).PosDef) :
    ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ ↦ ‖(prefixMatrix n (fun k ↦ φ k ω) m).pinv‖) atTop (𝓝 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ae_of_all μ fun ω ↦ ?_
    have h0 : ∀ m, ‖(prefixMatrix 0 (fun k ↦ φ k ω) m).pinv‖ = 0 := fun m ↦
      l2_opNorm_pinv_eq_zero_of_rank_zero (Nat.eq_zero_of_le_zero (by
        simpa only [Fintype.card_fin] using (prefixMatrix 0 (fun k ↦ φ k ω) m).rank_le_card_height))
    simp_rw [h0]; exact tendsto_const_nhds
  · have hrate : Tendsto (fun m : ℕ ↦
        Real.sqrt (2 / hSigma.isHermitian.eigenvalues₀
          ⟨n - 1, by simp only [Fintype.card_fin]; omega⟩) * (m : ℝ) ^ (-1 / 2 : ℝ))
        atTop (𝓝 0) := by
      have hr : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, neg_div] using
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
      simpa only [mul_zero] using hr.const_mul _
    filter_upwards [eventually_l2_opNorm_pinv_prefixMatrix_le_rate_ae hn φ hint hindep hident
      hSigma] with ω hω
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hω

/-- If `M_TM(m)` has i.i.d. columns with integrable positive-definite second moment and `M_TU(m)`
is any sequence of bounded operators into `ℝⁿ` with uniformly bounded norms `‖M_TU(m)‖ ≤ C`, then
`‖A(m)‖ = ‖M_TM(m)⁺ M_TU(m)‖ → 0` almost surely as `m → ∞`. -/
theorem tendsto_l2_opNorm_aliasing_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {n : ℕ} (φ : ℕ → Ω → (Fin n → ℝ))
    (hint : Integrable (fun ω ↦ Matrix.vecMulVec (φ 0 ω) (φ 0 ω)) μ)
    (hindep : Pairwise fun i j ↦ φ i ⟂ᵢ[μ] φ j)
    (hident : ∀ i, IdentDistrib (φ i) (φ 0) μ μ)
    (hSigma : (∫ ω', Matrix.vecMulVec (φ 0 ω') (φ 0 ω') ∂μ).PosDef)
    {U : ℕ → Type*} [∀ m, NormedAddCommGroup (U m)] [∀ m, InnerProductSpace ℝ (U m)]
    (M_TU : ∀ m, U m →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hbound : ∃ C : ℝ, ∀ m, ‖M_TU m‖ ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ ↦
      ‖(((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap)
        (prefixMatrix n (fun k ↦ φ k ω) m).pinv).comp (M_TU m)‖) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hbound
  filter_upwards [tendsto_l2_opNorm_pinv_prefixMatrix_ae φ hint hindep hident hSigma] with ω hω
  refine squeeze_zero (g := fun m ↦ ‖(prefixMatrix n (fun k ↦ φ k ω) m).pinv‖ * max C 0)
    (fun m ↦ norm_nonneg _) (fun m ↦ ?_) (by simpa only [zero_mul] using hω.mul_const (max C 0))
  calc ‖(((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap)
          (prefixMatrix n (fun k ↦ φ k ω) m).pinv).comp (M_TU m)‖
      ≤ ‖((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap)
            (prefixMatrix n (fun k ↦ φ k ω) m).pinv‖ * ‖M_TU m‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖(prefixMatrix n (fun k ↦ φ k ω) m).pinv‖ * ‖M_TU m‖ := by rw [← Matrix.l2_opNorm_def]
    _ ≤ ‖(prefixMatrix n (fun k ↦ φ k ω) m).pinv‖ * max C 0 :=
        mul_le_mul_of_nonneg_left ((hC m).trans (le_max_left C 0)) (norm_nonneg _)

/-- When `m ↦ ‖M_TU(m)‖` is nonincreasing in `m` (as holds automatically when moving columns from
`M_TU` into `M_TM`), `‖A(m)‖ = ‖M_TM(m)⁺ M_TU(m)‖ → 0` almost surely with no separate uniform
bound assumption. -/
theorem tendsto_l2_opNorm_aliasing_of_antitone_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {n : ℕ} (φ : ℕ → Ω → (Fin n → ℝ))
    (hint : Integrable (fun ω ↦ Matrix.vecMulVec (φ 0 ω) (φ 0 ω)) μ)
    (hindep : Pairwise fun i j ↦ φ i ⟂ᵢ[μ] φ j)
    (hident : ∀ i, IdentDistrib (φ i) (φ 0) μ μ)
    (hSigma : (∫ ω', Matrix.vecMulVec (φ 0 ω') (φ 0 ω') ∂μ).PosDef)
    {U : ℕ → Type*} [∀ m, NormedAddCommGroup (U m)] [∀ m, InnerProductSpace ℝ (U m)]
    (M_TU : ∀ m, U m →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hanti : Antitone fun m ↦ ‖M_TU m‖) :
    ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ ↦
      ‖(((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap)
        (prefixMatrix n (fun k ↦ φ k ω) m).pinv).comp (M_TU m)‖) atTop (𝓝 0) :=
  tendsto_l2_opNorm_aliasing_ae φ hint hindep hident hSigma M_TU
    ⟨‖M_TU 0‖, fun m ↦ hanti (Nat.zero_le m)⟩

/-- **Explicit `O(m^{-1/2})` almost-sure rate for `‖A(m)‖`**: under the hypotheses of
`tendsto_l2_opNorm_aliasing_ae`, there is a deterministic constant `K ≥ 0` such that almost surely
eventually `‖M_TM(m)⁺ ∘ M_TU(m)‖ ≤ K * m^(-1/2)`. -/
theorem eventually_l2_opNorm_aliasing_le_rate_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {n : ℕ} (φ : ℕ → Ω → (Fin n → ℝ))
    (hint : Integrable (fun ω ↦ Matrix.vecMulVec (φ 0 ω) (φ 0 ω)) μ)
    (hindep : Pairwise fun i j ↦ φ i ⟂ᵢ[μ] φ j)
    (hident : ∀ i, IdentDistrib (φ i) (φ 0) μ μ)
    (hSigma : (∫ ω', Matrix.vecMulVec (φ 0 ω') (φ 0 ω') ∂μ).PosDef)
    {U : ℕ → Type*} [∀ m, NormedAddCommGroup (U m)] [∀ m, InnerProductSpace ℝ (U m)]
    (M_TU : ∀ m, U m →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hbound : ∃ C : ℝ, ∀ m, ‖M_TU m‖ ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ ω ∂μ, ∀ᶠ m : ℕ in atTop,
      ‖(((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap)
          (prefixMatrix n (fun k ↦ φ k ω) m).pinv).comp (M_TU m)‖ ≤
        K * (m : ℝ) ^ (-1 / 2 : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, le_rfl, ae_of_all μ fun ω ↦ Eventually.of_forall fun m ↦ ?_⟩
    have h0 : (prefixMatrix 0 (fun k ↦ φ k ω) m).pinv = 0 := by
      have hr : (prefixMatrix 0 (fun k ↦ φ k ω) m).rank = 0 := Nat.eq_zero_of_le_zero (by
        simpa only [Fintype.card_fin] using (prefixMatrix 0 (fun k ↦ φ k ω) m).rank_le_card_height)
      have hA : prefixMatrix 0 (fun k ↦ φ k ω) m = 0 := by
        rw [Matrix.rank_eq_finrank_range_toEuclideanLin, Submodule.finrank_eq_zero,
          LinearMap.range_eq_bot] at hr
        exact Matrix.toEuclideanLin.injective (hr.trans (map_zero _).symm)
      rw [hA, Matrix.pinv_zero]
    rw [h0, map_zero, ContinuousLinearMap.zero_comp, norm_zero, zero_mul]
  · obtain ⟨C, hC⟩ := hbound
    let last : Fin (Fintype.card (Fin n)) := ⟨n - 1, by simp only [Fintype.card_fin]; omega⟩
    let K : ℝ := Real.sqrt (2 / hSigma.isHermitian.eigenvalues₀ last) * max C 0
    refine ⟨K, by positivity, ?_⟩
    filter_upwards [eventually_l2_opNorm_pinv_prefixMatrix_le_rate_ae hn φ hint hindep hident
      hSigma] with ω hω
    filter_upwards [hω] with m hm
    calc ‖(((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap)
            (prefixMatrix n (fun k ↦ φ k ω) m).pinv).comp (M_TU m)‖
        ≤ ‖((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap)
              (prefixMatrix n (fun k ↦ φ k ω) m).pinv‖ * ‖M_TU m‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖(prefixMatrix n (fun k ↦ φ k ω) m).pinv‖ * ‖M_TU m‖ := by rw [← Matrix.l2_opNorm_def]
      _ ≤ (Real.sqrt (2 / hSigma.isHermitian.eigenvalues₀ last) * (m : ℝ) ^ (-1 / 2 : ℝ)) *
            max C 0 :=
          mul_le_mul hm ((hC m).trans (le_max_left C 0)) (norm_nonneg _) (by positivity)
      _ = K * (m : ℝ) ^ (-1 / 2 : ℝ) := by simp only [K]; ring

end StrongLawAsymptotics

/-! ### 2. Standard Normal `O(m^{-1/2})` Expectation and `L²` Rate -/

section GaussianRates

/-- **Almost-sure Wishart eigenvalue identity for `‖M.pinv‖²`**: when `1 ≤ n`, almost surely
with respect to `stdGaussianMatrix n (n + p)`,
`‖M.pinv‖ ^ 2 = (wishartMinEigenvalue (gramSym M))⁻¹`. -/
theorem ae_l2_opNorm_pinv_sq_eq_inv_wishartMinEigenvalue {n p : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ M : Matrix (Fin n) (Fin (n + p)) ℝ ∂TauCeti.Probability.stdGaussianMatrix n (n + p),
      ‖M.pinv‖ ^ 2 =
        (TauCeti.Probability.wishartMinEigenvalue (TauCeti.Probability.gramSym M))⁻¹ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  filter_upwards [TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix
    (k := k + 1) (n := k + 1 + p) (Nat.le_add_right _ p)] with M hM
  let W := TauCeti.Probability.gramSym M
  have hW : (W : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ).PosDef := by
    simpa only [W, TauCeti.Probability.coe_gramSym] using hM
  let S : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    CFC.sqrt (W : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)⁻¹
  have hS_herm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hSS : Sᴴ * S = (M * Mᵀ)⁻¹ := by
    rw [hS_herm.eq, CFC.sqrt_mul_sqrt_self _ hW.inv.posSemidef.nonneg,
      TauCeti.Probability.coe_gramSym]
  have hpinv := (TauCeti.Probability.pinv_eq_of_posDef_mul_transpose hM).2.2.2
  have hnorm_sq : ‖M.pinv‖ ^ 2 = ‖S‖ ^ 2 := by
    rw [sq, sq, ← Matrix.l2_opNorm_conjTranspose_mul_self M.pinv,
      ← Matrix.l2_opNorm_conjTranspose_mul_self S, Matrix.conjTranspose_eq_transpose_of_trivial,
      hpinv, hSS]
  have hS_norm := TauCeti.Probability.l2_opNorm_cfcSqrt_inv_eq (k := k + 1) (Nat.le_add_left 1 k)
    (W := W) hW
  have hS_norm' : ‖S‖ = (Real.sqrt (TauCeti.Probability.wishartMinEigenvalue W))⁻¹ := by
    rw [Matrix.l2_opNorm_def S]; exact hS_norm
  have hmin_pos : 0 < TauCeti.Probability.wishartMinEigenvalue W :=
    TauCeti.Probability.wishartMinEigenvalue_pos hW
  rw [hnorm_sq, hS_norm', inv_pow, Real.sq_sqrt hmin_pos.le]

/-- **Square-integrability of `‖M.pinv‖` under `stdGaussianMatrix n (n + p)`** for `1 ≤ n` and
`2 ≤ p`. -/
theorem integrable_sq_l2_opNorm_pinv_stdGaussianMatrix {n p : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) :
    Integrable (fun M : Matrix (Fin n) (Fin (n + p)) ℝ ↦ ‖M.pinv‖ ^ 2)
      (TauCeti.Probability.stdGaussianMatrix n (n + p)) := by
  have hmap := TauCeti.Probability.map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure
    (k := n) (n := n + p) (Nat.le_add_right n p)
  have hcast : ((n + p : ℕ) : ℝ) = (n : ℝ) + p := by push_cast; ring
  rw [hcast] at hmap
  have hw := TauCeti.Probability.integrable_inv_minEigenvalue_nonsingularWishartMeasure hn hp
  rw [← hmap] at hw
  have hpull := (integrable_map_measure
    ((TauCeti.Probability.measurable_wishartMinEigenvalue n).inv).aestronglyMeasurable
    (TauCeti.Probability.measurable_gramSym n (n + p)).aemeasurable).mp hw
  refine hpull.congr ?_
  filter_upwards [ae_l2_opNorm_pinv_sq_eq_inv_wishartMinEigenvalue hn] with M hM
  exact hM.symm

private lemma memLp_l2_opNorm_pinv_stdGaussianMatrix {n p : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) :
    MemLp (fun M : Matrix (Fin n) (Fin (n + p)) ℝ ↦ ‖M.pinv‖) 2
      (TauCeti.Probability.stdGaussianMatrix n (n + p)) := by
  have hae_eq : (fun M : Matrix (Fin n) (Fin (n + p)) ℝ ↦ ‖M.pinv‖) =ᵐ[
      TauCeti.Probability.stdGaussianMatrix n (n + p)]
      fun M ↦ Real.sqrt (TauCeti.Probability.wishartMinEigenvalue
        (TauCeti.Probability.gramSym M))⁻¹ := by
    filter_upwards [ae_l2_opNorm_pinv_sq_eq_inv_wishartMinEigenvalue hn] with M hM
    rw [← Real.sqrt_sq (norm_nonneg M.pinv), hM]
  have haesm : AEStronglyMeasurable (fun M : Matrix (Fin n) (Fin (n + p)) ℝ ↦ ‖M.pinv‖)
      (TauCeti.Probability.stdGaussianMatrix n (n + p)) :=
    ((TauCeti.Probability.measurable_wishartMinEigenvalue n).comp
      (TauCeti.Probability.measurable_gramSym n (n + p))).inv.sqrt.aestronglyMeasurable.congr
      hae_eq.symm
  refine (memLp_two_iff_integrable_sq_norm haesm).mpr ?_
  exact (integrable_sq_l2_opNorm_pinv_stdGaussianMatrix hn hp).congr
    (ae_of_all _ fun M ↦ by simp only [Real.norm_of_nonneg (norm_nonneg _)])

/-- **Integrability of `‖M.pinv‖` under `stdGaussianMatrix n (n + p)`** for `1 ≤ n` and
`2 ≤ p`. -/
theorem integrable_l2_opNorm_pinv_stdGaussianMatrix {n p : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) :
    Integrable (fun M : Matrix (Fin n) (Fin (n + p)) ℝ ↦ ‖M.pinv‖)
      (TauCeti.Probability.stdGaussianMatrix n (n + p)) :=
  (memLp_l2_opNorm_pinv_stdGaussianMatrix hn hp).integrable one_le_two

/-- **Second-moment `O((n + p) / p²)` bound**: for `1 ≤ n` and `2 ≤ p`,
`𝔼[‖M.pinv‖²] ≤ (17 / 20) * (e² * (n + p) / p²)`. -/
theorem integral_sq_l2_opNorm_pinv_stdGaussianMatrix_le {n p : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) :
    ∫ M : Matrix (Fin n) (Fin (n + p)) ℝ, ‖M.pinv‖ ^ 2
        ∂(TauCeti.Probability.stdGaussianMatrix n (n + p)) ≤
      (17 / 20 : ℝ) * (Real.exp 1 ^ 2 * ((n : ℝ) + p) / (p : ℝ) ^ 2) := by
  let μ := TauCeti.Probability.stdGaussianMatrix n (n + p)
  have hmap := TauCeti.Probability.map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure
    (k := n) (n := n + p) (Nat.le_add_right n p)
  have hcast : ((n + p : ℕ) : ℝ) = (n : ℝ) + p := by push_cast; ring
  rw [hcast] at hmap
  calc ∫ M : Matrix (Fin n) (Fin (n + p)) ℝ, ‖M.pinv‖ ^ 2 ∂μ
      = ∫ M : Matrix (Fin n) (Fin (n + p)) ℝ,
          (TauCeti.Probability.wishartMinEigenvalue (TauCeti.Probability.gramSym M))⁻¹ ∂μ :=
        integral_congr_ae (ae_l2_opNorm_pinv_sq_eq_inv_wishartMinEigenvalue hn)
    _ = ∫ W, (TauCeti.Probability.wishartMinEigenvalue W)⁻¹
          ∂(TauCeti.Probability.nonsingularWishartMeasure ((n : ℝ) + p) 1) := by
        rw [← hmap]
        exact (integral_map (TauCeti.Probability.measurable_gramSym n (n + p)).aemeasurable
          ((TauCeti.Probability.measurable_wishartMinEigenvalue n).inv).aestronglyMeasurable).symm
    _ ≤ (17 / 20 : ℝ) * (Real.exp 1 ^ 2 * ((n : ℝ) + p) / (p : ℝ) ^ 2) :=
        TauCeti.Probability.integral_inv_minEigenvalue_nonsingularWishartMeasure_le_universal hn hp

/-- **First-moment `O(m^{-1/2})` bound**: for `1 ≤ n` and `2 ≤ p`,
`𝔼[‖M.pinv‖] ≤ √((17 / 20) * (e² * (n + p) / p²))`, decaying as `O(m^{-1/2})` for `m = n + p → ∞`
with fixed `n`. -/
theorem integral_l2_opNorm_pinv_stdGaussianMatrix_le {n p : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) :
    ∫ M : Matrix (Fin n) (Fin (n + p)) ℝ, ‖M.pinv‖
        ∂(TauCeti.Probability.stdGaussianMatrix n (n + p)) ≤
      Real.sqrt ((17 / 20 : ℝ) * (Real.exp 1 ^ 2 * ((n : ℝ) + p) / (p : ℝ) ^ 2)) := by
  let μ := TauCeti.Probability.stdGaussianMatrix n (n + p)
  have hmem := memLp_l2_opNorm_pinv_stdGaussianMatrix hn hp
  have hv := variance_nonneg (fun M : Matrix (Fin n) (Fin (n + p)) ℝ ↦ ‖M.pinv‖) μ
  rw [variance_eq_sub hmem] at hv
  simp only [Pi.pow_apply] at hv
  have hsq : (∫ M, ‖M.pinv‖ ∂μ) ^ 2 ≤
      (17 / 20 : ℝ) * (Real.exp 1 ^ 2 * ((n : ℝ) + p) / (p : ℝ) ^ 2) := by
    linarith [integral_sq_l2_opNorm_pinv_stdGaussianMatrix_le hn hp]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _)] at hsqrt

/-- **Explicit `O((n + p)^{-1/2})` decay when `n ≤ p`**: for `1 ≤ n`, `2 ≤ p`, and `n ≤ p`,
`𝔼[‖M.pinv‖] ≤ √(17 / 5) * e * (n + p)^(-1/2)`. -/
theorem integral_l2_opNorm_pinv_stdGaussianMatrix_le_rpow {n p : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p)
    (hnp : n ≤ p) :
    ∫ M : Matrix (Fin n) (Fin (n + p)) ℝ, ‖M.pinv‖
        ∂(TauCeti.Probability.stdGaussianMatrix n (n + p)) ≤
      Real.sqrt (17 / 5 : ℝ) * Real.exp 1 * ((n : ℝ) + p) ^ (-1 / 2 : ℝ) := by
  refine (integral_l2_opNorm_pinv_stdGaussianMatrix_le hn hp).trans ?_
  have hp_pos : (0 : ℝ) < p := by positivity
  have hm_pos : (0 : ℝ) < (n : ℝ) + p := by positivity
  have hnpR : (n : ℝ) ≤ p := by exact_mod_cast hnp
  have hfrac : ((n : ℝ) + p) / (p : ℝ) ^ 2 ≤ 4 / ((n : ℝ) + p) := by
    rw [div_le_div_iff₀ (pow_pos hp_pos 2) hm_pos]; nlinarith
  have hprod : (17 / 20 : ℝ) * (Real.exp 1 ^ 2 * ((n : ℝ) + p) / (p : ℝ) ^ 2) ≤
      (17 / 5 : ℝ) * Real.exp 1 ^ 2 * ((n : ℝ) + p)⁻¹ := by
    calc (17 / 20 : ℝ) * (Real.exp 1 ^ 2 * ((n : ℝ) + p) / (p : ℝ) ^ 2)
        = (17 / 20 : ℝ) * Real.exp 1 ^ 2 * (((n : ℝ) + p) / (p : ℝ) ^ 2) := by ring
      _ ≤ (17 / 20 : ℝ) * Real.exp 1 ^ 2 * (4 / ((n : ℝ) + p)) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = (17 / 5 : ℝ) * Real.exp 1 ^ 2 * ((n : ℝ) + p)⁻¹ := by ring
  refine (Real.sqrt_le_sqrt hprod).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (Real.exp_pos 1).le, Real.sqrt_inv, Real.sqrt_eq_rpow ((n : ℝ) + p),
    ← Real.rpow_neg hm_pos.le, ← neg_div]

/-- **Asymptotic `O((n + p)^{-1/2})` decay of `𝔼[‖M.pinv‖]`** for `stdGaussianMatrix n (n + p)`
as `p → ∞` for any fixed `n ≥ 1`. -/
theorem isBigO_integral_l2_opNorm_pinv_stdGaussianMatrix {n : ℕ} (hn : 1 ≤ n) :
    (fun p : ℕ ↦ ∫ M : Matrix (Fin n) (Fin (n + p)) ℝ, ‖M.pinv‖
        ∂(TauCeti.Probability.stdGaussianMatrix n (n + p))) =O[atTop]
      fun p : ℕ ↦ ((n : ℝ) + p) ^ (-1 / 2 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound (Real.sqrt (17 / 5 : ℝ) * Real.exp 1) ?_
  filter_upwards [eventually_ge_atTop (max 2 n)] with p hp
  have hnn : 0 ≤ ∫ M : Matrix (Fin n) (Fin (n + p)) ℝ, ‖M.pinv‖
      ∂(TauCeti.Probability.stdGaussianMatrix n (n + p)) :=
    integral_nonneg fun _ ↦ norm_nonneg _
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]
  exact integral_l2_opNorm_pinv_stdGaussianMatrix_le_rpow hn
    ((le_max_left 2 n).trans hp) ((le_max_right 2 n).trans hp)

/-- **Aliasing expectation bound under `stdGaussianMatrix n (n + p)`**: for `1 ≤ n`, `2 ≤ p`,
and any fixed unmodeled block `M_TU`,
`𝔼[‖M.pinv * M_TU‖] ≤ √((17 / 20) * (e² * (n + p) / p²)) * ‖M_TU‖`. -/
theorem integral_l2_opNorm_aliasing_stdGaussianMatrix_le {n p : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M_TU : Matrix (Fin n) ι ℝ) :
    ∫ M : Matrix (Fin n) (Fin (n + p)) ℝ, ‖M.pinv * M_TU‖
        ∂(TauCeti.Probability.stdGaussianMatrix n (n + p)) ≤
      Real.sqrt ((17 / 20 : ℝ) * (Real.exp 1 ^ 2 * ((n : ℝ) + p) / (p : ℝ) ^ 2)) * ‖M_TU‖ := by
  let μ := TauCeti.Probability.stdGaussianMatrix n (n + p)
  have hmeas_mul : Measurable fun M : Matrix (Fin n) (Fin (n + p)) ℝ ↦ M.pinv * M_TU := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    simp_rw [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ ↦
      ((Matrix.measurable_apply (i := i) (j := k)).comp Matrix.measurable_pinv).mul measurable_const
  have hcont_norm : Continuous fun N : Matrix (Fin (n + p)) ι ℝ ↦ ‖N‖ := by
    let L : Matrix (Fin (n + p)) ι ℝ →ₗ[ℝ]
        (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (Fin (n + p))) :=
      (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
    simp_rw [Matrix.l2_opNorm_def]
    exact continuous_norm.comp (LinearMap.continuous_of_finiteDimensional L)
  have haesm : AEStronglyMeasurable (fun M : Matrix (Fin n) (Fin (n + p)) ℝ ↦ ‖M.pinv * M_TU‖) μ :=
    (hcont_norm.measurable.comp hmeas_mul).aestronglyMeasurable
  have hdom : Integrable (fun M : Matrix (Fin n) (Fin (n + p)) ℝ ↦ ‖M.pinv‖ * ‖M_TU‖) μ :=
    (integrable_l2_opNorm_pinv_stdGaussianMatrix hn hp).mul_const ‖M_TU‖
  have hint_alias : Integrable (fun M : Matrix (Fin n) (Fin (n + p)) ℝ ↦ ‖M.pinv * M_TU‖) μ := by
    refine hdom.mono' haesm (ae_of_all _ fun M ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]; exact Matrix.l2_opNorm_mul M.pinv M_TU
  calc ∫ M : Matrix (Fin n) (Fin (n + p)) ℝ, ‖M.pinv * M_TU‖ ∂μ
      ≤ ∫ M : Matrix (Fin n) (Fin (n + p)) ℝ, ‖M.pinv‖ * ‖M_TU‖ ∂μ :=
        integral_mono hint_alias hdom fun M ↦ Matrix.l2_opNorm_mul M.pinv M_TU
    _ = (∫ M : Matrix (Fin n) (Fin (n + p)) ℝ, ‖M.pinv‖ ∂μ) * ‖M_TU‖ := integral_mul_const _ _
    _ ≤ Real.sqrt ((17 / 20 : ℝ) * (Real.exp 1 ^ 2 * ((n : ℝ) + p) / (p : ℝ) ^ 2)) * ‖M_TU‖ :=
        mul_le_mul_of_nonneg_right (integral_l2_opNorm_pinv_stdGaussianMatrix_le hn hp)
          (norm_nonneg _)

end GaussianRates

/-! ### 3. Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete i.i.d. Rademacher column-vector process in `ℝ²` satisfying all hypotheses of the
asymptotic SLLN theorems with population second moment `Σ₀ = I₂`. -/
theorem exists_iid_rademacher_columns_posDef :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (φ : ℕ → Ω → (Fin 2 → ℝ)),
      Integrable (fun ω ↦ Matrix.vecMulVec (φ 0 ω) (φ 0 ω)) μ ∧
      (Pairwise fun i j ↦ φ i ⟂ᵢ[μ] φ j) ∧
      (∀ i, IdentDistrib (φ i) (φ 0) μ μ) ∧
      (∫ ω, Matrix.vecMulVec (φ 0 ω) (φ 0 ω) ∂μ).PosDef := by
  let νBool : Measure Bool := (1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)
  have hνBool_prob : IsProbabilityMeasure νBool := ⟨by
    simp only [νBool, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, measure_univ, one_add_one_eq_two, one_div]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩
  let ν : Measure (Fin 2 → Bool) := Measure.pi (fun _ : Fin 2 ↦ νBool)
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  let Ω := ℕ → Fin 2 → Bool
  let μ : Measure Ω := Measure.infinitePi (fun _ : ℕ ↦ ν)
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  let enc : (Fin 2 → Bool) → (Fin 2 → ℝ) := fun b j ↦ if b j then 1 else -1
  let φ : ℕ → Ω → (Fin 2 → ℝ) := fun k ω ↦ enc (ω k)
  have henc_meas : Measurable enc := measurable_of_finite enc
  have hint : Integrable (fun ω ↦ Matrix.vecMulVec (φ 0 ω) (φ 0 ω)) μ := by
    refine Integrable.of_bound ?_ (4 : ℝ) (ae_of_all μ fun ω ↦ ?_)
    · have hm_mat : Measurable fun b : Fin 2 → Bool ↦ Matrix.vecMulVec (enc b) (enc b) :=
        measurable_of_finite _
      exact (hm_mat.comp (measurable_pi_apply 0)).aestronglyMeasurable
    · rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
      change ‖(Matrix.vecMulVec (φ 0 ω) (φ 0 ω)).toEuclideanLin x‖ ≤ 4 * ‖x‖
      have hcs : ∀ i j : Fin 2, |Matrix.vecMulVec (φ 0 ω) (φ 0 ω) i j| ≤ 1 := fun i j ↦ by
        simp only [Matrix.vecMulVec_apply, φ, enc]; split_ifs <;> norm_num
      have hnorm : ‖(Matrix.vecMulVec (φ 0 ω) (φ 0 ω)).toEuclideanLin x‖ ^ 2 ≤ (4 * ‖x‖) ^ 2 := by
        calc ‖(Matrix.vecMulVec (φ 0 ω) (φ 0 ω)).toEuclideanLin x‖ ^ 2
            = ∑ i : Fin 2, (∑ j : Fin 2, (φ 0 ω i * φ 0 ω j) * x j) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
                Matrix.vecMulVec_apply, Real.norm_eq_abs, sq_abs]
          _ ≤ ∑ _i : Fin 2, (∑ j : Fin 2, ‖x j‖) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [← sq_abs (∑ j : Fin 2, (φ 0 ω i * φ 0 ω j) * x j)]
              refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
              calc |∑ j : Fin 2, (φ 0 ω i * φ 0 ω j) * x j|
                  ≤ ∑ j : Fin 2, |(φ 0 ω i * φ 0 ω j) * x j| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ j : Fin 2, ‖x j‖ := Finset.sum_le_sum fun j _ ↦ by
                    rw [abs_mul, Real.norm_eq_abs]
                    exact mul_le_of_le_one_left (abs_nonneg _) (hcs i j)
          _ ≤ ∑ _i : Fin 2, (2 * ‖x‖) ^ 2 := by
              refine Finset.sum_le_sum fun _ _ ↦ pow_le_pow_left₀ (by positivity) ?_ 2
              calc ∑ j : Fin 2, ‖x j‖
                  ≤ ∑ _j : Fin 2, ‖x‖ := Finset.sum_le_sum fun j _ ↦ PiLp.norm_apply_le x j
                _ = 2 * ‖x‖ := by norm_num
          _ = 2 * (2 * ‖x‖) ^ 2 := by norm_num
          _ ≤ (4 * ‖x‖) ^ 2 := by nlinarith [sq_nonneg ‖x‖]
      exact le_of_sq_le_sq hnorm (mul_nonneg (by norm_num) (norm_nonneg x))
  have hindep_all : iIndepFun (fun k ω ↦ ω k) μ := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop), Measure.map_id']
    dsimp only [μ]; congr 1; funext k
    exact (measurePreserving_eval_infinitePi (fun _ ↦ ν) k).map_eq.symm
  have hindep : Pairwise fun i j ↦ φ i ⟂ᵢ[μ] φ j := fun i j hij ↦
    (hindep_all.indepFun hij).comp henc_meas henc_meas
  have hident : ∀ i, IdentDistrib (φ i) (φ 0) μ μ := fun i ↦ by
    refine ⟨(henc_meas.comp (measurable_pi_apply i)).aemeasurable,
      (henc_meas.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    change Measure.map (enc ∘ fun ω : Ω ↦ ω i) μ = Measure.map (enc ∘ fun ω : Ω ↦ ω 0) μ
    rw [← Measure.map_map henc_meas (measurable_pi_apply i),
      ← Measure.map_map henc_meas (measurable_pi_apply 0),
      (measurePreserving_eval_infinitePi (fun _ ↦ ν) i).map_eq,
      (measurePreserving_eval_infinitePi (fun _ ↦ ν) 0).map_eq]
  have hνBool_sing : ∀ x : Bool, νBool {x} = 1 / 2 := fun x ↦ by cases x <;> simp [νBool]
  have hν_sing : ∀ b : Fin 2 → Bool, ν.real {b} = 1 / 4 := fun b ↦ by
    have hset : ({b} : Set (Fin 2 → Bool)) = Set.univ.pi fun k ↦ ({b k} : Set Bool) := by
      ext b'; simp [funext_iff]
    rw [Measure.real, hset]
    change (Measure.pi (fun _ : Fin 2 ↦ νBool) (Set.univ.pi fun k ↦ ({b k} : Set Bool))).toReal =
      1 / 4
    rw [Measure.pi_pi]; simp_rw [hνBool_sing]; norm_num
  have hSigma_eq : ∫ ω, Matrix.vecMulVec (φ 0 ω) (φ 0 ω) ∂μ = 1 := by
    have hmap0 : μ.map (fun ω : Ω ↦ ω 0) = ν :=
      (measurePreserving_eval_infinitePi (fun _ ↦ ν) 0).map_eq
    have hm : AEStronglyMeasurable (fun b : Fin 2 → Bool ↦ Matrix.vecMulVec (enc b) (enc b)) ν :=
      AEStronglyMeasurable.of_discrete
    have hm_map : AEStronglyMeasurable (fun b : Fin 2 → Bool ↦ Matrix.vecMulVec (enc b) (enc b))
        (μ.map (fun ω : Ω ↦ ω 0)) := hmap0 ▸ hm
    have hpush : ∫ ω, Matrix.vecMulVec (φ 0 ω) (φ 0 ω) ∂μ =
        ∫ b : Fin 2 → Bool, Matrix.vecMulVec (enc b) (enc b) ∂ν := by
      have h1 := integral_map (μ := μ) (φ := fun ω : Ω ↦ ω 0)
        (f := fun b : Fin 2 → Bool ↦ Matrix.vecMulVec (enc b) (enc b))
        (measurable_pi_apply 0).aemeasurable hm_map
      simpa only [hmap0] using h1.symm
    rw [hpush, integral_fintype Integrable.of_finite]
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, hν_sing]
    let e : (Bool × Bool) ≃ (Fin 2 → Bool) :=
      { toFun := fun p j ↦ if j = 0 then p.1 else p.2
        invFun := fun b ↦ (b 0, b 1)
        left_inv := fun p ↦ by simp
        right_inv := fun b ↦ by ext k; fin_cases k <;> rfl }
    rw [← Equiv.sum_comp e]
    fin_cases i <;> fin_cases j <;> simp [e, enc, Fintype.sum_prod_type] <;> norm_num
  have hSigma : (∫ ω, Matrix.vecMulVec (φ 0 ω) (φ 0 ω) ∂μ).PosDef :=
    hSigma_eq ▸ Matrix.PosDef.one
  exact ⟨Ω, inferInstance, μ, hμ_prob, φ, hint, hindep, hident, hSigma⟩

/-- Concrete non-vacuity witness (`n = 1`, `p = 2`, `m = 3`) verifying that
`stdGaussianMatrix 1 3` is a probability measure under which `‖M.pinv‖` is integrable and
`𝔼[‖M.pinv‖²] ≤ (17 / 20) * (e² * 3 / 4)`. -/
theorem exists_stdGaussianMatrix_rate_witness :
    IsProbabilityMeasure (TauCeti.Probability.stdGaussianMatrix 1 3) ∧
      Integrable (fun M : Matrix (Fin 1) (Fin 3) ℝ ↦ ‖M.pinv‖)
        (TauCeti.Probability.stdGaussianMatrix 1 3) ∧
      (∫ M : Matrix (Fin 1) (Fin 3) ℝ, ‖M.pinv‖ ^ 2
          ∂(TauCeti.Probability.stdGaussianMatrix 1 3) ≤
        (17 / 20 : ℝ) * (Real.exp 1 ^ 2 * 3 / 4)) ∧
      (∫ M : Matrix (Fin 1) (Fin 3) ℝ, ‖M.pinv‖
          ∂(TauCeti.Probability.stdGaussianMatrix 1 3) ≤
        Real.sqrt ((17 / 20 : ℝ) * (Real.exp 1 ^ 2 * 3 / 4))) := by
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · simpa only using integrable_l2_opNorm_pinv_stdGaussianMatrix (n := 1) (p := 2) le_rfl le_rfl
  · have h := integral_sq_l2_opNorm_pinv_stdGaussianMatrix_le (n := 1) (p := 2) le_rfl le_rfl
    simpa only [Nat.cast_one, Nat.cast_ofNat] using (by norm_num at h ⊢; exact h)
  · have h := integral_l2_opNorm_pinv_stdGaussianMatrix_le (n := 1) (p := 2) le_rfl le_rfl
    simpa only [Nat.cast_one, Nat.cast_ofNat] using (by norm_num at h ⊢; exact h)

end NonVacuityWitnesses

end Papers.arxiv_2408_08294
