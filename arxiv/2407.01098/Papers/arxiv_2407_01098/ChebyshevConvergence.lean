module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassilis Kalantzis, Yuanzhe Xi, Lior
   Horesh, Yousef Saad, "Straggler-Tolerant Stationary Methods for Linear Systems",
   arXiv:2407.01098, https://arxiv.org/abs/2407.01098, DOI: https://doi.org/10.1137/24m1673346.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01098.Chebyshev

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Spectral Contraction and Expectation Convergence of Straggler Chebyshev (`arXiv:2407.01098`)

Spectral-radius contraction and asymptotic convergence in expectation for the stationary Chebyshev
semi-iterative method with straggling workers (`arXiv:2407.01098`):
1. Spectral-radius contraction $\rho(C) < 1$ of the $2 \times 2$ block Chebyshev companion matrix
   for symmetric positive-definite $A$ with spectrum in $[\alpha, \beta] \subset (0, \infty)$.
2. Global convergence of classical and expected straggler-tolerant Chebyshev block iterates to the
   stationary point $(A^{-1} v, A^{-1} v)$.
3. Concrete intended-domain joint non-vacuity witness on `Fin 2` combining a non-scalar symmetric
   positive-definite discrete Laplacian with canonical i.i.d. conditional-uniform row sampling for
   both straggler-tolerant Richardson and straggler-tolerant Chebyshev iterations.

## Main declarations

- `Papers.arxiv_2407_01098.spectralRadius_chebyshevBlockMatrix_lt_one`,
  `Papers.arxiv_2407_01098.chebyshevBlockMatrix_fixedPoint`,
  `Papers.arxiv_2407_01098.tendsto_classicalChebyshevBlockIter`,
  `Papers.arxiv_2407_01098.tendsto_integral_stragglerChebyshevBlockIter`,
  `Papers.arxiv_2407_01098.tendsto_integral_stragglerChebyshevBlockIter_of_identDistrib`,
  `Papers.arxiv_2407_01098.posDef_stragglerChebyshevBlockIter_unbiased_and_tendsto`,
  `Papers.arxiv_2407_01098.joint_straggler_stationary_witness_fin_two`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2407.01098`) Section 4
(`\label{sec:cheby}`, lines 761–811).

## Formalization Notes

None in the spectral contraction and convergence results covered by this module.
-/

public section

namespace Papers.arxiv_2407_01098

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator BigOperators

section AsymptoticConvergence

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι] [DecidableEq ι]

private lemma norm_lt_one_of_sq_sub_mul_add_eq_zero {b η : ℝ} (hη_lt : η < 1)
    (hb : |b| < 1 + η) {z : ℂ} (hz : z ^ 2 - (b : ℂ) * z + (η : ℂ) = 0) : ‖z‖ < 1 := by
  obtain ⟨hb_lo, hb_hi⟩ := abs_lt.mp hb; set w : ℂ := 2 * z - (b : ℂ)
  have hw_sq : w * w = ((b ^ 2 - 4 * η : ℝ) : ℂ) := by
    dsimp only [w]
    calc (2 * z - (b : ℂ)) * (2 * z - (b : ℂ))
        = 4 * (z ^ 2 - (b : ℂ) * z + (η : ℂ)) + ((b : ℂ) ^ 2 - 4 * (η : ℂ)) := by ring
      _ = ((b ^ 2 - 4 * η : ℝ) : ℂ) := by rw [hz]; push_cast; ring
  have hw_im : w.re * w.im + w.im * w.re = 0 := by
    simpa only [Complex.mul_im, Complex.ofReal_im] using congr_arg Complex.im hw_sq
  have hw_re : w.re * w.re - w.im * w.im = b ^ 2 - 4 * η := by
    simpa only [Complex.mul_re, Complex.ofReal_re] using congr_arg Complex.re hw_sq
  have hw_parts : w.re = 2 * z.re - b ∧ w.im = 2 * z.im := by dsimp only [w]; simp
  by_cases him0 : z.im = 0
  · have hre_quad : z.re ^ 2 - b * z.re + η = 0 := by
      have h0 := congr_arg Complex.re hz
      simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, him0, mul_zero, sub_zero, Complex.zero_re] at h0
      linarith
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him0])
    have hnorm : ‖z‖ = |z.re| := by nth_rw 1 [hz_eq]; rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, abs_lt]
    exact ⟨by by_contra hle; nlinarith [(z.re + 1) * (z.re + η)],
      by by_contra hge; nlinarith [(z.re - 1) * (z.re - η)]⟩
  · have hw_im_ne : w.im ≠ 0 := by rw [hw_parts.2]; positivity
    have hw_re0 : w.re = 0 := by
      rcases mul_eq_zero.mp (by linear_combination hw_im : (2 * w.re) * w.im = 0) with h2 | h0
      · linarith
      · exact (hw_im_ne h0).elim
    have hz_norm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h4 : 4 * ‖z‖ ^ 2 = 4 * η := by
      rw [hz_norm_sq]; rw [hw_re0, hw_parts.2] at hw_re; rw [hw_parts.1] at hw_re0
      linear_combination (2 * z.re + b) * hw_re0 - hw_re
    nlinarith [norm_nonneg z]

private lemma abs_one_add_chebyshevEta_sub_nu_mul_lt {α β r : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hr : r ∈ Set.Icc α β) :
    |1 + chebyshevEta α β - chebyshevNu α β * r| < 1 + chebyshevEta α β := by
  set ρ := chebyshevRho α β; have hρ := chebyshevRho_mem_Ioo hα hαβ
  have hν_pos := chebyshevNu_pos hα hαβ
  have hprod_pos : 0 < chebyshevNu α β * r := mul_pos hν_pos (lt_of_lt_of_le hα hr.1)
  have hsum_ne : α + β ≠ 0 := by linarith
  have hprod_le : chebyshevNu α β * r ≤ 4 * ρ * β / (α + β) := by
    calc chebyshevNu α β * r ≤ chebyshevNu α β * β := mul_le_mul_of_nonneg_left hr.2 hν_pos.le
      _ = 4 * ρ * β / (α + β) := by rw [chebyshevNu_def, chebyshevDelta_def]; field_simp; ring
  have h4ρ : 4 * ρ * β / (α + β) < 4 * ρ := by rw [div_lt_iff₀ (by linarith)]; nlinarith [hρ.1]
  have hquad : 4 * ρ < 2 * (1 + chebyshevEta α β) := by
    rw [chebyshevEta_def]
    have hsq : 0 < (1 - ρ) ^ 2 := sq_pos_of_ne_zero (by linarith [hρ.2])
    nlinarith
  rw [abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma exists_real_mem_spectrum_of_map_ofReal_mulVec {A : Matrix ι ι ℝ}
    (hSymm : A.IsHermitian) {y : ι → ℂ} (hy : y ≠ 0) {ξ : ℂ}
    (heig : (A.map Complex.ofReal) *ᵥ y = ξ • y) :
    ξ.im = 0 ∧ ξ.re ∈ spectrum ℝ A := by
  let AC : Matrix ι ι ℂ := A.map Complex.ofReal
  have hAC : AC.IsHermitian := by
    ext i j; have hij : A j i = A i j := by simpa using congr_fun (congr_fun hSymm i) j
    simp [AC, hij]
  have hquad_symm : star (star y ⬝ᵥ (AC *ᵥ y)) = star y ⬝ᵥ (AC *ᵥ y) :=
    hAC.star_dotProduct_mulVec_comm y y
  rw [heig, dotProduct_smul, smul_eq_mul] at hquad_symm
  have hyy_eq : star y ⬝ᵥ y = ((∑ i : ι, ‖y i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      Complex.ofReal_sum, Complex.ofReal_pow]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
  have hnorm_pos : 0 < ∑ i : ι, ‖y i‖ ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg ‖y i‖)
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩
  rw [hyy_eq] at hquad_symm
  have him0 : ξ.im = 0 := by
    have him := congr_arg Complex.im hquad_symm
    simp only [Complex.star_def, Complex.conj_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero] at him
    nlinarith
  have hξ_eq : ξ = (ξ.re : ℂ) := Complex.ext rfl (by simp [him0])
  rw [hξ_eq] at heig
  let u₁ : ι → ℝ := fun j ↦ (y j).re; let u₂ : ι → ℝ := fun j ↦ (y j).im
  have hu₁ : A *ᵥ u₁ = ξ.re • u₁ := by
    ext i; simpa [AC, u₁, Matrix.mulVec, dotProduct] using congr_arg Complex.re (congr_fun heig i)
  have hu₂ : A *ᵥ u₂ = ξ.re • u₂ := by
    ext i; simpa [AC, u₂, Matrix.mulVec, dotProduct] using congr_arg Complex.im (congr_fun heig i)
  have hu_or : u₁ ≠ 0 ∨ u₂ ≠ 0 := by
    by_contra hboth; push Not at hboth; apply hy; ext j
    exact Complex.ext (congr_fun hboth.1 j) (congr_fun hboth.2 j)
  refine ⟨him0, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ?_⟩
  rcases hu_or with h1 | h2
  · exact ⟨u₁, h1, hu₁⟩
  · exact ⟨u₂, h2, hu₂⟩

/-- For symmetric positive-definite `A` with `spectrum ℝ A ⊆ Set.Icc α β` and $0 < \alpha < \beta$,
the complex spectral radius of `chebyshevBlockMatrix A (chebyshevEta α β) (chebyshevNu α β)` is
strictly less than `1`. -/
theorem spectralRadius_chebyshevBlockMatrix_lt_one {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hspec : spectrum ℝ A ⊆ Set.Icc α β) :
    spectralRadius ℂ
      ((chebyshevBlockMatrix A (chebyshevEta α β) (chebyshevNu α β)).map Complex.ofReal) < 1 := by
  set η := chebyshevEta α β; set ν := chebyshevNu α β
  set C := (chebyshevBlockMatrix A η ν).map Complex.ofReal
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · have : IsEmpty (ι ⊕ ι) := inferInstance
    simp [spectrum.SpectralRadius.of_subsingleton]
  · obtain ⟨i₀⟩ := hNonempty
    have : Nonempty (ι ⊕ ι) := ⟨Sum.inl i₀⟩
    have hdeg : C.charpoly.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic C).ne_zero,
        Matrix.charpoly_natDegree_eq_dim]
      exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    obtain ⟨z₁, hz₁⟩ := IsAlgClosed.exists_root C.charpoly hdeg
    obtain ⟨z, hz_mem, hz_eq⟩ := spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty
      ⟨z₁, Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hz₁⟩
    rw [← hz_eq]; suffices hnorm : ‖z‖ < 1 by exact_mod_cast hnorm
    obtain ⟨w, hw_ne, hCw⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hz_mem
    let x : ι → ℂ := w ∘ Sum.inl; let y : ι → ℂ := w ∘ Sum.inr
    have hw_elim : w = Sum.elim x y := (Sum.elim_comp_inl_inr w).symm
    have hC_blocks : C = Matrix.fromBlocks
        (((1 + η : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - (ν : ℂ) • A.map Complex.ofReal)
        (((-η : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) 1 0 := by
      ext r s; rcases r with i | i <;> rcases s with j | j <;>
        by_cases hij : i = j <;> simp [C, chebyshevBlockMatrix_def, hij]
    rw [hw_elim, hC_blocks, Matrix.fromBlocks_mulVec] at hCw
    have hbot : x = z • y := by ext i; simpa using congr_fun hCw (Sum.inr i)
    have hy_ne : y ≠ 0 := fun hy0 ↦ hw_ne (by
      rw [hw_elim, hbot, hy0, smul_zero]; ext r; cases r <;> rfl)
    by_cases hz0 : z = 0
    · simp [hz0]
    · have hν_ne : (ν : ℂ) * z ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (chebyshevNu_pos hα hαβ).ne') hz0
      set ξ : ℂ := (((1 + η : ℝ) : ℂ) * z - z ^ 2 - (η : ℂ)) / ((ν : ℂ) * z)
      have heig : (A.map Complex.ofReal) *ᵥ y = ξ • y := by
        ext i; have hi := congr_fun hCw (Sum.inl i)
        simp only [Sum.elim_inl, Pi.add_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec, hbot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
        have hi' : (((1 + η : ℝ) : ℂ) * (z * y i) -
            (ν : ℂ) * (A.map Complex.ofReal *ᵥ (z • y)) i) +
            ((-η : ℝ) : ℂ) * y i = z * (z * y i) := hi
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hi'
        dsimp only [ξ, Pi.smul_apply, smul_eq_mul]; rw [div_mul_eq_mul_div, eq_div_iff hν_ne]
        push_cast at hi' ⊢; linear_combination -hi'
      obtain ⟨hξ_im, hξ_mem⟩ :=
        exists_real_mem_spectrum_of_map_ofReal_mulVec hA.isHermitian hy_ne heig
      have hξ_eq : ξ = (ξ.re : ℂ) := Complex.ext rfl (by simp [hξ_im])
      have hquad : z ^ 2 - ((1 + η - ν * ξ.re : ℝ) : ℂ) * z + (η : ℂ) = 0 := by
        have hmul : ξ * ((ν : ℂ) * z) = ((1 + η : ℝ) : ℂ) * z - z ^ 2 - (η : ℂ) :=
          div_mul_cancel₀ _ hν_ne
        rw [hξ_eq] at hmul; push_cast at hmul ⊢; linear_combination hmul
      exact norm_lt_one_of_sq_sub_mul_add_eq_zero (chebyshevEta_lt_one hα hαβ)
        (abs_one_add_chebyshevEta_sub_nu_mul_lt hα hαβ (hspec hξ_mem)) hquad

/-- For nonsingular `A`, `Sum.elim (A⁻¹ *ᵥ v) (A⁻¹ *ᵥ v)` is a fixed point of the block Chebyshev
affine step. -/
theorem chebyshevBlockMatrix_fixedPoint {A : Matrix ι ι ℝ} (hA : IsUnit A)
    (η ν : ℝ) (v : ι → ℝ) :
    chebyshevBlockMatrix A η ν *ᵥ Sum.elim (A⁻¹ *ᵥ v) (A⁻¹ *ᵥ v) + chebyshevBlockRhs ν v =
      Sum.elim (A⁻¹ *ᵥ v) (A⁻¹ *ᵥ v) := by
  have hAz : A *ᵥ (A⁻¹ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA),
      Matrix.one_mulVec]
  rw [chebyshevBlockMatrix_def, chebyshevBlockRhs_def, Matrix.fromBlocks_mulVec]
  ext r; rcases r with i | i
  · simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, hAz, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp

/-- Classical Chebyshev block iterates converge to `Sum.elim (A⁻¹ *ᵥ v) (A⁻¹ *ᵥ v)` for any initial
state `d₀` when `A.PosDef` and `spectrum ℝ A ⊆ Set.Icc α β`. -/
theorem tendsto_classicalChebyshevBlockIter {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hspec : spectrum ℝ A ⊆ Set.Icc α β)
    (v : ι → ℝ) (d₀ : ι ⊕ ι → ℝ) :
    Tendsto (classicalChebyshevBlockIter A (chebyshevEta α β) (chebyshevNu α β) v d₀)
      atTop (𝓝 (Sum.elim (A⁻¹ *ᵥ v) (A⁻¹ *ᵥ v))) := by
  set η := chebyshevEta α β; set ν := chebyshevNu α β
  set C := chebyshevBlockMatrix A η ν; set b := chebyshevBlockRhs ν v
  set d_star : ι ⊕ ι → ℝ := Sum.elim (A⁻¹ *ᵥ v) (A⁻¹ *ᵥ v)
  have hrho := spectralRadius_chebyshevBlockMatrix_lt_one hA hα hαβ hspec
  have hpow := (tendsto_pow_atTop_nhds_zero_iff_spectralRadius_map_lt_one C).mpr hrho
  have hgeom := tendsto_geom_sum_of_spectralRadius_map_lt_one hrho
  have hUnit := isUnit_one_sub_of_spectralRadius_map_lt_one hrho
  have hfix : (1 - C) *ᵥ d_star = b := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add']
    exact (chebyshevBlockMatrix_fixedPoint hA.isUnit η ν v).symm
  have hinv_b : (1 - C)⁻¹ *ᵥ b = d_star := by
    rw [← hfix, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((1 - C).isUnit_iff_isUnit_det.mp hUnit), Matrix.one_mulVec]
  have h1 : Tendsto (fun m : ℕ ↦ (C ^ m) *ᵥ d₀) atTop (𝓝 0) := by
    simpa only [Function.comp_def, matrixMulVecCLM_apply, Matrix.zero_mulVec] using
      ((matrixMulVecCLM d₀).continuous.tendsto 0).comp hpow
  have h2 : Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.range m, C ^ k) *ᵥ b) atTop (𝓝 d_star) := by
    simpa only [Function.comp_def, matrixMulVecCLM_apply, hinv_b] using
      ((matrixMulVecCLM b).continuous.tendsto (1 - C)⁻¹).comp hgeom
  have hsum := h1.add h2; rw [zero_add] at hsum
  exact hsum.congr fun m ↦ (classicalChebyshevBlockIter_eq_pow_add_sum A η ν v d₀ m).symm

/-- Expected straggler-tolerant Chebyshev block iterates converge to
`Sum.elim (A⁻¹ *ᵥ v) (A⁻¹ *ᵥ v)` when `A.PosDef`, `spectrum ℝ A ⊆ Set.Icc α β`, and
$\widehat{\nu} = \frac{N}{\mathbb{E}[T_0]} \nu$. -/
theorem tendsto_integral_stragglerChebyshevBlockIter [IsProbabilityMeasure μ]
    {T : ℕ → Ω → ℕ} {S : ℕ → Ω → Finset ι}
    (hModel : ∀ i, IsCondUniformSubset μ (T i) (S i)) (hIndep : iIndepFun S μ)
    (hMeanT : ∀ i, ∫ ω₀, (T i ω₀ : ℝ) ∂μ = ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ)
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hspec : spectrum ℝ A ⊆ Set.Icc α β) (v : ι → ℝ) (f : ι ⊕ ι → ℝ) :
    let ν := chebyshevNu α β
    let ν_hat := ((Fintype.card ι : ℝ) / ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) * ν
    Tendsto (fun m : ℕ ↦ ∫ ω₀, stragglerChebyshevBlockIter A (chebyshevEta α β) ν_hat ν v
      (fun i ↦ S i ω₀) f m ∂μ) atTop (𝓝 (Sum.elim (A⁻¹ *ᵥ v) (A⁻¹ *ᵥ v))) := by
  intro ν ν_hat
  exact (tendsto_classicalChebyshevBlockIter hA hα hαβ hspec v f).congr fun m ↦
    (integral_stragglerChebyshevBlockIter_eq hModel hIndep hMeanT A
      (chebyshevEta α β) ν v f m).symm

/-- Identically distributed cardinality specialization of
`tendsto_integral_stragglerChebyshevBlockIter`. -/
theorem tendsto_integral_stragglerChebyshevBlockIter_of_identDistrib [IsProbabilityMeasure μ]
    {T : ℕ → Ω → ℕ} {S : ℕ → Ω → Finset ι}
    (hModel : ∀ i, IsCondUniformSubset μ (T i) (S i)) (hIndep : iIndepFun S μ)
    (hIdent : ∀ i, IdentDistrib (T i) (T 0) μ μ)
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hspec : spectrum ℝ A ⊆ Set.Icc α β) (v : ι → ℝ) (f : ι ⊕ ι → ℝ) :
    let ν := chebyshevNu α β
    let ν_hat := ((Fintype.card ι : ℝ) / ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) * ν
    Tendsto (fun m : ℕ ↦ ∫ ω₀, stragglerChebyshevBlockIter A (chebyshevEta α β) ν_hat ν v
      (fun i ↦ S i ω₀) f m ∂μ) atTop (𝓝 (Sum.elim (A⁻¹ *ᵥ v) (A⁻¹ *ᵥ v))) := by
  refine tendsto_integral_stragglerChebyshevBlockIter hModel hIndep (fun i ↦ ?_)
    hA hα hαβ hspec v f
  simpa only [Function.comp_apply] using
    ((hIdent i).comp (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ)))).integral_eq

/-- Combined unbiasedness and asymptotic expectation-convergence theorem for symmetric
positive-definite Chebyshev semi-iteration with straggling workers. -/
theorem posDef_stragglerChebyshevBlockIter_unbiased_and_tendsto [IsProbabilityMeasure μ]
    {T : ℕ → Ω → ℕ} {S : ℕ → Ω → Finset ι}
    (hModel : ∀ i, IsCondUniformSubset μ (T i) (S i)) (hIndep : iIndepFun S μ)
    (hMeanT : ∀ i, ∫ ω₀, (T i ω₀ : ℝ) ∂μ = ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ)
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hspec : spectrum ℝ A ⊆ Set.Icc α β) (v : ι → ℝ) (f : ι ⊕ ι → ℝ) :
    let η := chebyshevEta α β; let ν := chebyshevNu α β
    let ν_hat := ((Fintype.card ι : ℝ) / ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) * ν
    (∀ m : ℕ, ∫ ω₀, stragglerChebyshevBlockIter A η ν_hat ν v (fun i ↦ S i ω₀) f m ∂μ =
        classicalChebyshevBlockIter A η ν v f m) ∧
      Tendsto (fun m : ℕ ↦ ∫ ω₀, stragglerChebyshevBlockIter A η ν_hat ν v
        (fun i ↦ S i ω₀) f m ∂μ) atTop (𝓝 (Sum.elim (A⁻¹ *ᵥ v) (A⁻¹ *ᵥ v))) ∧
      A *ᵥ (A⁻¹ *ᵥ v) = v := by
  refine ⟨fun m ↦ integral_stragglerChebyshevBlockIter_eq hModel hIndep hMeanT A _ _ v f m,
    tendsto_integral_stragglerChebyshevBlockIter hModel hIndep hMeanT hA hα hαβ hspec v f, ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA.isUnit),
    Matrix.one_mulVec]

end AsymptoticConvergence

section JointNonVacuity

private noncomputable def twoPointCardPMF : PMF ℕ :=
  PMF.ofFinset (fun t : ℕ ↦ if t = 1 ∨ t = 2 then (2 : ℝ≥0∞)⁻¹ else 0) ({1, 2} : Finset ℕ)
    (by
      rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
      simp only [true_or, or_true, ↓reduceIte]; exact ENNReal.inv_two_add_inv_two)
    (by intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha; simp [ha])

private lemma twoPointCardPMF_support :
    ∀ t ∈ twoPointCardPMF.support, 1 ≤ t ∧ t ≤ Fintype.card (Fin 2) := by
  intro t ht; rw [PMF.mem_support_iff, twoPointCardPMF, PMF.ofFinset_apply] at ht
  split_ifs at ht with h
  · rcases h with rfl | rfl <;> simp
  · exact (ht rfl).elim

private lemma integral_twoPointCardPMF :
    ∫ t : ℕ, (t : ℝ) ∂twoPointCardPMF.toMeasure = 3 / 2 := by
  have hae : (fun t : ℕ ↦ (t : ℝ)) =ᵐ[twoPointCardPMF.toMeasure]
      fun t : ℕ ↦ ({1} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) t +
        ({2} : Set ℕ).indicator (fun _ ↦ (2 : ℝ)) t := by
    rw [EventuallyEq, ae_iff, PMF.toMeasure_apply_eq_tsum, tsum_eq_zero_iff]
    intro t; rw [Set.indicator_apply]; split_ifs with hne
    · simp only [Set.mem_ofPred_eq] at hne
      by_cases ht : t = 1 ∨ t = 2
      · rcases ht with rfl | rfl <;> norm_num at hne
      · simp [twoPointCardPMF, ht]
    · rfl
  rw [integral_congr_ae hae,
    integral_add ((integrable_const (1 : ℝ)).indicator (MeasurableSet.singleton 1))
      ((integrable_const (2 : ℝ)).indicator (MeasurableSet.singleton 2)),
    integral_indicator (MeasurableSet.singleton 1),
    integral_indicator (MeasurableSet.singleton 2), setIntegral_const, setIntegral_const,
    Measure.real_def, Measure.real_def,
    PMF.toMeasure_apply_singleton _ 1 (MeasurableSet.singleton 1),
    PMF.toMeasure_apply_singleton _ 2 (MeasurableSet.singleton 2)]
  simp only [twoPointCardPMF, PMF.ofFinset_apply, true_or, or_true, ↓reduceIte,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]; norm_num

private lemma laplacianFinTwo_posDef_and_spectrum :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), -1], ![-1, 2]]
    A.PosDef ∧ (¬ ∃ c : ℝ, A = c • 1) ∧ spectrum ℝ A ⊆ Set.Icc 1 3 := by
  dsimp only; set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), -1], ![-1, 2]]
  have hHerm : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  refine ⟨Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_,
    fun ⟨c, hc⟩ ↦ by have h01 := congr_fun (congr_fun hc 0) 1; simp [A] at h01, fun r hr ↦ ?_⟩
  · have hnz : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h; exact hx (by ext i; fin_cases i <;> simp [h.1, h.2])
    have hsq_pos : 0 < (x 0) ^ 2 + (x 1) ^ 2 := by
      rcases hnz with h0 | h1
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
    have hval : star x ⬝ᵥ (A *ᵥ x) = (x 0 - x 1) ^ 2 + ((x 0) ^ 2 + (x 1) ^ 2) := by
      simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply, star_trivial,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hval]; nlinarith [sq_nonneg (x 0 - x 1)]
  · obtain ⟨u, hu_ne, hAu⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hr
    have h0 : 2 * u 0 - u 1 = r * u 0 := by
      have h := congr_fun hAu 0; simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
      linarith
    have h1 : -u 0 + 2 * u 1 = r * u 1 := by
      have h := congr_fun hAu 1; simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
      linarith
    by_cases hsum : u 0 + u 1 = 0
    · have hdiff : u 0 - u 1 ≠ 0 := fun hd ↦ hu_ne (by
        have hz0 : u 0 = 0 := by linarith
        have hz1 : u 1 = 0 := by linarith
        ext i; fin_cases i <;> simp [hz0, hz1])
      rcases mul_eq_zero.mp (by linarith : (r - 3) * (u 0 - u 1) = 0) with hr_eq | hd_eq
      · exact ⟨by linarith, by linarith⟩
      · exact (hdiff hd_eq).elim
    · rcases mul_eq_zero.mp (by linarith : (r - 1) * (u 0 + u 1) = 0) with hr_eq | hs_eq
      · exact ⟨by linarith, by linarith⟩
      · exact (hsum hs_eq).elim

/-- Concrete intended-domain joint non-vacuity witness on `Fin 2`: a non-scalar symmetric
positive-definite discrete Laplacian `A` with `spectrum ℝ A ⊆ Set.Icc 1 3` and a canonical i.i.d.
probability space `(P, T_i, S_i)` with $\mathbb{E}[T_i] = 3 / 2 < 2$ jointly satisfying all
hypotheses and expectation-convergence conclusions of both straggler-tolerant Richardson
($\omega = 1 / 2$) and straggler-tolerant Chebyshev ($\alpha = 1, \beta = 3$) iterations. -/
theorem joint_straggler_stationary_witness_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ)
      (P : Measure (ℕ → ℕ × Finset (Fin 2))) (_ : IsProbabilityMeasure P)
      (T_i : ℕ → (ℕ → ℕ × Finset (Fin 2)) → ℕ)
      (S_i : ℕ → (ℕ → ℕ × Finset (Fin 2)) → Finset (Fin 2)),
      (∀ i, IsCondUniformSubset P (T_i i) (S_i i)) ∧ iIndepFun S_i P ∧
      ∫ ω, (T_i 0 ω : ℝ) ∂P = 3 / 2 ∧ (A.PosDef ∧ ¬ ∃ c : ℝ, A = c • 1) ∧
      (∀ v z₀ : Fin 2 → ℝ,
        Tendsto (fun m : ℕ ↦ ∫ ω₀, stragglerRichardsonIter A
          (((Fintype.card (Fin 2) : ℝ) / ∫ ω', (T_i 0 ω' : ℝ) ∂P) * (1 / 2))
          (1 / 2) v (fun i ↦ S_i i ω₀) z₀ m ∂P) atTop (𝓝 (A⁻¹ *ᵥ v))) ∧
      (∀ (v : Fin 2 → ℝ) (f : Fin 2 ⊕ Fin 2 → ℝ),
        Tendsto (fun m : ℕ ↦ ∫ ω₀, stragglerChebyshevBlockIter A (chebyshevEta 1 3)
          (((Fintype.card (Fin 2) : ℝ) / ∫ ω', (T_i 0 ω' : ℝ) ∂P) * chebyshevNu 1 3)
          (chebyshevNu 1 3) v (fun i ↦ S_i i ω₀) f m ∂P)
          atTop (𝓝 (Sum.elim (A⁻¹ *ᵥ v) (A⁻¹ *ᵥ v)))) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), -1], ![-1, 2]]
  let baseμ : Measure (ℕ × Finset (Fin 2)) :=
    (uniformSubsetPairPMF twoPointCardPMF twoPointCardPMF_support).toMeasure
  let P : Measure (ℕ → ℕ × Finset (Fin 2)) := Measure.infinitePi fun _ : ℕ ↦ baseμ
  let T_i : ℕ → (ℕ → ℕ × Finset (Fin 2)) → ℕ := fun i ω ↦ (ω i).1
  let S_i : ℕ → (ℕ → ℕ × Finset (Fin 2)) → Finset (Fin 2) := fun i ω ↦ (ω i).2
  obtain ⟨hA_pos, hA_nonscalar, hA_spec⟩ := laplacianFinTwo_posDef_and_spectrum
  have hBaseModel :=
    isCondUniformSubset_uniformSubsetPairPMF twoPointCardPMF twoPointCardPMF_support
  have hModel : ∀ i, IsCondUniformSubset P (T_i i) (S_i i) := fun i ↦
    isCondUniformSubset_infinitePi_eval baseμ hBaseModel i
  have hIndep : iIndepFun S_i P :=
    (iIndepFun_infinitePi_eval baseμ).comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)
  have hMean_i : ∀ i, ∫ ω, (T_i i ω : ℝ) ∂P = 3 / 2 := fun i ↦ by
    have hid : IdentDistrib (T_i i) Prod.fst P baseμ :=
      (identDistrib_infinitePi_eval baseμ i).comp measurable_fst
    have hint_eq : ∫ ω, (T_i i ω : ℝ) ∂P = ∫ x, (x.1 : ℝ) ∂baseμ := by
      simpa only [Function.comp_apply] using
        (hid.comp (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ)))).integral_eq
    rw [hint_eq, integral_fst_uniformSubsetPairPMF twoPointCardPMF twoPointCardPMF_support,
      integral_twoPointCardPMF]
  have hMeanT : ∀ i, ∫ ω, (T_i i ω : ℝ) ∂P = ∫ ω, (T_i 0 ω : ℝ) ∂P := fun i ↦ by
    rw [hMean_i i, hMean_i 0]
  refine ⟨A, P, inferInstance, T_i, S_i, hModel, hIndep, hMean_i 0, ⟨hA_pos, hA_nonscalar⟩,
    ?_, fun v f ↦ tendsto_integral_stragglerChebyshevBlockIter hModel hIndep hMeanT hA_pos
      zero_lt_one (by norm_num) hA_spec v f⟩
  intro v z₀
  set ω_hat : ℝ := ((Fintype.card (Fin 2) : ℝ) / ∫ ω', (T_i 0 ω' : ℝ) ∂P) * (1 / 2)
  set G : Matrix (Fin 2) (Fin 2) ℝ := 1 - (1 / 2 : ℝ) • A
  let M : ℕ → (ℕ → ℕ × Finset (Fin 2)) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun i ω₀ ↦ 1 - ω_hat • (rowSelectionMatrix (R := ℝ) (S_i i ω₀) * A)
  have hMeasM : ∀ i, Measurable (M i) := fun i ↦
    (Measurable.of_discrete
      (f := fun U : Finset (Fin 2) ↦ 1 - ω_hat • (rowSelectionMatrix (R := ℝ) U * A))).comp
      (hModel i).measurable_S
  have hIndepM : iIndepFun M P :=
    hIndep.comp (fun _ U ↦ 1 - ω_hat • (rowSelectionMatrix (R := ℝ) U * A))
      (fun _ ↦ Measurable.of_discrete)
  have hIntM : ∀ i, Integrable (M i) P := fun i ↦
    (hModel i).integrable_one_sub_smul_rowSelectionMatrix_mul A ω_hat
  have hMeanM : ∀ i, ∫ ω₀, M i ω₀ ∂P = G := fun i ↦ by
    dsimp only [M, ω_hat, G]; rw [← hMeanT i]
    exact (hModel i).integral_one_sub_smul_rowSelectionMatrix_mul_eq A (1 / 2)
  have hexp : ∀ m : ℕ,
      ∫ ω₀, stragglerRichardsonIter A ω_hat (1 / 2) v (fun i ↦ S_i i ω₀) z₀ m ∂P =
        (G ^ m) *ᵥ z₀ + (∑ k ∈ Finset.range m, G ^ k) *ᵥ ((1 / 2 : ℝ) • v) := fun m ↦ by
    have hint_lead := integrable_matrixRevProd_of_iIndepFun hIndepM hMeasM hIntM 0 m
    have hint_term : ∀ k ∈ Finset.range m,
        Integrable (fun ω₀ ↦ revProd (fun i ↦ M i ω₀) (m - k) k) P := fun k _ ↦
      integrable_matrixRevProd_of_iIndepFun hIndepM hMeasM hIntM (m - k) k
    have hint_sum := integrable_finsetSum _ hint_term
    have hint1 : Integrable (fun ω₀ ↦ revProd (fun i ↦ M i ω₀) 0 m *ᵥ z₀) P := by
      simpa only [matrixMulVecCLM_apply] using (matrixMulVecCLM z₀).integrable_comp hint_lead
    have hint2 : Integrable (fun ω₀ ↦
        (∑ k ∈ Finset.range m, revProd (fun i ↦ M i ω₀) (m - k) k) *ᵥ ((1 / 2 : ℝ) • v)) P := by
      simpa only [matrixMulVecCLM_apply] using
        (matrixMulVecCLM ((1 / 2 : ℝ) • v)).integrable_comp hint_sum
    simp_rw [stragglerRichardsonIter_def, affineMatrixIter_eq_revProd_add_sum]
    rw [integral_add hint1 hint2, ← integral_matrix_mulVec hint_lead z₀,
      ← integral_matrix_mulVec hint_sum ((1 / 2 : ℝ) • v),
      integral_matrixRevProd_const_of_iIndepFun hIndepM hMeasM hIntM hMeanM 0 m,
      integral_finsetSum _ hint_term]
    congr 2; exact Finset.sum_congr rfl fun k _ ↦
      integral_matrixRevProd_const_of_iIndepFun hIndepM hMeasM hIntM hMeanM (m - k) k
  simp_rw [hexp]
  have hnormG : ‖G‖ < 1 :=
    (hA_pos.l2_opNorm_one_sub_smul_lt_one zero_lt_one (by norm_num) hA_spec (ω := (1 / 2 : ℝ))
      ⟨by norm_num, by norm_num⟩).2.2
  have hpowG := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnormG
  have hrhoG := (tendsto_pow_atTop_nhds_zero_iff_spectralRadius_map_lt_one G).mp hpowG
  have hUnitG := isUnit_one_sub_of_spectralRadius_map_lt_one hrhoG
  have hinvG : (1 - G)⁻¹ *ᵥ ((1 / 2 : ℝ) • v) = A⁻¹ *ᵥ v := by
    have h1G : (1 - G) *ᵥ (A⁻¹ *ᵥ v) = (1 / 2 : ℝ) • v := by
      dsimp only [G]; rw [sub_sub_cancel, Matrix.smul_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA_pos.isUnit), Matrix.one_mulVec]
    rw [← h1G, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((1 - G).isUnit_iff_isUnit_det.mp hUnitG), Matrix.one_mulVec]
  have h1 : Tendsto (fun m : ℕ ↦ (G ^ m) *ᵥ z₀) atTop (𝓝 0) := by
    simpa only [Function.comp_def, matrixMulVecCLM_apply, Matrix.zero_mulVec] using
      ((matrixMulVecCLM z₀).continuous.tendsto 0).comp hpowG
  have h2 : Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.range m, G ^ k) *ᵥ ((1 / 2 : ℝ) • v))
      atTop (𝓝 (A⁻¹ *ᵥ v)) := by
    simpa only [Function.comp_def, matrixMulVecCLM_apply, hinvG] using
      ((matrixMulVecCLM ((1 / 2 : ℝ) • v)).continuous.tendsto (1 - G)⁻¹).comp
        (tendsto_geom_sum_of_spectralRadius_map_lt_one hrhoG)
  simpa using h1.add h2

end JointNonVacuity

end Papers.arxiv_2407_01098
