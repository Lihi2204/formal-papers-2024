module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. G. Amosov, A. S. Mokeev, A. N. Pechen,
   "On the construction of a quantum channel corresponding to non-commutative graph for a qubit
   interacting with quantum oscillator", arXiv:2403.06733 (v1),
   https://arxiv.org/abs/2403.06733v1, DOI: https://doi.org/10.1134/S1995080221100036. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BandLimited
public import Papers.arxiv_2403_06733.GazeauKlauderMeasures

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gazeau–Klauder Coherent States, Spectral Gap, and Phase Measures

This module formalizes the Gazeau–Klauder coherent state families `|J, x, y⟩ ∈ H₁` and
`|S, x, y⟩ ∈ H₂`, their temporal stability and spectral action identities, and both the
band-limited Fejér/sinc Borel probability measure `μ(dy)` and the classical Cesàro ergodic mean
for Section 3 of G. G. Amosov, A. S. Mokeev, and A. N. Pechen,
*"On the construction of a quantum channel corresponding to non-commutative graph for a qubit
interacting with quantum oscillator"* (`arXiv:2403.06733v1`).

## Main declarations

- `Papers.arxiv_2403_06733.JCParams.gkState1`, `Papers.arxiv_2403_06733.JCParams.gkState2`:
  unit-norm Gazeau–Klauder coherent states `|J, x, y⟩ ∈ H₁` and `|S, x, y⟩ ∈ H₂`, proving joint
  continuity on `ℝ × ℝ`, temporal stability `U_t |J, x, y⟩ = |J, x, y + t⟩`,
  `U_t |S, x, y⟩ = |S, x, y + t⟩`, and Gazeau–Klauder spectral action identities on both branches.
- `Papers.arxiv_2403_06733.JCParams.spectralGap`, `Papers.arxiv_2403_06733.fejerMeasure`,
  `Papers.arxiv_2403_06733.JCParams.jcPhaseMeasure`,
  `Papers.arxiv_2403_06733.tendsto_cesaro_exp_mul`: uniform spectral gap lower bound,
  band-limited Fejér/sinc Borel probability measure `μ(dy)` killing off-diagonal frequencies, and
  the classical Cesàro ergodic mean `lim_{T → ∞} (2T)⁻¹ ∫_{-T}^T e^{i u y} dy`.

## Source correspondence

Corresponds to Section 3 (`main.tex` lines 194–215) of `main.tex`
(`arXiv:2403.06733v1`).

## Formalization Notes

None in this module (uses the eigenstate family from `JaynesCummingsSpectrum.lean`).
-/

@[expose] public section

noncomputable section

open ComplexConjugate Filter MeasureTheory ProbabilityTheory Real Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2403_06733

namespace JCParams

section CoherentStates

/-- `k`-th unnormalized term of the upper Gazeau–Klauder coherent state `|J, x, y⟩`:
`(x_+^{k/2} / √c_k^{(1)}) e^{-i J_k y} |k + 1, +⟩`. -/
def gkTerm1 (p : JCParams) (x y : ℝ) (k : ℕ) : JCHilbertSpace :=
  ((((Real.sqrt (max x 0)) ^ k / Real.sqrt (p.gkWeight1 k) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * ((p.energyPlus (k + 1) : ℝ) : ℂ) * y)) • p.dressedPlus (k + 1)

/-- Definitional unfolding of `JCParams.gkTerm1`. -/
theorem gkTerm1_def (p : JCParams) (x y : ℝ) (k : ℕ) :
    p.gkTerm1 x y k =
      ((((Real.sqrt (max x 0)) ^ k / Real.sqrt (p.gkWeight1 k) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((p.energyPlus (k + 1) : ℝ) : ℂ) * y)) •
        p.dressedPlus (k + 1) :=
  rfl

/-- `k`-th unnormalized term of the lower Gazeau–Klauder coherent state `|S, x, y⟩`:
`(x_+^{k/2} / √c_k^{(2)}) e^{-i S_{k + K₀} y} |k + K₀, -⟩`. -/
def gkTerm2 (p : JCParams) (x y : ℝ) (k : ℕ) : JCHilbertSpace :=
  ((((Real.sqrt (max x 0)) ^ k / Real.sqrt (p.gkWeight2 k) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * ((p.energyMinus (k + p.thresholdK0) : ℝ) : ℂ) * y)) •
    p.dressedMinus (k + p.thresholdK0)

/-- Definitional unfolding of `JCParams.gkTerm2`. -/
theorem gkTerm2_def (p : JCParams) (x y : ℝ) (k : ℕ) :
    p.gkTerm2 x y k =
      ((((Real.sqrt (max x 0)) ^ k / Real.sqrt (p.gkWeight2 k) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((p.energyMinus (k + p.thresholdK0) : ℝ) : ℂ) * y)) •
        p.dressedMinus (k + p.thresholdK0) :=
  rfl

private lemma norm_cexp_neg_I_mul_real (E y : ℝ) :
    ‖Complex.exp (-Complex.I * (E : ℂ) * y)‖ = 1 := by
  rw [show -Complex.I * (E : ℂ) * y = ((-(E * y) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Norm of the `k`-th upper Gazeau–Klauder series term. -/
theorem norm_gkTerm1 (p : JCParams) (x y : ℝ) (k : ℕ) :
    ‖p.gkTerm1 x y k‖ = (Real.sqrt (max x 0)) ^ k / Real.sqrt (p.gkWeight1 k) := by
  have hnn : 0 ≤ (Real.sqrt (max x 0)) ^ k / Real.sqrt (p.gkWeight1 k) :=
    div_nonneg (pow_nonneg (Real.sqrt_nonneg _) k) (Real.sqrt_nonneg _)
  rw [gkTerm1, norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn,
    norm_cexp_neg_I_mul_real, p.norm_dressedPlus_succ k, mul_one, mul_one]

/-- Norm of the `k`-th lower Gazeau–Klauder series term. -/
theorem norm_gkTerm2 (p : JCParams) (x y : ℝ) (k : ℕ) :
    ‖p.gkTerm2 x y k‖ = (Real.sqrt (max x 0)) ^ k / Real.sqrt (p.gkWeight2 k) := by
  have hnn : 0 ≤ (Real.sqrt (max x 0)) ^ k / Real.sqrt (p.gkWeight2 k) :=
    div_nonneg (pow_nonneg (Real.sqrt_nonneg _) k) (Real.sqrt_nonneg _)
  have hK : p.dressedMinus (k + p.thresholdK0) = p.dressedMinus ((k + p.thresholdK0 - 1) + 1) := by
    congr 1; have := p.three_le_thresholdK0; omega
  rw [gkTerm2, norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn,
    norm_cexp_neg_I_mul_real, hK, p.norm_dressedMinus_succ, mul_one, mul_one]

private lemma summable_sqrt_pow_div {g : ℕ → ℝ} (hg_pos : ∀ k, 0 < g k)
    (hg_top : Tendsto g atTop atTop) (r : ℝ) :
    Summable (fun k : ℕ ↦ (Real.sqrt r) ^ k / Real.sqrt (∏ j ∈ Finset.range k, g j)) := by
  have hcongr : (fun k : ℕ ↦ (Real.sqrt r) ^ k / Real.sqrt (∏ j ∈ Finset.range k, g j)) =
      fun k : ℕ ↦ (Real.sqrt r) ^ k / ∏ j ∈ Finset.range k, Real.sqrt (g j) := by
    ext k
    congr 1
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ,
        Real.sqrt_mul (Finset.prod_nonneg fun j _ ↦ (hg_pos j).le), ih]
  rw [hcongr]
  refine summable_pow_div_prod (fun k ↦ Real.sqrt_pos.mpr (hg_pos k)) ?_ (Real.sqrt r)
    (Real.sqrt_nonneg r)
  rw [Filter.tendsto_atTop]
  intro b
  rcases lt_or_ge b 0 with hb | hb
  · exact Filter.Eventually.of_forall fun k ↦ hb.le.trans (Real.sqrt_nonneg _)
  · filter_upwards [hg_top.eventually_ge_atTop (b ^ 2)] with k hk
    calc b = Real.sqrt (b ^ 2) := (Real.sqrt_sq hb).symm
    _ ≤ Real.sqrt (g k) := Real.sqrt_le_sqrt hk

/-- Absolute summability of the upper Gazeau–Klauder series. -/
theorem summable_norm_gkTerm1 (p : JCParams) (x y : ℝ) :
    Summable (fun k : ℕ ↦ ‖p.gkTerm1 x y k‖) := by
  simp_rw [p.norm_gkTerm1 x y, p.gkWeight1_def]
  exact summable_sqrt_pow_div p.upperGap_pos p.tendsto_upperGap_atTop (max x 0)

/-- Absolute summability of the lower Gazeau–Klauder series. -/
theorem summable_norm_gkTerm2 (p : JCParams) (x y : ℝ) :
    Summable (fun k : ℕ ↦ ‖p.gkTerm2 x y k‖) := by
  simp_rw [p.norm_gkTerm2 x y, p.gkWeight2_def]
  exact summable_sqrt_pow_div p.lowerGap_pos p.tendsto_lowerGap_atTop (max x 0)

/-- Summability of `gkTerm1 x y` in `JCHilbertSpace`. -/
theorem summable_gkTerm1 (p : JCParams) (x y : ℝ) :
    Summable (p.gkTerm1 x y) :=
  (p.summable_norm_gkTerm1 x y).of_norm

/-- Summability of `gkTerm2 x y` in `JCHilbertSpace`. -/
theorem summable_gkTerm2 (p : JCParams) (x y : ℝ) :
    Summable (p.gkTerm2 x y) :=
  (p.summable_norm_gkTerm2 x y).of_norm

/-- Upper-branch Gazeau–Klauder coherent state
`|J, x, y⟩ = (1 / N_1(x)) ∑_{k=0}^∞ (x_+^{k/2} e^{-i J_k y} / √c_k^{(1)}) |k + 1, +⟩`. -/
def gkState1 (p : JCParams) (x y : ℝ) : JCHilbertSpace :=
  (((Real.sqrt (p.gkNormSq1 x))⁻¹ : ℝ) : ℂ) • ∑' k : ℕ, p.gkTerm1 x y k

/-- Definitional unfolding of `JCParams.gkState1`. -/
theorem gkState1_def (p : JCParams) (x y : ℝ) :
    p.gkState1 x y = (((Real.sqrt (p.gkNormSq1 x))⁻¹ : ℝ) : ℂ) • ∑' k : ℕ, p.gkTerm1 x y k :=
  rfl

/-- Lower-branch Gazeau–Klauder coherent state
`|S, x, y⟩ = (1 / N_2(x)) ∑_{k=0}^∞ (x_+^{k/2} e^{-i S_{k + K₀} y} / √c_k^{(2)}) |k + K₀, -⟩`. -/
def gkState2 (p : JCParams) (x y : ℝ) : JCHilbertSpace :=
  (((Real.sqrt (p.gkNormSq2 x))⁻¹ : ℝ) : ℂ) • ∑' k : ℕ, p.gkTerm2 x y k

/-- Definitional unfolding of `JCParams.gkState2`. -/
theorem gkState2_def (p : JCParams) (x y : ℝ) :
    p.gkState2 x y = (((Real.sqrt (p.gkNormSq2 x))⁻¹ : ℝ) : ℂ) • ∑' k : ℕ, p.gkTerm2 x y k :=
  rfl

/-- Finite partial-sum approximant of `gkState1` (`N` terms). -/
def gkState1Partial (p : JCParams) (N : ℕ) (x y : ℝ) : JCHilbertSpace :=
  (((Real.sqrt (p.gkNormSq1 x))⁻¹ : ℝ) : ℂ) • ∑ k ∈ Finset.range N, p.gkTerm1 x y k

/-- Definitional unfolding of `JCParams.gkState1Partial`. -/
theorem gkState1Partial_def (p : JCParams) (N : ℕ) (x y : ℝ) :
    p.gkState1Partial N x y =
      (((Real.sqrt (p.gkNormSq1 x))⁻¹ : ℝ) : ℂ) • ∑ k ∈ Finset.range N, p.gkTerm1 x y k :=
  rfl

/-- Finite partial-sum approximant of `gkState2` (`N` terms). -/
def gkState2Partial (p : JCParams) (N : ℕ) (x y : ℝ) : JCHilbertSpace :=
  (((Real.sqrt (p.gkNormSq2 x))⁻¹ : ℝ) : ℂ) • ∑ k ∈ Finset.range N, p.gkTerm2 x y k

/-- Definitional unfolding of `JCParams.gkState2Partial`. -/
theorem gkState2Partial_def (p : JCParams) (N : ℕ) (x y : ℝ) :
    p.gkState2Partial N x y =
      (((Real.sqrt (p.gkNormSq2 x))⁻¹ : ℝ) : ℂ) • ∑ k ∈ Finset.range N, p.gkTerm2 x y k :=
  rfl

/-- Convergence `gkState1Partial N x y → gkState1 x y` as `N → ∞`. -/
theorem tendsto_gkState1Partial (p : JCParams) (x y : ℝ) :
    Tendsto (fun N : ℕ ↦ p.gkState1Partial N x y) atTop (𝓝 (p.gkState1 x y)) :=
  ((p.summable_gkTerm1 x y).hasSum.tendsto_sum_nat).const_smul _

/-- Convergence `gkState2Partial N x y → gkState2 x y` as `N → ∞`. -/
theorem tendsto_gkState2Partial (p : JCParams) (x y : ℝ) :
    Tendsto (fun N : ℕ ↦ p.gkState2Partial N x y) atTop (𝓝 (p.gkState2 x y)) :=
  ((p.summable_gkTerm2 x y).hasSum.tendsto_sum_nat).const_smul _

private lemma inner_gkTerm1 (p : JCParams) (x y : ℝ) (j k : ℕ) :
    ⟪p.gkTerm1 x y j, p.gkTerm1 x y k⟫_ℂ =
      if j = k then (((max x 0) ^ k / p.gkWeight1 k : ℝ) : ℂ) else 0 := by
  rw [gkTerm1, gkTerm1, inner_smul_left, inner_smul_right]
  have horth : ⟪p.dressedPlus (j + 1), p.dressedPlus (k + 1)⟫_ℂ = if j = k then 1 else 0 := by
    have h := (orthonormal_iff_ite.mp p.orthonormal_dressedVec) (.inr (.inl j)) (.inr (.inl k))
    change ⟪p.dressedPlus (j + 1), p.dressedPlus (k + 1)⟫_ℂ = _ at h
    simpa using h
  rw [horth]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, mul_one, map_mul, Complex.conj_ofReal]
    have hexp : starRingEnd ℂ (Complex.exp (-Complex.I * ((p.energyPlus (j + 1) : ℝ) : ℂ) * y)) *
        Complex.exp (-Complex.I * ((p.energyPlus (j + 1) : ℝ) : ℂ) * y) = 1 := by
      have hre : -Complex.I * ((p.energyPlus (j + 1) : ℝ) : ℂ) * y =
          ((-(p.energyPlus (j + 1) * y) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hre, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
      ring_nf; simp
    have hreal_sq : ((Real.sqrt (max x 0)) ^ j / Real.sqrt (p.gkWeight1 j)) *
        ((Real.sqrt (max x 0)) ^ j / Real.sqrt (p.gkWeight1 j)) =
        (max x 0) ^ j / p.gkWeight1 j := by
      rw [div_mul_div_comm, ← pow_add, ← two_mul, pow_mul,
        Real.sq_sqrt (le_max_right x 0), Real.mul_self_sqrt (p.gkWeight1_pos j).le]
    calc
      (((Real.sqrt (max x 0)) ^ j / Real.sqrt (p.gkWeight1 j) : ℝ) : ℂ) *
          (starRingEnd ℂ) (Complex.exp (-Complex.I * ((p.energyPlus (j + 1) : ℝ) : ℂ) * y)) *
          ((((Real.sqrt (max x 0)) ^ j / Real.sqrt (p.gkWeight1 j) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((p.energyPlus (j + 1) : ℝ) : ℂ) * y))
        = ((((Real.sqrt (max x 0)) ^ j / Real.sqrt (p.gkWeight1 j) : ℝ) : ℂ) *
            (((Real.sqrt (max x 0)) ^ j / Real.sqrt (p.gkWeight1 j) : ℝ) : ℂ)) *
            ((starRingEnd ℂ) (Complex.exp (-Complex.I * ((p.energyPlus (j + 1) : ℝ) : ℂ) * y)) *
              Complex.exp (-Complex.I * ((p.energyPlus (j + 1) : ℝ) : ℂ) * y)) := by ring
      _ = (((max x 0) ^ j / p.gkWeight1 j : ℝ) : ℂ) := by
            rw [hexp, mul_one, ← Complex.ofReal_mul, hreal_sq]
  · simp [hjk]

private lemma inner_gkTerm2 (p : JCParams) (x y : ℝ) (j k : ℕ) :
    ⟪p.gkTerm2 x y j, p.gkTerm2 x y k⟫_ℂ =
      if j = k then (((max x 0) ^ k / p.gkWeight2 k : ℝ) : ℂ) else 0 := by
  rw [gkTerm2, gkTerm2, inner_smul_left, inner_smul_right]
  have hK : 1 ≤ p.thresholdK0 := by have := p.three_le_thresholdK0; omega
  have horth : ⟪p.dressedMinus (j + p.thresholdK0), p.dressedMinus (k + p.thresholdK0)⟫_ℂ =
      if j = k then 1 else 0 := by
    have h := (orthonormal_iff_ite.mp p.orthonormal_dressedVec)
      (.inr (.inr (j + p.thresholdK0 - 1))) (.inr (.inr (k + p.thresholdK0 - 1)))
    have hj : j + p.thresholdK0 - 1 + 1 = j + p.thresholdK0 := by omega
    have hk : k + p.thresholdK0 - 1 + 1 = k + p.thresholdK0 := by omega
    have heq : (j + p.thresholdK0 - 1 = k + p.thresholdK0 - 1) ↔ j = k := by omega
    change ⟪p.dressedMinus (j + p.thresholdK0 - 1 + 1),
      p.dressedMinus (k + p.thresholdK0 - 1 + 1)⟫_ℂ = _ at h
    simpa [hj, hk, heq] using h
  rw [horth]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, mul_one, map_mul, Complex.conj_ofReal]
    have hexp : starRingEnd ℂ
          (Complex.exp (-Complex.I * ((p.energyMinus (j + p.thresholdK0) : ℝ) : ℂ) * y)) *
        Complex.exp (-Complex.I * ((p.energyMinus (j + p.thresholdK0) : ℝ) : ℂ) * y) = 1 := by
      have hre : -Complex.I * ((p.energyMinus (j + p.thresholdK0) : ℝ) : ℂ) * y =
          ((-(p.energyMinus (j + p.thresholdK0) * y) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hre, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
      ring_nf; simp
    have hreal_sq : ((Real.sqrt (max x 0)) ^ j / Real.sqrt (p.gkWeight2 j)) *
        ((Real.sqrt (max x 0)) ^ j / Real.sqrt (p.gkWeight2 j)) =
        (max x 0) ^ j / p.gkWeight2 j := by
      rw [div_mul_div_comm, ← pow_add, ← two_mul, pow_mul,
        Real.sq_sqrt (le_max_right x 0), Real.mul_self_sqrt (p.gkWeight2_pos j).le]
    calc
      (((Real.sqrt (max x 0)) ^ j / Real.sqrt (p.gkWeight2 j) : ℝ) : ℂ) *
          (starRingEnd ℂ)
            (Complex.exp (-Complex.I * ((p.energyMinus (j + p.thresholdK0) : ℝ) : ℂ) * y)) *
          ((((Real.sqrt (max x 0)) ^ j / Real.sqrt (p.gkWeight2 j) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((p.energyMinus (j + p.thresholdK0) : ℝ) : ℂ) * y))
        = ((((Real.sqrt (max x 0)) ^ j / Real.sqrt (p.gkWeight2 j) : ℝ) : ℂ) *
            (((Real.sqrt (max x 0)) ^ j / Real.sqrt (p.gkWeight2 j) : ℝ) : ℂ)) *
            ((starRingEnd ℂ)
              (Complex.exp (-Complex.I * ((p.energyMinus (j + p.thresholdK0) : ℝ) : ℂ) * y)) *
              Complex.exp (-Complex.I * ((p.energyMinus (j + p.thresholdK0) : ℝ) : ℂ) * y)) := by
            ring
      _ = (((max x 0) ^ j / p.gkWeight2 j : ℝ) : ℂ) := by
            rw [hexp, mul_one, ← Complex.ofReal_mul, hreal_sq]
  · simp [hjk]

/-- Squared norm of `gkState1Partial N x y`. -/
theorem norm_sq_gkState1Partial (p : JCParams) (N : ℕ) (x y : ℝ) :
    ‖p.gkState1Partial N x y‖ ^ 2 =
      (∑ k ∈ Finset.range N, (max x 0) ^ k / p.gkWeight1 k) / p.gkNormSq1 x := by
  have hre : ‖p.gkState1Partial N x y‖ ^ 2 =
      (⟪p.gkState1Partial N x y, p.gkState1Partial N x y⟫_ℂ).re :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  rw [hre, gkState1Partial, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    sum_inner, Finset.sum_congr rfl fun j _ ↦ inner_sum _ _ _]
  have hsum : (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ⟪p.gkTerm1 x y j, p.gkTerm1 x y k⟫_ℂ) =
      ((∑ k ∈ Finset.range N, (max x 0) ^ k / p.gkWeight1 k : ℝ) : ℂ) := by
    simp_rw [p.inner_gkTerm1 x y]
    have hinner_sum : ∀ j ∈ Finset.range N,
        (∑ k ∈ Finset.range N, if j = k then (((max x 0) ^ k / p.gkWeight1 k : ℝ) : ℂ) else 0) =
        (((max x 0) ^ j / p.gkWeight1 j : ℝ) : ℂ) := fun j hj ↦ by
      simp [Finset.mem_range.mp hj]
    rw [Finset.sum_congr rfl hinner_sum, Complex.ofReal_sum]
  rw [hsum, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← mul_assoc, ← mul_inv_rev, Real.mul_self_sqrt (p.gkNormSq1_pos x).le, inv_mul_eq_div]

/-- Squared norm of `gkState2Partial N x y`. -/
theorem norm_sq_gkState2Partial (p : JCParams) (N : ℕ) (x y : ℝ) :
    ‖p.gkState2Partial N x y‖ ^ 2 =
      (∑ k ∈ Finset.range N, (max x 0) ^ k / p.gkWeight2 k) / p.gkNormSq2 x := by
  have hre : ‖p.gkState2Partial N x y‖ ^ 2 =
      (⟪p.gkState2Partial N x y, p.gkState2Partial N x y⟫_ℂ).re :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  rw [hre, gkState2Partial, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    sum_inner, Finset.sum_congr rfl fun j _ ↦ inner_sum _ _ _]
  have hsum : (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ⟪p.gkTerm2 x y j, p.gkTerm2 x y k⟫_ℂ) =
      ((∑ k ∈ Finset.range N, (max x 0) ^ k / p.gkWeight2 k : ℝ) : ℂ) := by
    simp_rw [p.inner_gkTerm2 x y]
    have hinner_sum : ∀ j ∈ Finset.range N,
        (∑ k ∈ Finset.range N, if j = k then (((max x 0) ^ k / p.gkWeight2 k : ℝ) : ℂ) else 0) =
        (((max x 0) ^ j / p.gkWeight2 j : ℝ) : ℂ) := fun j hj ↦ by
      simp [Finset.mem_range.mp hj]
    rw [Finset.sum_congr rfl hinner_sum, Complex.ofReal_sum]
  rw [hsum, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← mul_assoc, ← mul_inv_rev, Real.mul_self_sqrt (p.gkNormSq2_pos x).le, inv_mul_eq_div]

/-- Uniform contraction bound `‖gkState1Partial N x y‖ ≤ 1`. -/
theorem norm_gkState1Partial_le_one (p : JCParams) (N : ℕ) (x y : ℝ) :
    ‖p.gkState1Partial N x y‖ ≤ 1 := by
  have hsq : ‖p.gkState1Partial N x y‖ ^ 2 ≤ 1 := by
    rw [p.norm_sq_gkState1Partial N x y, div_le_one (p.gkNormSq1_pos x), gkNormSq1_def]
    exact (p.summable_gkNormSeries1 x).sum_le_tsum (Finset.range N) fun k _ ↦
      div_nonneg (pow_nonneg (le_max_right x 0) k) (p.gkWeight1_pos k).le
  nlinarith [norm_nonneg (p.gkState1Partial N x y)]

/-- Uniform contraction bound `‖gkState2Partial N x y‖ ≤ 1`. -/
theorem norm_gkState2Partial_le_one (p : JCParams) (N : ℕ) (x y : ℝ) :
    ‖p.gkState2Partial N x y‖ ≤ 1 := by
  have hsq : ‖p.gkState2Partial N x y‖ ^ 2 ≤ 1 := by
    rw [p.norm_sq_gkState2Partial N x y, div_le_one (p.gkNormSq2_pos x), gkNormSq2_def]
    exact (p.summable_gkNormSeries2 x).sum_le_tsum (Finset.range N) fun k _ ↦
      div_nonneg (pow_nonneg (le_max_right x 0) k) (p.gkWeight2_pos k).le
  nlinarith [norm_nonneg (p.gkState2Partial N x y)]

/-- Unit normalization `‖|J, x, y⟩‖ = 1` for every `(x, y) ∈ ℝ × ℝ`. -/
@[simp]
theorem norm_gkState1 (p : JCParams) (x y : ℝ) : ‖p.gkState1 x y‖ = 1 := by
  have htend_norm : Tendsto (fun N : ℕ ↦ ‖p.gkState1Partial N x y‖ ^ 2) atTop
      (𝓝 (‖p.gkState1 x y‖ ^ 2)) :=
    ((p.tendsto_gkState1Partial x y).norm).pow 2
  have htend_val : Tendsto (fun N : ℕ ↦ ‖p.gkState1Partial N x y‖ ^ 2) atTop (𝓝 1) := by
    simp_rw [p.norm_sq_gkState1Partial _ x y]
    have hlim := ((p.summable_gkNormSeries1 x).hasSum.tendsto_sum_nat).div_const (p.gkNormSq1 x)
    rwa [← gkNormSq1_def, div_self (p.gkNormSq1_pos x).ne'] at hlim
  have hsq : ‖p.gkState1 x y‖ ^ 2 = 1 := tendsto_nhds_unique htend_norm htend_val
  nlinarith [norm_nonneg (p.gkState1 x y)]

/-- Unit normalization `‖|S, x, y⟩‖ = 1` for every `(x, y) ∈ ℝ × ℝ`. -/
@[simp]
theorem norm_gkState2 (p : JCParams) (x y : ℝ) : ‖p.gkState2 x y‖ = 1 := by
  have htend_norm : Tendsto (fun N : ℕ ↦ ‖p.gkState2Partial N x y‖ ^ 2) atTop
      (𝓝 (‖p.gkState2 x y‖ ^ 2)) :=
    ((p.tendsto_gkState2Partial x y).norm).pow 2
  have htend_val : Tendsto (fun N : ℕ ↦ ‖p.gkState2Partial N x y‖ ^ 2) atTop (𝓝 1) := by
    simp_rw [p.norm_sq_gkState2Partial _ x y]
    have hlim := ((p.summable_gkNormSeries2 x).hasSum.tendsto_sum_nat).div_const (p.gkNormSq2 x)
    rwa [← gkNormSq2_def, div_self (p.gkNormSq2_pos x).ne'] at hlim
  have hsq : ‖p.gkState2 x y‖ ^ 2 = 1 := tendsto_nhds_unique htend_norm htend_val
  nlinarith [norm_nonneg (p.gkState2 x y)]

/-- Every upper Gazeau–Klauder coherent state `|J, x, y⟩` belongs to `H₁`. -/
theorem gkState1_mem_subspace1 (p : JCParams) (x y : ℝ) : p.gkState1 x y ∈ p.subspace1 := by
  have hclosed : IsClosed (p.subspace1 : Set JCHilbertSpace) :=
    Submodule.isClosed_topologicalClosure _
  refine hclosed.mem_of_tendsto (p.tendsto_gkState1Partial x y)
    (Filter.Eventually.of_forall fun N ↦ ?_)
  refine Submodule.smul_mem _ _ (sum_mem fun k _ ↦ ?_)
  exact Submodule.smul_mem _ _ (p.dressedPlus_mem_subspace1 k)

/-- Every lower Gazeau–Klauder coherent state `|S, x, y⟩` belongs to `H₂`. -/
theorem gkState2_mem_subspace2 (p : JCParams) (x y : ℝ) : p.gkState2 x y ∈ p.subspace2 := by
  have hclosed : IsClosed (p.subspace2 : Set JCHilbertSpace) :=
    Submodule.isClosed_topologicalClosure _
  refine hclosed.mem_of_tendsto (p.tendsto_gkState2Partial x y)
    (Filter.Eventually.of_forall fun N ↦ ?_)
  refine Submodule.smul_mem _ _ (sum_mem fun k _ ↦ ?_)
  exact Submodule.smul_mem _ _ (p.dressedMinus_mem_subspace2 k)

/-- Joint continuity of `(x, y) ↦ |J, x, y⟩` on `ℝ × ℝ`. -/
theorem continuous_gkState1 (p : JCParams) :
    Continuous (Function.uncurry p.gkState1) := by
  have hpref : Continuous (fun z : ℝ × ℝ ↦ (((Real.sqrt (p.gkNormSq1 z.1))⁻¹ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (((Real.continuous_sqrt.comp (p.continuous_gkNormSq1.comp continuous_fst)).inv₀
        fun z ↦ (Real.sqrt_pos.mpr (p.gkNormSq1_pos z.1)).ne'))
  have hser : Continuous (fun z : ℝ × ℝ ↦ ∑' k : ℕ, p.gkTerm1 z.1 z.2 k) := by
    rw [continuous_iff_continuousAt]
    intro z₀
    have hcont_on : ContinuousOn (fun z : ℝ × ℝ ↦ ∑' k : ℕ, p.gkTerm1 z.1 z.2 k)
        (Set.Iic (z₀.1 + 1) ×ˢ Set.univ) := by
      refine continuousOn_tsum (fun k ↦ ?_) (p.summable_norm_gkTerm1 (z₀.1 + 1) 0)
        (fun k z hz ↦ ?_)
      · have hc1 : Continuous (fun z : ℝ × ℝ ↦
            (((Real.sqrt (max z.1 0)) ^ k / Real.sqrt (p.gkWeight1 k) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((p.energyPlus (k + 1) : ℝ) : ℂ) * z.2)) :=
          (Complex.continuous_ofReal.comp
            (((Real.continuous_sqrt.comp (continuous_fst.max continuous_const)).pow k).div_const
              _)).mul
            (Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))
        exact (hc1.smul continuous_const).continuousOn
      · rw [p.norm_gkTerm1 z.1 z.2 k, p.norm_gkTerm1 (z₀.1 + 1) 0 k]
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (Real.sqrt_nonneg _)
            (Real.sqrt_le_sqrt (max_le_max_right 0 hz.1)) k)
          (Real.sqrt_nonneg _)
    exact hcont_on.continuousAt (prod_mem_nhds (Iic_mem_nhds (by linarith)) Filter.univ_mem)
  exact hpref.smul hser

/-- Joint continuity of `(x, y) ↦ |S, x, y⟩` on `ℝ × ℝ`. -/
theorem continuous_gkState2 (p : JCParams) :
    Continuous (Function.uncurry p.gkState2) := by
  have hpref : Continuous (fun z : ℝ × ℝ ↦ (((Real.sqrt (p.gkNormSq2 z.1))⁻¹ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (((Real.continuous_sqrt.comp (p.continuous_gkNormSq2.comp continuous_fst)).inv₀
        fun z ↦ (Real.sqrt_pos.mpr (p.gkNormSq2_pos z.1)).ne'))
  have hser : Continuous (fun z : ℝ × ℝ ↦ ∑' k : ℕ, p.gkTerm2 z.1 z.2 k) := by
    rw [continuous_iff_continuousAt]
    intro z₀
    have hcont_on : ContinuousOn (fun z : ℝ × ℝ ↦ ∑' k : ℕ, p.gkTerm2 z.1 z.2 k)
        (Set.Iic (z₀.1 + 1) ×ˢ Set.univ) := by
      refine continuousOn_tsum (fun k ↦ ?_) (p.summable_norm_gkTerm2 (z₀.1 + 1) 0)
        (fun k z hz ↦ ?_)
      · have hc1 : Continuous (fun z : ℝ × ℝ ↦
            (((Real.sqrt (max z.1 0)) ^ k / Real.sqrt (p.gkWeight2 k) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((p.energyMinus (k + p.thresholdK0) : ℝ) : ℂ) * z.2)) :=
          (Complex.continuous_ofReal.comp
            (((Real.continuous_sqrt.comp (continuous_fst.max continuous_const)).pow k).div_const
              _)).mul
            (Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))
        exact (hc1.smul continuous_const).continuousOn
      · rw [p.norm_gkTerm2 z.1 z.2 k, p.norm_gkTerm2 (z₀.1 + 1) 0 k]
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (Real.sqrt_nonneg _)
            (Real.sqrt_le_sqrt (max_le_max_right 0 hz.1)) k)
          (Real.sqrt_nonneg _)
    exact hcont_on.continuousAt (prod_mem_nhds (Iic_mem_nhds (by linarith)) Filter.univ_mem)
  exact hpref.smul hser

/-- **Gazeau–Klauder temporal stability on `H₁`**:
`U_t |J, x, y⟩ = |J, x, y + t⟩`. -/
theorem unitaryEvolution_gkState1 (p : JCParams) (t x y : ℝ) :
    p.unitaryEvolution t (p.gkState1 x y) = p.gkState1 x (y + t) := by
  rw [gkState1, gkState1, map_smul, (p.unitaryEvolution t).map_tsum (p.summable_gkTerm1 x y)]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [gkTerm1, gkTerm1, map_smul]
  change _ • p.unitaryEvolution t (p.dressedVec (.inr (.inl k))) = _
  rw [p.unitaryEvolution_dressedVec]
  change _ • (Complex.exp (-Complex.I * ((p.energyPlus (k + 1) : ℝ) : ℂ) * t) •
    p.dressedPlus (k + 1)) = _
  rw [smul_smul]
  congr 1
  rw [mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- **Gazeau–Klauder temporal stability on `H₂`**:
`U_t |S, x, y⟩ = |S, x, y + t⟩`. -/
theorem unitaryEvolution_gkState2 (p : JCParams) (t x y : ℝ) :
    p.unitaryEvolution t (p.gkState2 x y) = p.gkState2 x (y + t) := by
  have hK : 1 ≤ p.thresholdK0 := by have := p.three_le_thresholdK0; omega
  rw [gkState2, gkState2, map_smul, (p.unitaryEvolution t).map_tsum (p.summable_gkTerm2 x y)]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [gkTerm2, gkTerm2, map_smul]
  have hidx : k + p.thresholdK0 - 1 + 1 = k + p.thresholdK0 := by omega
  have hvec : p.dressedMinus (k + p.thresholdK0) =
      p.dressedVec (.inr (.inr (k + p.thresholdK0 - 1))) := by
    change p.dressedMinus (k + p.thresholdK0) = p.dressedMinus (k + p.thresholdK0 - 1 + 1)
    rw [hidx]
  rw [hvec, p.unitaryEvolution_dressedVec]
  change _ • (Complex.exp (-Complex.I * ((p.energyMinus (k + p.thresholdK0 - 1 + 1) : ℝ) : ℂ) *
    t) • p.dressedMinus (k + p.thresholdK0 - 1 + 1)) = _
  rw [hidx, smul_smul]
  congr 1
  rw [mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Squared overlap `‖⟪|k + 1, +⟩, |J, x, y⟩⟫‖² = ((max x 0)^k / c_k^{(1)}) / N_1(x)^2`. -/
theorem norm_sq_inner_dressedPlus_gkState1 (p : JCParams) (x y : ℝ) (k : ℕ) :
    ‖⟪p.dressedPlus (k + 1), p.gkState1 x y⟫_ℂ‖ ^ 2 =
      ((max x 0) ^ k / p.gkWeight1 k) / p.gkNormSq1 x := by
  have hinner : ⟪p.dressedPlus (k + 1), p.gkState1 x y⟫_ℂ =
      (((Real.sqrt (p.gkNormSq1 x))⁻¹ : ℝ) : ℂ) *
        ((((Real.sqrt (max x 0)) ^ k / Real.sqrt (p.gkWeight1 k) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((p.energyPlus (k + 1) : ℝ) : ℂ) * y)) := by
    rw [gkState1, inner_smul_right]
    congr 1
    have hmap := (innerSL ℂ (p.dressedPlus (k + 1))).map_tsum (p.summable_gkTerm1 x y)
    change ⟪p.dressedPlus (k + 1), ∑' j : ℕ, p.gkTerm1 x y j⟫_ℂ =
      ∑' j : ℕ, ⟪p.dressedPlus (k + 1), p.gkTerm1 x y j⟫_ℂ at hmap
    rw [hmap]
    have hterm : ∀ j : ℕ,
        ⟪p.dressedPlus (k + 1), p.gkTerm1 x y j⟫_ℂ =
          if j = k then
            ((((Real.sqrt (max x 0)) ^ k / Real.sqrt (p.gkWeight1 k) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((p.energyPlus (k + 1) : ℝ) : ℂ) * y))
          else 0 := by
      intro j
      rw [gkTerm1, inner_smul_right]
      have horth : ⟪p.dressedPlus (k + 1), p.dressedPlus (j + 1)⟫_ℂ =
          if k = j then 1 else 0 := by
        have h := (orthonormal_iff_ite.mp p.orthonormal_dressedVec)
          (.inr (.inl k)) (.inr (.inl j))
        change ⟪p.dressedPlus (k + 1), p.dressedPlus (j + 1)⟫_ℂ = _ at h
        simpa using h
      rw [horth]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hkj : k ≠ j := Ne.symm hjk
        simp [hjk, hkj]
    simp_rw [hterm]
    exact tsum_ite_eq k _
  rw [hinner, norm_mul, norm_mul, norm_cexp_neg_I_mul_real, mul_one,
    Complex.norm_real, Complex.norm_real]
  have hnn1 : 0 ≤ (Real.sqrt (p.gkNormSq1 x))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hnn2 : 0 ≤ (Real.sqrt (max x 0)) ^ k / Real.sqrt (p.gkWeight1 k) :=
    div_nonneg (pow_nonneg (Real.sqrt_nonneg _) k) (Real.sqrt_nonneg _)
  rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn2, mul_pow, inv_pow, div_pow,
    ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (le_max_right x 0),
    Real.sq_sqrt (p.gkWeight1_pos k).le, Real.sq_sqrt (p.gkNormSq1_pos x).le, inv_mul_eq_div]

/-- Squared overlap `‖⟪|k + K₀, -⟩, |S, x, y⟩⟫‖² = ((max x 0)^k / c_k^{(2)}) / N_2(x)^2`. -/
theorem norm_sq_inner_dressedMinus_gkState2 (p : JCParams) (x y : ℝ) (k : ℕ) :
    ‖⟪p.dressedMinus (k + p.thresholdK0), p.gkState2 x y⟫_ℂ‖ ^ 2 =
      ((max x 0) ^ k / p.gkWeight2 k) / p.gkNormSq2 x := by
  have hK : 1 ≤ p.thresholdK0 := by have := p.three_le_thresholdK0; omega
  have hinner : ⟪p.dressedMinus (k + p.thresholdK0), p.gkState2 x y⟫_ℂ =
      (((Real.sqrt (p.gkNormSq2 x))⁻¹ : ℝ) : ℂ) *
        ((((Real.sqrt (max x 0)) ^ k / Real.sqrt (p.gkWeight2 k) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((p.energyMinus (k + p.thresholdK0) : ℝ) : ℂ) * y)) := by
    rw [gkState2, inner_smul_right]
    congr 1
    have hmap := (innerSL ℂ (p.dressedMinus (k + p.thresholdK0))).map_tsum (p.summable_gkTerm2 x y)
    change ⟪p.dressedMinus (k + p.thresholdK0), ∑' j : ℕ, p.gkTerm2 x y j⟫_ℂ =
      ∑' j : ℕ, ⟪p.dressedMinus (k + p.thresholdK0), p.gkTerm2 x y j⟫_ℂ at hmap
    rw [hmap]
    have hterm : ∀ j : ℕ,
        ⟪p.dressedMinus (k + p.thresholdK0), p.gkTerm2 x y j⟫_ℂ =
          if j = k then
            ((((Real.sqrt (max x 0)) ^ k / Real.sqrt (p.gkWeight2 k) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((p.energyMinus (k + p.thresholdK0) : ℝ) : ℂ) * y))
          else 0 := by
      intro j
      rw [gkTerm2, inner_smul_right]
      have horth : ⟪p.dressedMinus (k + p.thresholdK0), p.dressedMinus (j + p.thresholdK0)⟫_ℂ =
          if k = j then 1 else 0 := by
        have h := (orthonormal_iff_ite.mp p.orthonormal_dressedVec)
          (.inr (.inr (k + p.thresholdK0 - 1))) (.inr (.inr (j + p.thresholdK0 - 1)))
        have hk : k + p.thresholdK0 - 1 + 1 = k + p.thresholdK0 := by omega
        have hj : j + p.thresholdK0 - 1 + 1 = j + p.thresholdK0 := by omega
        have heq : (k + p.thresholdK0 - 1 = j + p.thresholdK0 - 1) ↔ k = j := by omega
        change ⟪p.dressedMinus (k + p.thresholdK0 - 1 + 1),
          p.dressedMinus (j + p.thresholdK0 - 1 + 1)⟫_ℂ = _ at h
        simpa [hk, hj, heq] using h
      rw [horth]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hkj : k ≠ j := Ne.symm hjk
        simp [hjk, hkj]
    simp_rw [hterm]
    exact tsum_ite_eq k _
  rw [hinner, norm_mul, norm_mul, norm_cexp_neg_I_mul_real, mul_one,
    Complex.norm_real, Complex.norm_real]
  have hnn1 : 0 ≤ (Real.sqrt (p.gkNormSq2 x))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hnn2 : 0 ≤ (Real.sqrt (max x 0)) ^ k / Real.sqrt (p.gkWeight2 k) :=
    div_nonneg (pow_nonneg (Real.sqrt_nonneg _) k) (Real.sqrt_nonneg _)
  rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn2, mul_pow, inv_pow, div_pow,
    ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (le_max_right x 0),
    Real.sq_sqrt (p.gkWeight2_pos k).le, Real.sq_sqrt (p.gkNormSq2_pos x).le, inv_mul_eq_div]

/-- **Gazeau–Klauder spectral action identity on `H₁`** (for the shifted energy operator
`J_k - J_0`): for every `x ≥ 0` and `y ∈ ℝ`,
`∑_{k=0}^∞ (J_k - J_0) ‖⟪|k + 1, +⟩, |J, x, y⟩⟫‖² = x`. -/
theorem gkState1_action_identity (p : JCParams) {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    (∑' k : ℕ, (p.energyPlus (k + 1) - p.energyPlus 1) *
      ‖⟪p.dressedPlus (k + 1), p.gkState1 x y⟫_ℂ‖ ^ 2) = x := by
  simp_rw [p.norm_sq_inner_dressedPlus_gkState1 x y, max_eq_left hx]
  let f : ℕ → ℝ := fun k ↦
    (p.energyPlus (k + 1) - p.energyPlus 1) * ((x ^ k / p.gkWeight1 k) / p.gkNormSq1 x)
  have hf_succ : ∀ m : ℕ, f (m + 1) = x * ((x ^ m / p.gkWeight1 m) / p.gkNormSq1 x) := by
    intro m
    dsimp [f]
    have hw : p.gkWeight1 (m + 1) = p.gkWeight1 m * (p.energyPlus (m + 2) - p.energyPlus 1) := by
      rw [p.gkWeight1_succ m, p.upperGap_def]
    have hg_ne : p.energyPlus (m + 2) - p.energyPlus 1 ≠ 0 := by
      rw [← p.upperGap_def]; exact (p.upperGap_pos m).ne'
    have hw_ne : p.gkWeight1 m ≠ 0 := (p.gkWeight1_pos m).ne'
    have hN_ne : p.gkNormSq1 x ≠ 0 := (p.gkNormSq1_pos x).ne'
    rw [show m + 1 + 1 = m + 2 by ring, hw, pow_succ]
    field_simp [hg_ne, hw_ne, hN_ne]
  have hf_zero : f 0 = 0 := by simp [f]
  have hsumm_succ : Summable (fun m : ℕ ↦ f (m + 1)) := by
    simp_rw [hf_succ]
    have hs := ((p.summable_gkNormSeries1 x).div_const (p.gkNormSq1 x)).mul_left x
    simpa [max_eq_left hx] using hs
  have hsumm_f : Summable f := (summable_nat_add_iff 1).mp hsumm_succ
  have hhas : HasSum (fun m : ℕ ↦ f (m + 1)) (∑' k : ℕ, f k - ∑ i ∈ Finset.range 1, f i) :=
    (hasSum_nat_add_iff' 1).mpr hsumm_f.hasSum
  rw [Finset.sum_range_one, hf_zero, sub_zero] at hhas
  change ∑' k : ℕ, f k = x
  rw [← hsumm_succ.hasSum.unique hhas]
  simp_rw [hf_succ]
  rw [tsum_mul_left, tsum_div_const]
  have htsum : (∑' m : ℕ, x ^ m / p.gkWeight1 m) = p.gkNormSq1 x := by
    rw [gkNormSq1_def]; simp [max_eq_left hx]
  rw [htsum, div_self (p.gkNormSq1_pos x).ne', mul_one]

/-- **Gazeau–Klauder spectral action identity on `H₂`** (for the shifted energy operator
`S_{k + K₀} - S_{K₀}`): for every `x ≥ 0` and `y ∈ ℝ`,
`∑_{k=0}^∞ (S_{k + K₀} - S_{K₀}) ‖⟪|k + K₀, -⟩, |S, x, y⟩⟫‖² = x`. -/
theorem gkState2_action_identity (p : JCParams) {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    (∑' k : ℕ, (p.energyMinus (k + p.thresholdK0) - p.energyMinus p.thresholdK0) *
      ‖⟪p.dressedMinus (k + p.thresholdK0), p.gkState2 x y⟫_ℂ‖ ^ 2) = x := by
  simp_rw [p.norm_sq_inner_dressedMinus_gkState2 x y, max_eq_left hx]
  let f : ℕ → ℝ := fun k ↦
    (p.energyMinus (k + p.thresholdK0) - p.energyMinus p.thresholdK0) *
      ((x ^ k / p.gkWeight2 k) / p.gkNormSq2 x)
  have hf_succ : ∀ m : ℕ, f (m + 1) = x * ((x ^ m / p.gkWeight2 m) / p.gkNormSq2 x) := by
    intro m
    dsimp [f]
    have hw : p.gkWeight2 (m + 1) =
        p.gkWeight2 m * (p.energyMinus (m + 1 + p.thresholdK0) - p.energyMinus p.thresholdK0) := by
      rw [p.gkWeight2_succ m, p.lowerGap_def]
    have hg_ne : p.energyMinus (m + 1 + p.thresholdK0) - p.energyMinus p.thresholdK0 ≠ 0 := by
      rw [← p.lowerGap_def]; exact (p.lowerGap_pos m).ne'
    have hw_ne : p.gkWeight2 m ≠ 0 := (p.gkWeight2_pos m).ne'
    have hN_ne : p.gkNormSq2 x ≠ 0 := (p.gkNormSq2_pos x).ne'
    rw [hw, pow_succ]
    field_simp [hg_ne, hw_ne, hN_ne]
  have hf_zero : f 0 = 0 := by simp [f]
  have hsumm_succ : Summable (fun m : ℕ ↦ f (m + 1)) := by
    simp_rw [hf_succ]
    have hs := ((p.summable_gkNormSeries2 x).div_const (p.gkNormSq2 x)).mul_left x
    simpa [max_eq_left hx] using hs
  have hsumm_f : Summable f := (summable_nat_add_iff 1).mp hsumm_succ
  have hhas : HasSum (fun m : ℕ ↦ f (m + 1)) (∑' k : ℕ, f k - ∑ i ∈ Finset.range 1, f i) :=
    (hasSum_nat_add_iff' 1).mpr hsumm_f.hasSum
  rw [Finset.sum_range_one, hf_zero, sub_zero] at hhas
  change ∑' k : ℕ, f k = x
  rw [← hsumm_succ.hasSum.unique hhas]
  simp_rw [hf_succ]
  rw [tsum_mul_left, tsum_div_const]
  have htsum : (∑' m : ℕ, x ^ m / p.gkWeight2 m) = p.gkNormSq2 x := by
    rw [gkNormSq2_def]; simp [max_eq_left hx]
  rw [htsum, div_self (p.gkNormSq2_pos x).ne', mul_one]

end CoherentStates

section SpectralGap

/-- Uniform minimum gap `spectralGap > 0` separating distinct eigenvalues inside `H₁` and inside
`H₂`: `min ω_f (E_{K₀ + 1, -} - E_{K₀, -})`. -/
def spectralGap (p : JCParams) : ℝ :=
  min p.ωf (p.energyMinus (p.thresholdK0 + 1) - p.energyMinus p.thresholdK0)

/-- Definitional unfolding of `JCParams.spectralGap`. -/
theorem spectralGap_def (p : JCParams) :
    p.spectralGap =
      min p.ωf (p.energyMinus (p.thresholdK0 + 1) - p.energyMinus p.thresholdK0) :=
  rfl

/-- Strict positivity `0 < spectralGap`. -/
theorem spectralGap_pos (p : JCParams) : 0 < p.spectralGap := by
  rw [spectralGap, lt_min_iff]
  refine ⟨p.hωf, sub_pos.mpr ?_⟩
  exact p.energyMinus_lt_succ_of_ge p.thresholdM0_le_thresholdK0

/-- Every distinct pair `j ≠ k` of upper eigenvalues `J_j = E_{j + 1, +}` is separated by at least
`spectralGap`. -/
theorem spectralGap_le_abs_energyPlus_sub (p : JCParams) {j k : ℕ} (hjk : j ≠ k) :
    p.spectralGap ≤ |p.energyPlus (j + 1) - p.energyPlus (k + 1)| := by
  have hstep : ∀ a b : ℕ, a < b → p.ωf ≤ p.energyPlus (b + 1) - p.energyPlus (a + 1) := by
    intro a b hab
    rw [energyPlus_def, energyPlus_def]
    have hrad : Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * ((a + 1 : ℕ) : ℝ)) ≤
        Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * ((b + 1 : ℕ) : ℝ)) := by
      apply Real.sqrt_le_sqrt; gcongr
    have hnat : (1 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
      have : a + 1 ≤ b := hab
      have hcast : ((a + 1 : ℕ) : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr this
      push_cast at hcast; linarith
    have hmul : p.ωf * 1 ≤ p.ωf * ((b : ℝ) - (a : ℝ)) :=
      mul_le_mul_of_nonneg_left hnat p.hωf.le
    push_cast at hrad ⊢
    linarith
  have hmin : p.spectralGap ≤ p.ωf := min_le_left _ _
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · have hpos := hstep j k hlt
    rw [abs_sub_comm, abs_of_nonneg (by linarith [p.hωf])]
    exact hmin.trans hpos
  · exact False.elim (hjk rfl)
  · have hpos := hstep k j hgt
    rw [abs_of_nonneg (by linarith [p.hωf])]
    exact hmin.trans hpos

private lemma energyMinus_step_mono (p : JCParams) {m n : ℕ} (hmn : m ≤ n) :
    p.energyMinus (m + 1) - p.energyMinus m ≤ p.energyMinus (n + 1) - p.energyMinus n := by
  by_cases hκ : p.κ = 0
  · simp [energyMinus_def, hκ]; linarith
  · rw [energyMinus_def, energyMinus_def, energyMinus_def, energyMinus_def]
    let d : ℕ → ℝ := fun r ↦
      Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * ((r + 1 : ℕ) : ℝ)) -
        Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * (r : ℝ))
    have hd_anti : d n ≤ d m := by
      let s : ℕ → ℝ := fun r ↦
        Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * ((r + 1 : ℕ) : ℝ)) +
          Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * (r : ℝ))
      have hs_pos : ∀ r, 0 < s r := fun r ↦
        add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_nonneg _)
      have hprod : ∀ r, d r * s r = p.κ ^ 2 := fun r ↦ by
        dsimp [d, s]
        have h1 : Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * ((r + 1 : ℕ) : ℝ)) ^ 2 =
            p.detuning ^ 2 + p.κ ^ 2 * ((r + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
        have h2 : Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * (r : ℝ)) ^ 2 =
            p.detuning ^ 2 + p.κ ^ 2 * (r : ℝ) := Real.sq_sqrt (by positivity)
        calc
          (Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * ((r + 1 : ℕ) : ℝ)) -
              Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * (r : ℝ))) *
            (Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * ((r + 1 : ℕ) : ℝ)) +
              Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * (r : ℝ)))
            = Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * ((r + 1 : ℕ) : ℝ)) ^ 2 -
                Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * (r : ℝ)) ^ 2 := by ring
          _ = p.κ ^ 2 := by rw [h1, h2]; push_cast; ring
      have hs_le : s m ≤ s n := by dsimp [s]; gcongr
      have hdm : d m = p.κ ^ 2 * (s m)⁻¹ := by
        field_simp [(hs_pos m).ne']; linarith [hprod m]
      have hdn : d n = p.κ ^ 2 * (s n)⁻¹ := by
        field_simp [(hs_pos n).ne']; linarith [hprod n]
      rw [hdm, hdn]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (hs_pos m) hs_le) (sq_nonneg p.κ)
    have hlin_m : p.ωf * (((m + 1 : ℕ) : ℝ) - 1 / 2) - p.ωf * ((m : ℝ) - 1 / 2) = p.ωf := by
      push_cast; ring
    have hlin_n : p.ωf * (((n + 1 : ℕ) : ℝ) - 1 / 2) - p.ωf * ((n : ℝ) - 1 / 2) = p.ωf := by
      push_cast; ring
    dsimp [d] at hd_anti
    linarith

/-- Every distinct pair `j ≠ k` of lower eigenvalues `S_{j + K₀} = E_{j + K₀, -}` is separated by
at least `spectralGap`. -/
theorem spectralGap_le_abs_energyMinus_sub (p : JCParams) {j k : ℕ} (hjk : j ≠ k) :
    p.spectralGap ≤ |p.energyMinus (j + p.thresholdK0) - p.energyMinus (k + p.thresholdK0)| := by
  have hstep : ∀ a b : ℕ, a < b →
      p.energyMinus (p.thresholdK0 + 1) - p.energyMinus p.thresholdK0 ≤
        p.energyMinus (b + p.thresholdK0) - p.energyMinus (a + p.thresholdK0) := by
    intro a b hab
    have hmono := p.energyMinus_strictMono_from_K0
    have ha1_le_b : a + 1 ≤ b := hab
    have hle1 : p.energyMinus (a + 1 + p.thresholdK0) ≤ p.energyMinus (b + p.thresholdK0) := by
      rcases eq_or_lt_of_le ha1_le_b with rfl | hlt
      · exact le_rfl
      · exact (hmono hlt).le
    have hle0 : p.energyMinus (p.thresholdK0 + 1) - p.energyMinus p.thresholdK0 ≤
        p.energyMinus (a + p.thresholdK0 + 1) - p.energyMinus (a + p.thresholdK0) :=
      p.energyMinus_step_mono (Nat.le_add_left p.thresholdK0 a)
    rw [show a + 1 + p.thresholdK0 = a + p.thresholdK0 + 1 by omega] at hle1
    linarith
  have hmin : p.spectralGap ≤ p.energyMinus (p.thresholdK0 + 1) - p.energyMinus p.thresholdK0 :=
    min_le_right _ _
  have hgap_pos : 0 < p.energyMinus (p.thresholdK0 + 1) - p.energyMinus p.thresholdK0 :=
    sub_pos.mpr (p.energyMinus_lt_succ_of_ge p.thresholdM0_le_thresholdK0)
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · have hpos := hstep j k hlt
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact hmin.trans hpos
  · exact False.elim (hjk rfl)
  · have hpos := hstep k j hgt
    rw [abs_of_nonneg (by linarith)]
    exact hmin.trans hpos

end SpectralGap

end JCParams

section PhaseMeasures

/-- Normalized Fejér/sinc probability density `(σ / π) sinc(σ y)²` on `ℝ` (`σ > 0`), whose Fourier
transform is supported on `[-2σ, 2σ]` and therefore vanishes on `|u| > 2σ`. -/
def fejerDensity (σ y : ℝ) : ℝ :=
  (σ / Real.pi) * (Real.sinc (σ * y)) ^ 2

/-- Definitional unfolding of `fejerDensity`. -/
theorem fejerDensity_def (σ y : ℝ) :
    fejerDensity σ y = (σ / Real.pi) * (Real.sinc (σ * y)) ^ 2 :=
  rfl

/-- Nonnegativity `0 ≤ fejerDensity σ y` for `0 ≤ σ`. -/
theorem fejerDensity_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (y : ℝ) : 0 ≤ fejerDensity σ y := by
  rw [fejerDensity]
  exact mul_nonneg (div_nonneg hσ Real.pi_pos.le) (sq_nonneg _)

/-- Continuity of `fejerDensity σ` on `ℝ`. -/
theorem continuous_fejerDensity (σ : ℝ) : Continuous (fejerDensity σ) := by
  rw [funext (fejerDensity_def σ)]
  exact continuous_const.mul
    ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2)

/-- Band-limited Fejér/sinc Borel measure `μ(dy) = fejerDensity σ y dy` on `ℝ`. -/
def fejerMeasure (σ : ℝ) : Measure ℝ :=
  volume.withDensity (fun y ↦ ENNReal.ofReal (fejerDensity σ y))

/-- Definitional unfolding of `fejerMeasure`. -/
theorem fejerMeasure_def (σ : ℝ) :
    fejerMeasure σ = volume.withDensity (fun y ↦ ENNReal.ofReal (fejerDensity σ y)) :=
  rfl

private lemma bochnerFourierInv_shifted_indicator {σ u : ℝ} (hσ : 0 ≤ σ) (y : ℝ) :
    MeasureTheory.bochnerFourierInv
        (Set.indicator (Set.Icc (-σ + u) (σ + u)) (fun _ ↦ (1 : ℂ))) y =
      Complex.exp (Complex.I * (u : ℂ) * y) *
        ((Real.sqrt (2 / Real.pi) * σ * Real.sinc (σ * y) : ℝ) : ℂ) := by
  rw [← MeasureTheory.bochnerFourierInv_indicator_Icc hσ y,
    MeasureTheory.bochnerFourierInv_def, MeasureTheory.bochnerFourierInv_def]
  rw [← smul_eq_mul (Complex.exp (Complex.I * (u : ℂ) * y)),
    smul_comm (Complex.exp (Complex.I * (u : ℂ) * y))]
  congr 1
  rw [← integral_smul]
  have htrans := integral_add_right_eq_self
    (μ := (volume : Measure ℝ))
    (fun ξ : ℝ ↦ Complex.exp ((⟪ξ, y⟫_ℝ : ℂ) * Complex.I) •
      Set.indicator (Set.Icc (-σ + u) (σ + u)) (fun _ ↦ (1 : ℂ)) ξ) u
  rw [← htrans]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  have hmem : (ξ + u ∈ Set.Icc (-σ + u) (σ + u)) ↔ ξ ∈ Set.Icc (-σ) σ := by
    simp only [Set.mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
  by_cases hξ : ξ ∈ Set.Icc (-σ) σ
  · have hξu : ξ + u ∈ Set.Icc (-σ + u) (σ + u) := hmem.mpr hξ
    simp only [hξ, hξu, Set.indicator_of_mem, smul_eq_mul, mul_one, RCLike.inner_apply,
      conj_trivial]
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  · have hξu : ξ + u ∉ Set.Icc (-σ + u) (σ + u) := fun h ↦ hξ (hmem.mp h)
    simp [hξ, hξu]

private lemma integrable_and_memLp_indicator_Icc (a b : ℝ) :
    Integrable (Set.indicator (Set.Icc a b) (fun _ : ℝ ↦ (1 : ℂ))) volume ∧
      MemLp (Set.indicator (Set.Icc a b) (fun _ : ℝ ↦ (1 : ℂ))) 2 volume := by
  have hs : volume (Set.Icc a b) < ⊤ := (isCompact_Icc (a := a) (b := b)).measure_lt_top
  have hint : Integrable (Set.indicator (Set.Icc a b) (fun _ : ℝ ↦ (1 : ℂ))) volume :=
    (integrableOn_const (hs := hs.ne)).integrable_indicator measurableSet_Icc
  have h1 : Integrable (Set.indicator (Set.Icc a b) (fun _ : ℝ ↦ ‖(1 : ℂ)‖ ^ 2)) volume :=
    (integrableOn_const (hs := hs.ne)).integrable_indicator measurableSet_Icc
  refine ⟨hint, (memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable).mpr ?_⟩
  exact h1.congr (ae_of_all _ fun x ↦ by by_cases hx : x ∈ Set.Icc a b <;> simp [hx])

/-- Parseval evaluation of `∫ e^{i u y} fejerDensity σ y dy`:
equals `(2 σ)⁻¹ * volume.real ([-σ, σ] ∩ [-σ + u, σ + u])` for every `σ > 0` and `u ∈ ℝ`. -/
private lemma integral_exp_mul_fejerDensity_eq {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    Integrable (fun y : ℝ ↦ fejerDensity σ y) volume ∧
      ∫ y : ℝ, Complex.exp (Complex.I * (u : ℂ) * y) * (fejerDensity σ y : ℂ) =
        (((2 * σ)⁻¹ *
          (volume.real (Set.Icc (-σ) σ ∩ Set.Icc (-σ + u) (σ + u))) : ℝ) : ℂ) := by
  let g₁ : ℝ → ℂ := Set.indicator (Set.Icc (-σ) σ) (fun _ ↦ (1 : ℂ))
  let g₂ : ℝ → ℂ := Set.indicator (Set.Icc (-σ + u) (σ + u)) (fun _ ↦ (1 : ℂ))
  obtain ⟨hg₁_int, hg₁_lp⟩ := integrable_and_memLp_indicator_Icc (-σ) σ
  obtain ⟨hg₂_int, hg₂_lp⟩ := integrable_and_memLp_indicator_Icc (-σ + u) (σ + u)
  let G₁ : Lp (α := ℝ) ℂ 2 volume := hg₁_lp.toLp g₁
  let G₂ : Lp (α := ℝ) ℂ 2 volume := hg₂_lp.toLp g₂
  let U := (MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ).symm
  have hU₁ : (⇑(U G₁) : ℝ → ℂ) =ᵐ[volume]
      fun y ↦ ((Real.sqrt (2 / Real.pi) * σ * Real.sinc (σ * y) : ℝ) : ℂ) := by
    filter_upwards [hg₁_int.coeFn_bochnerPlancherelEquiv_symm_toLp hg₁_lp] with y hy
    rw [hy, MeasureTheory.bochnerFourierInv_indicator_Icc hσ.le y]
  have hU₂ : (⇑(U G₂) : ℝ → ℂ) =ᵐ[volume]
      fun y ↦ Complex.exp (Complex.I * (u : ℂ) * y) *
        ((Real.sqrt (2 / Real.pi) * σ * Real.sinc (σ * y) : ℝ) : ℂ) := by
    filter_upwards [hg₂_int.coeFn_bochnerPlancherelEquiv_symm_toLp hg₂_lp] with y hy
    rw [hy, bochnerFourierInv_shifted_indicator hσ.le y]
  have hf_int : Integrable (fun y : ℝ ↦ fejerDensity σ y) volume := by
    have hnorm_int : Integrable (fun y : ℝ ↦ ‖(U G₁) y‖ ^ 2) volume :=
      (Lp.memLp (U G₁)).integrable_norm_pow (by norm_num)
    have hae : (fun y : ℝ ↦ ‖(U G₁) y‖ ^ 2) =ᵐ[volume] fun y : ℝ ↦ (2 * σ) * fejerDensity σ y := by
      filter_upwards [hU₁] with y hy
      rw [hy, Complex.norm_real, Real.norm_eq_abs, sq_abs, fejerDensity]
      have hsq : Real.sqrt (2 / Real.pi) ^ 2 = 2 / Real.pi := Real.sq_sqrt (by positivity)
      calc
        (Real.sqrt (2 / Real.pi) * σ * Real.sinc (σ * y)) ^ 2
          = Real.sqrt (2 / Real.pi) ^ 2 * σ ^ 2 * Real.sinc (σ * y) ^ 2 := by ring
        _ = 2 * σ * (σ / Real.pi * Real.sinc (σ * y) ^ 2) := by rw [hsq]; ring
    have hmul_int : Integrable (fun y : ℝ ↦ (2 * σ) * fejerDensity σ y) volume :=
      hnorm_int.congr hae
    have hdiv := hmul_int.const_mul (2 * σ)⁻¹
    refine hdiv.congr (ae_of_all _ fun y ↦ ?_)
    dsimp; field_simp [hσ.ne']
  refine ⟨hf_int, ?_⟩
  have hparseval : ⟪U G₁, U G₂⟫_ℂ = ⟪G₁, G₂⟫_ℂ := U.inner_map_map G₁ G₂
  rw [L2.inner_def, L2.inner_def] at hparseval
  have hlhs : (∫ y : ℝ, ⟪(U G₁) y, (U G₂) y⟫_ℂ) =
      ((2 * σ : ℝ) : ℂ) * ∫ y : ℝ, Complex.exp (Complex.I * (u : ℂ) * y) *
        (fejerDensity σ y : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hU₁, hU₂] with y hy1 hy2
    rw [hy1, hy2, RCLike.inner_apply, Complex.conj_ofReal, fejerDensity]
    have hsq : Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi) = 2 / Real.pi :=
      Real.mul_self_sqrt (by positivity)
    set s := Real.sinc (σ * y)
    have hreal : (Real.sqrt (2 / Real.pi) * σ * s) * (Real.sqrt (2 / Real.pi) * σ * s) =
        (2 * σ) * (σ / Real.pi * s ^ 2) := by
      calc
        (Real.sqrt (2 / Real.pi) * σ * s) * (Real.sqrt (2 / Real.pi) * σ * s)
          = (Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi)) * σ ^ 2 * s ^ 2 := by ring
        _ = (2 * σ) * (σ / Real.pi * s ^ 2) := by rw [hsq]; ring
    calc
      Complex.exp (Complex.I * (u : ℂ) * y) *
          ((Real.sqrt (2 / Real.pi) * σ * s : ℝ) : ℂ) *
          ((Real.sqrt (2 / Real.pi) * σ * s : ℝ) : ℂ)
        = Complex.exp (Complex.I * (u : ℂ) * y) *
            (((Real.sqrt (2 / Real.pi) * σ * s) *
              (Real.sqrt (2 / Real.pi) * σ * s) : ℝ) : ℂ) := by
            push_cast; ring
      _ = ((2 * σ : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (u : ℂ) * y) * ((σ / Real.pi * s ^ 2 : ℝ) : ℂ)) := by
            rw [hreal]; push_cast; ring
  have hrhs : (∫ ξ : ℝ, ⟪G₁ ξ, G₂ ξ⟫_ℂ) =
      ((volume.real (Set.Icc (-σ) σ ∩ Set.Icc (-σ + u) (σ + u)) : ℝ) : ℂ) := by
    have hcongr : (fun ξ : ℝ ↦ ⟪G₁ ξ, G₂ ξ⟫_ℂ) =ᵐ[volume]
        Set.indicator (Set.Icc (-σ) σ ∩ Set.Icc (-σ + u) (σ + u)) (fun _ ↦ (1 : ℂ)) := by
      filter_upwards [hg₁_lp.coeFn_toLp, hg₂_lp.coeFn_toLp] with ξ h1 h2
      rw [h1, h2]
      change ⟪Set.indicator (Set.Icc (-σ) σ) (fun _ ↦ (1 : ℂ)) ξ,
        Set.indicator (Set.Icc (-σ + u) (σ + u)) (fun _ ↦ (1 : ℂ)) ξ⟫_ℂ = _
      by_cases hm1 : ξ ∈ Set.Icc (-σ) σ <;> by_cases hm2 : ξ ∈ Set.Icc (-σ + u) (σ + u) <;>
        simp [hm1, hm2]
    rw [integral_congr_ae hcongr,
      integral_indicator (measurableSet_Icc.inter measurableSet_Icc),
      setIntegral_const, Complex.real_smul, mul_one]
  rw [hlhs, hrhs] at hparseval
  have h2σ_ne : ((2 * σ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  calc
    ∫ y : ℝ, Complex.exp (Complex.I * (u : ℂ) * y) * (fejerDensity σ y : ℂ)
      = ((2 * σ : ℝ) : ℂ)⁻¹ *
          (((2 * σ : ℝ) : ℂ) *
            ∫ y : ℝ, Complex.exp (Complex.I * (u : ℂ) * y) * (fejerDensity σ y : ℂ)) := by
          rw [inv_mul_cancel_left₀ h2σ_ne]
    _ = ((2 * σ : ℝ) : ℂ)⁻¹ *
          ((volume.real (Set.Icc (-σ) σ ∩ Set.Icc (-σ + u) (σ + u)) : ℝ) : ℂ) := by
          rw [hparseval]
    _ = (((2 * σ)⁻¹ *
          volume.real (Set.Icc (-σ) σ ∩ Set.Icc (-σ + u) (σ + u)) : ℝ) : ℂ) := by
          push_cast; rfl

/-- Total integral `∫ fejerDensity σ y dy = 1` for `σ > 0`. -/
theorem integral_fejerDensity {σ : ℝ} (hσ : 0 < σ) :
    ∫ y : ℝ, fejerDensity σ y = 1 := by
  obtain ⟨_, heval⟩ := integral_exp_mul_fejerDensity_eq hσ 0
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, add_zero,
    Set.inter_self] at heval
  have hcast : (∫ y : ℝ, (fejerDensity σ y : ℂ)) = ((∫ y : ℝ, fejerDensity σ y : ℝ) : ℂ) :=
    integral_ofReal
  rw [hcast] at heval
  have hre := congrArg Complex.re heval
  simp only [Complex.ofReal_re] at hre
  rw [hre, Real.volume_real_Icc_of_le (by linarith)]
  field_simp [hσ.ne']; ring

/-- `fejerMeasure σ` is a genuine Borel probability measure on `ℝ` whenever `σ > 0`. -/
theorem isProbabilityMeasure_fejerMeasure {σ : ℝ} (hσ : 0 < σ) :
    IsProbabilityMeasure (fejerMeasure σ) := by
  rw [isProbabilityMeasure_iff, fejerMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  obtain ⟨hf_int, -⟩ := integral_exp_mul_fejerDensity_eq hσ 0
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ (fejerDensity_nonneg hσ.le)),
    integral_fejerDensity hσ, ENNReal.ofReal_one]

/-- **Band-limited frequency annihilation**: whenever `2 * σ ≤ |u|` (`σ > 0`),
`∫ e^{i u y} d(fejerMeasure σ)(y) = 0`. -/
theorem integral_exp_fejerMeasure_eq_zero {σ u : ℝ} (hσ : 0 < σ) (hu : 2 * σ ≤ |u|) :
    ∫ y : ℝ, Complex.exp (Complex.I * (u : ℂ) * y) ∂fejerMeasure σ = 0 := by
  have hmeas : Measurable (fun y : ℝ ↦ ENNReal.ofReal (fejerDensity σ y)) :=
    ENNReal.measurable_ofReal.comp (continuous_fejerDensity σ).measurable
  rw [fejerMeasure, integral_withDensity_eq_integral_toReal_smul hmeas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hsmul : (fun y : ℝ ↦ (ENNReal.ofReal (fejerDensity σ y)).toReal •
        Complex.exp (Complex.I * (u : ℂ) * y)) =
      fun y : ℝ ↦ Complex.exp (Complex.I * (u : ℂ) * y) * (fejerDensity σ y : ℂ) := by
    ext y
    rw [ENNReal.toReal_ofReal (fejerDensity_nonneg hσ.le y), Complex.real_smul, mul_comm]
  rw [hsmul, (integral_exp_mul_fejerDensity_eq hσ u).2]
  have hinter_sub : Set.Icc (-σ) σ ∩ Set.Icc (-σ + u) (σ + u) ⊆
      if 0 ≤ u then {σ} else {-σ} := by
    intro ξ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    split_ifs with hsign
    · have hu' : 2 * σ ≤ u := by rwa [abs_of_nonneg hsign] at hu
      exact Set.mem_singleton_iff.mpr (by linarith)
    · have hu' : 2 * σ ≤ -u := by rwa [abs_of_neg (lt_of_not_ge hsign)] at hu
      exact Set.mem_singleton_iff.mpr (by linarith)
  have hvol_zero : volume (Set.Icc (-σ) σ ∩ Set.Icc (-σ + u) (σ + u)) = 0 := by
    refine measure_mono_null hinter_sub ?_
    split_ifs <;> simp
  simp [measureReal_def, hvol_zero]

/-- Band-limited phase probability measure `jcPhaseMeasure p = fejerMeasure (p.spectralGap / 3)` on
`ℝ`, whose Fourier transform vanishes at all nonzero spectral gaps inside `H₁` and `H₂`. -/
def JCParams.jcPhaseMeasure (p : JCParams) : Measure ℝ :=
  fejerMeasure (p.spectralGap / 3)

/-- Definitional unfolding of `JCParams.jcPhaseMeasure`. -/
theorem JCParams.jcPhaseMeasure_def (p : JCParams) :
    p.jcPhaseMeasure = fejerMeasure (p.spectralGap / 3) :=
  rfl

/-- `jcPhaseMeasure` is a Borel probability measure on `ℝ`. -/
instance JCParams.instIsProbabilityMeasureJcPhaseMeasure (p : JCParams) :
    IsProbabilityMeasure p.jcPhaseMeasure :=
  isProbabilityMeasure_fejerMeasure (by linarith [p.spectralGap_pos])

/-- Orthogonal phase integration for any frequency `u` with `p.spectralGap ≤ |u|` (including all
off-diagonal gaps `J_j - J_k` and `S_{j + K₀} - S_{k + K₀}` for `j ≠ k`). -/
theorem JCParams.integral_exp_jcPhaseMeasure_eq_zero (p : JCParams) {u : ℝ}
    (hu : p.spectralGap ≤ |u|) :
    ∫ y : ℝ, Complex.exp (Complex.I * (u : ℂ) * y) ∂p.jcPhaseMeasure = 0 := by
  have hσ : 0 < p.spectralGap / 3 := by linarith [p.spectralGap_pos]
  exact integral_exp_fejerMeasure_eq_zero hσ (by linarith [p.spectralGap_pos])

/-- **Classical Gazeau–Klauder Cesàro phase mean**: for every real frequency `u ∈ ℝ`,
`lim_{T → +∞} (2 T)⁻¹ ∫_{-T}^T e^{i u y} dy = (if u = 0 then 1 else 0)`. -/
theorem tendsto_cesaro_exp_mul (u : ℝ) :
    Tendsto
      (fun T : ℝ ↦ ((2 * T : ℝ) : ℂ)⁻¹ * ∫ y in (-T)..T, Complex.exp (Complex.I * (u : ℂ) * y))
      atTop (𝓝 (if u = 0 then 1 else 0)) := by
  by_cases hu : u = 0
  · subst hu
    simp only [↓reduceIte, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_neg_eq_add, Complex.real_smul, mul_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    have h2T : ((2 * T : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    rw [show ((T + T : ℝ) : ℂ) = ((2 * T : ℝ) : ℂ) by push_cast; ring, inv_mul_cancel₀ h2T]
  · simp only [hu, ↓reduceIte]
    have hIu : Complex.I * (u : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hu)
    have hbound : ∀ᶠ T : ℝ in atTop,
        ‖((2 * T : ℝ) : ℂ)⁻¹ * ∫ y in (-T)..T, Complex.exp (Complex.I * (u : ℂ) * y)‖ ≤
          (|u|⁻¹) * T⁻¹ := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
      let F : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * (u : ℂ) * y) / (Complex.I * (u : ℂ))
      have hderiv : ∀ y ∈ Set.uIcc (-T) T,
          HasDerivAt F (Complex.exp (Complex.I * (u : ℂ) * y)) y := fun y _ ↦ by
        have hlin : HasDerivAt (fun t : ℝ ↦ (Complex.I * (u : ℂ)) * (t : ℂ))
            (Complex.I * (u : ℂ)) y := by
          simpa [mul_comm] using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul
            (Complex.I * (u : ℂ))
        simpa [F, mul_div_cancel_right₀ _ hIu] using
          ((Complex.hasDerivAt_exp _).comp y hlin).div_const (Complex.I * (u : ℂ))
      have hint : (∫ y in (-T)..T, Complex.exp (Complex.I * (u : ℂ) * y)) = F T - F (-T) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((Complex.continuous_exp.comp (by fun_prop)).intervalIntegrable (-T) T)
      have hFT : ‖F T - F (-T)‖ ≤ 2 / |u| := by
        dsimp [F]
        rw [← sub_div, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs]
        have hn1 : ‖Complex.exp (Complex.I * (u : ℂ) * T)‖ = 1 := by
          rw [show Complex.I * (u : ℂ) * T = ((u * T : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        have hn2 : ‖Complex.exp (Complex.I * (u : ℂ) * ((-T : ℝ) : ℂ))‖ = 1 := by
          rw [show Complex.I * (u : ℂ) * ((-T : ℝ) : ℂ) = ((-(u * T) : ℝ) : ℂ) * Complex.I by
              push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        have htri : ‖Complex.exp (Complex.I * (u : ℂ) * T) -
            Complex.exp (Complex.I * (u : ℂ) * ((-T : ℝ) : ℂ))‖ ≤ 2 := by
          calc
            ‖Complex.exp (Complex.I * (u : ℂ) * T) -
                Complex.exp (Complex.I * (u : ℂ) * ((-T : ℝ) : ℂ))‖
              ≤ ‖Complex.exp (Complex.I * (u : ℂ) * T)‖ +
                  ‖Complex.exp (Complex.I * (u : ℂ) * ((-T : ℝ) : ℂ))‖ := norm_sub_le _ _
            _ = 2 := by rw [hn1, hn2]; norm_num
        exact div_le_div_of_nonneg_right htri (abs_nonneg u)
      rw [hint, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc
        (2 * T)⁻¹ * ‖F T - F (-T)‖ ≤ (2 * T)⁻¹ * (2 / |u|) :=
          mul_le_mul_of_nonneg_left hFT (by positivity)
        _ = |u|⁻¹ * T⁻¹ := by field_simp [hT.ne', abs_ne_zero.mpr hu]
    refine squeeze_zero_norm' hbound ?_
    simpa [mul_zero] using (tendsto_const_nhds (x := |u|⁻¹)).mul tendsto_inv_atTop_zero

end PhaseMeasures

end Papers.arxiv_2403_06733

end
