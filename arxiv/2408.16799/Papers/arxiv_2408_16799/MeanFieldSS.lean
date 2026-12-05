module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takashi Takahashi, "Replica Analysis for Ensemble Techniques in Variable Selection",
arXiv:2408.16799 (v1), https://arxiv.org/abs/2408.16799 (published in J. Phys. Soc. Jpn. 94,
031011 (2025), DOI: 10.7566/JPSJ.94.031011). Original paper copyright (c) 2024 Takashi Takahashi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2408_16799.SingleBodySS

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Mean-Field Self-Consistent Equations for Stability Selection (Section 4.1)

Formalization of the stability selection (SS) mean-field self-consistent equations and structural
invariants in Section 4.1 (`main.tex`, `arXiv:2408.16799v1`,
lines 510–554) of Takashi Takahashi, *Replica Analysis for Ensemble Techniques in Variable
Selection*, together with an exact closed-form unregularized (`λ = 0`) solution witnessing joint
non-vacuity.

## Main declarations

- **Self-consistent equations & structural invariants**: `SatisfiesSSSelfConsistentEqs`,
  `satisfiesSSSelfConsistentEqs_def`, `ssSelfConsistent_qHat_eq_mHat`,
  `ssSelfConsistent_qHat_pos`, `ssSelfConsistent_mse_eq`, `ssSelfConsistent_mse_nonneg`,
  `ssSelfConsistent_v_nonneg`, `ssSelfConsistent_chiHat_nonneg`,
  `ssSelfConsistent_vHat_nonneg`, `ssSelfConsistent_chiHat_pos`, `ssSelfConsistent_vHat_pos`,
  `ssSelfConsistent_qHat_mul_chi_eq`, `ssSelfConsistent_chi_mem_Icc`.
- **Closed-form unregularized solution & non-vacuity**: `exists_ssSelfConsistent_lam_zero`,
  `exists_nontrivial_ssSelfConsistent_witness`.

## Source correspondence

Source: `main.tex` (`arXiv:2408.16799v1`, Section 4.1,
lines 510–554):

- Eqs. `\eqref{eq: self-consistent ss qhat}`–`\eqref{eq: self-consistent ss v}` (lines 510–534):
  `SatisfiesSSSelfConsistentEqs`, `ssSelfConsistent_qHat_eq_mHat`, `ssSelfConsistent_qHat_pos`,
  `ssSelfConsistent_mse_eq`, `ssSelfConsistent_mse_nonneg`, `ssSelfConsistent_qHat_mul_chi_eq`,
  `ssSelfConsistent_chi_mem_Icc`, `ssSelfConsistent_v_nonneg`, `ssSelfConsistent_chiHat_nonneg`,
  `ssSelfConsistent_vHat_nonneg`, `ssSelfConsistent_chiHat_pos`, `ssSelfConsistent_vHat_pos`,
  `exists_ssSelfConsistent_lam_zero`, `exists_nontrivial_ssSelfConsistent_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_16799

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ## SS Self-Consistent Equations and Structural Theorems (Eqs. 510–534) -/

section SelfConsistentEquations

/-- Predicate expressing that $(\widehat{Q}, \widehat{m}, \widehat{\chi}, \widehat{v},
q, m, \chi, v)$ solves the stability selection mean-field self-consistent equations (Eqs. 500–534)
for sampling ratio $\alpha$, sparsity $\rho$, noise variance $\Delta$, regularization $\lambda$,
and bootstrap resampling rate $\mu_B$. -/
def SatisfiesSSSelfConsistentEqs (α ρ Δ lam : ℝ) (μB : NNReal)
    (qHat mHat chiHat vHat q m χ v : ℝ) : Prop :=
  let f₁ := ssPoissonF1 μB χ
  let f₂ := ssPoissonF2 μB χ
  let γ := ProbabilityTheory.gaussianReal 0 1
  let μOuter := γ.prod (gaussBernoulliMeasure ρ)
  let μFull := μOuter.prod γ
  (qHat = mHat ∧ qHat = α * f₁) ∧
  chiHat = α * f₁ ^ 2 * (q - 2 * m + ρ + Δ) ∧
  vHat = α * ((f₂ - f₁ ^ 2) * (q - 2 * m + ρ + Δ) + v * f₂) ∧
  q = ∫ p : ℝ × ℝ,
    (∫ η : ℝ, ssEffectiveEstimator qHat mHat chiHat vHat lam p.1 p.2 η ∂γ) ^ 2 ∂μOuter ∧
  m = ∫ p : (ℝ × ℝ) × ℝ,
    p.1.2 * ssEffectiveEstimator qHat mHat chiHat vHat lam p.1.1 p.1.2 p.2 ∂μFull ∧
  χ = ∫ p : (ℝ × ℝ) × ℝ,
    deriv (fun x ↦ singleBodyEstimator qHat x lam)
      (ssLocalField mHat chiHat vHat p.1.1 p.1.2 p.2) ∂μFull ∧
  v = ∫ p : ℝ × ℝ,
    ((∫ η : ℝ, ssEffectiveEstimator qHat mHat chiHat vHat lam p.1 p.2 η ^ 2 ∂γ) -
     (∫ η : ℝ, ssEffectiveEstimator qHat mHat chiHat vHat lam p.1 p.2 η ∂γ) ^ 2) ∂μOuter

/-- Defining formula for `Papers.arxiv_2408_16799.SatisfiesSSSelfConsistentEqs`. -/
lemma satisfiesSSSelfConsistentEqs_def (α ρ Δ lam : ℝ) (μB : NNReal)
    (qHat mHat chiHat vHat q m χ v : ℝ) :
    SatisfiesSSSelfConsistentEqs α ρ Δ lam μB qHat mHat chiHat vHat q m χ v ↔
      (qHat = mHat ∧ qHat = α * ssPoissonF1 μB χ) ∧
      chiHat = α * ssPoissonF1 μB χ ^ 2 * (q - 2 * m + ρ + Δ) ∧
      vHat = α * ((ssPoissonF2 μB χ - ssPoissonF1 μB χ ^ 2) * (q - 2 * m + ρ + Δ) +
        v * ssPoissonF2 μB χ) ∧
      q = ∫ p : ℝ × ℝ,
        (∫ η : ℝ, ssEffectiveEstimator qHat mHat chiHat vHat lam p.1 p.2 η
          ∂(gaussianReal 0 1)) ^ 2 ∂((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) ∧
      m = ∫ p : (ℝ × ℝ) × ℝ,
        p.1.2 * ssEffectiveEstimator qHat mHat chiHat vHat lam p.1.1 p.1.2 p.2
        ∂(((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)).prod (gaussianReal 0 1)) ∧
      χ = ∫ p : (ℝ × ℝ) × ℝ,
        deriv (fun x ↦ singleBodyEstimator qHat x lam)
          (ssLocalField mHat chiHat vHat p.1.1 p.1.2 p.2)
        ∂(((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)).prod (gaussianReal 0 1)) ∧
      v = ∫ p : ℝ × ℝ,
        ((∫ η : ℝ, ssEffectiveEstimator qHat mHat chiHat vHat lam p.1 p.2 η ^ 2
            ∂(gaussianReal 0 1)) -
         (∫ η : ℝ, ssEffectiveEstimator qHat mHat chiHat vHat lam p.1 p.2 η
            ∂(gaussianReal 0 1)) ^ 2)
        ∂((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) :=
  Iff.rfl

private lemma integrable_gaussBernoulliMeasure (ρ : ℝ) {f : ℝ → ℝ}
    (hf : Integrable f (gaussianReal 0 1)) : Integrable f (gaussBernoulliMeasure ρ) := by
  have hdirac : Integrable f (Measure.dirac (0 : ℝ)) := integrable_dirac (by simp)
  rw [gaussBernoulliMeasure_def]
  exact (hf.smul_measure ENNReal.ofReal_ne_top).add_measure
    (hdirac.smul_measure ENNReal.ofReal_ne_top)

private lemma integrable_sq_gaussianReal : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
  have hmem2 : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  simpa only [Real.norm_eq_abs, sq_abs] using
    (memLp_two_iff_integrable_sq_norm hmem2.aestronglyMeasurable).mp hmem2

private lemma integral_sq_gaussianReal_eq_one :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hv
  simpa only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] using hv

private lemma integrable_id_gaussianReal : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 1).integrable le_rfl

private lemma abs_ssEffectiveEstimator_le (qHat mHat chiHat vHat lam ξ w₀ η : ℝ) :
    |ssEffectiveEstimator qHat mHat chiHat vHat lam ξ w₀ η| ≤
      2 * |1 / qHat| *
        (|mHat| * |w₀| + |Real.sqrt chiHat| * |ξ| + |Real.sqrt vHat| * |η| + |lam|) := by
  rw [ssEffectiveEstimator_def, singleBodyEstimator_def, abs_mul, Real.softThreshold_def]
  set h : ℝ := ssLocalField mHat chiHat vHat ξ w₀ η
  have h1 : |max (h - lam) 0| ≤ |h| + |lam| := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (abs_sub h lam)) (by positivity)
  have h2 : |max (-h - lam) 0| ≤ |h| + |lam| := by
    rw [abs_of_nonneg (le_max_right _ _)]
    have hle : |-h - lam| ≤ |h| + |lam| := by simpa only [abs_neg] using abs_sub (-h) lam
    exact max_le ((le_abs_self _).trans hle) (by positivity)
  have hh : |h| ≤ |mHat| * |w₀| + |Real.sqrt chiHat| * |ξ| + |Real.sqrt vHat| * |η| := by
    dsimp only [h]; rw [ssLocalField_def]
    calc |mHat * w₀ + Real.sqrt chiHat * ξ + Real.sqrt vHat * η|
        ≤ |mHat * w₀ + Real.sqrt chiHat * ξ| + |Real.sqrt vHat * η| := abs_add_le _ _
      _ ≤ (|mHat * w₀| + |Real.sqrt chiHat * ξ|) + |Real.sqrt vHat * η| := by
          gcongr; exact abs_add_le _ _
      _ = |mHat| * |w₀| + |Real.sqrt chiHat| * |ξ| + |Real.sqrt vHat| * |η| := by
          rw [abs_mul, abs_mul, abs_mul]
  calc |1 / qHat| * |max (h - lam) 0 - max (-h - lam) 0|
      ≤ |1 / qHat| * (|max (h - lam) 0| + |max (-h - lam) 0|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
    _ ≤ |1 / qHat| * (2 * (|h| + |lam|)) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ ≤ 2 * |1 / qHat| *
        (|mHat| * |w₀| + |Real.sqrt chiHat| * |ξ| + |Real.sqrt vHat| * |η| + |lam|) := by
          nlinarith [abs_nonneg (1 / qHat)]

private lemma integrable_ssEffectiveEstimator_sq_full {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (qHat mHat chiHat vHat lam : ℝ) :
    Integrable (fun q : (ℝ × ℝ) × ℝ ↦
      ssEffectiveEstimator qHat mHat chiHat vHat lam q.1.1 q.1.2 q.2 ^ 2)
      (((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)).prod (gaussianReal 0 1)) := by
  have hprob_gb : IsProbabilityMeasure (gaussBernoulliMeasure ρ) :=
    isProbabilityMeasure_gaussBernoulliMeasure hρ
  let γ := gaussianReal 0 1
  let μOuter := γ.prod (gaussBernoulliMeasure ρ)
  let μFull := μOuter.prod γ
  have hξ2 : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1 ^ 2) μFull :=
    (integrable_sq_gaussianReal.comp_fst (gaussBernoulliMeasure ρ)).comp_fst γ
  have hw2 : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ q.1.2 ^ 2) μFull :=
    ((integrable_gaussBernoulliMeasure ρ integrable_sq_gaussianReal).comp_snd γ).comp_fst γ
  have hη2 : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ q.2 ^ 2) μFull :=
    integrable_sq_gaussianReal.comp_snd μOuter
  let M : ℝ := max (max |mHat| |Real.sqrt chiHat|) (max |Real.sqrt vHat| |lam|)
  let C : ℝ := 2 * |1 / qHat| * M
  have hC : 0 ≤ C := by positivity
  let bound : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ 4 * C ^ 2 * (q.1.1 ^ 2 + q.1.2 ^ 2 + q.2 ^ 2 + 1)
  have hbound_int : Integrable bound μFull :=
    (((hξ2.add hw2).add hη2).add (integrable_const 1)).const_mul (4 * C ^ 2)
  refine hbound_int.mono'
    ((measurable_ssEffectiveEstimator qHat mHat chiHat vHat lam).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun q ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hm : |mHat| ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hchi : |Real.sqrt chiHat| ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hv : |Real.sqrt vHat| ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hlam_le : |lam| ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hlin : |mHat| * |q.1.2| + |Real.sqrt chiHat| * |q.1.1| + |Real.sqrt vHat| * |q.2| + |lam| ≤
      M * (|q.1.1| + |q.1.2| + |q.2| + 1) := by
    nlinarith [mul_le_mul_of_nonneg_right hm (abs_nonneg q.1.2),
      mul_le_mul_of_nonneg_right hchi (abs_nonneg q.1.1),
      mul_le_mul_of_nonneg_right hv (abs_nonneg q.2)]
  have hle_sum : |ssEffectiveEstimator qHat mHat chiHat vHat lam q.1.1 q.1.2 q.2| ≤
      C * (|q.1.1| + |q.1.2| + |q.2| + 1) :=
    (abs_ssEffectiveEstimator_le qHat mHat chiHat vHat lam q.1.1 q.1.2 q.2).trans
      (by dsimp only [C]; nlinarith [abs_nonneg (1 / qHat)])
  have hsq4 : (|q.1.1| + |q.1.2| + |q.2| + 1) ^ 2 ≤ 4 * (q.1.1 ^ 2 + q.1.2 ^ 2 + q.2 ^ 2 + 1) := by
    nlinarith [sq_nonneg (|q.1.1| - |q.1.2|), sq_nonneg (|q.1.1| - |q.2|),
      sq_nonneg (|q.1.1| - 1), sq_nonneg (|q.1.2| - |q.2|), sq_nonneg (|q.1.2| - 1),
      sq_nonneg (|q.2| - 1), sq_abs q.1.1, sq_abs q.1.2, sq_abs q.2]
  calc ssEffectiveEstimator qHat mHat chiHat vHat lam q.1.1 q.1.2 q.2 ^ 2
      = |ssEffectiveEstimator qHat mHat chiHat vHat lam q.1.1 q.1.2 q.2| ^ 2 := (sq_abs _).symm
    _ ≤ (C * (|q.1.1| + |q.1.2| + |q.2| + 1)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle_sum 2
    _ ≤ bound q := by dsimp only [bound]; nlinarith [sq_nonneg C]

private lemma integrable_snd_mul_ssEffectiveEstimator_full {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (qHat mHat chiHat vHat lam : ℝ) :
    Integrable (fun q : (ℝ × ℝ) × ℝ ↦
      q.1.2 * ssEffectiveEstimator qHat mHat chiHat vHat lam q.1.1 q.1.2 q.2)
      (((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)).prod (gaussianReal 0 1)) := by
  have hprob_gb : IsProbabilityMeasure (gaussBernoulliMeasure ρ) :=
    isProbabilityMeasure_gaussBernoulliMeasure hρ
  let γ := gaussianReal 0 1
  let μFull := (γ.prod (gaussBernoulliMeasure ρ)).prod γ
  have hw2 : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ q.1.2 ^ 2) μFull :=
    ((integrable_gaussBernoulliMeasure ρ integrable_sq_gaussianReal).comp_snd γ).comp_fst γ
  refine (hw2.add (integrable_ssEffectiveEstimator_sq_full hρ qHat mHat chiHat vHat lam)).mono'
    ((measurable_snd.comp measurable_fst).mul
      (measurable_ssEffectiveEstimator qHat mHat chiHat vHat lam)).aestronglyMeasurable
    (ae_of_all _ fun q ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  change |q.1.2| * |ssEffectiveEstimator qHat mHat chiHat vHat lam q.1.1 q.1.2 q.2| ≤
    q.1.2 ^ 2 + ssEffectiveEstimator qHat mHat chiHat vHat lam q.1.1 q.1.2 q.2 ^ 2
  nlinarith [sq_nonneg (|q.1.2| - |ssEffectiveEstimator qHat mHat chiHat vHat lam q.1.1 q.1.2 q.2|),
    sq_abs q.1.2, sq_abs (ssEffectiveEstimator qHat mHat chiHat vHat lam q.1.1 q.1.2 q.2)]

private lemma inner_sq_sub_integral_sq_eq (qHat mHat chiHat vHat lam ξ w₀ : ℝ) :
    ∫ η : ℝ, (ssEffectiveEstimator qHat mHat chiHat vHat lam ξ w₀ η -
      ∫ η' : ℝ, ssEffectiveEstimator qHat mHat chiHat vHat lam ξ w₀ η' ∂(gaussianReal 0 1)) ^ 2
      ∂(gaussianReal 0 1) =
      (∫ η : ℝ, ssEffectiveEstimator qHat mHat chiHat vHat lam ξ w₀ η ^ 2 ∂(gaussianReal 0 1)) -
        (∫ η : ℝ, ssEffectiveEstimator qHat mHat chiHat vHat lam ξ w₀ η
          ∂(gaussianReal 0 1)) ^ 2 := by
  let W : ℝ → ℝ := fun η ↦ ssEffectiveEstimator qHat mHat chiHat vHat lam ξ w₀ η
  let mbar : ℝ := ∫ η : ℝ, W η ∂(gaussianReal 0 1)
  have hmeas : Measurable W :=
    (measurable_ssEffectiveEstimator qHat mHat chiHat vHat lam).comp
      ((measurable_const (a := (ξ, w₀))).prodMk measurable_id')
  let A : ℝ := 2 * |1 / qHat| * |Real.sqrt vHat|
  let B : ℝ := 2 * |1 / qHat| * (|mHat| * |w₀| + |Real.sqrt chiHat| * |ξ| + |lam|)
  have h1 : Integrable W (gaussianReal 0 1) := by
    let b1 : ℝ → ℝ := fun η ↦ A * |η| + B
    have hb1 : Integrable b1 (gaussianReal 0 1) :=
      ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul A).add (integrable_const B)
    refine hb1.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun η ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [b1, A, B]
    linarith [abs_ssEffectiveEstimator_le qHat mHat chiHat vHat lam ξ w₀ η]
  have h2 : Integrable (fun η ↦ W η ^ 2) (gaussianReal 0 1) := by
    let b2 : ℝ → ℝ := fun η ↦ 2 * A ^ 2 * η ^ 2 + 2 * B ^ 2
    have hb2 : Integrable b2 (gaussianReal 0 1) :=
      (integrable_sq_gaussianReal.const_mul (2 * A ^ 2)).add (integrable_const (2 * B ^ 2))
    refine hb2.mono' (hmeas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun η ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have habs : |W η| ≤ A * |η| + B := by
      dsimp only [A, B]; linarith [abs_ssEffectiveEstimator_le qHat mHat chiHat vHat lam ξ w₀ η]
    have hsq : (|W η|) ^ 2 ≤ (A * |η| + B) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    dsimp only [b2]; nlinarith [sq_abs (W η), sq_abs η, sq_nonneg (A * |η| - B)]
  have hexp : (fun η ↦ (W η - mbar) ^ 2) = fun η ↦ (W η ^ 2 - 2 * mbar * W η) + mbar ^ 2 := by
    ext η; ring
  have hsub_int : Integrable (fun η ↦ W η ^ 2 - 2 * mbar * W η) (gaussianReal 0 1) :=
    h2.sub (h1.const_mul (2 * mbar))
  have hsub : ∫ η : ℝ, (W η ^ 2 - 2 * mbar * W η) ∂(gaussianReal 0 1) =
      (∫ η : ℝ, W η ^ 2 ∂(gaussianReal 0 1)) - 2 * mbar ^ 2 := by
    rw [integral_sub h2 (h1.const_mul (2 * mbar)), integral_const_mul]
    change (∫ η : ℝ, W η ^ 2 ∂(gaussianReal 0 1)) - 2 * mbar * mbar = _; ring
  rw [hexp, integral_add hsub_int (integrable_const (mbar ^ 2)), hsub,
    integral_const, probReal_univ, one_smul]
  ring

/-- Every solution of `SatisfiesSSSelfConsistentEqs` satisfies $\widehat{Q} = \widehat{m}$. -/
theorem ssSelfConsistent_qHat_eq_mHat {α ρ Δ lam : ℝ} {μB : NNReal}
    {qHat mHat chiHat vHat q m χ v : ℝ}
    (hsol : SatisfiesSSSelfConsistentEqs α ρ Δ lam μB qHat mHat chiHat vHat q m χ v) :
    qHat = mHat :=
  hsol.1.1

/-- For $\alpha > 0$, $\mu_B > 0$, and $\chi \ge 0$, every solution of
`SatisfiesSSSelfConsistentEqs` has $\widehat{Q} > 0$. -/
theorem ssSelfConsistent_qHat_pos {α ρ Δ lam : ℝ} {μB : NNReal}
    {qHat mHat chiHat vHat q m χ v : ℝ}
    (hα : 0 < α) (hμ : 0 < μB) (hχ : 0 ≤ χ)
    (hsol : SatisfiesSSSelfConsistentEqs α ρ Δ lam μB qHat mHat chiHat vHat q m χ v) :
    0 < qHat := by
  rw [hsol.1.2]
  exact mul_pos hα (ssPoissonF1_pos hμ hχ)

/-- **Exact mean-squared-error identity**: for $\rho \in [0, 1]$ and any solution of
`SatisfiesSSSelfConsistentEqs`, $q - 2m + \rho =
\mathbb{E}_{\xi, w_0}[(\mathbb{E}_\eta[\hat{\mathsf{w}}_{\mathrm{SS}}(\xi, w_0, \eta)] -
w_0)^2]$. -/
theorem ssSelfConsistent_mse_eq {α ρ Δ lam : ℝ} {μB : NNReal}
    {qHat mHat chiHat vHat q m χ v : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (hsol : SatisfiesSSSelfConsistentEqs α ρ Δ lam μB qHat mHat chiHat vHat q m χ v) :
    q - 2 * m + ρ =
      ∫ p : ℝ × ℝ,
        ((∫ η : ℝ, ssEffectiveEstimator qHat mHat chiHat vHat lam p.1 p.2 η
            ∂(gaussianReal 0 1)) - p.2) ^ 2
        ∂((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) := by
  have hprob_gb : IsProbabilityMeasure (gaussBernoulliMeasure ρ) :=
    isProbabilityMeasure_gaussBernoulliMeasure hρ
  let γ := gaussianReal 0 1
  let μOuter := γ.prod (gaussBernoulliMeasure ρ)
  let Wbar : ℝ × ℝ → ℝ := fun p ↦
    ∫ η : ℝ, ssEffectiveEstimator qHat mHat chiHat vHat lam p.1 p.2 η ∂γ
  have hWbar_sm : StronglyMeasurable Wbar :=
    StronglyMeasurable.integral_prod_right
      (measurable_ssEffectiveEstimator qHat mHat chiHat vHat lam).stronglyMeasurable
  have hsq_outer := (integrable_ssEffectiveEstimator_sq_full hρ qHat mHat chiHat vHat
    lam).integral_prod_left
  have hWbar_sq_int : Integrable (fun p : ℝ × ℝ ↦ Wbar p ^ 2) μOuter := by
    refine hsq_outer.mono' (hWbar_sm.pow 2).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hvar_nn : 0 ≤ ∫ η : ℝ, (ssEffectiveEstimator qHat mHat chiHat vHat lam p.1 p.2 η -
        Wbar p) ^ 2 ∂γ := integral_nonneg fun _ ↦ sq_nonneg _
    rw [inner_sq_sub_integral_sq_eq] at hvar_nn
    linarith
  have hm_prod : Integrable (fun p : ℝ × ℝ ↦ p.2 * Wbar p) μOuter := by
    have hfull := (integrable_snd_mul_ssEffectiveEstimator_full hρ qHat mHat chiHat vHat
      lam).integral_prod_left
    refine hfull.congr (ae_of_all _ fun p ↦ ?_)
    dsimp only [Wbar]
    exact integral_const_mul p.2 _
  have hw0_sq_int : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) μOuter :=
    (integrable_gaussBernoulliMeasure ρ integrable_sq_gaussianReal).comp_snd γ
  have hexp : (fun p : ℝ × ℝ ↦ (Wbar p - p.2) ^ 2) =
      fun p : ℝ × ℝ ↦ (Wbar p ^ 2 - 2 * (p.2 * Wbar p)) + p.2 ^ 2 := by ext p; ring
  have hq_eq : q = ∫ p : ℝ × ℝ, Wbar p ^ 2 ∂μOuter := hsol.2.2.2.1
  have hm_eq : m = ∫ p : ℝ × ℝ, p.2 * Wbar p ∂μOuter := by
    rw [hsol.2.2.2.2.1, integral_prod _
      (integrable_snd_mul_ssEffectiveEstimator_full hρ qHat mHat chiHat vHat lam)]
    congr 1 with p; exact integral_const_mul p.2 _
  have hw0_eq : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂μOuter = ρ := by
    rw [integral_fun_snd (fun w₀ : ℝ ↦ w₀ ^ 2), probReal_univ, one_smul,
      integral_sq_gaussBernoulliMeasure hρ]
  have hsub_int : Integrable (fun p : ℝ × ℝ ↦ Wbar p ^ 2 - 2 * (p.2 * Wbar p)) μOuter :=
    hWbar_sq_int.sub (hm_prod.const_mul 2)
  have hsub : ∫ p : ℝ × ℝ, (Wbar p ^ 2 - 2 * (p.2 * Wbar p)) ∂μOuter = q - 2 * m := by
    rw [integral_sub hWbar_sq_int (hm_prod.const_mul 2), integral_const_mul, ← hq_eq, ← hm_eq]
  rw [hexp, integral_add hsub_int hw0_sq_int, hsub, hw0_eq]

/-- Nonnegativity of the asymptotic MSE $q - 2m + \rho \ge 0$ for $\rho \in [0, 1]$. -/
theorem ssSelfConsistent_mse_nonneg {α ρ Δ lam : ℝ} {μB : NNReal}
    {qHat mHat chiHat vHat q m χ v : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (hsol : SatisfiesSSSelfConsistentEqs α ρ Δ lam μB qHat mHat chiHat vHat q m χ v) :
    0 ≤ q - 2 * m + ρ := by
  rw [ssSelfConsistent_mse_eq hρ hsol]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of the algorithmic variance order parameter $v \ge 0$. -/
theorem ssSelfConsistent_v_nonneg {α ρ Δ lam : ℝ} {μB : NNReal}
    {qHat mHat chiHat vHat q m χ v : ℝ}
    (hsol : SatisfiesSSSelfConsistentEqs α ρ Δ lam μB qHat mHat chiHat vHat q m χ v) :
    0 ≤ v := by
  rw [hsol.2.2.2.2.2.2]
  refine integral_nonneg fun p ↦ ?_
  rw [← inner_sq_sub_integral_sq_eq]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of $\widehat{\chi} \ge 0$ for $\alpha > 0$, $\rho \in [0, 1]$, and
$\Delta \ge 0$. -/
theorem ssSelfConsistent_chiHat_nonneg {α ρ Δ lam : ℝ} {μB : NNReal}
    {qHat mHat chiHat vHat q m χ v : ℝ} (hα : 0 < α) (hρ : ρ ∈ Set.Icc 0 1) (hΔ : 0 ≤ Δ)
    (hsol : SatisfiesSSSelfConsistentEqs α ρ Δ lam μB qHat mHat chiHat vHat q m χ v) :
    0 ≤ chiHat := by
  rw [hsol.2.1]; have hmse := ssSelfConsistent_mse_nonneg hρ hsol; positivity

/-- Nonnegativity of $\widehat{v} \ge 0$ for $\alpha > 0$, $\rho \in [0, 1]$, $\Delta \ge 0$,
and $\chi \ge 0$. -/
theorem ssSelfConsistent_vHat_nonneg {α ρ Δ lam : ℝ} {μB : NNReal}
    {qHat mHat chiHat vHat q m χ v : ℝ} (hα : 0 < α) (hρ : ρ ∈ Set.Icc 0 1) (hΔ : 0 ≤ Δ)
    (hχ : 0 ≤ χ)
    (hsol : SatisfiesSSSelfConsistentEqs α ρ Δ lam μB qHat mHat chiHat vHat q m χ v) :
    0 ≤ vHat := by
  rw [hsol.2.2.1]
  have hf := sub_nonneg.mpr (sq_ssPoissonF1_le_ssPoissonF2 μB hχ)
  have hmse : 0 ≤ q - 2 * m + ρ + Δ := add_nonneg (ssSelfConsistent_mse_nonneg hρ hsol) hΔ
  have hv := ssSelfConsistent_v_nonneg hsol
  have hf2 := ssPoissonF2_nonneg μB χ
  exact mul_nonneg hα.le (add_nonneg (mul_nonneg hf hmse) (mul_nonneg hv hf2))

/-- Strict positivity of $\widehat{\chi} > 0$ when $\alpha > 0$, $\rho \in [0, 1]$, $\Delta > 0$,
$\mu_B > 0$, and $\chi \ge 0$. -/
theorem ssSelfConsistent_chiHat_pos {α ρ Δ lam : ℝ} {μB : NNReal}
    {qHat mHat chiHat vHat q m χ v : ℝ} (hα : 0 < α) (hρ : ρ ∈ Set.Icc 0 1) (hΔ : 0 < Δ)
    (hμ : 0 < μB) (hχ : 0 ≤ χ)
    (hsol : SatisfiesSSSelfConsistentEqs α ρ Δ lam μB qHat mHat chiHat vHat q m χ v) :
    0 < chiHat := by
  rw [hsol.2.1]
  have hf1 := ssPoissonF1_pos hμ hχ
  have hmse : 0 < q - 2 * m + ρ + Δ :=
    add_pos_of_nonneg_of_pos (ssSelfConsistent_mse_nonneg hρ hsol) hΔ
  positivity

/-- Strict positivity of $\widehat{v} > 0$ when $\alpha > 0$, $\rho \in [0, 1]$, $\Delta > 0$,
$\mu_B > 0$, and $\chi \ge 0$. -/
theorem ssSelfConsistent_vHat_pos {α ρ Δ lam : ℝ} {μB : NNReal}
    {qHat mHat chiHat vHat q m χ v : ℝ} (hα : 0 < α) (hρ : ρ ∈ Set.Icc 0 1) (hΔ : 0 < Δ)
    (hμ : 0 < μB) (hχ : 0 ≤ χ)
    (hsol : SatisfiesSSSelfConsistentEqs α ρ Δ lam μB qHat mHat chiHat vHat q m χ v) :
    0 < vHat := by
  rw [hsol.2.2.1]
  have hf := sub_pos.mpr (sq_ssPoissonF1_lt_ssPoissonF2 hμ hχ)
  have hmse : 0 < q - 2 * m + ρ + Δ :=
    add_pos_of_nonneg_of_pos (ssSelfConsistent_mse_nonneg hρ hsol) hΔ
  have hv := ssSelfConsistent_v_nonneg hsol
  have hf2 := ssPoissonF2_nonneg μB χ
  exact mul_pos hα (add_pos_of_pos_of_nonneg (mul_pos hf hmse) (mul_nonneg hv hf2))

private lemma deriv_singleBodyEstimator_eq_of_ne {qHat h lam : ℝ} (hq : 0 < qHat) (hlam : 0 ≤ lam)
    (h1 : h ≠ lam) (h2 : h ≠ -lam) :
    deriv (fun x ↦ singleBodyEstimator qHat x lam) h =
      (1 / qHat) * (if singleBodyEstimator qHat h lam ≠ 0 then (1 : ℝ) else 0) := by
  have hne : |h| ≠ lam := fun heq ↦ by
    rcases (abs_eq hlam).mp heq with rfl | rfl <;> contradiction
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hzero : ¬ lam < |h| := not_lt.mpr hlt.le
    rw [(hasDerivAt_singleBodyEstimator_of_lt hlt).deriv,
      ite_eq_right (fun hn ↦ hzero ((singleBodyEstimator_ne_zero_iff hq hlam).mp hn)),
      mul_zero]
  · rw [(hasDerivAt_singleBodyEstimator_of_gt hlam hgt).deriv,
      ite_eq_left ((singleBodyEstimator_ne_zero_iff hq hlam).mpr hgt),
      mul_one]

/-- **Exact susceptibility–selection-probability identity**: for $\rho \in [0, 1]$,
$\lambda \ge 0$, $\widehat{Q} > 0$, and $\widehat{v} > 0$, any solution of
`SatisfiesSSSelfConsistentEqs` satisfies
$\widehat{Q} \chi = \mathbb{E}_{\xi, w_0}[\Pi_{\mathrm{SS}}(\xi, w_0)]$. -/
theorem ssSelfConsistent_qHat_mul_chi_eq {α ρ Δ lam : ℝ} {μB : NNReal}
    {qHat mHat chiHat vHat q m χ v : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (hlam : 0 ≤ lam)
    (hqHat : 0 < qHat) (hvHat : 0 < vHat)
    (hsol : SatisfiesSSSelfConsistentEqs α ρ Δ lam μB qHat mHat chiHat vHat q m χ v) :
    qHat * χ =
      ∫ p : ℝ × ℝ, ssSelectionProb qHat mHat chiHat vHat lam p.1 p.2
        ∂((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) := by
  have hprob_gb : IsProbabilityMeasure (gaussBernoulliMeasure ρ) :=
    isProbabilityMeasure_gaussBernoulliMeasure hρ
  let γ : Measure ℝ := gaussianReal 0 1
  let μOuter : Measure (ℝ × ℝ) := γ.prod (gaussBernoulliMeasure ρ)
  let μFull : Measure ((ℝ × ℝ) × ℝ) := μOuter.prod γ
  have hnull : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
  have hσ : 0 < Real.sqrt vHat := Real.sqrt_pos.mpr hvHat
  let g : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
    (1 / qHat) * (if ssEffectiveEstimator qHat mHat chiHat vHat lam q.1.1 q.1.2 q.2 ≠ 0
      then (1 : ℝ) else 0)
  have hg_meas : Measurable g :=
    measurable_const.mul (Measurable.ite ((measurableSet_singleton 0).compl.preimage
      (measurable_ssEffectiveEstimator qHat mHat chiHat vHat lam))
      measurable_const measurable_const)
  have hg_int : Integrable g μFull :=
    Integrable.of_bound hg_meas.aestronglyMeasurable (1 / qHat) (ae_of_all _ fun q ↦ by
      dsimp only [g]; rw [norm_mul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hqHat)]
      split_ifs
      · rw [norm_one, mul_one]
      · rw [norm_zero, mul_zero]; exact (one_div_pos.mpr hqHat).le)
  let bad : Set ((ℝ × ℝ) × ℝ) := {q | ssLocalField mHat chiHat vHat q.1.1 q.1.2 q.2 = lam ∨
    ssLocalField mHat chiHat vHat q.1.1 q.1.2 q.2 = -lam}
  have hbad_meas : MeasurableSet bad := by
    have hlf : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
        ssLocalField mHat chiHat vHat q.1.1 q.1.2 q.2) :=
      (continuous_ssLocalField mHat chiHat vHat).measurable
    exact (measurableSet_singleton lam).preimage hlf |>.union
      ((measurableSet_singleton (-lam)).preimage hlf)
  have hbad_fiber : ∀ p : ℝ × ℝ, γ (Prod.mk p ⁻¹' bad) = 0 := fun p ↦ by
    let μ : ℝ := mHat * p.2 + Real.sqrt chiHat * p.1
    let σ : ℝ := Real.sqrt vHat
    have hsub : Prod.mk p ⁻¹' bad = {(lam - μ) / σ, (-lam - μ) / σ} := by
      ext η
      simp only [Set.mem_preimage, bad, Set.mem_ofPred_eq, ssLocalField_def, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro (h | h) <;> [left; right] <;>
          exact (eq_div_iff hσ.ne').mpr (by dsimp only [μ, σ]; linarith)
      · rintro (rfl | rfl) <;> [left; right] <;>
          · dsimp only [μ, σ]; field_simp [hσ.ne']; ring
    have hsing : ∀ x : ℝ, γ {x} = 0 := fun x ↦ measure_singleton (μ := gaussianReal 0 1) x
    rw [hsub]
    have hle : γ ({(lam - μ) / σ} ∪ {(-lam - μ) / σ}) ≤ 0 :=
      (measure_union_le {(lam - μ) / σ} {(-lam - μ) / σ}).trans_eq
        (by rw [hsing, hsing, add_zero])
    exact nonpos_iff_eq_zero.mp hle
  have hbad_null : μFull bad = 0 := by
    rw [Measure.prod_apply hbad_meas]; simp_rw [hbad_fiber, lintegral_zero]
  have hae : (fun q : (ℝ × ℝ) × ℝ ↦
      deriv (fun x ↦ singleBodyEstimator qHat x lam)
        (ssLocalField mHat chiHat vHat q.1.1 q.1.2 q.2)) =ᵐ[μFull] g := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun q hq ↦ ?_) hbad_null
    by_contra hnbad
    simp only [Set.mem_ofPred_eq, bad, not_or] at hnbad
    exact hq (deriv_singleBodyEstimator_eq_of_ne hqHat hlam hnbad.1 hnbad.2)
  have hχ_eq : χ = ∫ p : ℝ × ℝ, (1 / qHat) * ssSelectionProb qHat mHat chiHat vHat lam p.1 p.2
      ∂μOuter := by
    rw [hsol.2.2.2.2.2.1, integral_congr_ae hae, integral_prod _ hg_int]
    congr 1 with p; exact integral_const_mul (1 / qHat) _
  rw [hχ_eq, integral_const_mul, ← mul_assoc, mul_one_div_cancel hqHat.ne', one_mul]

/-- Susceptibility enclosure $0 \le \chi \le 1 / \widehat{Q}$ for any solution with
$\rho \in [0, 1]$, $\lambda \ge 0$, $\widehat{Q} > 0$, and $\widehat{v} > 0$. -/
theorem ssSelfConsistent_chi_mem_Icc {α ρ Δ lam : ℝ} {μB : NNReal}
    {qHat mHat chiHat vHat q m χ v : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (hlam : 0 ≤ lam)
    (hqHat : 0 < qHat) (hvHat : 0 < vHat)
    (hsol : SatisfiesSSSelfConsistentEqs α ρ Δ lam μB qHat mHat chiHat vHat q m χ v) :
    χ ∈ Set.Icc 0 (1 / qHat) := by
  have hprob_gb : IsProbabilityMeasure (gaussBernoulliMeasure ρ) :=
    isProbabilityMeasure_gaussBernoulliMeasure hρ
  have hint : Integrable (fun p : ℝ × ℝ ↦
      ssSelectionProb qHat mHat chiHat vHat lam p.1 p.2)
      ((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) :=
    Integrable.of_bound
      (stronglyMeasurable_ssSelectionProb qHat mHat chiHat vHat lam).aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ by
        have hm := ssSelectionProb_mem_Icc qHat mHat chiHat vHat lam p.1 p.2
        rw [Real.norm_eq_abs, abs_of_nonneg hm.1]; exact hm.2)
  have hid := ssSelfConsistent_qHat_mul_chi_eq hρ hlam hqHat hvHat hsol
  have hnonneg : 0 ≤ qHat * χ := by
    rw [hid]; exact integral_nonneg fun _ ↦ ssSelectionProb_nonneg ..
  have hle_one : qHat * χ ≤ 1 := by
    rw [hid]
    calc ∫ p : ℝ × ℝ, ssSelectionProb qHat mHat chiHat vHat lam p.1 p.2
          ∂((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ))
        ≤ ∫ _ : ℝ × ℝ, (1 : ℝ) ∂((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) :=
          integral_mono hint (integrable_const 1) fun _ ↦ ssSelectionProb_le_one ..
      _ = 1 := by simp
  exact ⟨(mul_nonneg_iff_of_pos_left hqHat).mp hnonneg, (le_div_iff₀' hqHat).mpr hle_one⟩

end SelfConsistentEquations

/-! ## Closed-Form Unregularized (`λ = 0`) Solution and Non-Vacuity Witness -/

section NonVacuity

private lemma integral_prod_three_id_mul_const {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) :
    ∫ q : (ℝ × ℝ) × ℝ, q.1.2 * q.1.1
      ∂(((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)).prod (gaussianReal 0 1)) = 0 ∧
    ∫ q : (ℝ × ℝ) × ℝ, q.1.2 * q.2
      ∂(((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)).prod (gaussianReal 0 1)) = 0 := by
  have hprob_gb : IsProbabilityMeasure (gaussBernoulliMeasure ρ) :=
    isProbabilityMeasure_gaussBernoulliMeasure hρ
  constructor
  · rw [integral_fun_fst (fun p : ℝ × ℝ ↦ p.2 * p.1), probReal_univ, one_smul]
    simp_rw [mul_comm (_ : ℝ) _]
    rw [integral_prod_mul (fun x : ℝ ↦ x) (fun w₀ : ℝ ↦ w₀), integral_id_gaussianReal, zero_mul]
  · rw [integral_prod_mul (fun p : ℝ × ℝ ↦ p.2) (fun η : ℝ ↦ η), integral_id_gaussianReal,
      mul_zero]

/-- **Closed-form unregularized ($\lambda = 0$) solution**: whenever $\mu_B > 0$,
$\rho \in [0, 1]$, $\Delta \ge 0$, and $\alpha (1 - e^{-\mu_B}) > 1$, there exists a solution
to `SatisfiesSSSelfConsistentEqs α ρ Δ 0 μB` with $\widehat{Q} > 0$, $\chi > 0$,
$\widehat{\chi}, \widehat{v}, v \ge 0$ (and $\widehat{\chi}, \widehat{v}, v > 0$ when $\Delta > 0$).
-/
theorem exists_ssSelfConsistent_lam_zero {α ρ Δ : ℝ} {μB : NNReal}
    (hμ : 0 < μB) (hρ : ρ ∈ Set.Icc 0 1) (hΔ : 0 ≤ Δ)
    (hα : 1 < α * (1 - Real.exp (-(μB : ℝ)))) :
    ∃ qHat mHat chiHat vHat q m χ v : ℝ,
      0 < qHat ∧ 0 < χ ∧ 0 ≤ chiHat ∧ 0 ≤ vHat ∧ 0 ≤ v ∧
      (0 < Δ → 0 < chiHat ∧ 0 < vHat ∧ 0 < v) ∧
      SatisfiesSSSelfConsistentEqs α ρ Δ 0 μB qHat mHat chiHat vHat q m χ v := by
  have hprob_gb : IsProbabilityMeasure (gaussBernoulliMeasure ρ) :=
    isProbabilityMeasure_gaussBernoulliMeasure hρ
  have hinc_pos : 0 < 1 - Real.exp (-(μB : ℝ)) := by
    have hμ_pos : (0 : ℝ) < (μB : ℝ) := hμ
    linarith [Real.exp_lt_one_iff.mpr (neg_neg_of_pos hμ_pos)]
  have hinc_lt : 1 - Real.exp (-(μB : ℝ)) < 1 := sub_lt_self 1 (Real.exp_pos _)
  have hα_gt1 : 1 < α := by nlinarith
  have hα_pos : 0 < α := by linarith
  have htarget : 1 / α < 1 - Real.exp (-(μB : ℝ)) := (div_lt_iff₀' hα_pos).mpr hα
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    ((tendsto_mul_ssPoissonF1_atTop μB).eventually (Ioi_mem_nhds htarget))
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hcont : ContinuousOn (fun x : ℝ ↦ x * ssPoissonF1 μB x) (Set.Icc 0 M) :=
    (continuousOn_mul_ssPoissonF1 μB).mono Set.Icc_subset_Ici_self
  have hmem : 1 / α ∈ Set.Icc ((0 : ℝ) * ssPoissonF1 μB 0) (M * ssPoissonF1 μB M) := by
    rw [zero_mul]; exact ⟨(one_div_pos.mpr hα_pos).le, (hM₀ M (le_max_left M₀ 1)).le⟩
  obtain ⟨χ, ⟨hχ0, _⟩, hχ_eq⟩ := intermediate_value_Icc hM_pos.le hcont hmem
  dsimp only at hχ_eq
  have hχ_pos : 0 < χ := by
    rcases eq_or_lt_of_le hχ0 with rfl | hpos
    · rw [zero_mul] at hχ_eq; linarith [one_div_pos.mpr hα_pos]
    · exact hpos
  let f₁ : ℝ := ssPoissonF1 μB χ
  let f₂ : ℝ := ssPoissonF2 μB χ
  have hf1_pos : 0 < f₁ := ssPoissonF1_pos hμ hχ0
  have hαχf1 : α * (χ * f₁) = 1 := by dsimp only [f₁]; rw [hχ_eq, mul_one_div_cancel hα_pos.ne']
  let qHat : ℝ := α * f₁
  have hqHat_pos : 0 < qHat := mul_pos hα_pos hf1_pos
  have hqHat_chi : qHat * χ = 1 := by dsimp only [qHat]; linarith
  have hqHat_inv : 1 / qHat = χ := by rw [div_eq_iff hqHat_pos.ne', mul_comm, hqHat_chi]
  let chiHat : ℝ := Δ / ((α - 1) * χ ^ 2)
  have hchiHat_nn : 0 ≤ chiHat := div_nonneg hΔ (by positivity)
  have hden_vHat_pos : 0 < 1 - α * χ ^ 2 * f₂ := by
    have hlt := mul_ssPoissonF2_lt_ssPoissonF1 hμ hχ_pos
    have hid : α * χ ^ 2 * f₂ = (χ * f₂) / f₁ := by
      have h1 : α * χ = 1 / f₁ := by field_simp [hf1_pos.ne']; linarith [hαχf1]
      calc α * χ ^ 2 * f₂ = (α * χ) * (χ * f₂) := by ring
        _ = (χ * f₂) / f₁ := by rw [h1]; ring
    rw [hid, sub_pos, div_lt_one hf1_pos]; exact hlt
  let vHat : ℝ := (α ^ 2 * (f₂ - f₁ ^ 2) * Δ / (α - 1)) / (1 - α * χ ^ 2 * f₂)
  have hf2_gt : 0 < f₂ - f₁ ^ 2 := sub_pos.mpr (sq_ssPoissonF1_lt_ssPoissonF2 hμ hχ0)
  have hvHat_nn : 0 ≤ vHat := div_nonneg
    (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg α) hf2_gt.le) hΔ) (by linarith))
    hden_vHat_pos.le
  let q : ℝ := ρ + χ ^ 2 * chiHat
  let m : ℝ := ρ
  let v : ℝ := χ ^ 2 * vHat
  refine ⟨qHat, qHat, chiHat, vHat, q, m, χ, v, hqHat_pos, hχ_pos, hchiHat_nn, hvHat_nn,
    mul_nonneg (sq_nonneg χ) hvHat_nn, fun hΔ_pos ↦ ?_, ?_⟩
  · have hvHat_pos : 0 < vHat := div_pos
      (div_pos (mul_pos (mul_pos (sq_pos_of_pos hα_pos) hf2_gt) hΔ_pos) (by linarith))
      hden_vHat_pos
    exact ⟨div_pos hΔ_pos (by positivity), hvHat_pos, mul_pos (sq_pos_of_pos hχ_pos) hvHat_pos⟩
  · rw [satisfiesSSSelfConsistentEqs_def]
    let γ := gaussianReal 0 1
    let μOuter := γ.prod (gaussBernoulliMeasure ρ)
    let μFull := μOuter.prod γ
    have hW_eval : ∀ ξ w₀ η : ℝ, ssEffectiveEstimator qHat qHat chiHat vHat 0 ξ w₀ η =
        w₀ + χ * Real.sqrt chiHat * ξ + χ * Real.sqrt vHat * η := fun ξ w₀ η ↦ by
      rw [ssEffectiveEstimator_def, singleBodyEstimator_zero_lam, ssLocalField_def]
      calc (qHat * w₀ + Real.sqrt chiHat * ξ + Real.sqrt vHat * η) / qHat
          = w₀ + (1 / qHat) * (Real.sqrt chiHat * ξ) + (1 / qHat) * (Real.sqrt vHat * η) := by
              field_simp [hqHat_pos.ne']
        _ = w₀ + χ * Real.sqrt chiHat * ξ + χ * Real.sqrt vHat * η := by
              rw [hqHat_inv]; ring
    have hinner_eval : ∀ ξ w₀ : ℝ,
        ∫ η : ℝ, ssEffectiveEstimator qHat qHat chiHat vHat 0 ξ w₀ η ∂γ =
          w₀ + χ * Real.sqrt chiHat * ξ := fun ξ w₀ ↦ by
      simp_rw [hW_eval]
      rw [integral_add (integrable_const _) (integrable_id_gaussianReal.const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_id_gaussianReal,
        mul_zero, add_zero]
    have hinner_sq_eval : ∀ ξ w₀ : ℝ,
        ∫ η : ℝ, ssEffectiveEstimator qHat qHat chiHat vHat 0 ξ w₀ η ^ 2 ∂γ =
          (w₀ + χ * Real.sqrt chiHat * ξ) ^ 2 + χ ^ 2 * vHat := fun ξ w₀ ↦ by
      simp_rw [hW_eval]
      let a : ℝ := w₀ + χ * Real.sqrt chiHat * ξ
      let b : ℝ := χ * Real.sqrt vHat
      change ∫ η : ℝ, (a + b * η) ^ 2 ∂γ = _
      have hexp : ∀ η : ℝ, (a + b * η) ^ 2 = (a ^ 2 + 2 * a * b * η) + b ^ 2 * η ^ 2 :=
        fun η ↦ by ring
      have hlin_int : Integrable (fun η : ℝ ↦ a ^ 2 + 2 * a * b * η) γ :=
        (integrable_const _).add (integrable_id_gaussianReal.const_mul _)
      simp_rw [hexp]
      rw [integral_add hlin_int (integrable_sq_gaussianReal.const_mul _),
        integral_add (integrable_const _) (integrable_id_gaussianReal.const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_id_gaussianReal,
        mul_zero, add_zero, integral_const_mul, integral_sq_gaussianReal_eq_one, mul_one]
      dsimp only [a, b]; rw [mul_pow, Real.sq_sqrt hvHat_nn]
    have hw2_outer : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) μOuter :=
      (integrable_gaussBernoulliMeasure ρ integrable_sq_gaussianReal).comp_snd γ
    have hξ2_outer : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) μOuter :=
      integrable_sq_gaussianReal.comp_fst (gaussBernoulliMeasure ρ)
    have hcross_outer : Integrable (fun p : ℝ × ℝ ↦ p.2 * p.1) μOuter :=
      (hw2_outer.add hξ2_outer).mono'
        ((measurable_snd.mul measurable_fst).aestronglyMeasurable) (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          change |p.2| * |p.1| ≤ p.2 ^ 2 + p.1 ^ 2
          nlinarith [sq_nonneg (|p.2| - |p.1|), sq_abs p.2, sq_abs p.1])
    have hq_eq : q = ∫ p : ℝ × ℝ,
        (∫ η : ℝ, ssEffectiveEstimator qHat qHat chiHat vHat 0 p.1 p.2 η ∂γ) ^ 2 ∂μOuter := by
      simp_rw [hinner_eval]
      let c : ℝ := χ * Real.sqrt chiHat
      change _ = ∫ p : ℝ × ℝ, (p.2 + c * p.1) ^ 2 ∂μOuter
      have hexp : ∀ p : ℝ × ℝ, (p.2 + c * p.1) ^ 2 =
          (p.2 ^ 2 + 2 * c * (p.2 * p.1)) + c ^ 2 * p.1 ^ 2 := fun p ↦ by ring
      have hlin_outer : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2 + 2 * c * (p.2 * p.1)) μOuter :=
        hw2_outer.add (hcross_outer.const_mul (2 * c))
      simp_rw [hexp]
      rw [integral_add hlin_outer (hξ2_outer.const_mul (c ^ 2)),
        integral_add hw2_outer (hcross_outer.const_mul (2 * c)),
        integral_fun_snd (fun w₀ : ℝ ↦ w₀ ^ 2), probReal_univ, one_smul,
        integral_sq_gaussBernoulliMeasure hρ, integral_const_mul]
      have hzero : ∫ p : ℝ × ℝ, p.2 * p.1 ∂μOuter = 0 := by
        simp_rw [mul_comm (_ : ℝ) _]
        rw [integral_prod_mul (fun ξ : ℝ ↦ ξ) (fun w₀ : ℝ ↦ w₀), integral_id_gaussianReal,
          zero_mul]
      rw [hzero, mul_zero, add_zero, integral_const_mul, integral_fun_fst (fun ξ : ℝ ↦ ξ ^ 2),
        probReal_univ, one_smul, integral_sq_gaussianReal_eq_one, mul_one]
      dsimp only [q, c]; rw [mul_pow, Real.sq_sqrt hchiHat_nn]
    have hm_eq : m = ∫ q' : (ℝ × ℝ) × ℝ,
        q'.1.2 * ssEffectiveEstimator qHat qHat chiHat vHat 0 q'.1.1 q'.1.2 q'.2 ∂μFull := by
      have hexp : (fun q' : (ℝ × ℝ) × ℝ ↦
          q'.1.2 * ssEffectiveEstimator qHat qHat chiHat vHat 0 q'.1.1 q'.1.2 q'.2) =
          fun q' : (ℝ × ℝ) × ℝ ↦ (q'.1.2 ^ 2 + χ * Real.sqrt chiHat * (q'.1.2 * q'.1.1)) +
            χ * Real.sqrt vHat * (q'.1.2 * q'.2) := funext fun q' ↦ by rw [hW_eval]; ring
      have hw2_int : Integrable (fun q' : (ℝ × ℝ) × ℝ ↦ q'.1.2 ^ 2) μFull :=
        hw2_outer.comp_fst γ
      have hc1_int : Integrable (fun q' : (ℝ × ℝ) × ℝ ↦
          χ * Real.sqrt chiHat * (q'.1.2 * q'.1.1)) μFull :=
        (hcross_outer.comp_fst γ).const_mul _
      have hc2_int : Integrable (fun q' : (ℝ × ℝ) × ℝ ↦
          χ * Real.sqrt vHat * (q'.1.2 * q'.2)) μFull :=
        ((integrable_gaussBernoulliMeasure ρ integrable_id_gaussianReal).comp_snd γ |>.mul_prod
          integrable_id_gaussianReal).const_mul _
      have h12_int : Integrable (fun q' : (ℝ × ℝ) × ℝ ↦
          q'.1.2 ^ 2 + χ * Real.sqrt chiHat * (q'.1.2 * q'.1.1)) μFull :=
        hw2_int.add hc1_int
      have hzero := integral_prod_three_id_mul_const hρ
      rw [hexp, integral_add h12_int hc2_int, integral_add hw2_int hc1_int,
        integral_const_mul, integral_const_mul, hzero.1, hzero.2, mul_zero, mul_zero, add_zero,
        add_zero, integral_fun_fst (fun p : ℝ × ℝ ↦ p.2 ^ 2), probReal_univ, one_smul,
        integral_fun_snd (fun w₀ : ℝ ↦ w₀ ^ 2), probReal_univ, one_smul,
        integral_sq_gaussBernoulliMeasure hρ]
    have hχ_deriv : χ = ∫ q' : (ℝ × ℝ) × ℝ,
        deriv (fun x ↦ singleBodyEstimator qHat x 0)
          (ssLocalField qHat chiHat vHat q'.1.1 q'.1.2 q'.2) ∂μFull := by
      simp_rw [(hasDerivAt_singleBodyEstimator_zero_lam qHat _).deriv]
      rw [integral_const, probReal_univ, one_smul, hqHat_inv]
    have hv_eq : v = ∫ p : ℝ × ℝ,
        ((∫ η : ℝ, ssEffectiveEstimator qHat qHat chiHat vHat 0 p.1 p.2 η ^ 2 ∂γ) -
         (∫ η : ℝ, ssEffectiveEstimator qHat qHat chiHat vHat 0 p.1 p.2 η ∂γ) ^ 2) ∂μOuter := by
      simp_rw [hinner_sq_eval, hinner_eval, add_sub_cancel_left]
      rw [integral_const, probReal_univ, one_smul]
    refine ⟨⟨rfl, rfl⟩, ?_, ?_, hq_eq, hm_eq, hχ_deriv, hv_eq⟩
    · dsimp only [chiHat, q, m]
      have hmse : ρ + χ ^ 2 * (Δ / ((α - 1) * χ ^ 2)) - 2 * ρ + ρ + Δ = α * Δ / (α - 1) := by
        field_simp [hχ_pos.ne', (by linarith : α - 1 ≠ 0)]; ring
      have hf1_eq : α * ssPoissonF1 μB χ ^ 2 = 1 / (α * χ ^ 2) := by
        have h1 : α * f₁ * χ = 1 := by linarith
        change α * f₁ ^ 2 = 1 / (α * χ ^ 2)
        have h1_sq : (α * f₁ * χ) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) h1
        have hne : α * χ ^ 2 ≠ 0 := by positivity
        rw [eq_div_iff hne]
        linear_combination h1_sq
      rw [hmse, hf1_eq]; field_simp [hα_pos.ne', hχ_pos.ne', (by linarith : α - 1 ≠ 0)]
    · dsimp only [vHat, v, q, m]
      have hmse : ρ + χ ^ 2 * (Δ / ((α - 1) * χ ^ 2)) - 2 * ρ + ρ + Δ = α * Δ / (α - 1) := by
        field_simp [hχ_pos.ne', (by linarith : α - 1 ≠ 0)]; ring
      rw [hmse]
      change (α ^ 2 * (f₂ - f₁ ^ 2) * Δ / (α - 1)) / (1 - α * χ ^ 2 * f₂) =
        α * ((f₂ - f₁ ^ 2) * (α * Δ / (α - 1)) +
          χ ^ 2 * ((α ^ 2 * (f₂ - f₁ ^ 2) * Δ / (α - 1)) / (1 - α * χ ^ 2 * f₂)) * f₂)
      have hden_ne : 1 - α * χ ^ 2 * f₂ ≠ 0 := hden_vHat_pos.ne'
      have hden_ne' : 1 - α * f₂ * χ ^ 2 ≠ 0 := fun h ↦ hden_ne (by linear_combination h)
      have ha1_ne : α - 1 ≠ 0 := by linarith
      field_simp [hden_ne, hden_ne', ha1_ne]; ring

/-- Concrete intended-domain non-vacuity witness at $(\alpha, \rho, \Delta, \lambda, \mu_B) =
(2, 1/2, 1, 0, 1)$ where $\widehat{Q}, \widehat{m}, \widehat{\chi}, \widehat{v}, \chi, v$
are all strictly positive. -/
theorem exists_nontrivial_ssSelfConsistent_witness :
    ∃ qHat mHat chiHat vHat q m χ v : ℝ,
      0 < qHat ∧ 0 < mHat ∧ 0 < chiHat ∧ 0 < vHat ∧ 0 < χ ∧ 0 < v ∧
      SatisfiesSSSelfConsistentEqs 2 (1 / 2) 1 0 1 qHat mHat chiHat vHat q m χ v := by
  have hexp : Real.exp (-1 : ℝ) < 1 / 2 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    have hprod : Real.exp 1 * Real.exp (-1 : ℝ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have he_pos : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
    nlinarith
  have hα : 1 < (2 : ℝ) * (1 - Real.exp (-((1 : NNReal) : ℝ))) := by
    simp only [NNReal.coe_one]; linarith
  obtain ⟨qHat, mHat, chiHat, vHat, q, m, χ, v, hqHat, hχ, _, _, _, hpos, hsol⟩ :=
    exists_ssSelfConsistent_lam_zero (α := 2) (ρ := 1 / 2) (Δ := 1) (μB := 1)
      zero_lt_one ⟨by norm_num, by norm_num⟩ zero_le_one hα
  obtain ⟨hchiHat, hvHat, hv⟩ := hpos zero_lt_one
  exact ⟨qHat, mHat, chiHat, vHat, q, m, χ, v, hqHat, hsol.1.1 ▸ hqHat, hchiHat, hvHat, hχ, hv,
    hsol⟩

end NonVacuity

end Papers.arxiv_2408_16799
