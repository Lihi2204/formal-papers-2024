module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Béguinot and Olivier Rioul,
   "What can Information Guess? Guessing Advantage vs. Rényi Entropy for Small Leakages",
   arXiv:2401.17057 (v1), https://arxiv.org/abs/2401.17057. Original paper copyright (c) 2024
   Julien Béguinot and Olivier Rioul, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Papers.arxiv_2401_17057.Conditional

import Mathlib.Topology.Order.IntermediateValue

/-!
# Optimal Bounds on Guessing Entropy and Guessing Advantage vs. Shannon Entropy

This module formalizes Sections III-A and III-B of Julien Béguinot and Olivier Rioul, *"What can
Information Guess? Guessing Advantage vs. Rényi Entropy for Small Leakages"* (`arXiv:2401.17057v1`):
- Classical Gibbs cross-entropy inequality `shannonEntropy p ≤ -∑ i, p(i) log q(i)` on `Fin M`
  under sharp support containment `p.support ⊆ q.support`, equality characterization `p = q`,
  and full-support corollaries.
- Generalized geometric distribution `genGeomPMF ρ hγ` (`q(x) = c_γ γ^(x^ρ)`), nonincreasing
  ordering for `ρ ≥ 0` and `γ ∈ (0, 1]`, Gibbs tangency bounds, and Theorem 2
  (`optimal_lower_bound_GrhoH`, `optimal_lower_bound_GrhoH_attained`) for all `γ ∈ (0, 1]`.
- Truncated geometric distribution `truncGeomPMF hγ = genGeomPMF 1 hγ`, Theorem 1
  (`optimal_lower_bound_GH`, `optimal_lower_bound_GH_attained`) on `γ ∈ (0, 1]` including `γ = 1`,
  uniform limits as `γ → 1⁻`, Dirac limits as `γ → 0⁺`, full entropy-range attainability on
  `(0, log M)`, and the hyperbolic cotangent parameterization (`eq:DeltaGDeltaH`) via `Real.coth`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_17057

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

/-! ### Classical Gibbs Cross-Entropy Inequality on `Fin M` -/

section GibbsInequality

variable {M : ℕ}

/-- Full strict positivity `∀ i, 0 < prob q i` implies `p.support ⊆ q.support`. -/
theorem support_subset_of_prob_pos (p q : PMF (Fin M)) (hq : ∀ i, 0 < prob q i) :
    p.support ⊆ q.support := fun i _ ↦ (mem_support_iff_prob_pos q i).2 (hq i)

private lemma crossEntropy_sum_nonneg (p q : PMF (Fin M)) (hsupp : p.support ⊆ q.support) :
    0 ≤ -∑ i : Fin M, prob p i * Real.log (prob q i) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  by_cases hp0 : prob p i = 0
  · rw [hp0, zero_mul, neg_zero]
  · have hpi : 0 < prob p i := lt_of_le_of_ne (prob_nonneg p i) (Ne.symm hp0)
    have hqi : 0 < prob q i :=
      (mem_support_iff_prob_pos q i).1 (hsupp ((mem_support_iff_prob_pos p i).2 hpi))
    nlinarith [Real.log_nonpos hqi.le (prob_le_one q i)]

private lemma pmfCrossEntropy_eq_ofReal_neg_sum (p q : PMF (Fin M))
    (hsupp : p.support ⊆ q.support) :
    InformationTheory.pmfCrossEntropy p q =
      ENNReal.ofReal (-∑ i : Fin M, prob p i * Real.log (prob q i)) := by
  rw [InformationTheory.pmfCrossEntropy_fintype hsupp, ← Finset.sum_neg_distrib]
  exact congrArg ENNReal.ofReal (Finset.sum_congr rfl fun i _ ↦ by rw [prob_def, prob_def, neg_mul])

/-- **Classical Gibbs inequality**: for `p, q : PMF (Fin M)` with `p.support ⊆ q.support`,
`H(p) ≤ -∑ i, p(i) log q(i)`. -/
theorem shannonEntropy_le_neg_sum_prob_mul_log (p q : PMF (Fin M))
    (hsupp : p.support ⊆ q.support) :
    shannonEntropy p ≤ -∑ i : Fin M, prob p i * Real.log (prob q i) := by
  have hle := InformationTheory.pmfShannonEntropy_le_pmfCrossEntropy p q
  rw [InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal,
    ← shannonEntropy_eq_pmfShannonEntropyReal, pmfCrossEntropy_eq_ofReal_neg_sum p q hsupp] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (crossEntropy_sum_nonneg p q hsupp)).mp hle

/-- **Equality in the Gibbs inequality**: for `p, q : PMF (Fin M)` with `p.support ⊆ q.support`,
`H(p) = -∑ i, p(i) log q(i)` if and only if `p = q`. -/
theorem shannonEntropy_eq_neg_sum_prob_mul_log_iff (p q : PMF (Fin M))
    (hsupp : p.support ⊆ q.support) :
    shannonEntropy p = -∑ i : Fin M, prob p i * Real.log (prob q i) ↔ p = q := by
  have hp_fin : InformationTheory.pmfShannonEntropy p ≠ ∞ :=
    InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal p ▸ ENNReal.ofReal_ne_top
  rw [← InformationTheory.pmfCrossEntropy_eq_pmfShannonEntropy_iff hp_fin,
    InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal,
    ← shannonEntropy_eq_pmfShannonEntropyReal, pmfCrossEntropy_eq_ofReal_neg_sum p q hsupp, eq_comm]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  have := congrArg ENNReal.toReal h
  rwa [ENNReal.toReal_ofReal (shannonEntropy_nonneg p),
    ENNReal.toReal_ofReal (crossEntropy_sum_nonneg p q hsupp)] at this

/-- Full-support corollary of `shannonEntropy_le_neg_sum_prob_mul_log` when `∀ i, 0 < prob q i`. -/
theorem shannonEntropy_le_neg_sum_prob_mul_log_of_prob_pos (p q : PMF (Fin M))
    (hq : ∀ i, 0 < prob q i) :
    shannonEntropy p ≤ -∑ i : Fin M, prob p i * Real.log (prob q i) :=
  shannonEntropy_le_neg_sum_prob_mul_log p q (support_subset_of_prob_pos p q hq)

/-- Full-support corollary of `shannonEntropy_eq_neg_sum_prob_mul_log_iff`. -/
theorem shannonEntropy_eq_neg_sum_prob_mul_log_iff_of_prob_pos (p q : PMF (Fin M))
    (hq : ∀ i, 0 < prob q i) :
    shannonEntropy p = -∑ i : Fin M, prob p i * Real.log (prob q i) ↔ p = q :=
  shannonEntropy_eq_neg_sum_prob_mul_log_iff p q (support_subset_of_prob_pos p q hq)

end GibbsInequality

/-! ### Generalized Geometric PMF and Optimal Lower Bound on `G_ρ(X|Y)` vs. `H(X|Y)` -/

section GeneralizedGeometric

variable {M : ℕ} {Y : Type*} [MeasurableSpace Y]

/-- Normalizing denominator `∑_{i=1}^M γ^(i^ρ)` of the generalized geometric distribution. -/
def genGeomDenom (M : ℕ) (ρ γ : ℝ) : ℝ := ∑ i : Fin M, γ ^ (rankVal i ^ ρ)

/-- Definitional unfolding of `genGeomDenom`. -/
lemma genGeomDenom_def (M : ℕ) (ρ γ : ℝ) :
    genGeomDenom M ρ γ = ∑ i : Fin M, γ ^ (rankVal i ^ ρ) := by rw [genGeomDenom]

/-- For `[NeZero M]` and `γ > 0`, `genGeomDenom M ρ γ` is strictly positive. -/
theorem genGeomDenom_pos [NeZero M] (ρ : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    0 < genGeomDenom M ρ γ := by
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp (NeZero.pos M)
  exact Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos hγ (rankVal i ^ ρ)) Finset.univ_nonempty

/-- At `γ = 1`, `genGeomDenom M ρ 1 = M`. -/
@[simp] theorem genGeomDenom_one (M : ℕ) (ρ : ℝ) : genGeomDenom M ρ 1 = M := by
  simp [genGeomDenom_def]

/-- Normalization constant `c_γ = (∑_{i=1}^M γ^(i^ρ))⁻¹` of the generalized geometric PMF. -/
def genGeomNorm (M : ℕ) (ρ γ : ℝ) : ℝ := (genGeomDenom M ρ γ)⁻¹

/-- Definitional unfolding of `genGeomNorm`. -/
lemma genGeomNorm_def (M : ℕ) (ρ γ : ℝ) :
    genGeomNorm M ρ γ = (genGeomDenom M ρ γ)⁻¹ := by rw [genGeomNorm]

/-- For `[NeZero M]` and `γ > 0`, `genGeomNorm M ρ γ` is strictly positive. -/
theorem genGeomNorm_pos [NeZero M] (ρ : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    0 < genGeomNorm M ρ γ := inv_pos.mpr (genGeomDenom_pos ρ hγ)

/-- At `γ = 1`, `genGeomNorm M ρ 1 = M⁻¹`. -/
@[simp] theorem genGeomNorm_one (M : ℕ) (ρ : ℝ) : genGeomNorm M ρ 1 = (M : ℝ)⁻¹ := by
  simp [genGeomNorm_def]

/-- Logarithm of `genGeomNorm M ρ γ`: `log (genGeomNorm M ρ γ) = -log (genGeomDenom M ρ γ)`. -/
theorem log_genGeomNorm (M : ℕ) (ρ γ : ℝ) :
    Real.log (genGeomNorm M ρ γ) = -Real.log (genGeomDenom M ρ γ) := by
  rw [genGeomNorm_def, Real.log_inv]

/-- Product identity `genGeomNorm M ρ γ * genGeomDenom M ρ γ = 1`. -/
theorem genGeomNorm_mul_genGeomDenom [NeZero M] (ρ : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    genGeomNorm M ρ γ * genGeomDenom M ρ γ = 1 := inv_mul_cancel₀ (genGeomDenom_pos ρ hγ).ne'

/-- Generalized geometric PMF `q_{ρ,γ}(i) = c_γ γ^((i + 1)^ρ)` on `Fin M`. -/
def genGeomPMF [NeZero M] (ρ : ℝ) {γ : ℝ} (hγ : 0 < γ) : PMF (Fin M) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (genGeomNorm M ρ γ * γ ^ (rankVal i ^ ρ))) (by
    have hnn : ∀ i : Fin M, 0 ≤ genGeomNorm M ρ γ * γ ^ (rankVal i ^ ρ) := fun i ↦
      mul_nonneg (genGeomNorm_pos ρ hγ).le (Real.rpow_pos_of_pos hγ _).le
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hnn i, ← Finset.mul_sum, ← genGeomDenom_def,
      genGeomNorm_mul_genGeomDenom ρ hγ, ENNReal.ofReal_one])

/-- Definitional unfolding of `genGeomPMF`. -/
lemma genGeomPMF_def [NeZero M] (ρ : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    genGeomPMF (M := M) ρ hγ =
      PMF.ofFintype (fun i ↦ ENNReal.ofReal (genGeomNorm M ρ γ * γ ^ (rankVal i ^ ρ))) (by
        have hnn : ∀ i : Fin M, 0 ≤ genGeomNorm M ρ γ * γ ^ (rankVal i ^ ρ) := fun i ↦
          mul_nonneg (genGeomNorm_pos ρ hγ).le (Real.rpow_pos_of_pos hγ _).le
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hnn i, ← Finset.mul_sum, ← genGeomDenom_def,
          genGeomNorm_mul_genGeomDenom ρ hγ, ENNReal.ofReal_one]) := by rw [genGeomPMF]

/-- Pointwise mass evaluation of `genGeomPMF ρ hγ` at `i : Fin M`. -/
@[simp, grind =]
theorem genGeomPMF_apply [NeZero M] (ρ : ℝ) {γ : ℝ} (hγ : 0 < γ) (i : Fin M) :
    genGeomPMF (M := M) ρ hγ i = ENNReal.ofReal (genGeomNorm M ρ γ * γ ^ (rankVal i ^ ρ)) := by
  rw [genGeomPMF, PMF.ofFintype_apply]

/-- Real probability mass of `genGeomPMF ρ hγ` at `i : Fin M`. -/
@[grind =]
theorem prob_genGeomPMF [NeZero M] (ρ : ℝ) {γ : ℝ} (hγ : 0 < γ) (i : Fin M) :
    prob (genGeomPMF ρ hγ) i = genGeomNorm M ρ γ * γ ^ (rankVal i ^ ρ) := by
  rw [prob_def, genGeomPMF_apply, ENNReal.toReal_ofReal
    (mul_nonneg (genGeomNorm_pos ρ hγ).le (Real.rpow_pos_of_pos hγ _).le)]

/-- Every outcome of `Fin M` has strictly positive probability under `genGeomPMF ρ hγ`. -/
theorem prob_genGeomPMF_pos [NeZero M] (ρ : ℝ) {γ : ℝ} (hγ : 0 < γ) (i : Fin M) :
    0 < prob (genGeomPMF ρ hγ) i := by
  rw [prob_genGeomPMF]; exact mul_pos (genGeomNorm_pos ρ hγ) (Real.rpow_pos_of_pos hγ _)

/-- Logarithm of `prob (genGeomPMF ρ hγ) i`: `log c_γ + (i + 1)^ρ log γ`. -/
theorem log_prob_genGeomPMF [NeZero M] (ρ : ℝ) {γ : ℝ} (hγ : 0 < γ) (i : Fin M) :
    Real.log (prob (genGeomPMF ρ hγ) i) =
      Real.log (genGeomNorm M ρ γ) + rankVal i ^ ρ * Real.log γ := by
  rw [prob_genGeomPMF, Real.log_mul (genGeomNorm_pos ρ hγ).ne' (Real.rpow_pos_of_pos hγ _).ne',
    Real.log_rpow hγ]

/-- For `ρ ≥ 0` and `0 < γ ≤ 1`, `genGeomPMF ρ hγ0` is nonincreasing. -/
theorem isNonincreasingPMF_genGeomPMF [NeZero M] {ρ : ℝ} (hρ : 0 ≤ ρ) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) : IsNonincreasingPMF (genGeomPMF (M := M) ρ hγ0) := by
  rw [isNonincreasingPMF_iff]; intro i j hij; simp only [prob_genGeomPMF]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hγ0 hγ1 (rankVal_rpow_mono hρ hij))
    (genGeomNorm_pos ρ hγ0).le

/-- At `γ = 1`, `genGeomPMF ρ zero_lt_one` is the uniform distribution on `Fin M`. -/
@[simp] theorem genGeomPMF_one [NeZero M] (ρ : ℝ) :
    genGeomPMF (M := M) ρ zero_lt_one = PMF.uniformFintype (Fin M) := by
  refine prob_eq_of_ext fun i ↦ ?_; rw [prob_genGeomPMF, prob_uniformFintype]; simp

private lemma neg_sum_prob_mul_log_genGeomPMF [NeZero M] (ρ : ℝ) {γ : ℝ} (hγ0 : 0 < γ)
    (p : PMF (Fin M)) :
    -∑ i : Fin M, prob p i * Real.log (prob (genGeomPMF ρ hγ0) i) =
      -Real.log (genGeomNorm M ρ γ) - Real.log γ * ∑ i : Fin M, prob p i * rankVal i ^ ρ := by
  have hterm : ∀ i : Fin M, prob p i * Real.log (prob (genGeomPMF ρ hγ0) i) =
      prob p i * Real.log (genGeomNorm M ρ γ) + Real.log γ * (prob p i * rankVal i ^ ρ) :=
    fun i ↦ by rw [log_prob_genGeomPMF]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_prob p, one_mul]
  ring

/-- For `ρ ≥ 0` and `0 < γ ≤ 1`, `G_ρ(q_{ρ,γ}) = (∑ i, i^ρ γ^(i^ρ)) (∑ i, γ^(i^ρ))⁻¹`. -/
theorem guessingEntropy_genGeomPMF_eq [NeZero M] {ρ : ℝ} (hρ : 0 ≤ ρ) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) :
    guessingEntropy ρ (genGeomPMF (M := M) ρ hγ0) =
      (∑ i : Fin M, rankVal i ^ ρ * γ ^ (rankVal i ^ ρ)) *
        (∑ i : Fin M, γ ^ (rankVal i ^ ρ))⁻¹ := by
  rw [guessingEntropy_eq_sum_of_isNonincreasingPMF hρ (isNonincreasingPMF_genGeomPMF hρ hγ0 hγ1)]
  simp only [prob_genGeomPMF, genGeomNorm_def, genGeomDenom_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- For `ρ ≥ 0` and `0 < γ ≤ 1`, `H(q_{ρ,γ}) = -log c_γ - (log γ) G_ρ(q_{ρ,γ})`. -/
theorem shannonEntropy_genGeomPMF_eq_neg_log_sub [NeZero M] {ρ : ℝ} (hρ : 0 ≤ ρ) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    shannonEntropy (genGeomPMF (M := M) ρ hγ0) = -Real.log (genGeomNorm M ρ γ) -
      Real.log γ * guessingEntropy ρ (genGeomPMF (M := M) ρ hγ0) := by
  rw [shannonEntropy_def, neg_sum_prob_mul_log_genGeomPMF,
    guessingEntropy_eq_sum_of_isNonincreasingPMF hρ (isNonincreasingPMF_genGeomPMF hρ hγ0 hγ1)]

/-- For `ρ ≥ 0` and `0 < γ ≤ 1`,
`H(q_{ρ,γ}) = log (∑ i, γ^(i^ρ)) - (log γ) (∑ i, i^ρ γ^(i^ρ)) / (∑ i, γ^(i^ρ))`. -/
theorem shannonEntropy_genGeomPMF_eq [NeZero M] {ρ : ℝ} (hρ : 0 ≤ ρ) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) :
    shannonEntropy (genGeomPMF (M := M) ρ hγ0) =
      Real.log (∑ i : Fin M, γ ^ (rankVal i ^ ρ)) -
        Real.log γ *
          ((∑ i : Fin M, rankVal i ^ ρ * γ ^ (rankVal i ^ ρ)) /
            ∑ i : Fin M, γ ^ (rankVal i ^ ρ)) := by
  rw [shannonEntropy_genGeomPMF_eq_neg_log_sub hρ hγ0 hγ1, log_genGeomNorm, neg_neg,
    genGeomDenom_def, guessingEntropy_genGeomPMF_eq hρ hγ0 hγ1, ← div_eq_mul_inv]

/-- **Unconditional Gibbs tangency bound for `G_ρ` vs. `H`**: for `ρ ≥ 0` and `0 < γ ≤ 1`,
`H(p) ≤ -log (genGeomNorm M ρ γ) - (log γ) G_ρ(p)`. -/
theorem shannonEntropy_le_neg_log_genGeomNorm_sub [NeZero M] {ρ : ℝ} (hρ : 0 ≤ ρ) {γ : ℝ}
    (hγ0 : 0 < γ) (_hγ1 : γ ≤ 1) (p : PMF (Fin M)) :
    shannonEntropy p ≤ -Real.log (genGeomNorm M ρ γ) - Real.log γ * guessingEntropy ρ p := by
  obtain ⟨σ, hσ⟩ := exists_perm_antitone_prob p
  have hgibbs := shannonEntropy_le_neg_sum_prob_mul_log_of_prob_pos (permPMF p σ)
    (genGeomPMF ρ hγ0) (prob_genGeomPMF_pos ρ hγ0)
  rw [shannonEntropy_permPMF, neg_sum_prob_mul_log_genGeomPMF] at hgibbs
  have hG : guessingEntropy ρ p = ∑ i : Fin M, prob (permPMF p σ) i * rankVal i ^ ρ := by
    rw [guessingEntropy_eq_of_antitone_perm hρ p hσ, guessingMomentPerm_def]
    simp only [prob_permPMF]
  rwa [← hG] at hgibbs

/-- For a nonincreasing PMF `p`, `H(p) = -log (genGeomNorm M ρ γ) - (log γ) G_ρ(p)` iff
`p = genGeomPMF ρ hγ0`. -/
theorem shannonEntropy_eq_neg_log_genGeomNorm_sub_iff_of_isNonincreasingPMF [NeZero M]
    {ρ : ℝ} (hρ : 0 ≤ ρ) {γ : ℝ} (hγ0 : 0 < γ) {p : PMF (Fin M)} (hp : IsNonincreasingPMF p) :
    shannonEntropy p = -Real.log (genGeomNorm M ρ γ) - Real.log γ * guessingEntropy ρ p ↔
      p = genGeomPMF ρ hγ0 := by
  rw [guessingEntropy_eq_sum_of_isNonincreasingPMF hρ hp,
    ← neg_sum_prob_mul_log_genGeomPMF ρ hγ0 p]
  exact shannonEntropy_eq_neg_sum_prob_mul_log_iff_of_prob_pos p _ (prob_genGeomPMF_pos ρ hγ0)

/-- **Conditional Gibbs tangency bound for `G_ρ(X|Y)` vs. `H(X|Y)`**: for `ρ ≥ 0` and
`0 < γ ≤ 1`, `H(X|Y) ≤ -log (genGeomNorm M ρ γ) - (log γ) G_ρ(X|Y)`. -/
theorem condShannonEntropy_le_neg_log_genGeomNorm_sub [NeZero M] {ν : Measure Y}
    [IsProbabilityMeasure ν] {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    condShannonEntropy ν p ≤
      -Real.log (genGeomNorm M ρ γ) - Real.log γ * condGuessingEntropy ρ ν p := by
  rw [condShannonEntropy_def, condGuessingEntropy_def]
  have hint : Integrable
      (fun y ↦ -Real.log (genGeomNorm M ρ γ) - Real.log γ * guessingEntropy ρ (p y)) ν :=
    (integrable_const _).sub ((hp.integrable_guessingEntropy ρ).const_mul (Real.log γ))
  have hle := integral_mono hp.integrable_shannonEntropy hint fun y ↦
    shannonEntropy_le_neg_log_genGeomNorm_sub hρ hγ0 hγ1 (p y)
  rwa [integral_sub (integrable_const _)
      ((hp.integrable_guessingEntropy ρ).const_mul (Real.log γ)),
    integral_const, probReal_univ, one_smul, integral_const_mul] at hle

/-- **Optimal lower bound on `G_ρ(X|Y)` vs. `H(X|Y)` (Theorem 2)**: for `[NeZero M]`, `ρ ≥ 0`,
and all `γ ∈ (0, 1]` (`0 < γ` and `γ ≤ 1`, including `γ = 1`), if `H(q_{ρ,γ}) ≤ H(X|Y)`, then
`(∑_{i=1}^M i^ρ γ^(i^ρ)) (∑_{i=1}^M γ^(i^ρ))⁻¹ ≤ G_ρ(X|Y)`. -/
theorem optimal_lower_bound_GrhoH [NeZero M] {ν : Measure Y} [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hH : shannonEntropy (genGeomPMF (M := M) ρ hγ0) ≤ condShannonEntropy ν p) :
    (∑ i : Fin M, rankVal i ^ ρ * γ ^ (rankVal i ^ ρ)) *
        (∑ i : Fin M, γ ^ (rankVal i ^ ρ))⁻¹ ≤
      condGuessingEntropy ρ ν p := by
  rcases lt_or_eq_of_le hγ1 with hlt | rfl
  · have hlog : Real.log γ < 0 := Real.log_neg hγ0 hlt
    have hbound := condShannonEntropy_le_neg_log_genGeomNorm_sub (ν := ν) hp hρ hγ0 hγ1
    have hq := shannonEntropy_genGeomPMF_eq_neg_log_sub (M := M) hρ hγ0 hγ1
    have hdiff : 0 ≤ (-Real.log γ) *
        (condGuessingEntropy ρ ν p - guessingEntropy ρ (genGeomPMF (M := M) ρ hγ0)) := by linarith
    rw [← guessingEntropy_genGeomPMF_eq hρ hγ0 hγ1]
    linarith [nonneg_of_mul_nonneg_right hdiff (neg_pos.mpr hlog)]
  · rw [genGeomPMF_one ρ, shannonEntropy_uniformFintype] at hH
    have hle : condShannonEntropy ν p ≤ Real.log M := by
      simpa using condRenyiEntropy_le_log_card ν hp zero_lt_one
    rw [condGuessingEntropy_eq_uniform_of_condShannonEntropy_eq ν hp hρ (le_antisymm hle hH),
      uniformGuessingEntropy_def]
    simp [mul_comm]

/-- Constant posterior `fun _ ↦ genGeomPMF ρ hγ0` attains the `(H, G_ρ)` curve on `γ ∈ (0, 1]`. -/
theorem optimal_lower_bound_GrhoH_attained [NeZero M] (ν : Measure Y) [IsProbabilityMeasure ν]
    {ρ : ℝ} (hρ : 0 ≤ ρ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    condShannonEntropy ν (fun _ ↦ genGeomPMF (M := M) ρ hγ0) =
        Real.log (∑ i : Fin M, γ ^ (rankVal i ^ ρ)) - Real.log γ *
          ((∑ i : Fin M, rankVal i ^ ρ * γ ^ (rankVal i ^ ρ)) /
            ∑ i : Fin M, γ ^ (rankVal i ^ ρ)) ∧
      condGuessingEntropy ρ ν (fun _ ↦ genGeomPMF (M := M) ρ hγ0) =
        (∑ i : Fin M, rankVal i ^ ρ * γ ^ (rankVal i ^ ρ)) *
          (∑ i : Fin M, γ ^ (rankVal i ^ ρ))⁻¹ := by
  rw [condShannonEntropy_const, condGuessingEntropy_const]
  exact ⟨shannonEntropy_genGeomPMF_eq hρ hγ0 hγ1, guessingEntropy_genGeomPMF_eq hρ hγ0 hγ1⟩

end GeneralizedGeometric

/-! ### Truncated Geometric PMF and Optimal Bounds on `G(X|Y)` vs. `H(X|Y)` and `ΔG` vs. `ΔH` -/

section TruncatedGeometric

variable {M : ℕ} {Y : Type*} [MeasurableSpace Y]

/-- Normalizing denominator `∑_{i=1}^M γ^i` of the truncated geometric distribution on `Fin M`. -/
def truncGeomDenom (M : ℕ) (γ : ℝ) : ℝ := ∑ i : Fin M, γ ^ ((i : ℕ) + 1)

/-- Definitional unfolding of `truncGeomDenom`. -/
lemma truncGeomDenom_def (M : ℕ) (γ : ℝ) :
    truncGeomDenom M γ = ∑ i : Fin M, γ ^ ((i : ℕ) + 1) := by rw [truncGeomDenom]

/-- `genGeomDenom M 1 γ` coincides with `truncGeomDenom M γ`. -/
theorem genGeomDenom_one_eq_truncGeomDenom (M : ℕ) (γ : ℝ) :
    genGeomDenom M 1 γ = truncGeomDenom M γ := by
  rw [genGeomDenom_def, truncGeomDenom_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Real.rpow_one, rankVal_def, ← Nat.cast_add_one, Real.rpow_natCast]

/-- For `[NeZero M]` and `γ > 0`, `truncGeomDenom M γ` is strictly positive. -/
theorem truncGeomDenom_pos [NeZero M] {γ : ℝ} (hγ : 0 < γ) : 0 < truncGeomDenom M γ :=
  genGeomDenom_one_eq_truncGeomDenom M γ ▸ genGeomDenom_pos 1 hγ

/-- At `γ = 1`, `truncGeomDenom M 1 = M`. -/
@[simp] theorem truncGeomDenom_one (M : ℕ) : truncGeomDenom M 1 = M := by simp [truncGeomDenom_def]

/-- Closed-form geometric series identity `∑_{i=1}^M γ^i = γ (1 - γ^M) / (1 - γ)` for `γ ≠ 1`. -/
theorem truncGeomDenom_eq {γ : ℝ} (hγ : γ ≠ 1) :
    truncGeomDenom M γ = γ * (1 - γ ^ M) / (1 - γ) := by
  have hsub : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  induction M with
  | zero => simp [truncGeomDenom_def]
  | succ n ih =>
    rw [truncGeomDenom_def, Fin.sum_univ_castSucc]
    have hcast : (∑ i : Fin n, γ ^ ((i.castSucc : ℕ) + 1)) = truncGeomDenom n γ := rfl
    rw [hcast, ih, Fin.val_last, pow_succ]; field_simp; ring

/-- Normalization constant `c_γ = (∑_{i=1}^M γ^i)⁻¹` of the truncated geometric distribution. -/
def truncGeomNorm (M : ℕ) (γ : ℝ) : ℝ := (truncGeomDenom M γ)⁻¹

/-- Definitional unfolding of `truncGeomNorm`. -/
lemma truncGeomNorm_def (M : ℕ) (γ : ℝ) :
    truncGeomNorm M γ = (truncGeomDenom M γ)⁻¹ := by rw [truncGeomNorm]

/-- `genGeomNorm M 1 γ` coincides with `truncGeomNorm M γ`. -/
theorem genGeomNorm_one_eq_truncGeomNorm (M : ℕ) (γ : ℝ) :
    genGeomNorm M 1 γ = truncGeomNorm M γ := by
  rw [genGeomNorm_def, truncGeomNorm_def, genGeomDenom_one_eq_truncGeomDenom M γ]

/-- For `[NeZero M]` and `γ > 0`, `truncGeomNorm M γ` is strictly positive. -/
theorem truncGeomNorm_pos [NeZero M] {γ : ℝ} (hγ : 0 < γ) : 0 < truncGeomNorm M γ :=
  inv_pos.mpr (truncGeomDenom_pos hγ)

/-- At `γ = 1`, `truncGeomNorm M 1 = M⁻¹`. -/
@[simp] theorem truncGeomNorm_one (M : ℕ) : truncGeomNorm M 1 = (M : ℝ)⁻¹ := by
  simp [truncGeomNorm_def]

/-- Closed-form expression `truncGeomNorm M γ = (1 - γ) / (γ * (1 - γ^M))` for `γ ≠ 1`. -/
theorem truncGeomNorm_eq {γ : ℝ} (hγ : γ ≠ 1) :
    truncGeomNorm M γ = (1 - γ) / (γ * (1 - γ ^ M)) := by
  rw [truncGeomNorm_def, truncGeomDenom_eq hγ, inv_div]

/-- Truncated geometric PMF `q_γ(i) = c_γ γ^(i + 1)` on `Fin M` (`ρ = 1` specialization). -/
def truncGeomPMF [NeZero M] {γ : ℝ} (hγ : 0 < γ) : PMF (Fin M) := genGeomPMF 1 hγ

/-- Definitional unfolding of `truncGeomPMF`. -/
lemma truncGeomPMF_def [NeZero M] {γ : ℝ} (hγ : 0 < γ) :
    truncGeomPMF (M := M) hγ = genGeomPMF 1 hγ := by rw [truncGeomPMF]

/-- Pointwise mass evaluation of `truncGeomPMF hγ` at `i : Fin M`. -/
@[simp, grind =]
theorem truncGeomPMF_apply [NeZero M] {γ : ℝ} (hγ : 0 < γ) (i : Fin M) :
    truncGeomPMF (M := M) hγ i = ENNReal.ofReal (truncGeomNorm M γ * γ ^ ((i : ℕ) + 1)) := by
  rw [truncGeomPMF_def, genGeomPMF_apply, genGeomNorm_one_eq_truncGeomNorm, Real.rpow_one,
    rankVal_def, ← Nat.cast_add_one, Real.rpow_natCast]

/-- Real probability mass of `truncGeomPMF hγ` at `i : Fin M`. -/
@[grind =]
theorem prob_truncGeomPMF [NeZero M] {γ : ℝ} (hγ : 0 < γ) (i : Fin M) :
    prob (truncGeomPMF hγ) i = truncGeomNorm M γ * γ ^ ((i : ℕ) + 1) := by
  rw [truncGeomPMF_def, prob_genGeomPMF, genGeomNorm_one_eq_truncGeomNorm M γ, Real.rpow_one,
    rankVal_def, ← Nat.cast_add_one, Real.rpow_natCast]

/-- Every outcome of `Fin M` has strictly positive probability under `truncGeomPMF hγ`. -/
theorem prob_truncGeomPMF_pos [NeZero M] {γ : ℝ} (hγ : 0 < γ) (i : Fin M) :
    0 < prob (truncGeomPMF hγ) i := prob_genGeomPMF_pos 1 hγ i

/-- For `0 < γ ≤ 1`, `truncGeomPMF hγ0` is nonincreasing. -/
theorem isNonincreasingPMF_truncGeomPMF [NeZero M] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    IsNonincreasingPMF (truncGeomPMF (M := M) hγ0) :=
  isNonincreasingPMF_genGeomPMF zero_le_one hγ0 hγ1

/-- At `γ = 1`, `truncGeomPMF zero_lt_one` is the uniform distribution on `Fin M`. -/
@[simp] theorem truncGeomPMF_one [NeZero M] :
    truncGeomPMF (M := M) zero_lt_one = PMF.uniformFintype (Fin M) := genGeomPMF_one 1

private lemma sum_rankVal_mul_pow_eq (n : ℕ) {γ : ℝ} (hγ : γ ≠ 1) :
    ∑ i : Fin n, rankVal i * γ ^ ((i : ℕ) + 1) =
      (γ * (1 - γ ^ n) - (n : ℝ) * γ ^ (n + 1) * (1 - γ)) / (1 - γ) ^ 2 := by
  have hsub : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast : (∑ i : Fin m, rankVal i.castSucc * γ ^ ((i.castSucc : ℕ) + 1)) =
        ∑ i : Fin m, rankVal i * γ ^ ((i : ℕ) + 1) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [rankVal_def, rankVal_def, Fin.val_castSucc]
    rw [hcast, ih, rankVal_def, Fin.val_last, Nat.cast_succ, pow_succ γ m, pow_succ γ (m + 1)]
    field_simp; ring

/-- Closed-form first-order guessing entropy of `truncGeomPMF hγ0` for `0 < γ < 1`. -/
theorem guessingEntropy_truncGeomPMF_eq [NeZero M] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    guessingEntropy 1 (truncGeomPMF (M := M) hγ0) =
      1 / (1 - γ) - (M : ℝ) * γ ^ M / (1 - γ ^ M) := by
  rw [truncGeomPMF_def, guessingEntropy_genGeomPMF_eq zero_le_one hγ0 hγ1.le]
  have hsum1 : (∑ i : Fin M, rankVal i ^ (1 : ℝ) * γ ^ (rankVal i ^ (1 : ℝ))) =
      ∑ i : Fin M, rankVal i * γ ^ ((i : ℕ) + 1) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Real.rpow_one, rankVal_def, ← Nat.cast_add_one, Real.rpow_natCast]
  rw [hsum1, ← genGeomDenom_def, genGeomDenom_one_eq_truncGeomDenom M γ,
    sum_rankVal_mul_pow_eq M hγ1.ne, truncGeomDenom_eq hγ1.ne]
  have hsub : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ1.ne.symm
  have hγ_ne : γ ≠ 0 := hγ0.ne'
  have hsubM : 1 - γ ^ M ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hγ0.le hγ1 (NeZero.ne M)).ne.symm
  rw [pow_succ]; field_simp

/-- For `0 < γ ≤ 1`, `H(q_γ) = -log (truncGeomNorm M γ) - (log γ) G_1(q_γ)`. -/
theorem shannonEntropy_truncGeomPMF_eq_neg_log_sub [NeZero M] {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) :
    shannonEntropy (truncGeomPMF (M := M) hγ0) =
      -Real.log (truncGeomNorm M γ) -
        Real.log γ * guessingEntropy 1 (truncGeomPMF (M := M) hγ0) := by
  rw [truncGeomPMF_def, shannonEntropy_genGeomPMF_eq_neg_log_sub zero_le_one hγ0 hγ1,
    genGeomNorm_one_eq_truncGeomNorm M γ]

/-- Closed-form Shannon entropy of `truncGeomPMF hγ0` for `0 < γ < 1`. -/
theorem shannonEntropy_truncGeomPMF_eq [NeZero M] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    shannonEntropy (truncGeomPMF (M := M) hγ0) =
      Real.log (γ * (1 - γ ^ M) / (1 - γ)) -
        Real.log γ * (1 / (1 - γ) - (M : ℝ) * γ ^ M / (1 - γ ^ M)) := by
  rw [shannonEntropy_truncGeomPMF_eq_neg_log_sub hγ0 hγ1.le, truncGeomNorm_def, Real.log_inv,
    neg_neg, truncGeomDenom_eq hγ1.ne, guessingEntropy_truncGeomPMF_eq hγ0 hγ1]

/-- At `γ = 1`, `G_1(truncGeomPMF zero_lt_one) = (M + 1) / 2`. -/
theorem guessingEntropy_truncGeomPMF_one [NeZero M] :
    guessingEntropy 1 (truncGeomPMF (M := M) zero_lt_one) = ((M : ℝ) + 1) / 2 := by
  rw [truncGeomPMF_one, guessingEntropy_uniformFintype zero_le_one, uniformGuessingEntropy_one]

/-- At `γ = 1`, `H(truncGeomPMF zero_lt_one) = log M`. -/
theorem shannonEntropy_truncGeomPMF_one [NeZero M] :
    shannonEntropy (truncGeomPMF (M := M) zero_lt_one) = Real.log M := by
  rw [truncGeomPMF_one, shannonEntropy_uniformFintype]

/-- Unconditional Gibbs tangency bound for `G_1` vs. `H` on `0 < γ ≤ 1`. -/
theorem shannonEntropy_le_neg_log_truncGeomNorm_sub [NeZero M] {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (p : PMF (Fin M)) :
    shannonEntropy p ≤ -Real.log (truncGeomNorm M γ) - Real.log γ * guessingEntropy 1 p :=
  genGeomNorm_one_eq_truncGeomNorm M γ ▸
    shannonEntropy_le_neg_log_genGeomNorm_sub zero_le_one hγ0 hγ1 p

/-- Conditional Gibbs tangency bound for `G_1(X|Y)` vs. `H(X|Y)` on `0 < γ ≤ 1`. -/
theorem condShannonEntropy_le_neg_log_truncGeomNorm_sub [NeZero M] {ν : Measure Y}
    [IsProbabilityMeasure ν] {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    condShannonEntropy ν p ≤
      -Real.log (truncGeomNorm M γ) - Real.log γ * condGuessingEntropy 1 ν p :=
  genGeomNorm_one_eq_truncGeomNorm M γ ▸
    condShannonEntropy_le_neg_log_genGeomNorm_sub hp zero_le_one hγ0 hγ1

/-- Linear lower bound `-(log γ)⁻¹ (H(X|Y) + log (truncGeomNorm M γ)) ≤ G_1(X|Y)` for
`0 < γ < 1`. -/
theorem neg_inv_log_mul_add_le_condGuessingEntropy [NeZero M] {ν : Measure Y}
    [IsProbabilityMeasure ν] {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    -(Real.log γ)⁻¹ * (condShannonEntropy ν p + Real.log (truncGeomNorm M γ)) ≤
      condGuessingEntropy 1 ν p := by
  have hneg : 0 < -Real.log γ := neg_pos.mpr (Real.log_neg hγ0 hγ1)
  have hmul : condShannonEntropy ν p + Real.log (truncGeomNorm M γ) ≤
      (-Real.log γ) * condGuessingEntropy 1 ν p := by
    linarith [condShannonEntropy_le_neg_log_truncGeomNorm_sub (ν := ν) hp hγ0 hγ1.le]
  rw [← inv_neg]
  exact (inv_mul_le_iff₀ hneg).mpr (by simpa [mul_comm] using hmul)

/-- **Optimal lower bound on `G_1(X|Y)` vs. `H(X|Y)` (Theorem 1)**: for `[NeZero M]`, `ν`, `p`,
and all `γ ∈ (0, 1]` (`0 < γ` and `γ ≤ 1`, including the uniform limit `γ = 1`), if
`H(q_γ) ≤ H(X|Y)`, then `G_1(q_γ) ≤ G_1(X|Y)`. -/
theorem optimal_lower_bound_GH [NeZero M] {ν : Measure Y} [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hH : (if γ = 1 then Real.log M else
        Real.log (γ * (1 - γ ^ M) / (1 - γ)) -
          Real.log γ * (1 / (1 - γ) - (M : ℝ) * γ ^ M / (1 - γ ^ M))) ≤
      condShannonEntropy ν p) :
    (if γ = 1 then ((M : ℝ) + 1) / 2 else
      1 / (1 - γ) - (M : ℝ) * γ ^ M / (1 - γ ^ M)) ≤
      condGuessingEntropy 1 ν p := by
  rcases lt_or_eq_of_le hγ1 with hlt | rfl
  · simp only [hlt.ne, ↓reduceIte] at hH ⊢
    rw [← shannonEntropy_truncGeomPMF_eq hγ0 hlt, truncGeomPMF_def] at hH
    have hge := optimal_lower_bound_GrhoH hp zero_le_one hγ0 hγ1 hH
    rwa [← guessingEntropy_genGeomPMF_eq zero_le_one hγ0 hγ1, ← truncGeomPMF_def,
      guessingEntropy_truncGeomPMF_eq hγ0 hlt] at hge
  · simp only [↓reduceIte] at hH ⊢
    have hle : condShannonEntropy ν p ≤ Real.log M := by
      simpa using condRenyiEntropy_le_log_card ν hp zero_lt_one
    rw [condGuessingEntropy_eq_uniform_of_condShannonEntropy_eq ν hp zero_le_one
      (le_antisymm hle hH), uniformGuessingEntropy_one]

/-- Constant posterior `fun _ ↦ truncGeomPMF hγ0` attains the `(H, G_1)` curve on `γ ∈ (0, 1]`
(including `γ = 1`). -/
theorem optimal_lower_bound_GH_attained [NeZero M] (ν : Measure Y) [IsProbabilityMeasure ν]
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    condShannonEntropy ν (fun _ ↦ truncGeomPMF (M := M) hγ0) =
        (if γ = 1 then Real.log M else
          Real.log (γ * (1 - γ ^ M) / (1 - γ)) -
            Real.log γ * (1 / (1 - γ) - (M : ℝ) * γ ^ M / (1 - γ ^ M))) ∧
      condGuessingEntropy 1 ν (fun _ ↦ truncGeomPMF (M := M) hγ0) =
        (if γ = 1 then ((M : ℝ) + 1) / 2 else
          1 / (1 - γ) - (M : ℝ) * γ ^ M / (1 - γ ^ M)) := by
  rcases lt_or_eq_of_le hγ1 with hlt | rfl
  · simp only [hlt.ne, ↓reduceIte, condShannonEntropy_const, condGuessingEntropy_const]
    exact ⟨shannonEntropy_truncGeomPMF_eq hγ0 hlt, guessingEntropy_truncGeomPMF_eq hγ0 hlt⟩
  · simp only [↓reduceIte, condShannonEntropy_const, condGuessingEntropy_const]
    exact ⟨shannonEntropy_truncGeomPMF_one, guessingEntropy_truncGeomPMF_one⟩

private lemma tendsto_finset_sum_real {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_truncGeomDenom (M : ℕ) (γ : ℝ) : ContinuousAt (truncGeomDenom M) γ := by
  rw [show truncGeomDenom M = fun t ↦ ∑ j : Fin M, t ^ ((j : ℕ) + 1) from
    funext (truncGeomDenom_def M)]
  exact tendsto_finset_sum_real Finset.univ fun j _ ↦ (continuous_pow _).continuousAt

private def truncProb (M : ℕ) [NeZero M] (γ : ℝ) (i : Fin M) : ℝ :=
  if hγ : 0 < γ then prob (truncGeomPMF (M := M) hγ) i else 0

private lemma truncProb_of_pos [NeZero M] {γ : ℝ} (hγ : 0 < γ) (i : Fin M) :
    truncProb M γ i = prob (truncGeomPMF (M := M) hγ) i := by simp [truncProb, hγ]

private lemma tendsto_truncProb_one [NeZero M] (i : Fin M) :
    Tendsto (fun γ : ℝ ↦ truncProb M γ i) (𝓝[<] (1 : ℝ)) (𝓝 ((M : ℝ)⁻¹)) := by
  have hg : ContinuousAt (fun γ : ℝ ↦ truncGeomNorm M γ * γ ^ ((i : ℕ) + 1)) 1 :=
    ((continuousAt_truncGeomDenom M 1).inv₀
      (by rw [truncGeomDenom_one]; exact Nat.cast_ne_zero.mpr (NeZero.ne M))).mul
      (continuous_pow _).continuousAt
  have hlim : Tendsto (fun γ : ℝ ↦ truncGeomNorm M γ * γ ^ ((i : ℕ) + 1))
      (𝓝[<] (1 : ℝ)) (𝓝 ((M : ℝ)⁻¹)) := by
    simpa using hg.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with γ hγ
  rw [truncProb_of_pos hγ.1, prob_truncGeomPMF]

private lemma tendsto_truncProb_zero [NeZero M] (i : Fin M) :
    Tendsto (fun γ : ℝ ↦ truncProb M γ i) (𝓝[>] (0 : ℝ))
      (𝓝 (if i = 0 then (1 : ℝ) else 0)) := by
  let den : ℝ → ℝ := fun γ ↦ ∑ j : Fin M, γ ^ (j : ℕ)
  have hpow0 : ∀ j : Fin M, (0 : ℝ) ^ (j : ℕ) = if j = 0 then (1 : ℝ) else 0 := fun j ↦ by
    by_cases hj : j = 0 <;> simp [hj, zero_pow (Fin.val_ne_zero_iff.mpr _)]
  have hden0 : den 0 = 1 := by simp [den, hpow0, Finset.sum_ite_eq']
  have hcont : ContinuousAt (fun γ ↦ γ ^ (i : ℕ) / den γ) 0 :=
    (continuous_pow _).continuousAt.div
      (tendsto_finset_sum_real Finset.univ fun j _ ↦ (continuous_pow _).continuousAt)
      (by rw [hden0]; exact one_ne_zero)
  have hlim : Tendsto (fun γ ↦ γ ^ (i : ℕ) / den γ) (𝓝[>] (0 : ℝ))
      (𝓝 (if i = 0 then (1 : ℝ) else 0)) := by
    simpa [hpow0, hden0] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with γ hγ
  rw [truncProb_of_pos hγ.1, prob_truncGeomPMF, truncGeomNorm_def, truncGeomDenom_def]
  have hden_eq : (∑ j : Fin M, γ ^ ((j : ℕ) + 1)) = γ * den γ := by
    dsimp only [den]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ pow_succ' γ (j : ℕ)
  rw [hden_eq, pow_succ' γ (i : ℕ)]; have hγ_ne : γ ≠ 0 := hγ.1.ne'; field_simp

private lemma tendsto_shannonEntropy_of_tendsto_truncProb [NeZero M] {l : Filter ℝ}
    {q : Fin M → ℝ} (hq : ∀ i : Fin M, Tendsto (fun γ ↦ truncProb M γ i) l (𝓝 (q i))) :
    Tendsto (fun γ : ℝ ↦ if hγ : 0 < γ then shannonEntropy (truncGeomPMF (M := M) hγ) else 0)
      l (𝓝 (-∑ i : Fin M, q i * Real.log (q i))) := by
  have heq : (fun γ : ℝ ↦ if hγ : 0 < γ then shannonEntropy (truncGeomPMF (M := M) hγ) else 0) =
      fun γ ↦ -∑ i : Fin M, truncProb M γ i * Real.log (truncProb M γ i) := by
    ext γ; by_cases hγ : 0 < γ <;> simp [hγ, truncProb, shannonEntropy_def]
  rw [heq]
  exact (tendsto_finset_sum_real Finset.univ fun i _ ↦
    Real.continuous_mul_log.continuousAt.tendsto.comp (hq i)).neg

private lemma tendsto_guessingEntropy_of_tendsto_truncProb [NeZero M] {l : Filter ℝ}
    (hl : Set.Ioo (0 : ℝ) 1 ∈ l) {q : Fin M → ℝ}
    (hq : ∀ i : Fin M, Tendsto (fun γ ↦ truncProb M γ i) l (𝓝 (q i))) :
    Tendsto
      (fun γ : ℝ ↦ if hγ : 0 < γ then guessingEntropy 1 (truncGeomPMF (M := M) hγ) else 0)
      l (𝓝 (∑ i : Fin M, q i * rankVal i ^ (1 : ℝ))) := by
  refine (tendsto_finset_sum_real Finset.univ fun i _ ↦
    (hq i).mul_const (rankVal i ^ (1 : ℝ))).congr' ?_
  filter_upwards [hl] with γ hγ
  simp [hγ.1, truncProb_of_pos, guessingEntropy_eq_sum_of_isNonincreasingPMF zero_le_one
    (isNonincreasingPMF_truncGeomPMF hγ.1 hγ.2.le)]

/-- **Uniform limit as `γ → 1⁻`**: `H(q_γ) → log M` as `γ → 1⁻`. -/
theorem tendsto_shannonEntropy_truncGeomPMF_one [NeZero M] :
    Tendsto
      (fun γ : ℝ ↦ if hγ : 0 < γ then shannonEntropy (truncGeomPMF (M := M) hγ) else 0)
      (𝓝[<] (1 : ℝ)) (𝓝 (Real.log M)) := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have h := tendsto_shannonEntropy_of_tendsto_truncProb (M := M) tendsto_truncProb_one
  rwa [show (-∑ _i : Fin M, (M : ℝ)⁻¹ * Real.log ((M : ℝ)⁻¹)) = Real.log M by
    simp [Real.log_inv, ← mul_assoc, mul_inv_cancel₀ hM]] at h

/-- **Uniform limit as `γ → 1⁻`**: `G_1(q_γ) → (M + 1) / 2` as `γ → 1⁻`. -/
theorem tendsto_guessingEntropy_truncGeomPMF_one [NeZero M] :
    Tendsto
      (fun γ : ℝ ↦ if hγ : 0 < γ then guessingEntropy 1 (truncGeomPMF (M := M) hγ) else 0)
      (𝓝[<] (1 : ℝ)) (𝓝 (((M : ℝ) + 1) / 2)) := by
  have h := tendsto_guessingEntropy_of_tendsto_truncProb (M := M)
    (Ioo_mem_nhdsLT zero_lt_one) tendsto_truncProb_one
  rwa [show (∑ i : Fin M, (M : ℝ)⁻¹ * rankVal i ^ (1 : ℝ)) = ((M : ℝ) + 1) / 2 by
    rw [← Finset.mul_sum, ← uniformGuessingEntropy_def, uniformGuessingEntropy_one]] at h

/-- **Dirac limit as `γ → 0⁺`**: `H(q_γ) → 0` as `γ → 0⁺`. -/
theorem tendsto_shannonEntropy_truncGeomPMF_zero [NeZero M] :
    Tendsto
      (fun γ : ℝ ↦ if hγ : 0 < γ then shannonEntropy (truncGeomPMF (M := M) hγ) else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := tendsto_shannonEntropy_of_tendsto_truncProb (M := M) tendsto_truncProb_zero
  rwa [show (-∑ i : Fin M, (if i = 0 then (1 : ℝ) else 0) *
      Real.log (if i = 0 then (1 : ℝ) else 0)) = 0 by
    rw [neg_eq_zero]; exact Finset.sum_eq_zero fun i _ ↦ by by_cases hi : i = 0 <;> simp [hi]] at h

/-- **Dirac limit as `γ → 0⁺`**: `G_1(q_γ) → 1` as `γ → 0⁺`. -/
theorem tendsto_guessingEntropy_truncGeomPMF_zero [NeZero M] :
    Tendsto
      (fun γ : ℝ ↦ if hγ : 0 < γ then guessingEntropy 1 (truncGeomPMF (M := M) hγ) else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h := tendsto_guessingEntropy_of_tendsto_truncProb (M := M)
    (Ioo_mem_nhdsGT zero_lt_one) tendsto_truncProb_zero
  rwa [show (∑ i : Fin M, (if i = 0 then (1 : ℝ) else 0) * rankVal i ^ (1 : ℝ)) = 1 by
    rw [Finset.sum_eq_single (0 : Fin M)] <;> simp_all] at h

/-- **Full entropy-range attainability**: when `2 ≤ M`, for every `H ∈ Set.Ioo 0 (Real.log M)`,
there exists `γ ∈ (0, 1)` with `shannonEntropy (truncGeomPMF (M := M) hγ0) = H`. -/
theorem exists_gamma_shannonEntropy_truncGeomPMF_eq (hM : 2 ≤ M) {H : ℝ}
    (hH : H ∈ Set.Ioo 0 (Real.log M)) :
    ∃ (γ : ℝ) (hγ0 : 0 < γ), γ < 1 ∧
      @shannonEntropy M (@truncGeomPMF M ⟨by omega⟩ γ hγ0) = H := by
  have : NeZero M := ⟨by omega⟩
  let f : ℝ → ℝ := fun γ ↦ if hγ : 0 < γ then shannonEntropy (truncGeomPMF (M := M) hγ) else 0
  have hf_cont : ContinuousOn f (Set.Ioo 0 1) := by
    intro γ hγ
    have hg_cont : ContinuousAt (fun t : ℝ ↦ -∑ i : Fin M,
        (truncGeomNorm M t * t ^ ((i : ℕ) + 1)) *
          Real.log (truncGeomNorm M t * t ^ ((i : ℕ) + 1))) γ :=
      (tendsto_finset_sum_real Finset.univ fun i _ ↦
        Real.continuous_mul_log.continuousAt.comp
          (((continuousAt_truncGeomDenom M γ).inv₀
            (truncGeomDenom_pos hγ.1).ne').mul (continuous_pow _).continuousAt)).neg
    refine (hg_cont.congr ?_).continuousWithinAt
    filter_upwards [Ioi_mem_nhds hγ.1] with t (ht : 0 < t)
    dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true ht), shannonEntropy_def]
    simp_rw [prob_truncGeomPMF]
  obtain ⟨γ, hγ_mem, hγ_eq⟩ := IsPreconnected.intermediate_value_Ioo isPreconnected_Ioo
    (le_principal_iff.mpr (Ioo_mem_nhdsGT zero_lt_one))
    (le_principal_iff.mpr (Ioo_mem_nhdsLT zero_lt_one)) hf_cont
    tendsto_shannonEntropy_truncGeomPMF_zero tendsto_shannonEntropy_truncGeomPMF_one hH
  exact ⟨γ, hγ_mem.1, hγ_mem.2, by simpa [f, hγ_mem.1] using hγ_eq⟩

/-! ### Hyperbolic Parameterization of Guessing Advantage vs. Information Advantage -/

private lemma one_sub_exp_neg_two_mul (x : ℝ) :
    1 - Real.exp (-2 * x) = 2 * Real.exp (-x) * Real.sinh x := by
  rw [Real.sinh_eq, show 2 * Real.exp (-x) * ((Real.exp x - Real.exp (-x)) / 2) =
    Real.exp (-x) * Real.exp x - Real.exp (-x) * Real.exp (-x) by ring,
    ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  congr 2; ring

private lemma coth_eq_one_add_exp_div {x : ℝ} (hx : x ≠ 0) :
    Real.coth x = (1 + Real.exp (-2 * x)) / (1 - Real.exp (-2 * x)) := by
  have hsinh : Real.sinh x ≠ 0 := Real.sinh_ne_zero.mpr hx
  have hadd : 1 + Real.exp (-2 * x) = 2 * Real.exp (-x) * Real.cosh x := by
    rw [Real.cosh_eq, show 2 * Real.exp (-x) * ((Real.exp x + Real.exp (-x)) / 2) =
      Real.exp (-x) * Real.exp x + Real.exp (-x) * Real.exp (-x) by ring,
      ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    congr 2; ring
  rw [hadd, one_sub_exp_neg_two_mul, Real.coth_def,
    div_eq_div_iff hsinh (mul_ne_zero (mul_ne_zero two_ne_zero (Real.exp_ne_zero (-x))) hsinh)]
  ring

private lemma guessingEntropy_truncGeomPMF_exp_eq [NeZero M] {μ : ℝ} (hμ : 0 < μ) :
    guessingEntropy 1 (truncGeomPMF (M := M) (Real.exp_pos (-2 * μ))) =
      ((M : ℝ) + 1) / 2 - 1 / 2 * ((M : ℝ) * Real.coth ((M : ℝ) * μ) - Real.coth μ) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hγ1 : Real.exp (-2 * μ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpow : Real.exp (-2 * μ) ^ M = Real.exp (-2 * ((M : ℝ) * μ)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hne : ∀ {x : ℝ}, x ≠ 0 → 1 - Real.exp (-2 * x) ≠ 0 := fun {x : ℝ} hx ↦ by
    rw [one_sub_exp_neg_two_mul]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Real.exp_ne_zero (-x))) (Real.sinh_ne_zero.mpr hx)
  have h1 : 1 / (1 - Real.exp (-2 * μ)) = (1 + Real.coth μ) / 2 := by
    rw [coth_eq_one_add_exp_div hμ.ne']; have hs := hne hμ.ne'
    set e := Real.exp (-2 * μ); field_simp; ring
  have h2 : Real.exp (-2 * ((M : ℝ) * μ)) / (1 - Real.exp (-2 * ((M : ℝ) * μ))) =
      (Real.coth ((M : ℝ) * μ) - 1) / 2 := by
    have hm := (mul_pos hM_pos hμ).ne'; rw [coth_eq_one_add_exp_div hm]; have hs := hne hm
    set e := Real.exp (-2 * ((M : ℝ) * μ)); field_simp; ring
  rw [guessingEntropy_truncGeomPMF_eq (Real.exp_pos (-2 * μ)) hγ1, hpow, mul_div_assoc, h1, h2]
  ring

/-- Hyperbolic parameterization of guessing advantage of `truncGeomPMF (Real.exp_pos (-2 * μ))`:
`ΔG_1(X; Y) = (1 / 2) (M coth(M μ) - coth μ)`. -/
theorem guessingAdvantage_truncGeomPMF_exp [NeZero M] (ν : Measure Y) [IsProbabilityMeasure ν]
    {μ : ℝ} (hμ : 0 < μ) :
    guessingAdvantage 1 ν (fun _ ↦ truncGeomPMF (M := M) (Real.exp_pos (-2 * μ))) =
      1 / 2 * ((M : ℝ) * Real.coth ((M : ℝ) * μ) - Real.coth μ) := by
  rw [guessingAdvantage_const, uniformGuessingEntropy_one, guessingEntropy_truncGeomPMF_exp_eq hμ]
  ring

private lemma shannonEntropy_truncGeomPMF_exp_eq [NeZero M] {μ : ℝ} (hμ : 0 < μ) :
    shannonEntropy (truncGeomPMF (M := M) (Real.exp_pos (-2 * μ))) =
      Real.log (Real.sinh ((M : ℝ) * μ) / Real.sinh μ) -
        2 * μ * (1 / 2 * ((M : ℝ) * Real.coth ((M : ℝ) * μ) - Real.coth μ)) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hγ1 : Real.exp (-2 * μ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden : truncGeomDenom M (Real.exp (-2 * μ)) =
      Real.exp (-((M : ℝ) + 1) * μ) * (Real.sinh ((M : ℝ) * μ) / Real.sinh μ) := by
    have hpow : Real.exp (-2 * μ) ^ M = Real.exp (-2 * ((M : ℝ) * μ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hne : 2 * Real.exp (-μ) * Real.sinh μ ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Real.exp_ne_zero (-μ))) (Real.sinh_ne_zero.mpr hμ.ne')
    rw [truncGeomDenom_eq hγ1.ne, hpow, one_sub_exp_neg_two_mul μ,
      one_sub_exp_neg_two_mul ((M : ℝ) * μ), div_eq_iff hne]
    have hexp_id : Real.exp (-((M : ℝ) + 1) * μ) * Real.exp (-μ) =
        Real.exp (-2 * μ) * Real.exp (-((M : ℝ) * μ)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [show Real.exp (-((M : ℝ) + 1) * μ) * (Real.sinh ((M : ℝ) * μ) / Real.sinh μ) *
        (2 * Real.exp (-μ) * Real.sinh μ) =
      2 * (Real.sinh ((M : ℝ) * μ) / Real.sinh μ * Real.sinh μ) *
        (Real.exp (-((M : ℝ) + 1) * μ) * Real.exp (-μ)) by ring,
      div_mul_cancel₀ _ (Real.sinh_ne_zero.mpr hμ.ne'), hexp_id]
    ring
  have hdiv_pos : 0 < Real.sinh ((M : ℝ) * μ) / Real.sinh μ :=
    div_pos (Real.sinh_pos_iff.mpr (mul_pos hM_pos hμ)) (Real.sinh_pos_iff.mpr hμ)
  rw [shannonEntropy_truncGeomPMF_eq_neg_log_sub (Real.exp_pos (-2 * μ)) hγ1.le,
    truncGeomNorm_def, Real.log_inv, neg_neg, hden,
    Real.log_mul (Real.exp_ne_zero _) hdiv_pos.ne', Real.log_exp, Real.log_exp,
    guessingEntropy_truncGeomPMF_exp_eq hμ]
  ring

/-- Simplified hyperbolic parameterization of Shannon information advantage for `γ = e^(-2μ)`:
`ΔH_1(X; Y) = log (M sinh μ / sinh(M μ)) + 2 μ ΔG_1(X; Y)`. -/
theorem infoAdvantage_truncGeomPMF_exp_simplified [NeZero M] (ν : Measure Y)
    [IsProbabilityMeasure ν] {μ : ℝ} (hμ : 0 < μ) :
    infoAdvantage 1 ν (fun _ ↦ truncGeomPMF (M := M) (Real.exp_pos (-2 * μ))) =
      Real.log ((M : ℝ) * Real.sinh μ / Real.sinh ((M : ℝ) * μ)) +
        2 * μ * (1 / 2 * ((M : ℝ) * Real.coth ((M : ℝ) * μ) - Real.coth μ)) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hdiv_pos : 0 < Real.sinh ((M : ℝ) * μ) / Real.sinh μ :=
    div_pos (Real.sinh_pos_iff.mpr (mul_pos hM_pos hμ)) (Real.sinh_pos_iff.mpr hμ)
  have hlog := Real.log_div hM_pos.ne' hdiv_pos.ne'
  rw [div_div_eq_mul_div] at hlog
  rw [infoAdvantage_const, renyiEntropy_one, shannonEntropy_truncGeomPMF_exp_eq hμ]
  linarith

/-- Hyperbolic parameterization of Shannon information advantage for `γ = e^(-2μ)`:
`ΔH_1(X; Y) = log (M sinh μ / sinh(M μ)) + 2 μ (log e) ((1 / 2) (M coth(M μ) - coth μ))`. -/
theorem infoAdvantage_truncGeomPMF_exp [NeZero M] (ν : Measure Y) [IsProbabilityMeasure ν]
    {μ : ℝ} (hμ : 0 < μ) :
    infoAdvantage 1 ν (fun _ ↦ truncGeomPMF (M := M) (Real.exp_pos (-2 * μ))) =
      Real.log ((M : ℝ) * Real.sinh μ / Real.sinh ((M : ℝ) * μ)) +
        2 * μ * Real.log (Real.exp 1) *
          (1 / 2 * ((M : ℝ) * Real.coth ((M : ℝ) * μ) - Real.coth μ)) := by
  rw [Real.log_exp, mul_one]; exact infoAdvantage_truncGeomPMF_exp_simplified ν hμ

/-- **Optimal upper bound on guessing advantage `ΔG_1(X; Y)` vs. `ΔH_1(X; Y)`**: for `μ > 0`,
if `ΔH_1(X; Y) ≤ log (M sinh μ / sinh(M μ)) + 2 μ (log e) ((1 / 2) (M coth(M μ) - coth μ))`,
then `ΔG_1(X; Y) ≤ (1 / 2) (M coth(M μ) - coth μ)`. -/
theorem optimal_upper_bound_deltaG_deltaH [NeZero M] {ν : Measure Y} [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) {μ : ℝ} (hμ : 0 < μ)
    (hH : infoAdvantage 1 ν p ≤
      Real.log ((M : ℝ) * Real.sinh μ / Real.sinh ((M : ℝ) * μ)) +
        2 * μ * Real.log (Real.exp 1) *
          (1 / 2 * ((M : ℝ) * Real.coth ((M : ℝ) * μ) - Real.coth μ))) :
    guessingAdvantage 1 ν p ≤ 1 / 2 * ((M : ℝ) * Real.coth ((M : ℝ) * μ) - Real.coth μ) := by
  have hγ0 := Real.exp_pos (-2 * μ)
  have hγ1 : Real.exp (-2 * μ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [← infoAdvantage_truncGeomPMF_exp ν hμ, infoAdvantage_def, infoAdvantage_const,
    condRenyiEntropy_one, renyiEntropy_one, truncGeomPMF_def] at hH
  have hge := optimal_lower_bound_GrhoH hp zero_le_one hγ0 hγ1.le (by linarith)
  rw [← guessingEntropy_genGeomPMF_eq zero_le_one hγ0 hγ1.le, ← truncGeomPMF_def,
    guessingEntropy_truncGeomPMF_exp_eq hμ] at hge
  rw [guessingAdvantage_def, uniformGuessingEntropy_one]; linarith

/-- Constant posterior `fun _ ↦ truncGeomPMF (Real.exp_pos (-2 * μ))` attains the
`(ΔH_1, ΔG_1)` upper-bound curve. -/
theorem optimal_upper_bound_deltaG_deltaH_attained [NeZero M] (ν : Measure Y)
    [IsProbabilityMeasure ν] {μ : ℝ} (hμ : 0 < μ) :
    infoAdvantage 1 ν (fun _ ↦ truncGeomPMF (M := M) (Real.exp_pos (-2 * μ))) =
        Real.log ((M : ℝ) * Real.sinh μ / Real.sinh ((M : ℝ) * μ)) +
          2 * μ * Real.log (Real.exp 1) *
            (1 / 2 * ((M : ℝ) * Real.coth ((M : ℝ) * μ) - Real.coth μ)) ∧
      guessingAdvantage 1 ν (fun _ ↦ truncGeomPMF (M := M) (Real.exp_pos (-2 * μ))) =
        1 / 2 * ((M : ℝ) * Real.coth ((M : ℝ) * μ) - Real.coth μ) :=
  ⟨infoAdvantage_truncGeomPMF_exp ν hμ, guessingAdvantage_truncGeomPMF_exp ν hμ⟩

/-- **Standing-hypothesis non-vacuity witness** verifying that on `M = 2` and `Y = Unit` with
Dirac marginal `Measure.dirac ()`, the constant posterior `fun _ ↦ truncGeomPMF (1 / 2)` is
measurable, non-uniform, non-Dirac, has strictly positive information and guessing advantages,
and attains equality in eq. (5) (`optimal_lower_bound_GH_attained`). -/
theorem nonvacuity_shannonBounds :
    let q : PMF (Fin 2) := truncGeomPMF (M := 2) (by norm_num : (0 : ℝ) < 1 / 2)
    let p : Unit → PMF (Fin 2) := fun _ ↦ q
    IsProbabilityMeasure (Measure.dirac ()) ∧
      IsMeasurablePosterior p ∧
      q ≠ PMF.uniformFintype (Fin 2) ∧
      q ≠ PMF.pure 0 ∧
      0 < infoAdvantage 1 (Measure.dirac ()) p ∧
      0 < guessingAdvantage 1 (Measure.dirac ()) p ∧
      condShannonEntropy (Measure.dirac ()) p =
        Real.log ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ 2) / (1 - 1 / 2)) -
          Real.log (1 / 2) *
            (1 / (1 - 1 / 2) - (2 : ℝ) * (1 / 2) ^ 2 / (1 - (1 / 2) ^ 2)) ∧
      condGuessingEntropy 1 (Measure.dirac ()) p =
        1 / (1 - 1 / 2) - (2 : ℝ) * (1 / 2) ^ 2 / (1 - (1 / 2) ^ 2) := by
  dsimp only
  have hγ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hγ1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hq_ne_unif : truncGeomPMF (M := 2) hγ0 ≠ PMF.uniformFintype (Fin 2) := by
    intro h
    have h01 : prob (truncGeomPMF (M := 2) hγ0) 0 = prob (truncGeomPMF (M := 2) hγ0) 1 := by
      rw [h, prob_uniformFintype, prob_uniformFintype]
    rw [prob_truncGeomPMF, prob_truncGeomPMF] at h01
    simp only [Fin.val_zero, Fin.val_one, zero_add, pow_one] at h01
    have hpow := mul_left_cancel₀ (truncGeomNorm_pos (M := 2) hγ0).ne' h01
    norm_num at hpow
  have hq_ne_pure : truncGeomPMF (M := 2) hγ0 ≠ PMF.pure 0 := by
    intro h
    have hpos : 0 < prob (truncGeomPMF (M := 2) hγ0) 1 :=
      prob_truncGeomPMF_pos (M := 2) hγ0 1
    have h1 : prob (truncGeomPMF (M := 2) hγ0) 1 = prob (PMF.pure (0 : Fin 2)) 1 := by rw [h]
    have hne : (1 : Fin 2) ≠ 0 := by decide
    rw [prob_def, prob_def, PMF.pure_apply] at h1
    simp only [hne, ↓reduceIte, ENNReal.toReal_zero] at h1
    rw [prob_def] at hpos
    linarith
  have hInfo :
      0 < infoAdvantage 1 (Measure.dirac ()) (fun _ : Unit ↦ truncGeomPMF (M := 2) hγ0) := by
    rw [infoAdvantage_const, renyiEntropy_one]
    have hlt : shannonEntropy (truncGeomPMF (M := 2) hγ0) < Real.log (2 : ℕ) :=
      lt_of_le_of_ne (shannonEntropy_le_log_card (truncGeomPMF (M := 2) hγ0))
        ((shannonEntropy_eq_log_card_iff (truncGeomPMF (M := 2) hγ0)).not.mpr hq_ne_unif)
    linarith
  have hGuess :
      0 < guessingAdvantage 1 (Measure.dirac ())
        (fun _ : Unit ↦ truncGeomPMF (M := 2) hγ0) := by
    rw [guessingAdvantage_const, uniformGuessingEntropy_one,
      guessingEntropy_truncGeomPMF_eq hγ0 hγ1]
    simp only [Nat.cast_ofNat]
    norm_num
  obtain ⟨hAttH, hAttG⟩ :=
    optimal_lower_bound_GH_attained (M := 2) (Measure.dirac ()) hγ0 hγ1.le
  simp only [hγ1.ne, ↓reduceIte, Nat.cast_ofNat] at hAttH hAttG
  exact ⟨inferInstance, isMeasurablePosterior_const _, hq_ne_unif, hq_ne_pure, hInfo, hGuess,
    hAttH, hAttG⟩

end TruncatedGeometric

end Papers.arxiv_2401_17057

end
