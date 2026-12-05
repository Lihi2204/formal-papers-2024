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

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Renyi.Entropy

import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Guessing Advantage vs. Rényi Entropy: Unconditional Definitions and Foundational API

This module formalizes the unconditional definitions and rearrangement properties from Section I
(Introduction) and Section II (Notations) of Julien Béguinot and Olivier Rioul, *"What can
Information Guess? Guessing Advantage vs. Rényi Entropy for Small Leakages"*
(`arXiv:2401.17057v1`):
- Real probability mass `prob p i` of a secret `X` taking values in `Fin M` (`{1, ..., M}`) and
  the Hölder conjugate `holderConj α = α / (α - 1)`.
- Unconditional Rényi `α`-norm `renyiNorm α p` (`‖p‖_α = K_α(X)`), Shannon entropy
  `shannonEntropy p` (`H(X) = H_1(X)`), maximum probability `maxProb p` (`max p_X`), min-entropy
  `minEntropy p` (`H_∞(X)`), and Rényi entropy `renyiEntropy α p` (`H_α(X) = -α' log ‖p‖_α`),
  together with bridges to canonical `PaperLib` declarations
  (`InformationTheory.pmfShannonEntropyReal`, `InformationTheory.pmfMinEntropy`,
  `InformationTheory.pmfRenyiEntropy`).
- 1-indexed rank `rankVal i = i + 1`, permuted `ρ`-guessing moments `guessingMomentPerm ρ p σ`,
  `ρ`-guessing entropy `guessingEntropy ρ p` (`G_ρ(X)`), the rearrangement theorem showing that
  `G_ρ(p)` is minimized by arranging probabilities in nonincreasing order (`IsNonincreasingPMF`),
  and the uniform guessing moments `uniformGuessingEntropy ρ M` (`G_ρ(M)`), including closed forms
  for `G_1(M)`, `G_2(M)`, and variance nonnegativity/positivity `G_{2ρ}(M) - G_ρ(M)^2 ≥ 0`.

All entropies are expressed in nats (`Real.log`, so `log e = Real.log (Real.exp 1) = 1`), matching
`PaperLib.InformationTheory.Entropy.Shannon` and `PaperLib.InformationTheory.Renyi.Entropy`.

## Main declarations

- `Papers.arxiv_2401_17057.prob`, `Papers.arxiv_2401_17057.holderConj`
- `Papers.arxiv_2401_17057.renyiNorm`, `Papers.arxiv_2401_17057.shannonEntropy`,
  `Papers.arxiv_2401_17057.maxProb`, `Papers.arxiv_2401_17057.minEntropy`,
  `Papers.arxiv_2401_17057.renyiEntropy`
- `Papers.arxiv_2401_17057.shannonEntropy_eq_pmfShannonEntropyReal`,
  `Papers.arxiv_2401_17057.pmfMinEntropy_eq_ofReal_minEntropy`,
  `Papers.arxiv_2401_17057.pmfRenyiEntropy_eq_ofReal_renyiEntropy`
- `Papers.arxiv_2401_17057.rankVal`, `Papers.arxiv_2401_17057.guessingMomentPerm`,
  `Papers.arxiv_2401_17057.guessingEntropy`, `Papers.arxiv_2401_17057.IsNonincreasingPMF`,
  `Papers.arxiv_2401_17057.guessingEntropy_eq_of_antitone_perm`,
  `Papers.arxiv_2401_17057.guessingEntropy_eq_sum_of_isNonincreasingPMF`,
  `Papers.arxiv_2401_17057.uniformGuessingEntropy`

## Source correspondence

- Section II (lines 226–234): `prob`, `holderConj`, `renyiNorm`, `shannonEntropy`, `maxProb`,
  `minEntropy`, `renyiEntropy`, `exp_one_sub_div_mul_renyiEntropy`, and uniform-distribution
  identities.
- Section II (lines 236–242): `rankVal`, `guessingMomentPerm`, `guessingEntropy`,
  `IsNonincreasingPMF`, `exists_perm_antitone_prob`, `guessingMomentPerm_antitone_le`,
  `guessingEntropy_eq_of_antitone_perm`, `guessingEntropy_eq_sum_of_isNonincreasingPMF`,
  `uniformGuessingEntropy`, `uniformGuessingEntropy_one`, `uniformGuessingEntropy_two`,
  `uniformGuessingEntropy_nonneg_var`, `uniformGuessingEntropy_pos_var`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_17057

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

/-! ### Real PMF mass on `Fin M` and Hölder conjugate -/

section ProbAndHolderConj

variable {M : ℕ}

/-- Real-valued probability mass `p(i) ∈ [0, 1]` of `p : PMF (Fin M)` at `i : Fin M`. -/
def prob (p : PMF (Fin M)) (i : Fin M) : ℝ := (p i).toReal

/-- Definitional unfolding of `prob`. -/
lemma prob_def (p : PMF (Fin M)) (i : Fin M) : prob p i = (p i).toReal := by rw [prob]

/-- Pointwise evaluation of `prob p i`. -/
@[simp, grind =]
lemma prob_apply (p : PMF (Fin M)) (i : Fin M) : prob p i = (p i).toReal := prob_def p i

/-- Every probability mass `prob p i` is nonnegative. -/
theorem prob_nonneg (p : PMF (Fin M)) (i : Fin M) : 0 ≤ prob p i :=
  ENNReal.toReal_nonneg

/-- Every probability mass `prob p i` is at most `1`. -/
theorem prob_le_one (p : PMF (Fin M)) (i : Fin M) : prob p i ≤ 1 :=
  ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one i)

/-- Membership in `p.support` is equivalent to strict positivity of `prob p i`. -/
theorem mem_support_iff_prob_pos (p : PMF (Fin M)) (i : Fin M) :
    i ∈ p.support ↔ 0 < prob p i := by
  rw [PMF.mem_support_iff, prob_def, ENNReal.toReal_pos_iff]
  exact ⟨fun h ↦ ⟨pos_iff_ne_zero.mpr h, p.apply_lt_top i⟩, fun h ↦ h.1.ne'⟩

/-- `prob p i = 0` iff `p i = 0`. -/
theorem prob_eq_zero_iff (p : PMF (Fin M)) (i : Fin M) :
    prob p i = 0 ↔ p i = 0 := by
  rw [prob_def, ENNReal.toReal_eq_zero_iff]
  exact ⟨fun h ↦ h.resolve_right (p.apply_ne_top i), Or.inl⟩

/-- The real probability masses of `p : PMF (Fin M)` sum to `1`. -/
theorem sum_prob (p : PMF (Fin M)) : ∑ i : Fin M, prob p i = 1 :=
  p.sum_toReal_eq_one

/-- Two probability mass functions on `Fin M` are equal if their real masses agree pointwise. -/
theorem prob_eq_of_ext {p q : PMF (Fin M)} (h : ∀ i, prob p i = prob q i) : p = q :=
  PMF.ext fun i ↦ (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top i) (q.apply_ne_top i)).1 (h i)

/-- Pointwise equality of real probability masses is equivalent to equality of `PMF`s on `Fin M`. -/
theorem ext_prob {p q : PMF (Fin M)} : (∀ i, prob p i = prob q i) ↔ p = q :=
  ⟨prob_eq_of_ext, fun h _ ↦ h ▸ rfl⟩

/-- Every outcome of `Fin M` has real probability `(M : ℝ)⁻¹` under `PMF.uniformFintype (Fin M)`. -/
theorem prob_uniformFintype [NeZero M] (i : Fin M) :
    prob (PMF.uniformFintype (Fin M)) i = (M : ℝ)⁻¹ := by
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp (NeZero.pos M)
  simp

/-- Every `p : PMF (Fin M)` has at least one outcome with strictly positive real probability. -/
theorem exists_prob_pos (p : PMF (Fin M)) : ∃ i : Fin M, 0 < prob p i := by
  by_contra! h
  have h0 : ∑ i : Fin M, prob p i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ le_antisymm (h i) (prob_nonneg p i)
  linarith [sum_prob p]

/-- Permuting a probability mass function on `Fin M` by `σ : Equiv.Perm (Fin M)`. -/
def permPMF (p : PMF (Fin M)) (σ : Equiv.Perm (Fin M)) : PMF (Fin M) :=
  PMF.ofFintype (fun i ↦ p (σ i)) (by
    rw [Equiv.Perm.sum_comp σ Finset.univ (fun i ↦ p i) (by simp),
      ← tsum_fintype (L := .unconditional _) fun i ↦ p i, p.tsum_coe])

/-- Definitional unfolding of `permPMF`. -/
lemma permPMF_def (p : PMF (Fin M)) (σ : Equiv.Perm (Fin M)) :
    permPMF p σ =
      PMF.ofFintype (fun i ↦ p (σ i)) (by
        rw [Equiv.Perm.sum_comp σ Finset.univ (fun i ↦ p i) (by simp),
          ← tsum_fintype (L := .unconditional _) fun i ↦ p i, p.tsum_coe]) := by
  rw [permPMF]

/-- Pointwise evaluation of `permPMF p σ`. -/
@[grind =]
theorem prob_permPMF (p : PMF (Fin M)) (σ : Equiv.Perm (Fin M)) (i : Fin M) :
    prob (permPMF p σ) i = prob p (σ i) := by
  rw [prob_def, permPMF_def, PMF.ofFintype_apply, prob_def]

/-- The Hölder conjugate `α' = α / (α - 1)` of an order `α : ℝ`. -/
def holderConj (α : ℝ) : ℝ := α / (α - 1)

/-- Definitional unfolding of `holderConj`. -/
lemma holderConj_def (α : ℝ) : holderConj α = α / (α - 1) := by rw [holderConj]

/-- The Hölder conjugate identity `α⁻¹ + (holderConj α)⁻¹ = 1` for `α ≠ 0` and `α ≠ 1`. -/
theorem inv_add_inv_holderConj {α : ℝ} (h0 : α ≠ 0) (h1 : α ≠ 1) :
    α⁻¹ + (holderConj α)⁻¹ = 1 := by
  have hsub : α - 1 ≠ 0 := sub_ne_zero.mpr h1
  rw [holderConj_def]; field_simp; ring

/-- The conjugate product relation `(holderConj α - 1) * (α - 1) = 1` for `α ≠ 1`. -/
theorem holderConj_sub_one_mul_sub_one {α : ℝ} (h1 : α ≠ 1) :
    (holderConj α - 1) * (α - 1) = 1 := by
  have hsub : α - 1 ≠ 0 := sub_ne_zero.mpr h1
  rw [holderConj_def]; field_simp; ring

/-- For `α ≠ 1`, `holderConj α - 1 = (α - 1)⁻¹`. -/
theorem holderConj_sub_one {α : ℝ} (h1 : α ≠ 1) : holderConj α - 1 = (α - 1)⁻¹ := by
  have hsub : α - 1 ≠ 0 := sub_ne_zero.mpr h1
  rw [holderConj_def]; field_simp; ring

/-- For `α ≠ 1`, `1 - holderConj α = (1 - α)⁻¹`. -/
theorem one_sub_holderConj {α : ℝ} (h1 : α ≠ 1) : 1 - holderConj α = (1 - α)⁻¹ := by
  have hsub : α - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hsub' : 1 - α ≠ 0 := sub_ne_zero.mpr h1.symm
  rw [holderConj_def]; field_simp; ring

/-- For `α ≠ 0`, `holderConj α / α = (α - 1)⁻¹`. -/
theorem holderConj_div_self {α : ℝ} (h0 : α ≠ 0) : holderConj α / α = (α - 1)⁻¹ := by
  rw [holderConj_def, div_right_comm, div_self h0, one_div]

/-- For any `α : ℝ`, `(1 - α) / α = -(holderConj α)⁻¹`. -/
theorem one_sub_div_eq_neg_inv_holderConj (α : ℝ) : (1 - α) / α = -(holderConj α)⁻¹ := by
  rw [holderConj_def, inv_div]; ring

/-- For `0 < α < 1`, the Hölder conjugate `holderConj α` is strictly negative. -/
theorem holderConj_neg_of_lt_one {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : holderConj α < 0 := by
  rw [holderConj_def]; exact div_neg_of_pos_of_neg h0 (sub_neg.mpr h1)

/-- For `α < 1`, `holderConj α - 1 < 0`. -/
theorem holderConj_sub_one_neg_of_lt_one {α : ℝ} (h1 : α < 1) : holderConj α - 1 < 0 := by
  rw [holderConj_sub_one h1.ne, inv_lt_zero]; linarith

/-- For `1 < α`, `1 < holderConj α`. -/
theorem one_lt_holderConj_of_one_lt {α : ℝ} (h1 : 1 < α) : 1 < holderConj α := by
  have h : 0 < holderConj α - 1 := by rw [holderConj_sub_one h1.ne', inv_pos]; linarith
  linarith

/-- For `1 < α`, `0 < holderConj α`. -/
theorem holderConj_pos_of_one_lt {α : ℝ} (h1 : 1 < α) : 0 < holderConj α :=
  lt_trans zero_lt_one (one_lt_holderConj_of_one_lt h1)

/-- For `1 < α`, `0 < holderConj α - 1`. -/
theorem holderConj_sub_one_pos_of_one_lt {α : ℝ} (h1 : 1 < α) : 0 < holderConj α - 1 := by
  rw [holderConj_sub_one h1.ne', inv_pos]; linarith

end ProbAndHolderConj

/-! ### Unconditional Entropies, Norms, and Bridges to `PaperLib` -/

section UnconditionalEntropies

variable {M : ℕ}

/-- The Rényi `α`-norm `‖p‖_α = K_α(X) = (∑ i, p(i)^α)^(1/α)` of `p : PMF (Fin M)`. -/
def renyiNorm (α : ℝ) (p : PMF (Fin M)) : ℝ :=
  (∑ i : Fin M, prob p i ^ α) ^ (1 / α)

/-- Definitional unfolding of `renyiNorm`. -/
lemma renyiNorm_def (α : ℝ) (p : PMF (Fin M)) :
    renyiNorm α p = (∑ i : Fin M, prob p i ^ α) ^ (1 / α) := by rw [renyiNorm]

/-- The power sum `∑ i, p(i)^α` of any `p : PMF (Fin M)` is strictly positive. -/
theorem sum_prob_rpow_pos (α : ℝ) (p : PMF (Fin M)) :
    0 < ∑ i : Fin M, prob p i ^ α := by
  obtain ⟨i₀, hi₀⟩ := exists_prob_pos p
  exact Finset.sum_pos' (fun i _ ↦ Real.rpow_nonneg (prob_nonneg p i) α)
    ⟨i₀, Finset.mem_univ i₀, Real.rpow_pos_of_pos hi₀ α⟩

/-- The Rényi `α`-norm `renyiNorm α p` of any `p : PMF (Fin M)` is strictly positive. -/
theorem renyiNorm_pos (α : ℝ) (p : PMF (Fin M)) : 0 < renyiNorm α p :=
  Real.rpow_pos_of_pos (sum_prob_rpow_pos α p) (1 / α)

/-- The Rényi `α`-norm `renyiNorm α p` is always nonnegative. -/
theorem renyiNorm_nonneg (α : ℝ) (p : PMF (Fin M)) : 0 ≤ renyiNorm α p :=
  (renyiNorm_pos α p).le

/-- Permuting a PMF preserves its Rényi `α`-norm. -/
@[simp]
theorem renyiNorm_permPMF (α : ℝ) (p : PMF (Fin M)) (σ : Equiv.Perm (Fin M)) :
    renyiNorm α (permPMF p σ) = renyiNorm α p := by
  simp only [renyiNorm_def, prob_permPMF]
  rw [Equiv.Perm.sum_comp σ Finset.univ (fun i ↦ prob p i ^ α) (by simp)]

/-- At order `α = 1`, `‖p‖_1 = 1`. -/
@[simp]
theorem renyiNorm_one (p : PMF (Fin M)) : renyiNorm 1 p = 1 := by
  simp [renyiNorm_def]

/-- For `α > 0`, raising `renyiNorm α p` to the power `α` recovers `∑ i, p(i)^α`. -/
theorem renyiNorm_rpow {α : ℝ} (hα : 0 < α) (p : PMF (Fin M)) :
    renyiNorm α p ^ α = ∑ i : Fin M, prob p i ^ α := by
  rw [renyiNorm_def,
    ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (prob_nonneg p i) α),
    one_div_mul_cancel hα.ne', Real.rpow_one]

/-- The Rényi `α`-norm of the uniform distribution on `Fin M` is `M^((1 - α) / α)`. -/
theorem renyiNorm_uniformFintype [NeZero M] (α : ℝ) :
    renyiNorm α (PMF.uniformFintype (Fin M)) = (M : ℝ) ^ ((1 - α) / α) := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  rw [renyiNorm_def]
  simp only [prob_uniformFintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hdiv : (M : ℝ) * ((M : ℝ)⁻¹) ^ α = (M : ℝ) ^ (1 - α) := by
    rw [Real.inv_rpow hM.le, Real.rpow_sub hM, Real.rpow_one, div_eq_mul_inv]
  rw [hdiv, ← Real.rpow_mul hM.le]; congr 1; ring

/-- Unconditional discrete Shannon entropy `H(p) = -∑ i, p(i) log p(i)` in nats. -/
def shannonEntropy (p : PMF (Fin M)) : ℝ := -∑ i : Fin M, prob p i * Real.log (prob p i)

/-- Definitional unfolding of `shannonEntropy`. -/
lemma shannonEntropy_def (p : PMF (Fin M)) :
    shannonEntropy p = -∑ i : Fin M, prob p i * Real.log (prob p i) := by rw [shannonEntropy]

/-- `shannonEntropy p` coincides with `InformationTheory.pmfShannonEntropyReal p`. -/
theorem shannonEntropy_eq_pmfShannonEntropyReal (p : PMF (Fin M)) :
    shannonEntropy p = InformationTheory.pmfShannonEntropyReal p := by
  rw [shannonEntropy_def, InformationTheory.pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.negMulLog]

/-- Permuting a PMF preserves its Shannon entropy. -/
@[simp]
theorem shannonEntropy_permPMF (p : PMF (Fin M)) (σ : Equiv.Perm (Fin M)) :
    shannonEntropy (permPMF p σ) = shannonEntropy p := by
  simp only [shannonEntropy_def, prob_permPMF]
  rw [Equiv.Perm.sum_comp σ Finset.univ (fun i ↦ prob p i * Real.log (prob p i)) (by simp)]

/-- Discrete Shannon entropy `shannonEntropy p` is nonnegative. -/
theorem shannonEntropy_nonneg (p : PMF (Fin M)) : 0 ≤ shannonEntropy p :=
  shannonEntropy_eq_pmfShannonEntropyReal p ▸ InformationTheory.pmfShannonEntropyReal_nonneg p

/-- Discrete Shannon entropy on `Fin M` is bounded above by `log M`. -/
theorem shannonEntropy_le_log_card (p : PMF (Fin M)) : shannonEntropy p ≤ Real.log M := by
  rw [shannonEntropy_eq_pmfShannonEntropyReal]
  simpa using InformationTheory.pmfShannonEntropyReal_le_log_card p

/-- The Shannon entropy of a Dirac distribution `PMF.pure a` is `0`. -/
@[simp]
theorem shannonEntropy_pure (a : Fin M) : shannonEntropy (PMF.pure a) = 0 := by
  rw [shannonEntropy_eq_pmfShannonEntropyReal, InformationTheory.pmfShannonEntropyReal_pure]

/-- The Shannon entropy of the uniform distribution on `Fin M` is `log M`. -/
@[simp]
theorem shannonEntropy_uniformFintype [NeZero M] :
    shannonEntropy (PMF.uniformFintype (Fin M)) = Real.log M := by
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp (NeZero.pos M)
  rw [shannonEntropy_eq_pmfShannonEntropyReal]
  simpa using
    (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (Fin M))).mpr rfl

/-- Discrete Shannon entropy on `Fin M` equals `log M` if and only if `p` is uniform. -/
theorem shannonEntropy_eq_log_card_iff [NeZero M] (p : PMF (Fin M)) :
    shannonEntropy p = Real.log M ↔ p = PMF.uniformFintype (Fin M) := by
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp (NeZero.pos M)
  rw [shannonEntropy_eq_pmfShannonEntropyReal]
  simpa using InformationTheory.pmfShannonEntropyReal_eq_log_card_iff p

/-- The maximum probability mass `max p_X = ⨆ i, p(i)` of `p : PMF (Fin M)`. -/
def maxProb (p : PMF (Fin M)) : ℝ := ⨆ i : Fin M, prob p i

/-- Definitional unfolding of `maxProb`. -/
lemma maxProb_def (p : PMF (Fin M)) : maxProb p = ⨆ i : Fin M, prob p i := by rw [maxProb]

/-- Every outcome probability `prob p i` is bounded above by `maxProb p`. -/
theorem prob_le_maxProb (p : PMF (Fin M)) (i : Fin M) : prob p i ≤ maxProb p :=
  le_ciSup (Finite.bddAbove_range _) i

/-- On a nonempty alphabet `Fin M`, `maxProb p` is attained at some index `i : Fin M`. -/
theorem exists_prob_eq_maxProb [NeZero M] (p : PMF (Fin M)) :
    ∃ i : Fin M, prob p i = maxProb p := by
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp (NeZero.pos M)
  exact exists_eq_ciSup_of_finite

/-- The maximum probability mass of `p : PMF (Fin M)` is at least `M⁻¹`. -/
theorem inv_card_le_maxProb [NeZero M] (p : PMF (Fin M)) : (M : ℝ)⁻¹ ≤ maxProb p := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hsum : (1 : ℝ) ≤ M * maxProb p := by
    calc (1 : ℝ) = ∑ i : Fin M, prob p i := (sum_prob p).symm
      _ ≤ ∑ _i : Fin M, maxProb p := Finset.sum_le_sum fun i _ ↦ prob_le_maxProb p i
      _ = M * maxProb p := by simp
  rwa [inv_le_iff_one_le_mul₀' hM]

/-- On `Fin M` with `[NeZero M]`, `maxProb p` is strictly positive. -/
theorem maxProb_pos [NeZero M] (p : PMF (Fin M)) : 0 < maxProb p :=
  lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos M))) (inv_card_le_maxProb p)

/-- The maximum probability mass `maxProb p` is at most `1`. -/
theorem maxProb_le_one (p : PMF (Fin M)) : maxProb p ≤ 1 := by
  have _ : Nonempty (Fin M) := p.support_nonempty.nonempty
  exact ciSup_le fun i ↦ prob_le_one p i

/-- The maximum probability of the uniform distribution on `Fin M` is `M⁻¹`. -/
@[simp]
theorem maxProb_uniformFintype [NeZero M] :
    maxProb (PMF.uniformFintype (Fin M)) = (M : ℝ)⁻¹ := by
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp (NeZero.pos M)
  simp [maxProb_def, ciSup_const]

/-- Unconditional min-entropy `H_∞(p) = -log (max p)` in nats. -/
def minEntropy (p : PMF (Fin M)) : ℝ := -Real.log (maxProb p)

/-- Definitional unfolding of `minEntropy`. -/
lemma minEntropy_def (p : PMF (Fin M)) : minEntropy p = -Real.log (maxProb p) := by rw [minEntropy]

/-- Exponentiating `-minEntropy p` recovers `maxProb p`. -/
theorem exp_neg_minEntropy [NeZero M] (p : PMF (Fin M)) :
    Real.exp (-minEntropy p) = maxProb p := by
  rw [minEntropy_def, neg_neg, Real.exp_log (maxProb_pos p)]

/-- Unconditional min-entropy `minEntropy p` is nonnegative. -/
theorem minEntropy_nonneg (p : PMF (Fin M)) : 0 ≤ minEntropy p := by
  have hne : Nonempty (Fin M) := p.support_nonempty.nonempty
  have : NeZero M := ⟨(Fin.pos_iff_nonempty.mpr hne).ne'⟩
  rw [minEntropy_def, neg_nonneg]
  exact Real.log_nonpos (maxProb_pos p).le (maxProb_le_one p)

/-- Unconditional min-entropy on `Fin M` is at most `log M`. -/
theorem minEntropy_le_log_card (p : PMF (Fin M)) : minEntropy p ≤ Real.log M := by
  have hne : Nonempty (Fin M) := p.support_nonempty.nonempty
  have : NeZero M := ⟨(Fin.pos_iff_nonempty.mpr hne).ne'⟩
  have hlog := Real.log_le_log (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos M)))
    (inv_card_le_maxProb p)
  rw [Real.log_inv] at hlog; rw [minEntropy_def]; linarith

/-- The min-entropy of the uniform distribution on `Fin M` is `log M`. -/
@[simp]
theorem minEntropy_uniformFintype [NeZero M] :
    minEntropy (PMF.uniformFintype (Fin M)) = Real.log M := by
  rw [minEntropy_def, maxProb_uniformFintype, Real.log_inv, neg_neg]

/-- Bridge to canonical `InformationTheory.pmfMinEntropy`: on `Fin M`,
`InformationTheory.pmfMinEntropy p = ENNReal.ofReal (minEntropy p)`. -/
theorem pmfMinEntropy_eq_ofReal_minEntropy (p : PMF (Fin M)) :
    InformationTheory.pmfMinEntropy p = ENNReal.ofReal (minEntropy p) := by
  have hne : Nonempty (Fin M) := p.support_nonempty.nonempty
  have : NeZero M := ⟨(Fin.pos_iff_nonempty.mpr hne).ne'⟩
  have hsup : (⨆ i : Fin M, p i) = ENNReal.ofReal (maxProb p) := by
    refine le_antisymm ?_ ?_
    · exact iSup_le fun i ↦ by
        rw [← ENNReal.ofReal_toReal (p.apply_ne_top i)]
        exact ENNReal.ofReal_le_ofReal (prob_le_maxProb p i)
    · obtain ⟨i₀, hi₀⟩ := exists_prob_eq_maxProb p
      rw [← hi₀, prob_def, ENNReal.ofReal_toReal (p.apply_ne_top i₀)]
      exact le_iSup (fun i : Fin M ↦ p i) i₀
  rw [InformationTheory.pmfMinEntropy_def, hsup, ENNReal.log_ofReal_of_pos (maxProb_pos p),
    minEntropy_def]
  simp

/-- Unconditional Rényi entropy `H_α(p) = -α' log ‖p‖_α` of order `α : ℝ` (with `H_1(p) = H(p)`). -/
def renyiEntropy (α : ℝ) (p : PMF (Fin M)) : ℝ :=
  if α = 1 then shannonEntropy p else -holderConj α * Real.log (renyiNorm α p)

/-- Definitional unfolding of `renyiEntropy`. -/
lemma renyiEntropy_def (α : ℝ) (p : PMF (Fin M)) :
    renyiEntropy α p =
      if α = 1 then shannonEntropy p else -holderConj α * Real.log (renyiNorm α p) := by
  rw [renyiEntropy]

/-- At `α = 1`, Rényi entropy reduces to Shannon entropy. -/
@[simp, grind =]
theorem renyiEntropy_one (p : PMF (Fin M)) : renyiEntropy 1 p = shannonEntropy p := by
  simp [renyiEntropy_def]

/-- For `α ≠ 1`, `renyiEntropy α p = -holderConj α * Real.log (renyiNorm α p)`. -/
theorem renyiEntropy_of_ne_one {α : ℝ} (hα : α ≠ 1) (p : PMF (Fin M)) :
    renyiEntropy α p = -holderConj α * Real.log (renyiNorm α p) := by
  simp [renyiEntropy_def, hα]

/-- Standard power-sum formula `H_α(p) = (1 - α)⁻¹ * log (∑ i, p(i)^α)` for `α > 0, α ≠ 1`. -/
theorem renyiEntropy_eq_div_log_sum {α : ℝ} (hα : 0 < α) (h1 : α ≠ 1) (p : PMF (Fin M)) :
    renyiEntropy α p = (1 - α)⁻¹ * Real.log (∑ i : Fin M, prob p i ^ α) := by
  rw [renyiEntropy_of_ne_one h1, renyiNorm_def, Real.log_rpow (sum_prob_rpow_pos α p),
    holderConj_def]
  have hsub : α - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hsub' : 1 - α ≠ 0 := sub_ne_zero.mpr h1.symm
  have h0 : α ≠ 0 := hα.ne'
  field_simp; ring

/-- Exponentiating `((1 - α) / α) * H_α(p)` recovers the Rényi `α`-norm `K_α(X) = ‖p‖_α`. -/
theorem exp_one_sub_div_mul_renyiEntropy {α : ℝ} (hα : 0 < α) (h1 : α ≠ 1) (p : PMF (Fin M)) :
    Real.exp (((1 - α) / α) * renyiEntropy α p) = renyiNorm α p := by
  have hconj : holderConj α ≠ 0 := div_ne_zero hα.ne' (sub_ne_zero.mpr h1)
  rw [renyiEntropy_of_ne_one h1, one_sub_div_eq_neg_inv_holderConj α]
  have hmul : -(holderConj α)⁻¹ * (-holderConj α * Real.log (renyiNorm α p)) =
      Real.log (renyiNorm α p) := by field_simp
  rw [hmul, Real.exp_log (renyiNorm_pos α p)]

/-- For `α > 0`, the Rényi entropy of a Dirac distribution `PMF.pure a` is `0`. -/
@[simp]
theorem renyiEntropy_pure {α : ℝ} (hα : 0 < α) (a : Fin M) :
    renyiEntropy α (PMF.pure a) = 0 := by
  by_cases h1 : α = 1
  · subst h1; simp
  · rw [renyiEntropy_eq_div_log_sum hα h1]
    have hsum : ∑ i : Fin M, prob (PMF.pure a) i ^ α = 1 := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro i _ hia; simp [PMF.pure_apply, hia, Real.zero_rpow hα.ne']
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hsum, Real.log_one, mul_zero]

/-- For any `α > 0`, the Rényi entropy of the uniform distribution on `Fin M` is `log M`. -/
@[simp]
theorem renyiEntropy_uniformFintype [NeZero M] {α : ℝ} (hα : 0 < α) :
    renyiEntropy α (PMF.uniformFintype (Fin M)) = Real.log M := by
  by_cases h1 : α = 1
  · subst h1; simp
  · have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
    rw [renyiEntropy_of_ne_one h1, renyiNorm_uniformFintype, Real.log_rpow hM, holderConj_def]
    have hsub : α - 1 ≠ 0 := sub_ne_zero.mpr h1
    have h0 : α ≠ 0 := hα.ne'
    field_simp; ring

/-- Bridge to canonical `InformationTheory.pmfRenyiEntropy`: for `α > 0` and `p : PMF (Fin M)`,
`InformationTheory.pmfRenyiEntropy (ENNReal.ofReal α) p = ENNReal.ofReal (renyiEntropy α p)`. -/
theorem pmfRenyiEntropy_eq_ofReal_renyiEntropy {α : ℝ} (hα : 0 < α) (p : PMF (Fin M)) :
    InformationTheory.pmfRenyiEntropy (ENNReal.ofReal α) p =
      ENNReal.ofReal (renyiEntropy α p) := by
  by_cases h1 : α = 1
  · subst h1
    rw [ENNReal.ofReal_one, InformationTheory.pmfRenyiEntropy_one, renyiEntropy_one,
      shannonEntropy_eq_pmfShannonEntropyReal,
      InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]
  · have hα_ne0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα).ne'
    have hα_ne1 : ENNReal.ofReal α ≠ 1 := by
      intro h; apply h1
      have := congrArg ENNReal.toReal h
      rwa [ENNReal.toReal_ofReal hα.le, ENNReal.toReal_one] at this
    have hα_neTop : ENNReal.ofReal α ≠ ∞ := ENNReal.ofReal_ne_top
    rw [InformationTheory.pmfRenyiEntropy_fintype hα_ne0 hα_ne1 hα_neTop p,
      ENNReal.toReal_ofReal hα.le, renyiEntropy_eq_div_log_sum hα h1]
    simp only [prob_apply]

/-- For `α > 0`, `renyiEntropy α p` is nonnegative. -/
theorem renyiEntropy_nonneg {α : ℝ} (hα : 0 < α) (p : PMF (Fin M)) :
    0 ≤ renyiEntropy α p := by
  by_cases h1 : α = 1
  · subst h1; simpa using shannonEntropy_nonneg p
  · rw [renyiEntropy_eq_div_log_sum hα h1]
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · have hge : 1 ≤ ∑ i : Fin M, prob p i ^ α := by
        calc (1 : ℝ) = ∑ i : Fin M, prob p i := (sum_prob p).symm
          _ ≤ ∑ i : Fin M, prob p i ^ α := Finset.sum_le_sum fun i _ ↦ by
              simpa using Real.rpow_le_rpow_of_exponent_ge'
                (prob_nonneg p i) (prob_le_one p i) hα.le hlt.le
      exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hlt.le)) (Real.log_nonneg hge)
    · have hle : ∑ i : Fin M, prob p i ^ α ≤ 1 := by
        calc ∑ i : Fin M, prob p i ^ α ≤ ∑ i : Fin M, prob p i := Finset.sum_le_sum fun i _ ↦ by
              simpa using Real.rpow_le_rpow_of_exponent_ge'
                (prob_nonneg p i) (prob_le_one p i) zero_le_one hgt.le
          _ = 1 := sum_prob p
      exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (sub_nonpos.mpr hgt.le))
        (Real.log_nonpos (sum_prob_rpow_pos α p).le hle)

/-- For `α > 0`, `renyiEntropy α p ≤ Real.log M`. -/
theorem renyiEntropy_le_log_card {α : ℝ} (hα : 0 < α) (p : PMF (Fin M)) :
    renyiEntropy α p ≤ Real.log M := by
  have hle := InformationTheory.pmfRenyiEntropy_le_log_card (ENNReal.ofReal α) p
  rw [Fintype.card_fin, pmfRenyiEntropy_eq_ofReal_renyiEntropy hα p] at hle
  have hM : 1 ≤ M := Fin.pos_iff_nonempty.mpr p.support_nonempty.nonempty
  have hlog_nn : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  exact (ENNReal.ofReal_le_ofReal_iff hlog_nn).mp hle

end UnconditionalEntropies

/-! ### `ρ`-Guessing Entropy, Rearrangement Inequality, and Uniform Moments -/

section GuessingEntropy

variable {M : ℕ}

/-- The 1-indexed rank `i + 1 ∈ {1, ..., M}` associated to `i : Fin M`. -/
def rankVal (i : Fin M) : ℝ := (i : ℕ) + 1

/-- Definitional unfolding of `rankVal`. -/
lemma rankVal_def (i : Fin M) : rankVal i = (i : ℕ) + 1 := by rw [rankVal]

/-- Pointwise evaluation of `rankVal i`. -/
@[simp, grind =]
lemma rankVal_apply (i : Fin M) : rankVal i = (i : ℕ) + 1 := rankVal_def i

/-- Every 1-indexed rank `rankVal i` is at least `1`. -/
theorem one_le_rankVal (i : Fin M) : 1 ≤ rankVal i := by simp

/-- Every 1-indexed rank `rankVal i` is strictly positive. -/
theorem rankVal_pos (i : Fin M) : 0 < rankVal i :=
  lt_of_lt_of_le zero_lt_one (one_le_rankVal i)

/-- Every 1-indexed rank `rankVal i` on `Fin M` is at most `M`. -/
theorem rankVal_le_card (i : Fin M) : rankVal i ≤ M := by
  rw [rankVal_def]; exact_mod_cast Nat.succ_le_of_lt i.isLt

/-- The 1-indexed rank map `rankVal : Fin M → ℝ` is strictly increasing. -/
theorem rankVal_strictMono : StrictMono (rankVal (M := M)) :=
  fun _ _ hij ↦ by simp only [rankVal_def, add_lt_add_iff_right, Nat.cast_lt]; exact hij

/-- For `ρ > 0`, the `ρ`th-power rank sequence `i ↦ (i + 1)^ρ` is strictly increasing. -/
theorem rankVal_rpow_strictMono {ρ : ℝ} (hρ : 0 < ρ) :
    StrictMono fun i : Fin M ↦ rankVal i ^ ρ :=
  fun i _ hij ↦ Real.rpow_lt_rpow (rankVal_pos i).le (rankVal_strictMono hij) hρ

/-- For `ρ ≥ 0`, the `ρ`th-power rank sequence `i ↦ (i + 1)^ρ` is nondecreasing. -/
theorem rankVal_rpow_mono {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Monotone fun i : Fin M ↦ rankVal i ^ ρ :=
  fun i _ hij ↦ Real.rpow_le_rpow (rankVal_pos i).le (rankVal_strictMono.monotone hij) hρ

/-- The `ρ`th-order guessing moment `∑_{i=1}^M p(σ(i)) i^ρ` under a guessing permutation `σ`. -/
def guessingMomentPerm (ρ : ℝ) (p : PMF (Fin M)) (σ : Equiv.Perm (Fin M)) : ℝ :=
  ∑ i : Fin M, prob p (σ i) * rankVal i ^ ρ

/-- Definitional unfolding of `guessingMomentPerm`. -/
lemma guessingMomentPerm_def (ρ : ℝ) (p : PMF (Fin M)) (σ : Equiv.Perm (Fin M)) :
    guessingMomentPerm ρ p σ = ∑ i : Fin M, prob p (σ i) * rankVal i ^ ρ := by
  rw [guessingMomentPerm]

/-- At the identity permutation, `guessingMomentPerm` evaluates the unpermuted sum. -/
@[simp]
theorem guessingMomentPerm_refl (ρ : ℝ) (p : PMF (Fin M)) :
    guessingMomentPerm ρ p (Equiv.refl (Fin M)) = ∑ i : Fin M, prob p i * rankVal i ^ ρ := by
  rw [guessingMomentPerm_def]; rfl

/-- The unconditional `ρ`-guessing entropy `G_ρ(p) = min_σ ∑_{i=1}^M p(σ(i)) i^ρ`. -/
def guessingEntropy (ρ : ℝ) (p : PMF (Fin M)) : ℝ :=
  ⨅ σ : Equiv.Perm (Fin M), guessingMomentPerm ρ p σ

/-- Definitional unfolding of `guessingEntropy`. -/
lemma guessingEntropy_def (ρ : ℝ) (p : PMF (Fin M)) :
    guessingEntropy ρ p = ⨅ σ : Equiv.Perm (Fin M), guessingMomentPerm ρ p σ := by
  rw [guessingEntropy]

/-- `guessingEntropy ρ p` is bounded above by the guessing moment of any permutation `σ`. -/
theorem guessingEntropy_le_perm (ρ : ℝ) (p : PMF (Fin M)) (σ : Equiv.Perm (Fin M)) :
    guessingEntropy ρ p ≤ guessingMomentPerm ρ p σ :=
  ciInf_le (Finite.bddBelow_range _) σ

/-- There exists an optimal guessing permutation `σ` attaining `guessingEntropy ρ p`. -/
theorem exists_perm_guessingEntropy_eq (ρ : ℝ) (p : PMF (Fin M)) :
    ∃ σ : Equiv.Perm (Fin M), guessingEntropy ρ p = guessingMomentPerm ρ p σ := by
  obtain ⟨σ, hσ⟩ := exists_eq_ciInf_of_finite (f := guessingMomentPerm ρ p)
  exact ⟨σ, hσ.symm⟩

/-- For `ρ ≥ 0`, `1 ≤ G_ρ(p)`. -/
theorem one_le_guessingEntropy {ρ : ℝ} (hρ : 0 ≤ ρ) (p : PMF (Fin M)) :
    1 ≤ guessingEntropy ρ p := by
  refine le_ciInf fun σ ↦ ?_
  calc (1 : ℝ) = ∑ i : Fin M, prob p (σ i) * 1 := by
        simp only [mul_one]
        rw [Equiv.Perm.sum_comp σ Finset.univ (prob p) (by simp), sum_prob]
    _ ≤ ∑ i : Fin M, prob p (σ i) * rankVal i ^ ρ :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (Real.one_le_rpow (one_le_rankVal i) hρ) (prob_nonneg p (σ i))

/-- For `ρ ≥ 0`, `G_ρ(p) ≤ M^ρ`. -/
theorem guessingEntropy_le_card_rpow {ρ : ℝ} (hρ : 0 ≤ ρ) (p : PMF (Fin M)) :
    guessingEntropy ρ p ≤ (M : ℝ) ^ ρ := by
  refine (guessingEntropy_le_perm ρ p (Equiv.refl (Fin M))).trans ?_
  calc ∑ i : Fin M, prob p i * rankVal i ^ ρ ≤ ∑ i : Fin M, prob p i * (M : ℝ) ^ ρ :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (rankVal_pos i).le (rankVal_le_card i) hρ) (prob_nonneg p i)
    _ = (M : ℝ) ^ ρ := by rw [← Finset.sum_mul, sum_prob, one_mul]

/-- Predicate that a probability mass function `p : PMF (Fin M)` is arranged in nonincreasing order
`p(0) ≥ p(1) ≥ ... ≥ p(M - 1)`. -/
def IsNonincreasingPMF (p : PMF (Fin M)) : Prop := Antitone (prob p)

/-- Definitional unfolding of `IsNonincreasingPMF`. -/
lemma isNonincreasingPMF_def (p : PMF (Fin M)) : IsNonincreasingPMF p = Antitone (prob p) := by
  rw [IsNonincreasingPMF]

/-- Characterization of `IsNonincreasingPMF p` as `Antitone (prob p)`. -/
@[simp, grind =]
theorem isNonincreasingPMF_iff (p : PMF (Fin M)) : IsNonincreasingPMF p ↔ Antitone (prob p) := by
  rw [IsNonincreasingPMF]

/-- Every `p : PMF (Fin M)` admits a permutation `σ` arranging its masses in nonincreasing order. -/
theorem exists_perm_antitone_prob (p : PMF (Fin M)) :
    ∃ σ : Equiv.Perm (Fin M), Antitone (fun i ↦ prob p (σ i)) :=
  ⟨Tuple.sortDesc (prob p), Tuple.antitone_sortDesc (prob p)⟩

/-- **Rearrangement inequality for guessing moments**: for `ρ ≥ 0`, any permutation `σ` that sorts
`p` into nonincreasing order minimizes `guessingMomentPerm ρ p` over all permutations `τ`. -/
theorem guessingMomentPerm_antitone_le {ρ : ℝ} (hρ : 0 ≤ ρ) (p : PMF (Fin M))
    {σ : Equiv.Perm (Fin M)} (hσ : Antitone (fun i ↦ prob p (σ i)))
    (τ : Equiv.Perm (Fin M)) :
    guessingMomentPerm ρ p σ ≤ guessingMomentPerm ρ p τ := by
  have hanti : Antivary (fun i : Fin M ↦ prob p (σ i)) (fun i : Fin M ↦ rankVal i ^ ρ) :=
    hσ.antivary (rankVal_rpow_mono hρ)
  simpa [guessingMomentPerm_def] using
    hanti.sum_mul_le_sum_comp_perm_mul (σ := τ.trans σ.symm)

/-- For `ρ ≥ 0`, if `σ` arranges `p` in nonincreasing order, then `G_ρ(p)` equals the guessing
moment under `σ`. -/
theorem guessingEntropy_eq_of_antitone_perm {ρ : ℝ} (hρ : 0 ≤ ρ) (p : PMF (Fin M))
    {σ : Equiv.Perm (Fin M)} (hσ : Antitone (fun i ↦ prob p (σ i))) :
    guessingEntropy ρ p = guessingMomentPerm ρ p σ :=
  le_antisymm (guessingEntropy_le_perm ρ p σ)
    (le_ciInf (guessingMomentPerm_antitone_le hρ p hσ))

/-- For `ρ ≥ 0` and a nonincreasing PMF `p`, `G_ρ(p) = ∑_{i=1}^M p(i) i^ρ`. -/
theorem guessingEntropy_eq_sum_of_isNonincreasingPMF {ρ : ℝ} (hρ : 0 ≤ ρ) {p : PMF (Fin M)}
    (hp : IsNonincreasingPMF p) :
    guessingEntropy ρ p = ∑ i : Fin M, prob p i * rankVal i ^ ρ :=
  guessingEntropy_eq_of_antitone_perm hρ p (σ := Equiv.refl (Fin M)) hp

/-- For `ρ ≥ 0`, the `ρ`-guessing entropy of a Dirac distribution `PMF.pure a` is `1`. -/
@[simp]
theorem guessingEntropy_pure {ρ : ℝ} (hρ : 0 ≤ ρ) (a : Fin M) :
    guessingEntropy ρ (PMF.pure a) = 1 := by
  have hne : Nonempty (Fin M) := ⟨a⟩
  have : NeZero M := ⟨(Fin.pos_iff_nonempty.mpr hne).ne'⟩
  refine le_antisymm ?_ (one_le_guessingEntropy hρ (PMF.pure a))
  refine (guessingEntropy_le_perm ρ (PMF.pure a) (Equiv.swap 0 a)).trans_eq ?_
  rw [guessingMomentPerm_def, Finset.sum_eq_single (0 : Fin M)]
  · simp
  · intro i _ hi0
    have hne' : Equiv.swap (0 : Fin M) a i ≠ a := by
      intro h; exact hi0 ((Equiv.swap (0 : Fin M) a).injective (by simpa using h))
    simp [PMF.pure_apply, hne']
  · intro h0; exact absurd (Finset.mem_univ 0) h0

/-- The `ρ`-guessing entropy `G_ρ(M) = M⁻¹ ∑_{i=1}^M i^ρ` of a uniform secret on `{1, ..., M}`. -/
def uniformGuessingEntropy (ρ : ℝ) (M : ℕ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ i : Fin M, rankVal i ^ ρ

/-- Definitional unfolding of `uniformGuessingEntropy`. -/
lemma uniformGuessingEntropy_def (ρ : ℝ) (M : ℕ) :
    uniformGuessingEntropy ρ M = (M : ℝ)⁻¹ * ∑ i : Fin M, rankVal i ^ ρ := by
  rw [uniformGuessingEntropy]

/-- For `ρ ≥ 0`, the `ρ`-guessing entropy of `PMF.uniformFintype (Fin M)` is `G_ρ(M)`. -/
@[simp]
theorem guessingEntropy_uniformFintype [NeZero M] {ρ : ℝ} (hρ : 0 ≤ ρ) :
    guessingEntropy ρ (PMF.uniformFintype (Fin M)) = uniformGuessingEntropy ρ M := by
  have hanti : IsNonincreasingPMF (PMF.uniformFintype (Fin M)) := fun _ _ _ ↦ by
    rw [prob_uniformFintype, prob_uniformFintype]
  rw [guessingEntropy_eq_sum_of_isNonincreasingPMF hρ hanti, uniformGuessingEntropy_def,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [prob_uniformFintype]

private lemma sum_rankVal (n : ℕ) :
    ∑ i : Fin n, rankVal i = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast : (∑ i : Fin n, rankVal i.castSucc) = ∑ i : Fin n, rankVal i :=
      Finset.sum_congr rfl fun i _ ↦ rfl
    rw [hcast, ih, rankVal_def, Fin.val_last, Nat.cast_succ]; ring

private lemma sum_rankVal_sq (n : ℕ) :
    ∑ i : Fin n, rankVal i ^ (2 : ℝ) =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast : (∑ i : Fin n, rankVal i.castSucc ^ (2 : ℝ)) =
        ∑ i : Fin n, rankVal i ^ (2 : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ rfl
    rw [hcast, ih, Real.rpow_two, rankVal_def, Fin.val_last, Nat.cast_succ]; ring

/-- The first-order uniform guessing entropy is `G_1(M) = (M + 1) / 2`. -/
theorem uniformGuessingEntropy_one [NeZero M] :
    uniformGuessingEntropy 1 M = ((M : ℝ) + 1) / 2 := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [uniformGuessingEntropy_def]; simp only [Real.rpow_one]; rw [sum_rankVal]; field_simp

/-- The second-order uniform guessing moment is `G_2(M) = (M + 1)(2M + 1) / 6`. -/
theorem uniformGuessingEntropy_two [NeZero M] :
    uniformGuessingEntropy 2 M = ((M : ℝ) + 1) * (2 * (M : ℝ) + 1) / 6 := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [uniformGuessingEntropy_def, sum_rankVal_sq]; field_simp

/-- The variance of a uniform rank on `{1, ..., M}` is `G_2(M) - G_1(M)^2 = (M^2 - 1) / 12`. -/
theorem uniformGuessingEntropy_two_sub_sq_one [NeZero M] :
    uniformGuessingEntropy 2 M - uniformGuessingEntropy 1 M ^ 2 = ((M : ℝ) ^ 2 - 1) / 12 := by
  rw [uniformGuessingEntropy_two, uniformGuessingEntropy_one]; ring

/-- Twice the uniform rank variance is `2 (G_2(M) - G_1(M)^2) = (M^2 - 1) / 6`. -/
theorem two_mul_uniformGuessingEntropy_two_sub_sq_one [NeZero M] :
    2 * (uniformGuessingEntropy 2 M - uniformGuessingEntropy 1 M ^ 2) =
      ((M : ℝ) ^ 2 - 1) / 6 := by
  rw [uniformGuessingEntropy_two_sub_sq_one]; ring

/-- Variance decomposition `G_{2ρ}(M) - G_ρ(M)^2 = M⁻¹ ∑_{i=1}^M (i^ρ - G_ρ(M))^2`. -/
theorem uniformGuessingEntropy_var_eq [NeZero M] (ρ : ℝ) :
    uniformGuessingEntropy (2 * ρ) M - uniformGuessingEntropy ρ M ^ 2 =
      (M : ℝ)⁻¹ * ∑ i : Fin M, (rankVal i ^ ρ - uniformGuessingEntropy ρ M) ^ 2 := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hsq : ∀ i : Fin M,
      (rankVal i ^ ρ - uniformGuessingEntropy ρ M) ^ 2 =
        rankVal i ^ (2 * ρ) - 2 * uniformGuessingEntropy ρ M * rankVal i ^ ρ +
          uniformGuessingEntropy ρ M ^ 2 := fun i ↦ by
    have hrpow : (rankVal i ^ ρ) ^ 2 = rankVal i ^ (2 * ρ) := by
      rw [← Real.rpow_two (rankVal i ^ ρ), ← Real.rpow_mul (rankVal_pos i).le, mul_comm]
    calc (rankVal i ^ ρ - uniformGuessingEntropy ρ M) ^ 2
          = (rankVal i ^ ρ) ^ 2 - 2 * uniformGuessingEntropy ρ M * rankVal i ^ ρ +
              uniformGuessingEntropy ρ M ^ 2 := by ring
      _ = rankVal i ^ (2 * ρ) - 2 * uniformGuessingEntropy ρ M * rankVal i ^ ρ +
              uniformGuessingEntropy ρ M ^ 2 := by rw [hrpow]
  simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum : ∑ i : Fin M, rankVal i ^ ρ = (M : ℝ) * uniformGuessingEntropy ρ M := by
    rw [uniformGuessingEntropy_def, ← mul_assoc, mul_inv_cancel₀ hM, one_mul]
  have hsum2 : ∑ i : Fin M, rankVal i ^ (2 * ρ) =
      (M : ℝ) * uniformGuessingEntropy (2 * ρ) M := by
    rw [uniformGuessingEntropy_def, ← mul_assoc, mul_inv_cancel₀ hM, one_mul]
  rw [hsum, hsum2]; field_simp; ring

/-- By variance nonnegativity (Cauchy–Schwarz), `0 ≤ G_{2ρ}(M) - G_ρ(M)^2`. -/
theorem uniformGuessingEntropy_nonneg_var [NeZero M] (ρ : ℝ) :
    0 ≤ uniformGuessingEntropy (2 * ρ) M - uniformGuessingEntropy ρ M ^ 2 := by
  rw [uniformGuessingEntropy_var_eq]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- For `M ≥ 2` and `ρ > 0`, the uniform rank moment variance `G_{2ρ}(M) - G_ρ(M)^2` is strictly
positive. -/
theorem uniformGuessingEntropy_pos_var (hM : 2 ≤ M) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < uniformGuessingEntropy (2 * ρ) M - uniformGuessingEntropy ρ M ^ 2 := by
  have : NeZero M := ⟨by omega⟩
  rw [uniformGuessingEntropy_var_eq]
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos M))) ?_
  let i₀ : Fin M := ⟨0, by omega⟩
  let i₁ : Fin M := ⟨1, by omega⟩
  have hlt : rankVal i₀ ^ ρ < rankVal i₁ ^ ρ :=
    rankVal_rpow_strictMono hρ (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
  have hne : rankVal i₀ ^ ρ ≠ uniformGuessingEntropy ρ M ∨
      rankVal i₁ ^ ρ ≠ uniformGuessingEntropy ρ M := by
    by_contra! h; exact hlt.ne (h.1.trans h.2.symm)
  rcases hne with h0 | h1
  · exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero (sub_ne_zero.mpr h0)⟩
  · exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
      ⟨i₁, Finset.mem_univ i₁, sq_pos_of_ne_zero (sub_ne_zero.mpr h1)⟩

end GuessingEntropy

end Papers.arxiv_2401_17057

end
