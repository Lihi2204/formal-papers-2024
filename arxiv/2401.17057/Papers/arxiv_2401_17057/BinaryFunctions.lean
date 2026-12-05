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

public import Papers.arxiv_2401_17057.Conditional

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Binary Rényi Functions, Convexity, and Restricted Inverses (Section III-C, Example 1)

Formalizes the binary distribution and binary Rényi norm/entropy foundations from Section III-C,
Example 1 (`M = 2`, `main.tex`, lines 537–568) of Béguinot & Rioul
(`arXiv:2401.17057v1`) under standard Lean axioms:
- **Section 1 (`BinaryBasics`)**: `bernoulliPMF`, `binaryRenyiNorm`, `binaryRenyiEntropy`,
  `min_prob_fin_two_mem_Icc`, `uniformGuessingEntropy_two_eq`, and reductions on `PMF (Fin 2)` to
  `min (prob q 0) (prob q 1)` (`guessingEntropy_pmf_fin_two`, `renyiNorm_pmf_fin_two`,
  `renyiEntropy_pmf_fin_two`).
- **Section 2 (`BinaryConvexityAndInverses`)**: continuity, convexity/concavity, and strict
  monotonicity on `[0, 1 / 2]`, restricted inverses `binaryRenyiNormInv` and
  `binaryRenyiEntropyInv`, `continuousOn_invFunOn_compact`, convexity of the restricted inverses,
  and continuity of `binaryRenyiEntropyInv α` on `[0, log 2]`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_17057

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

/-! ### Section 1: Bernoulli Distribution and Binary Rényi Functions -/

section BinaryBasics

private lemma bernoulliPMF_sum_eq_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ i : Fin 2, (if i = 0 then ENNReal.ofReal (1 - p) else ENNReal.ofReal p) = 1 := by
  rw [Fin.sum_univ_two]
  simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, show ¬ ((2 : ℕ) = 1) by decide]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel, ENNReal.ofReal_one]

/-- Bernoulli distribution `B(p)` on `Fin 2` with `prob 0 = 1 - p` and `prob 1 = p`. -/
def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Fin 2) :=
  PMF.ofFintype (fun i : Fin 2 ↦ if i = 0 then ENNReal.ofReal (1 - p) else ENNReal.ofReal p)
    (bernoulliPMF_sum_eq_one hp0 hp1)

/-- Definitional unfolding of `bernoulliPMF`. -/
lemma bernoulliPMF_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliPMF p hp0 hp1 = PMF.ofFintype
      (fun i : Fin 2 ↦ if i = 0 then ENNReal.ofReal (1 - p) else ENNReal.ofReal p)
      (by rw [Fin.sum_univ_two]
          simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, show ¬ ((2 : ℕ) = 1) by decide]
          rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel,
            ENNReal.ofReal_one]) := by rw [bernoulliPMF]

/-- Probability mass of `bernoulliPMF p hp0 hp1` at outcome `0` is `1 - p`. -/
@[grind =]
theorem prob_bernoulliPMF_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    prob (bernoulliPMF p hp0 hp1) 0 = 1 - p := by
  rw [prob_def, bernoulliPMF_def, PMF.ofFintype_apply]
  simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

/-- Probability mass of `bernoulliPMF p hp0 hp1` at outcome `1` is `p`. -/
@[grind =]
theorem prob_bernoulliPMF_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    prob (bernoulliPMF p hp0 hp1) 1 = p := by
  rw [prob_def, bernoulliPMF_def, PMF.ofFintype_apply]
  simp [show ¬ ((1 : Fin 2) = 0) by decide, ENNReal.toReal_ofReal hp0]

/-- `bernoulliPMF 0` equals `PMF.pure 0`. -/
theorem bernoulliPMF_zero : bernoulliPMF 0 le_rfl zero_le_one = PMF.pure 0 := by
  refine prob_eq_of_ext fun i ↦ ?_; fin_cases i <;> dsimp
  · rw [prob_bernoulliPMF_zero, prob_def, PMF.pure_apply]; simp
  · rw [prob_bernoulliPMF_one, prob_def, PMF.pure_apply]; simp

/-- `bernoulliPMF (1 / 2)` equals `PMF.uniformFintype (Fin 2)`. -/
theorem bernoulliPMF_half :
    bernoulliPMF (1 / 2) (by norm_num) (by norm_num) = PMF.uniformFintype (Fin 2) := by
  refine prob_eq_of_ext fun i ↦ ?_; fin_cases i <;> dsimp
  · rw [prob_bernoulliPMF_zero, prob_uniformFintype]; norm_num
  · rw [prob_bernoulliPMF_one, prob_uniformFintype]; norm_num

/-- For `p ≤ 1 / 2`, `bernoulliPMF p hp0 hp1` is arranged in nonincreasing order. -/
theorem isNonincreasingPMF_bernoulliPMF {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : p ≤ 1 / 2) :
    IsNonincreasingPMF (bernoulliPMF p hp0 hp1) := by
  rw [isNonincreasingPMF_iff]; intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp
  · exact le_rfl
  · rw [prob_bernoulliPMF_one, prob_bernoulliPMF_zero]; linarith
  · exact absurd hij (by decide)
  · exact le_rfl

/-- For `0 ≤ ρ` and `p ≤ 1 / 2`, `G_ρ(B(p)) = 1 + (2 ^ ρ - 1) * p`. -/
theorem guessingEntropy_bernoulliPMF {ρ p : ℝ} (hρ : 0 ≤ ρ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp : p ≤ 1 / 2) : guessingEntropy ρ (bernoulliPMF p hp0 hp1) = 1 + (2 ^ ρ - 1) * p := by
  rw [guessingEntropy_eq_sum_of_isNonincreasingPMF hρ
    (isNonincreasingPMF_bernoulliPMF hp0 hp1 hp), Fin.sum_univ_two]
  simp only [Fin.isValue, prob_bernoulliPMF_zero, prob_bernoulliPMF_one, rankVal_apply,
    Fin.val_zero, CharP.cast_eq_zero, zero_add, Real.one_rpow, mul_one, Fin.val_one, Nat.cast_one]
  norm_num; ring

/-- Binary Rényi `α`-norm `k_α(p) = ((1 - p) ^ α + p ^ α) ^ (1 / α)`. -/
def binaryRenyiNorm (α p : ℝ) : ℝ := ((1 - p) ^ α + p ^ α) ^ (1 / α)

/-- Definitional unfolding of `binaryRenyiNorm`. -/
lemma binaryRenyiNorm_def (α p : ℝ) :
    binaryRenyiNorm α p = ((1 - p) ^ α + p ^ α) ^ (1 / α) := by rw [binaryRenyiNorm]

/-- Binary Rényi entropy `h_α(p) = H_α(B(p))` in nats. -/
def binaryRenyiEntropy (α p : ℝ) : ℝ :=
  if α = 1 then -((1 - p) * Real.log (1 - p) + p * Real.log p)
  else -holderConj α * Real.log (binaryRenyiNorm α p)

/-- Definitional unfolding of `binaryRenyiEntropy`. -/
lemma binaryRenyiEntropy_def (α p : ℝ) :
    binaryRenyiEntropy α p = if α = 1 then -((1 - p) * Real.log (1 - p) + p * Real.log p)
      else -holderConj α * Real.log (binaryRenyiNorm α p) := by rw [binaryRenyiEntropy]

/-- At `α = 1`, `binaryRenyiEntropy 1 p` reduces to binary Shannon entropy. -/
@[simp, grind =]
theorem binaryRenyiEntropy_one (p : ℝ) :
    binaryRenyiEntropy 1 p = -((1 - p) * Real.log (1 - p) + p * Real.log p) := by
  simp [binaryRenyiEntropy_def]

/-- For `α ≠ 1`, `binaryRenyiEntropy α p = -holderConj α * Real.log (binaryRenyiNorm α p)`. -/
theorem binaryRenyiEntropy_of_ne_one {α : ℝ} (hα : α ≠ 1) (p : ℝ) :
    binaryRenyiEntropy α p = -holderConj α * Real.log (binaryRenyiNorm α p) := by
  simp [binaryRenyiEntropy_def, hα]

/-- For `p ∈ [0, 1]`, `renyiNorm α (bernoulliPMF p hp0 hp1) = binaryRenyiNorm α p`. -/
theorem renyiNorm_bernoulliPMF (α : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    renyiNorm α (bernoulliPMF p hp0 hp1) = binaryRenyiNorm α p := by
  rw [renyiNorm_def, Fin.sum_univ_two, prob_bernoulliPMF_zero, prob_bernoulliPMF_one,
    binaryRenyiNorm_def]

/-- For `p ∈ [0, 1]`, `renyiEntropy α (bernoulliPMF p hp0 hp1) = binaryRenyiEntropy α p`. -/
theorem renyiEntropy_bernoulliPMF (α : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    renyiEntropy α (bernoulliPMF p hp0 hp1) = binaryRenyiEntropy α p := by
  by_cases h1 : α = 1
  · subst h1; simp only [renyiEntropy_one, shannonEntropy_def, Fin.sum_univ_two, Fin.isValue,
      prob_bernoulliPMF_zero, prob_bernoulliPMF_one, binaryRenyiEntropy_one]
  · rw [renyiEntropy_of_ne_one h1, binaryRenyiEntropy_of_ne_one h1, renyiNorm_bernoulliPMF]

/-- Standard formula `h_α(p) = (1 - α)⁻¹ * log ((1 - p) ^ α + p ^ α)` for `α > 0, α ≠ 1`. -/
theorem binaryRenyiEntropy_eq_div_log {α : ℝ} (hα : 0 < α) (h1 : α ≠ 1)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryRenyiEntropy α p = (1 - α)⁻¹ * Real.log ((1 - p) ^ α + p ^ α) := by
  rw [← renyiEntropy_bernoulliPMF α hp0 hp1, renyiEntropy_eq_div_log_sum hα h1, Fin.sum_univ_two,
    prob_bernoulliPMF_zero, prob_bernoulliPMF_one]

/-- Exponentiating `((1 - α) / α) * h_α(p)` recovers `k_α(p)`. -/
theorem exp_one_sub_div_mul_binaryRenyiEntropy {α : ℝ} (hα : 0 < α) (h1 : α ≠ 1)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.exp (((1 - α) / α) * binaryRenyiEntropy α p) = binaryRenyiNorm α p := by
  rw [← renyiEntropy_bernoulliPMF α hp0 hp1, ← renyiNorm_bernoulliPMF α hp0 hp1]
  exact exp_one_sub_div_mul_renyiEntropy hα h1 (bernoulliPMF p hp0 hp1)

/-- For `α > 0`, `binaryRenyiNorm α 0 = 1`. -/
@[simp]
theorem binaryRenyiNorm_zero {α : ℝ} (hα : 0 < α) : binaryRenyiNorm α 0 = 1 := by
  rw [binaryRenyiNorm_def, sub_zero, Real.one_rpow, Real.zero_rpow hα.ne', add_zero, Real.one_rpow]

/-- `binaryRenyiNorm α (1 / 2) = 2 ^ ((1 - α) / α)`. -/
theorem binaryRenyiNorm_half (α : ℝ) : binaryRenyiNorm α (1 / 2) = (2 : ℝ) ^ ((1 - α) / α) := by
  rw [← renyiNorm_bernoulliPMF α (by norm_num) (by norm_num), bernoulliPMF_half,
    renyiNorm_uniformFintype]; norm_num

/-- For `α > 0`, `binaryRenyiEntropy α 0 = 0`. -/
@[simp]
theorem binaryRenyiEntropy_zero {α : ℝ} (hα : 0 < α) : binaryRenyiEntropy α 0 = 0 := by
  rw [← renyiEntropy_bernoulliPMF α le_rfl zero_le_one, bernoulliPMF_zero, renyiEntropy_pure hα 0]

/-- For `α > 0`, `binaryRenyiEntropy α (1 / 2) = Real.log 2`. -/
theorem binaryRenyiEntropy_half {α : ℝ} (hα : 0 < α) :
    binaryRenyiEntropy α (1 / 2) = Real.log 2 := by
  rw [← renyiEntropy_bernoulliPMF α (by norm_num) (by norm_num), bernoulliPMF_half,
    renyiEntropy_uniformFintype hα]; norm_num

/-- For `p ∈ [0, 1]`, `binaryRenyiNorm α p` is strictly positive. -/
theorem binaryRenyiNorm_pos {α p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 < binaryRenyiNorm α p := by
  rw [← renyiNorm_bernoulliPMF α hp0 hp1]; exact renyiNorm_pos α (bernoulliPMF p hp0 hp1)

/-- For any `q : PMF (Fin 2)`, the smaller coordinate mass `min (prob q 0) (prob q 1)` lies in
`[0, 1 / 2]`. -/
theorem min_prob_fin_two_mem_Icc (q : PMF (Fin 2)) :
    min (prob q 0) (prob q 1) ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  have hsum : prob q 0 + prob q 1 = 1 := by simpa [Fin.sum_univ_two] using sum_prob q
  refine ⟨le_min (prob_nonneg q 0) (prob_nonneg q 1), ?_⟩
  rcases le_total (prob q 0) (prob q 1) with h | h <;>
    [rw [min_eq_left h]; rw [min_eq_right h]] <;> linarith

/-- Uniform guessing moment on `Fin 2`: `G_ρ(2) = 1 + (2 ^ ρ - 1) / 2`. -/
theorem uniformGuessingEntropy_two_eq (ρ : ℝ) :
    uniformGuessingEntropy ρ 2 = 1 + ((2 : ℝ) ^ ρ - 1) / 2 := by
  rw [uniformGuessingEntropy_def, Fin.sum_univ_two]; simp [rankVal_apply]; norm_num; ring

private lemma eq_bernoulliPMF_or_perm (q : PMF (Fin 2)) :
    let m := min (prob q 0) (prob q 1)
    let hm := min_prob_fin_two_mem_Icc q
    let b := bernoulliPMF m hm.1 (hm.2.trans (by norm_num))
    q = b ∨ q = permPMF b (Equiv.swap 0 1) := by
  intro m hm b
  have hsum : prob q 0 + prob q 1 = 1 := by simpa [Fin.sum_univ_two] using sum_prob q
  rcases le_total (prob q 1) (prob q 0) with hle | hle
  · left; refine prob_eq_of_ext fun i ↦ ?_; fin_cases i
    · change prob q 0 =
      prob b 0; rw [prob_bernoulliPMF_zero]; dsimp [m]; rw [min_eq_right hle]; linarith
    · change prob q 1 = prob b 1; rw [prob_bernoulliPMF_one]; dsimp [m]; rw [min_eq_right hle]
  · right; refine prob_eq_of_ext fun i ↦ ?_; fin_cases i
    · change prob q 0 = prob (permPMF b (Equiv.swap 0 1)) 0
      rw [prob_permPMF, Equiv.swap_apply_left,
        prob_bernoulliPMF_one]; dsimp [m]; rw [min_eq_left hle]
    · change prob q 1 = prob (permPMF b (Equiv.swap 0 1)) 1
      rw [prob_permPMF, Equiv.swap_apply_right, prob_bernoulliPMF_zero]; dsimp [m]
      rw [min_eq_left hle]; linarith

private lemma guessingEntropy_permPMF {M : ℕ} (ρ : ℝ) (q : PMF (Fin M))
    (σ : Equiv.Perm (Fin M)) : guessingEntropy ρ (permPMF q σ) = guessingEntropy ρ q := by
  rw [guessingEntropy_def, guessingEntropy_def]
  refine le_antisymm
    (le_ciInf fun τ ↦ (ciInf_le (Finite.bddBelow_range _) (τ.trans σ.symm)).trans_eq ?_)
    (le_ciInf fun τ ↦ (ciInf_le (Finite.bddBelow_range _) (τ.trans σ)).trans_eq ?_) <;>
  · simp only [guessingMomentPerm_def]; congr 1; ext x; rw [prob_permPMF]; simp

private lemma renyiEntropy_permPMF {M : ℕ} (α : ℝ) (q : PMF (Fin M))
    (σ : Equiv.Perm (Fin M)) : renyiEntropy α (permPMF q σ) = renyiEntropy α q := by
  by_cases h1 : α = 1 <;> [subst h1; simp [renyiEntropy_of_ne_one h1]]; simp

private lemma binary_invariant_eq {α : Type*} (f : PMF (Fin 2) → α)
    (hperm : ∀ q σ, f (permPMF q σ) = f q) (q : PMF (Fin 2)) :
    let hm := min_prob_fin_two_mem_Icc q
    f q = f (bernoulliPMF (min (prob q 0) (prob q 1)) hm.1 (hm.2.trans (by norm_num))) := by
  rcases eq_bernoulliPMF_or_perm q with hq | hq
  · exact congrArg f hq
  · exact (congrArg f hq).trans (hperm _ _)

/-- For any `q : PMF (Fin 2)` and `0 ≤ ρ`,
`G_ρ(q) = 1 + (2 ^ ρ - 1) * min (prob q 0) (prob q 1)`. -/
theorem guessingEntropy_pmf_fin_two {ρ : ℝ} (hρ : 0 ≤ ρ) (q : PMF (Fin 2)) :
    guessingEntropy ρ q = 1 + (2 ^ ρ - 1) * min (prob q 0) (prob q 1) := by
  rw [binary_invariant_eq (guessingEntropy ρ) (guessingEntropy_permPMF ρ) q]
  exact guessingEntropy_bernoulliPMF hρ _ _ (min_prob_fin_two_mem_Icc q).2

/-- For any `q : PMF (Fin 2)`, `renyiNorm α q = binaryRenyiNorm α (min (prob q 0) (prob q 1))`. -/
theorem renyiNorm_pmf_fin_two (α : ℝ) (q : PMF (Fin 2)) :
    renyiNorm α q = binaryRenyiNorm α (min (prob q 0) (prob q 1)) := by
  rw [binary_invariant_eq (renyiNorm α) (renyiNorm_permPMF α) q]; exact renyiNorm_bernoulliPMF α _ _

/-- For any `q : PMF (Fin 2)` and `0 < α`,
`renyiEntropy α q = binaryRenyiEntropy α (min (prob q 0) (prob q 1))`. -/
theorem renyiEntropy_pmf_fin_two {α : ℝ} (_hα : 0 < α) (q : PMF (Fin 2)) :
    renyiEntropy α q = binaryRenyiEntropy α (min (prob q 0) (prob q 1)) := by
  rw [binary_invariant_eq (renyiEntropy α) (renyiEntropy_permPMF α) q]
  exact renyiEntropy_bernoulliPMF α _ _

end BinaryBasics

/-! ### Section 2: Convexity, Concavity, Monotonicity, and Restricted Inverses -/

section BinaryConvexityAndInverses

private lemma powSum_pos_Ioo {α p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < (1 - p) ^ α + p ^ α :=
  add_pos (Real.rpow_pos_of_pos (by linarith [hp.2]) α) (Real.rpow_pos_of_pos hp.1 α)

private lemma hasDerivAt_one_sub_rpow {α p : ℝ} (hp1 : p < 1) :
    HasDerivAt (fun x : ℝ ↦ (1 - x) ^ α) (-α * (1 - p) ^ (α - 1)) p :=
  ((Real.hasDerivAt_rpow_const (Or.inl (sub_pos.mpr hp1).ne')).comp p
    ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p))).congr_deriv (by ring)

private lemma hasDerivAt_binaryRenyiNorm {α p : ℝ} (hα : α ≠ 0) (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (binaryRenyiNorm α)
      (((1 - p) ^ α + p ^ α) ^ (1 / α - 1) * (p ^ (α - 1) - (1 - p) ^ (α - 1))) p := by
  have hS : 0 < (1 - p) ^ α + p ^ α :=
    add_pos (Real.rpow_pos_of_pos (sub_pos.mpr hp1) α) (Real.rpow_pos_of_pos hp0 α)
  have hsum : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ α + x ^ α)
      (α * (p ^ (α - 1) - (1 - p) ^ (α - 1))) p :=
    ((hasDerivAt_one_sub_rpow hp1).add
      (Real.hasDerivAt_rpow_const (Or.inl hp0.ne'))).congr_deriv (by ring)
  exact (((Real.hasDerivAt_rpow_const (p := 1 / α) (Or.inl hS.ne')).comp p
    hsum).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
      dsimp; rw [binaryRenyiNorm_def])).congr_deriv (by field_simp)

private lemma deriv2_binaryRenyiNorm_eq {α p : ℝ} (hα : α ≠ 0) (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (deriv^[2] (binaryRenyiNorm α)) p =
      (α - 1) * ((1 - p) ^ α + p ^ α) ^ (1 / α - 2) * p ^ (α - 2) * (1 - p) ^ (α - 2) := by
  have hp0 : 0 < p := hp.1; have hp1 : p < 1 := hp.2.trans (by norm_num)
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  let S : ℝ → ℝ := fun x ↦ (1 - x) ^ α + x ^ α; have hS : 0 < S p := powSum_pos_Ioo hp
  have hS_pow : HasDerivAt (fun x ↦ S x ^ (1 / α - 1))
      ((1 / α - 1) * S p ^ (1 / α - 2) * (α * (p ^ (α - 1) - (1 - p) ^ (α - 1)))) p :=
    ((Real.hasDerivAt_rpow_const (p := 1 / α - 1) (Or.inl hS.ne')).congr_deriv
      (by rw [show (1 / α - 1 - 1 : ℝ) = 1 / α - 2 by ring])).comp p
      (((hasDerivAt_one_sub_rpow hp1).add
        (Real.hasDerivAt_rpow_const (Or.inl hp0.ne'))).congr_deriv (by ring))
  have hD : HasDerivAt (fun x ↦ x ^ (α - 1) - (1 - x) ^ (α - 1))
      ((α - 1) * p ^ (α - 2) - (-(α - 1) * (1 - p) ^ (α - 2))) p :=
    ((Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hp0.ne')).sub
      (hasDerivAt_one_sub_rpow (α := α - 1) hp1)).congr_deriv
      (by rw [show (α - 1 - 1 : ℝ) = α - 2 by ring])
  have hmul : HasDerivAt (fun x ↦ S x ^ (1 / α - 1) * (x ^ (α - 1) - (1 - x) ^ (α - 1)))
      ((α - 1) * S p ^ (1 / α - 2) * p ^ (α - 2) * (1 - p) ^ (α - 2)) p := by
    refine (hS_pow.mul hD).congr_deriv ?_
    have h1 : ∀ {x r : ℝ}, 0 < x → x ^ (r - 1) = x ^ (r - 2) * x := fun {x r} hx ↦ by
      rw [show r - 1 = (r - 2) + 1 by ring, Real.rpow_add hx, Real.rpow_one]
    have h2 : ∀ {x r : ℝ}, 0 < x → x ^ r = x ^ (r - 2) * x ^ 2 := fun {x r} hx ↦ by
      rw [show r = (r - 2) + 2 by ring, Real.rpow_add hx]; norm_num
    rw [h1 hS, h1 hp0, h1 h1p, show S p = (1 - p) ^ α + p ^ α from rfl, h2 hp0, h2 h1p]
    field_simp; ring
  exact (hmul.congr_of_eventuallyEq (by
    filter_upwards [isOpen_Ioo.mem_nhds hp] with x hx
    exact (hasDerivAt_binaryRenyiNorm hα hx.1 (hx.2.trans (by norm_num))).deriv)).deriv

/-- For `α > 0`, `binaryRenyiNorm α` is continuous on `[0, 1 / 2]`. -/
theorem continuousOn_binaryRenyiNorm {α : ℝ} (hα : 0 < α) :
    ContinuousOn (binaryRenyiNorm α) (Set.Icc 0 (1 / 2)) := by
  rw [funext (binaryRenyiNorm_def α)]
  exact (((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hα.le).add
    (continuous_id.rpow_const fun _ ↦ Or.inr hα.le)).continuousOn.rpow_const fun p hp ↦
      Or.inl (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos
        (sub_pos.mpr (hp.2.trans_lt (by norm_num : (1 / 2 : ℝ) < 1))) α)
        (Real.rpow_nonneg hp.1 α)).ne'

/-- For `α > 0`, `binaryRenyiEntropy α` is continuous on `[0, 1 / 2]`. -/
theorem continuousOn_binaryRenyiEntropy {α : ℝ} (hα : 0 < α) :
    ContinuousOn (binaryRenyiEntropy α) (Set.Icc 0 (1 / 2)) := by
  by_cases h1 : α = 1
  · subst h1
    rw [show binaryRenyiEntropy 1 = fun p : ℝ ↦ Real.negMulLog (1 - p) + Real.negMulLog p from
      funext fun p ↦ by rw [binaryRenyiEntropy_one]; simp only [Real.negMulLog_def]; ring]
    exact ((Real.continuous_negMulLog.comp (continuous_const.sub continuous_id)).add
      Real.continuous_negMulLog).continuousOn
  · rw [funext (binaryRenyiEntropy_of_ne_one h1)]
    exact continuousOn_const.mul ((continuousOn_binaryRenyiNorm hα).log fun p hp ↦
      (binaryRenyiNorm_pos hp.1 (hp.2.trans (by norm_num))).ne')

private lemma deriv2_factor_pos {α p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < ((1 - p) ^ α + p ^ α) ^ (1 / α - 2) * p ^ (α - 2) * (1 - p) ^ (α - 2) :=
  mul_pos (mul_pos (Real.rpow_pos_of_pos (powSum_pos_Ioo hp) _) (Real.rpow_pos_of_pos hp.1 _))
    (Real.rpow_pos_of_pos (by linarith [hp.2]) _)

/-- For `0 < α < 1`, `binaryRenyiNorm α` is strictly concave on `[0, 1 / 2]`. -/
theorem strictConcaveOn_binaryRenyiNorm {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictConcaveOn ℝ (Set.Icc 0 (1 / 2)) (binaryRenyiNorm α) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 (1 / 2)) (continuousOn_binaryRenyiNorm hα0) ?_
  rw [interior_Icc]; intro p hp; rw [deriv2_binaryRenyiNorm_eq hα0.ne' hp]
  nlinarith [deriv2_factor_pos (α := α) hp, sub_neg.mpr hα1]

/-- For `0 < α < 1`, `binaryRenyiNorm α` is concave on `[0, 1 / 2]`. -/
theorem concaveOn_binaryRenyiNorm {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ConcaveOn ℝ (Set.Icc 0 (1 / 2)) (binaryRenyiNorm α) :=
  (strictConcaveOn_binaryRenyiNorm hα0 hα1).concaveOn

/-- For `0 < α < 1`, `binaryRenyiNorm α` is strictly increasing on `[0, 1 / 2]`. -/
theorem strictMonoOn_binaryRenyiNorm {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictMonoOn (binaryRenyiNorm α) (Set.Icc 0 (1 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2)) (continuousOn_binaryRenyiNorm hα0) ?_
  rw [interior_Icc]; intro p hp
  rw [(hasDerivAt_binaryRenyiNorm hα0.ne' hp.1 (hp.2.trans (by norm_num))).deriv]
  exact mul_pos (Real.rpow_pos_of_pos (powSum_pos_Ioo hp) _)
    (sub_pos.mpr (Real.rpow_lt_rpow_of_neg hp.1 (by linarith [hp.2]) (sub_neg.mpr hα1)))

/-- For `1 < α`, `binaryRenyiNorm α` is strictly convex on `[0, 1 / 2]`. -/
theorem strictConvexOn_binaryRenyiNorm {α : ℝ} (hα : 1 < α) :
    StrictConvexOn ℝ (Set.Icc 0 (1 / 2)) (binaryRenyiNorm α) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  refine strictConvexOn_of_deriv2_pos (convex_Icc 0 (1 / 2)) (continuousOn_binaryRenyiNorm hα0) ?_
  rw [interior_Icc]; intro p hp; rw [deriv2_binaryRenyiNorm_eq hα0.ne' hp]
  nlinarith [deriv2_factor_pos (α := α) hp, sub_pos.mpr hα]

/-- For `1 < α`, `binaryRenyiNorm α` is convex on `[0, 1 / 2]`. -/
theorem convexOn_binaryRenyiNorm {α : ℝ} (hα : 1 < α) :
    ConvexOn ℝ (Set.Icc 0 (1 / 2)) (binaryRenyiNorm α) :=
  (strictConvexOn_binaryRenyiNorm hα).convexOn

/-- For `1 < α`, `binaryRenyiNorm α` is strictly decreasing on `[0, 1 / 2]`. -/
theorem strictAntiOn_binaryRenyiNorm {α : ℝ} (hα : 1 < α) :
    StrictAntiOn (binaryRenyiNorm α) (Set.Icc 0 (1 / 2)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (1 / 2)) (continuousOn_binaryRenyiNorm hα0) ?_
  rw [interior_Icc]; intro p hp
  rw [(hasDerivAt_binaryRenyiNorm hα0.ne' hp.1 (hp.2.trans (by norm_num))).deriv]
  exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (powSum_pos_Ioo hp) _)
    (sub_neg.mpr (Real.rpow_lt_rpow hp.1.le (by linarith [hp.2]) (sub_pos.mpr hα)))

/-- For `α = 1`, `binaryRenyiEntropy 1` is strictly concave on `[0, 1 / 2]`. -/
theorem strictConcaveOn_binaryRenyiEntropy_one :
    StrictConcaveOn ℝ (Set.Icc 0 (1 / 2)) (binaryRenyiEntropy 1) := by
  refine ⟨convex_Icc 0 (1 / 2), fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [binaryRenyiEntropy_one, smul_eq_mul]
  have h1 := Real.strictConcaveOn_negMulLog.2 (show 0 ≤ 1 - x by linarith [hx.2])
    (show 0 ≤ 1 - y by linarith [hy.2]) (fun h ↦ hxy (by linarith)) ha hb hab
  have h2 := Real.strictConcaveOn_negMulLog.2 hx.1 hy.1 hxy ha hb hab
  simp only [Real.negMulLog_def, smul_eq_mul] at h1 h2
  rw [show 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) by
    calc 1 - (a * x + b * y) = (a + b) - (a * x + b * y) := by rw [hab]
      _ = a * (1 - x) + b * (1 - y) := by ring]; linarith

/-- For `α = 1`, binary Shannon entropy `binaryRenyiEntropy 1` is concave on `[0, 1 / 2]`. -/
theorem concaveOn_binaryRenyiEntropy_one :
    ConcaveOn ℝ (Set.Icc 0 (1 / 2)) (binaryRenyiEntropy 1) :=
  strictConcaveOn_binaryRenyiEntropy_one.concaveOn

/-- For all `α > 0`, `binaryRenyiEntropy α` is strictly increasing on `[0, 1 / 2]`. -/
theorem strictMonoOn_binaryRenyiEntropy {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (binaryRenyiEntropy α) (Set.Icc 0 (1 / 2)) := by
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · intro x hx y hy hxy
    rw [binaryRenyiEntropy_of_ne_one hlt.ne, binaryRenyiEntropy_of_ne_one hlt.ne]
    exact mul_lt_mul_of_pos_left (Real.log_lt_log (binaryRenyiNorm_pos hx.1
      (hx.2.trans (by norm_num))) (strictMonoOn_binaryRenyiNorm hα hlt hx hy hxy))
      (neg_pos.mpr (holderConj_neg_of_lt_one hα hlt))
  · refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2))
      (continuousOn_binaryRenyiEntropy zero_lt_one) ?_
    rw [interior_Icc]; intro p hp
    have hd : HasDerivAt (binaryRenyiEntropy 1) (Real.log (1 - p) - Real.log p) p :=
      ((((Real.hasDerivAt_mul_log (by linarith [hp.2] : (1 - p) ≠ 0)).comp p
        ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p))).add
        (Real.hasDerivAt_mul_log hp.1.ne')).neg.congr_of_eventuallyEq
          (Eventually.of_forall fun x ↦ by dsimp; rw [binaryRenyiEntropy_one]))
        |>.congr_deriv (by ring)
    rw [hd.deriv]; exact sub_pos.mpr (Real.log_lt_log hp.1 (by linarith [hp.2]))
  · intro x hx y hy hxy
    rw [binaryRenyiEntropy_of_ne_one hgt.ne', binaryRenyiEntropy_of_ne_one hgt.ne']
    exact mul_lt_mul_of_neg_left (Real.log_lt_log (binaryRenyiNorm_pos hy.1
      (hy.2.trans (by norm_num))) (strictAntiOn_binaryRenyiNorm hgt hx hy hxy))
      (neg_lt_zero.mpr (holderConj_pos_of_one_lt hgt))

/-- Restricted inverse `k_α⁻¹` of `binaryRenyiNorm α` on `[0, 1 / 2]`. -/
def binaryRenyiNormInv (α y : ℝ) : ℝ :=
  Function.invFunOn (binaryRenyiNorm α) (Set.Icc 0 (1 / 2)) y

/-- Definitional unfolding of `binaryRenyiNormInv`. -/
lemma binaryRenyiNormInv_def (α y : ℝ) : binaryRenyiNormInv α y =
    Function.invFunOn (binaryRenyiNorm α) (Set.Icc 0 (1 / 2)) y := by rw [binaryRenyiNormInv]

/-- Restricted inverse `h_α⁻¹` of `binaryRenyiEntropy α` on `[0, 1 / 2]`. -/
def binaryRenyiEntropyInv (α y : ℝ) : ℝ :=
  Function.invFunOn (binaryRenyiEntropy α) (Set.Icc 0 (1 / 2)) y

/-- Definitional unfolding of `binaryRenyiEntropyInv`. -/
lemma binaryRenyiEntropyInv_def (α y : ℝ) : binaryRenyiEntropyInv α y =
    Function.invFunOn (binaryRenyiEntropy α) (Set.Icc 0 (1 / 2)) y := by rw [binaryRenyiEntropyInv]

private lemma image_Icc_of_strictMonoOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Set.Icc a b)) (hm : StrictMonoOn f (Set.Icc a b)) :
    f '' Set.Icc a b = Set.Icc (f a) (f b) :=
  le_antisymm (by rintro _ ⟨x, hx, rfl⟩; exact ⟨hm.monotoneOn ⟨le_rfl, hab⟩ hx hx.1,
    hm.monotoneOn hx ⟨hab, le_rfl⟩ hx.2⟩) (intermediate_value_Icc hab hc)

/-- Image of `[0, 1 / 2]` under `binaryRenyiNorm α` for `0 < α < 1`. -/
theorem image_binaryRenyiNorm_of_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    binaryRenyiNorm α '' Set.Icc 0 (1 / 2) = Set.Icc 1 ((2 : ℝ) ^ ((1 - α) / α)) := by
  have himg := image_Icc_of_strictMonoOn (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (continuousOn_binaryRenyiNorm hα0) (strictMonoOn_binaryRenyiNorm hα0 hα1)
  rwa [binaryRenyiNorm_zero hα0, binaryRenyiNorm_half α] at himg

/-- Image of `[0, 1 / 2]` under `binaryRenyiNorm α` for `1 < α`. -/
theorem image_binaryRenyiNorm_of_one_lt {α : ℝ} (hα : 1 < α) :
    binaryRenyiNorm α '' Set.Icc 0 (1 / 2) = Set.Icc ((2 : ℝ) ^ ((1 - α) / α)) 1 := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have ha := (strictAntiOn_binaryRenyiNorm hα).antitoneOn
  refine le_antisymm (by rintro y ⟨p, hp, rfl⟩; exact ⟨binaryRenyiNorm_half α ▸
    ha hp ⟨by norm_num, le_rfl⟩ hp.2, binaryRenyiNorm_zero hα0 ▸ ha ⟨le_rfl, by norm_num⟩ hp hp.1⟩)
    ?_
  have himg := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (continuousOn_binaryRenyiNorm hα0)
  rwa [binaryRenyiNorm_half α, binaryRenyiNorm_zero hα0] at himg

/-- Image of `[0, 1 / 2]` under `binaryRenyiEntropy α` for all `α > 0`. -/
theorem image_binaryRenyiEntropy {α : ℝ} (hα : 0 < α) :
    binaryRenyiEntropy α '' Set.Icc 0 (1 / 2) = Set.Icc 0 (Real.log 2) := by
  have himg := image_Icc_of_strictMonoOn (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (continuousOn_binaryRenyiEntropy hα) (strictMonoOn_binaryRenyiEntropy hα)
  rwa [binaryRenyiEntropy_zero hα, binaryRenyiEntropy_half hα] at himg

/-- Left inverse identity `k_α⁻¹(k_α(p)) = p` on `[0, 1 / 2]` for `α > 0, α ≠ 1`. -/
theorem binaryRenyiNormInv_binaryRenyiNorm {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    binaryRenyiNormInv α (binaryRenyiNorm α p) = p := by
  rw [binaryRenyiNormInv_def]; rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · exact (strictMonoOn_binaryRenyiNorm hα0 hlt).injOn.leftInvOn_invFunOn hp
  · exact (strictAntiOn_binaryRenyiNorm hgt).injOn.leftInvOn_invFunOn hp

/-- Left inverse identity `h_α⁻¹(h_α(p)) = p` on `[0, 1 / 2]` for `α > 0`. -/
theorem binaryRenyiEntropyInv_binaryRenyiEntropy {α : ℝ} (hα : 0 < α)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    binaryRenyiEntropyInv α (binaryRenyiEntropy α p) = p := by
  rw [binaryRenyiEntropyInv_def]
  exact (strictMonoOn_binaryRenyiEntropy hα).injOn.leftInvOn_invFunOn hp

/-- Membership `h_α⁻¹(y) ∈ [0, 1 / 2]` for `y ∈ [0, log 2]`. -/
theorem binaryRenyiEntropyInv_mem_Icc {α : ℝ} (hα : 0 < α)
    {y : ℝ} (hy : y ∈ Set.Icc 0 (Real.log 2)) :
    binaryRenyiEntropyInv α y ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  rw [← image_binaryRenyiEntropy hα] at hy
  rw [binaryRenyiEntropyInv_def]
  exact Function.invFunOn_mem hy

/-- Right inverse identity `h_α(h_α⁻¹(y)) = y` for `y ∈ [0, log 2]`. -/
theorem binaryRenyiEntropy_binaryRenyiEntropyInv {α : ℝ} (hα : 0 < α)
    {y : ℝ} (hy : y ∈ Set.Icc 0 (Real.log 2)) :
    binaryRenyiEntropy α (binaryRenyiEntropyInv α y) = y := by
  rw [← image_binaryRenyiEntropy hα] at hy
  rw [binaryRenyiEntropyInv_def]
  exact Function.invFunOn_eq hy

/-- `h_α⁻¹(0) = 0` for `α > 0`. -/
@[simp]
theorem binaryRenyiEntropyInv_zero {α : ℝ} (hα : 0 < α) : binaryRenyiEntropyInv α 0 = 0 := by
  have h := binaryRenyiEntropyInv_binaryRenyiEntropy hα (p := 0) ⟨le_rfl, by norm_num⟩
  rwa [binaryRenyiEntropy_zero hα] at h

/-- `h_α⁻¹(log 2) = 1 / 2` for `α > 0`. -/
@[simp]
theorem binaryRenyiEntropyInv_log_two {α : ℝ} (hα : 0 < α) :
    binaryRenyiEntropyInv α (Real.log 2) = 1 / 2 := by
  have h := binaryRenyiEntropyInv_binaryRenyiEntropy hα (p := 1 / 2) ⟨by norm_num, le_rfl⟩
  rwa [binaryRenyiEntropy_half hα] at h

/-- Identity `h_α⁻¹(y) = k_α⁻¹(exp(((1 - α) / α) * y))` for `α > 0, α ≠ 1` & `y ∈ [0, log 2]`. -/
theorem binaryRenyiEntropyInv_eq_binaryRenyiNormInv {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    {y : ℝ} (hy : y ∈ Set.Icc 0 (Real.log 2)) :
    binaryRenyiEntropyInv α y = binaryRenyiNormInv α (Real.exp (((1 - α) / α) * y)) := by
  have hp := binaryRenyiEntropyInv_mem_Icc hα0 hy
  conv_rhs => rw [← binaryRenyiEntropy_binaryRenyiEntropyInv hα0 hy]
  rw [exp_one_sub_div_mul_binaryRenyiEntropy hα0 hα1 hp.1 (hp.2.trans (by norm_num)),
    binaryRenyiNormInv_binaryRenyiNorm hα0 hα1 hp]

/-- The restricted inverse `Function.invFunOn f s` of a continuous injective function on a compact
set `s : Set ℝ` is continuous on the image `f '' s`. -/
theorem continuousOn_invFunOn_compact {f : ℝ → ℝ} {s : Set ℝ}
    (hs : IsCompact s) (hf_cont : ContinuousOn f s) (hf_inj : InjOn f s) :
    ContinuousOn (Function.invFunOn f s) (f '' s) := by
  rw [continuousOn_iff_isClosed]; intro C hC
  refine ⟨f '' (s ∩ C),
    ((hs.inter_right hC).image_of_continuousOn (hf_cont.mono Set.inter_subset_left)).isClosed, ?_⟩
  ext y; simp only [Set.mem_inter_iff, Set.mem_preimage]; constructor
  · rintro ⟨hC, hy⟩; exact ⟨⟨_, ⟨Function.invFunOn_mem hy, hC⟩, Function.invFunOn_eq hy⟩, hy⟩
  · rintro ⟨⟨x, ⟨hxs, hxC⟩, rfl⟩, hy⟩; exact ⟨by rwa [hf_inj.leftInvOn_invFunOn hxs], hy⟩

private lemma convexOn_invFunOn_of_concaveOn_strictMonoOn {f : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hfc : ConcaveOn ℝ s f) (hfm : StrictMonoOn f s)
    (hfs : Convex ℝ (f '' s)) : ConvexOn ℝ (f '' s) (Function.invFunOn f s) := by
  refine ⟨hfs, fun u hu v hv a b ha hb hab ↦ ?_⟩
  have hcomb := hfs hu hv ha hb hab
  have hconc := hfc.2 (Function.invFunOn_mem hu) (Function.invFunOn_mem hv) ha hb hab
  rw [Function.invFunOn_eq hu, Function.invFunOn_eq hv, ← Function.invFunOn_eq hcomb] at hconc
  exact (hfm.le_iff_le (Function.invFunOn_mem hcomb)
    (hs (Function.invFunOn_mem hu) (Function.invFunOn_mem hv) ha hb hab)).mp hconc

private lemma convexOn_invFunOn_of_convexOn_strictAntiOn {f : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hfc : ConvexOn ℝ s f) (hfa : StrictAntiOn f s)
    (hfs : Convex ℝ (f '' s)) : ConvexOn ℝ (f '' s) (Function.invFunOn f s) := by
  refine ⟨hfs, fun u hu v hv a b ha hb hab ↦ ?_⟩
  have hcomb := hfs hu hv ha hb hab
  have hconv := hfc.2 (Function.invFunOn_mem hu) (Function.invFunOn_mem hv) ha hb hab
  rw [Function.invFunOn_eq hu, Function.invFunOn_eq hv, ← Function.invFunOn_eq hcomb] at hconv
  exact (hfa.le_iff_ge (hs (Function.invFunOn_mem hu) (Function.invFunOn_mem hv)
    ha hb hab) (Function.invFunOn_mem hcomb)).mp hconv

/-- For `0 < α < 1`, `binaryRenyiNormInv α` is convex on `[1, 2 ^ ((1 - α) / α)]`. -/
theorem convexOn_binaryRenyiNormInv_of_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ConvexOn ℝ (Set.Icc 1 ((2 : ℝ) ^ ((1 - α) / α))) (binaryRenyiNormInv α) := by
  rw [funext (binaryRenyiNormInv_def α), ← image_binaryRenyiNorm_of_lt_one hα0 hα1]
  exact convexOn_invFunOn_of_concaveOn_strictMonoOn (convex_Icc 0 (1 / 2))
    (concaveOn_binaryRenyiNorm hα0 hα1) (strictMonoOn_binaryRenyiNorm hα0 hα1)
    (by rw [image_binaryRenyiNorm_of_lt_one hα0 hα1]; exact convex_Icc _ _)

/-- For `1 < α`, `binaryRenyiNormInv α` is convex on `[2 ^ ((1 - α) / α), 1]`. -/
theorem convexOn_binaryRenyiNormInv_of_one_lt {α : ℝ} (hα : 1 < α) :
    ConvexOn ℝ (Set.Icc ((2 : ℝ) ^ ((1 - α) / α)) 1) (binaryRenyiNormInv α) := by
  rw [funext (binaryRenyiNormInv_def α), ← image_binaryRenyiNorm_of_one_lt hα]
  exact convexOn_invFunOn_of_convexOn_strictAntiOn (convex_Icc 0 (1 / 2))
    (convexOn_binaryRenyiNorm hα) (strictAntiOn_binaryRenyiNorm hα)
    (by rw [image_binaryRenyiNorm_of_one_lt hα]; exact convex_Icc _ _)

/-- For `α = 1`, `binaryRenyiEntropyInv 1` is convex on `[0, log 2]`. -/
theorem convexOn_binaryRenyiEntropyInv_one :
    ConvexOn ℝ (Set.Icc 0 (Real.log 2)) (binaryRenyiEntropyInv 1) := by
  rw [funext (binaryRenyiEntropyInv_def 1), ← image_binaryRenyiEntropy zero_lt_one]
  exact convexOn_invFunOn_of_concaveOn_strictMonoOn (convex_Icc 0 (1 / 2))
    concaveOn_binaryRenyiEntropy_one (strictMonoOn_binaryRenyiEntropy zero_lt_one)
    (by rw [image_binaryRenyiEntropy zero_lt_one]; exact convex_Icc _ _)

/-- Continuity of `binaryRenyiEntropyInv α` on `[0, log 2]` for all `α > 0`. -/
theorem continuousOn_binaryRenyiEntropyInv {α : ℝ} (hα : 0 < α) :
    ContinuousOn (binaryRenyiEntropyInv α) (Set.Icc 0 (Real.log 2)) := by
  rw [funext (binaryRenyiEntropyInv_def α), ← image_binaryRenyiEntropy hα]
  exact continuousOn_invFunOn_compact isCompact_Icc (continuousOn_binaryRenyiEntropy hα)
    (strictMonoOn_binaryRenyiEntropy hα).injOn

end BinaryConvexityAndInverses

end Papers.arxiv_2401_17057
