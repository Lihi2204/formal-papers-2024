module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Evans, Gun Ho Jang, "Relative
   belief inferences from decision theory", arXiv:2406.08732v1, https://arxiv.org/abs/2406.08732.
   Original paper copyright (c) 2024 Michael Evans, Gun Ho Jang, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_08732.DiscreteEstimation

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Section 3 Supplements and Countable Admissibility Counterexample

Formalization of the Section 3 supplemental remarks on uniform priors and binary hypothesis
testing from `arXiv:2406.08732v1`, together with an unconditional counterexample disproving the
countable-case admissibility claim of Corollary 4, proved under standard Lean axioms.

## Main declarations

- **Uniform-prior coincidence**: `isMAPEstimate_iff_isRelativeBeliefEstimate_of_const`,
  `isUniqueMAPEstimate_iff_isUniqueRelativeBeliefEstimate_of_const`,
  `isMAPEstimate_iff_isRelativeBeliefEstimate_of_uniform`,
  `isUniqueMAPEstimate_iff_isUniqueRelativeBeliefEstimate_of_uniform`.
- **Binary hypothesis testing equivalence**: `one_lt_relativeBeliefRatio_iff_lt_one_binary`,
  `relativeBeliefRatio_lt_one_iff_one_lt_binary`,
  `isUniqueRelativeBeliefEstimate_of_one_lt_binary`,
  `isUniqueRelativeBeliefEstimate_snd_of_lt_one_binary`.
- **Countable admissibility counterexample**:
  `exists_countable_not_isAdmissibleEstimator_rbEstimator`.

## Source correspondence

Corresponds to Section 3 of `arXiv:2406.08732v1` (lines 507, 520–527, and 555–561):
- Line 507: coincidence of $\psi_{MAP}$ and $\psi_{RB}$ when $\Pi_\Psi$ is uniform
  (`isMAPEstimate_iff_isRelativeBeliefEstimate_of_const`,
  `isUniqueMAPEstimate_iff_isUniqueRelativeBeliefEstimate_of_const`,
  `isMAPEstimate_iff_isRelativeBeliefEstimate_of_uniform`,
  `isUniqueMAPEstimate_iff_isUniqueRelativeBeliefEstimate_of_uniform`).
- Lines 520–527: binary parameter space $\Psi(\Theta) = \{\psi_0, \psi_1\}$ equivalence
  $RB_\Psi(\psi_0 \mid x) > 1 \iff RB_\Psi(\psi_1 \mid x) < 1$ and the resulting decision rule
  (`one_lt_relativeBeliefRatio_iff_lt_one_binary`, `relativeBeliefRatio_lt_one_iff_one_lt_binary`,
  `isUniqueRelativeBeliefEstimate_of_one_lt_binary`,
  `isUniqueRelativeBeliefEstimate_snd_of_lt_one_binary`).
- Lines 555–561: Corollary 4 countable-space admissibility counterexample
  (`exists_countable_not_isAdmissibleEstimator_rbEstimator`); see `README.md` (`## Formalization
  Notes`) for discussion alongside the repaired theorem
  `isAdmissibleEstimator_rbEstimator_of_countable`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_08732

section Section3Supplements

/-- When the prior density $\pi_\Psi$ takes a constant positive value $c > 0$, MAP estimates and
relative belief estimates coincide. -/
theorem isMAPEstimate_iff_isRelativeBeliefEstimate_of_const {E : Type*}
    {πΨ πPost : E → ℝ} {c : ℝ} (hc : 0 < c) (hπΨ : ∀ ψ : E, πΨ ψ = c) (ψHat : E) :
    IsMAPEstimate πPost ψHat ↔ IsRelativeBeliefEstimate πΨ πPost ψHat := by
  rw [isMAPEstimate_iff, isRelativeBeliefEstimate_iff]
  refine forall_congr' fun ψ ↦ ?_
  rw [relativeBeliefRatio_apply, relativeBeliefRatio_apply, hπΨ ψ, hπΨ ψHat,
    div_le_div_iff_of_pos_right hc]

/-- When the prior density $\pi_\Psi$ takes a constant positive value $c > 0$, unique MAP
estimates and unique relative belief estimates coincide. -/
theorem isUniqueMAPEstimate_iff_isUniqueRelativeBeliefEstimate_of_const {E : Type*}
    {πΨ πPost : E → ℝ} {c : ℝ} (hc : 0 < c) (hπΨ : ∀ ψ : E, πΨ ψ = c) (ψHat : E) :
    IsUniqueMAPEstimate πPost ψHat ↔ IsUniqueRelativeBeliefEstimate πΨ πPost ψHat := by
  rw [isUniqueMAPEstimate_iff, isUniqueRelativeBeliefEstimate_iff,
    isMAPEstimate_iff_isRelativeBeliefEstimate_of_const hc hπΨ ψHat]
  refine and_congr_right fun _ ↦ forall₂_congr fun ψ _ ↦ ?_
  rw [relativeBeliefRatio_apply, relativeBeliefRatio_apply, hπΨ ψ, hπΨ ψHat,
    div_lt_div_iff_of_pos_right hc]

/-- When the prior density $\pi_\Psi$ is positive and constant across all pairs of parameters,
MAP estimates and relative belief estimates coincide. -/
theorem isMAPEstimate_iff_isRelativeBeliefEstimate_of_uniform {E : Type*}
    {πΨ πPost : E → ℝ} (hπΨ_pos : ∀ ψ : E, 0 < πΨ ψ)
    (hπΨ_const : ∀ ψ₁ ψ₂ : E, πΨ ψ₁ = πΨ ψ₂) (ψHat : E) :
    IsMAPEstimate πPost ψHat ↔ IsRelativeBeliefEstimate πΨ πPost ψHat :=
  isMAPEstimate_iff_isRelativeBeliefEstimate_of_const (hπΨ_pos ψHat)
    (fun ψ ↦ hπΨ_const ψ ψHat) ψHat

/-- When the prior density $\pi_\Psi$ is positive and constant across all pairs of parameters,
unique MAP estimates and unique relative belief estimates coincide. -/
theorem isUniqueMAPEstimate_iff_isUniqueRelativeBeliefEstimate_of_uniform {E : Type*}
    {πΨ πPost : E → ℝ} (hπΨ_pos : ∀ ψ : E, 0 < πΨ ψ)
    (hπΨ_const : ∀ ψ₁ ψ₂ : E, πΨ ψ₁ = πΨ ψ₂) (ψHat : E) :
    IsUniqueMAPEstimate πPost ψHat ↔ IsUniqueRelativeBeliefEstimate πΨ πPost ψHat :=
  isUniqueMAPEstimate_iff_isUniqueRelativeBeliefEstimate_of_const (hπΨ_pos ψHat)
    (fun ψ ↦ hπΨ_const ψ ψHat) ψHat

/-- Binary hypothesis testing ratio reversal: on two outcomes $\psi_0, \psi_1$ with total prior
$\pi_\Psi(\psi_0) + \pi_\Psi(\psi_1) = 1$ and total posterior
$\pi_{\mathrm{post}}(\psi_0) + \pi_{\mathrm{post}}(\psi_1) = 1$,
$RB_\Psi(\psi_0) > 1$ if and only if $RB_\Psi(\psi_1) < 1$. -/
theorem one_lt_relativeBeliefRatio_iff_lt_one_binary {E : Type*} {πΨ πPost : E → ℝ}
    {ψ₀ ψ₁ : E} (hπΨ₀ : 0 < πΨ ψ₀) (hπΨ₁ : 0 < πΨ ψ₁) (hπΨ_sum : πΨ ψ₀ + πΨ ψ₁ = 1)
    (hπPost_sum : πPost ψ₀ + πPost ψ₁ = 1) :
    1 < relativeBeliefRatio πΨ πPost ψ₀ ↔ relativeBeliefRatio πΨ πPost ψ₁ < 1 := by
  rw [relativeBeliefRatio_apply, relativeBeliefRatio_apply, one_lt_div hπΨ₀, div_lt_one hπΨ₁]
  constructor <;> intro h <;> linarith

/-- Symmetric binary hypothesis testing ratio reversal:
$RB_\Psi(\psi_0) < 1$ if and only if $RB_\Psi(\psi_1) > 1$. -/
theorem relativeBeliefRatio_lt_one_iff_one_lt_binary {E : Type*} {πΨ πPost : E → ℝ}
    {ψ₀ ψ₁ : E} (hπΨ₀ : 0 < πΨ ψ₀) (hπΨ₁ : 0 < πΨ ψ₁) (hπΨ_sum : πΨ ψ₀ + πΨ ψ₁ = 1)
    (hπPost_sum : πPost ψ₀ + πPost ψ₁ = 1) :
    relativeBeliefRatio πΨ πPost ψ₀ < 1 ↔ 1 < relativeBeliefRatio πΨ πPost ψ₁ := by
  rw [add_comm] at hπΨ_sum hπPost_sum
  exact (one_lt_relativeBeliefRatio_iff_lt_one_binary hπΨ₁ hπΨ₀ hπΨ_sum hπPost_sum).symm

/-- On a two-point parameter space $E = \{\psi_0, \psi_1\}$, if $RB_\Psi(\psi_0) > 1$, then
$\psi_0$ is the unique relative belief estimate. -/
theorem isUniqueRelativeBeliefEstimate_of_one_lt_binary {E : Type*} {πΨ πPost : E → ℝ}
    {ψ₀ ψ₁ : E} (hE : ∀ ψ : E, ψ = ψ₀ ∨ ψ = ψ₁)
    (hπΨ₀ : 0 < πΨ ψ₀) (hπΨ₁ : 0 < πΨ ψ₁) (hπΨ_sum : πΨ ψ₀ + πΨ ψ₁ = 1)
    (hπPost_sum : πPost ψ₀ + πPost ψ₁ = 1)
    (hgt : 1 < relativeBeliefRatio πΨ πPost ψ₀) :
    IsUniqueRelativeBeliefEstimate πΨ πPost ψ₀ := by
  have hlt₁ : relativeBeliefRatio πΨ πPost ψ₁ < 1 :=
    (one_lt_relativeBeliefRatio_iff_lt_one_binary hπΨ₀ hπΨ₁ hπΨ_sum hπPost_sum).mp hgt
  rw [isUniqueRelativeBeliefEstimate_iff, isRelativeBeliefEstimate_iff]
  refine ⟨fun ψ ↦ ?_, fun ψ hne ↦ ?_⟩
  · rcases hE ψ with rfl | rfl
    · exact le_rfl
    · exact (hlt₁.trans hgt).le
  · rcases hE ψ with rfl | rfl
    · exact absurd rfl hne
    · exact hlt₁.trans hgt

/-- On a two-point parameter space $E = \{\psi_0, \psi_1\}$, if $RB_\Psi(\psi_0) < 1$, then
$\psi_1$ is the unique relative belief estimate. -/
theorem isUniqueRelativeBeliefEstimate_snd_of_lt_one_binary {E : Type*} {πΨ πPost : E → ℝ}
    {ψ₀ ψ₁ : E} (hE : ∀ ψ : E, ψ = ψ₀ ∨ ψ = ψ₁)
    (hπΨ₀ : 0 < πΨ ψ₀) (hπΨ₁ : 0 < πΨ ψ₁) (hπΨ_sum : πΨ ψ₀ + πΨ ψ₁ = 1)
    (hπPost_sum : πPost ψ₀ + πPost ψ₁ = 1)
    (hlt : relativeBeliefRatio πΨ πPost ψ₀ < 1) :
    IsUniqueRelativeBeliefEstimate πΨ πPost ψ₁ := by
  have hgt₁ : 1 < relativeBeliefRatio πΨ πPost ψ₁ :=
    (relativeBeliefRatio_lt_one_iff_one_lt_binary hπΨ₀ hπΨ₁ hπΨ_sum hπPost_sum).mp hlt
  rw [add_comm] at hπΨ_sum hπPost_sum
  exact isUniqueRelativeBeliefEstimate_of_one_lt_binary (fun ψ ↦ (hE ψ).symm)
    hπΨ₁ hπΨ₀ hπΨ_sum hπPost_sum hgt₁

end Section3Supplements

section CountableAdmissibilityCounterexample

private noncomputable def cePrior (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

private noncomputable def ceNoise (x : ℕ) : ℝ := (1 / 1000 : ℝ) * (1 / 4 : ℝ) ^ x

private noncomputable def ceWeight (k : ℕ) : ℝ := (1 / 3 : ℝ) - (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ k

private noncomputable def ceTail (n : ℕ) : ℝ :=
  (1 - (1 / 750 : ℝ) - ceWeight (2 * n) - ceWeight (2 * n + 1)) / 5

private noncomputable def ceCond (n x : ℕ) : ℝ :=
  if n = 0 then (1 / 5 : ℝ) * (4 / 5 : ℝ) ^ x
  else ceNoise x + (if x = n - 1 then ceWeight (2 * n) else 0) +
    (if x = n then ceWeight (2 * n + 1) else 0) +
    (if n + 1 ≤ x ∧ x ≤ n + 5 then ceTail n else 0)

private lemma cePrior_pos (n : ℕ) : 0 < cePrior n := by dsimp [cePrior]; positivity

private lemma cePrior_hasSum : HasSum cePrior 1 := by
  convert (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (1 / 2 : ℝ) using 1
  · ext n; dsimp [cePrior]; ring
  · norm_num

private lemma ceNoise_pos (x : ℕ) : 0 < ceNoise x := by dsimp [ceNoise]; positivity

private lemma ceNoise_hasSum : HasSum ceNoise (1 / 750 : ℝ) := by
  convert (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (1 / 1000 : ℝ) using 1
  · rfl
  · norm_num

private lemma ceWeight_bounds {k : ℕ} (hk : 2 ≤ k) :
    (37 / 120 : ℝ) ≤ ceWeight k ∧ ceWeight k < 1 / 3 := by
  dsimp [ceWeight]
  refine ⟨?_, ?_⟩
  · have hpow : (1 / 2 : ℝ) ^ k ≤ 1 / 4 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans (by norm_num)
    linarith
  · have hpos : 0 < (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ k := by positivity
    linarith

private lemma ceWeight_lt_succ (k : ℕ) : ceWeight k < ceWeight (k + 1) := by
  dsimp [ceWeight]
  have hpow : (1 / 2 : ℝ) ^ (k + 1) < (1 / 2 : ℝ) ^ k := by
    rw [pow_succ']
    have hp : 0 < (1 / 2 : ℝ) ^ k := by positivity
    linarith
  linarith

private lemma ceTail_bounds {n : ℕ} (hn : 1 ≤ n) :
    (0 : ℝ) < ceTail n ∧ ceTail n < 37 / 120 := by
  have h1 := ceWeight_bounds (k := 2 * n) (by omega)
  have h2 := ceWeight_bounds (k := 2 * n + 1) (by omega)
  dsimp [ceTail]
  constructor <;> linarith

private lemma ceCond_of_ne_zero {n : ℕ} (hn : n ≠ 0) (x : ℕ) :
    ceCond n x = ceNoise x + (if x = n - 1 then ceWeight (2 * n) else 0) +
      (if x = n then ceWeight (2 * n + 1) else 0) +
      (if n + 1 ≤ x ∧ x ≤ n + 5 then ceTail n else 0) := by
  dsimp [ceCond]; simp only [hn, ↓reduceIte]

private lemma ceCond_pos (n x : ℕ) : 0 < ceCond n x := by
  by_cases hn : n = 0
  · subst hn; dsimp [ceCond]; positivity
  · rw [ceCond_of_ne_zero hn]
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hnoise := ceNoise_pos x
    have hw1 : 0 ≤ if x = n - 1 then ceWeight (2 * n) else 0 := by
      split_ifs
      · linarith [(ceWeight_bounds (by omega : 2 ≤ 2 * n)).1]
      · exact le_rfl
    have hw2 : 0 ≤ if x = n then ceWeight (2 * n + 1) else 0 := by
      split_ifs
      · linarith [(ceWeight_bounds (by omega : 2 ≤ 2 * n + 1)).1]
      · exact le_rfl
    have htail : 0 ≤ if n + 1 ≤ x ∧ x ≤ n + 5 then ceTail n else 0 := by
      split_ifs
      · exact (ceTail_bounds hn1).1.le
      · exact le_rfl
    linarith

private lemma ceCond_hasSum (n : ℕ) : HasSum (ceCond n) 1 := by
  by_cases hn : n = 0
  · subst hn
    have hfun : ceCond 0 = fun x ↦ (1 / 5 : ℝ) * (4 / 5 : ℝ) ^ x := by
      ext x; dsimp [ceCond]
    rw [hfun]
    convert (hasSum_geometric_of_lt_one (r := (4 / 5 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (1 / 5 : ℝ) using 1
    norm_num
  · have h1 : HasSum (fun x : ℕ ↦ if x = n - 1 then ceWeight (2 * n) else 0)
        (ceWeight (2 * n)) := hasSum_ite_eq (n - 1) (ceWeight (2 * n))
    have h2 : HasSum (fun x : ℕ ↦ if x = n then ceWeight (2 * n + 1) else 0)
        (ceWeight (2 * n + 1)) := hasSum_ite_eq n (ceWeight (2 * n + 1))
    have h3 : HasSum (fun x : ℕ ↦ if n + 1 ≤ x ∧ x ≤ n + 5 then ceTail n else 0)
        (5 * ceTail n) := by
      let s : Finset ℕ := Finset.Icc (n + 1) (n + 5)
      have hs : ∀ x ∉ s, (if n + 1 ≤ x ∧ x ≤ n + 5 then ceTail n else 0) = 0 := fun x hx ↦ by
        rw [Finset.mem_Icc] at hx
        simp only [hx, ↓reduceIte]
      have hsum3 : Summable (fun x : ℕ ↦ if n + 1 ≤ x ∧ x ≤ n + 5 then ceTail n else 0) :=
        summable_of_ne_finset_zero hs
      have htsum3 : (∑' x : ℕ, if n + 1 ≤ x ∧ x ≤ n + 5 then ceTail n else 0) = 5 * ceTail n := by
        rw [tsum_eq_sum hs]
        have hsum_s : ∑ x ∈ s, (if n + 1 ≤ x ∧ x ≤ n + 5 then ceTail n else 0) =
            ∑ _x ∈ s, ceTail n := Finset.sum_congr rfl fun x hx ↦ by
          rw [Finset.mem_Icc] at hx
          simp [hx]
        have hcard : s.card = 5 := by simp [s, Nat.card_Icc]
        rw [hsum_s, Finset.sum_const, hcard, nsmul_eq_mul]
        norm_num
      rw [← htsum3]
      exact hsum3.hasSum
    have hfun : ceCond n = fun x ↦
        ((ceNoise x + (if x = n - 1 then ceWeight (2 * n) else 0)) +
          (if x = n then ceWeight (2 * n + 1) else 0)) +
          (if n + 1 ≤ x ∧ x ≤ n + 5 then ceTail n else 0) := by
      ext x; exact ceCond_of_ne_zero hn x
    rw [hfun]
    convert ((ceNoise_hasSum.add h1).add h2).add h3 using 1
    dsimp [ceTail]; ring

private lemma ceCond_le_one (n x : ℕ) : ceCond n x ≤ 1 :=
  (ceCond_hasSum n).tsum_eq ▸
    (ceCond_hasSum n).summable.le_tsum x fun y _ ↦ (ceCond_pos n y).le

private lemma ceCond_strictMax (x n : ℕ) (hn : n ≠ x + 1) : ceCond n x < ceCond (x + 1) x := by
  have hrb : ceCond (x + 1) x = ceNoise x + ceWeight (2 * x + 2) := by
    rw [ceCond_of_ne_zero (Nat.succ_ne_zero x)]
    have h1 : x = x + 1 - 1 := by omega
    have h2 : ¬ (x = x + 1) := by omega
    have h3 : ¬ (x + 1 + 1 ≤ x ∧ x ≤ x + 1 + 5) := by omega
    simp only [← h1, h2, h3, ↓reduceIte, add_zero]
    rw [show 2 * (x + 1) = 2 * x + 2 by omega]
  have hrb_lb : ceNoise x + 37 / 120 ≤ ceCond (x + 1) x := by
    rw [hrb]
    linarith [(ceWeight_bounds (k := 2 * x + 2) (by omega)).1]
  by_cases hn0 : n = 0
  · subst hn0
    have h0_le : ceCond 0 x ≤ 1 / 5 := by
      have hpow : (4 / 5 : ℝ) ^ x ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      dsimp [ceCond]
      linarith
    have hnoise := ceNoise_pos x
    linarith
  · by_cases hnx : n = x
    · subst hnx
      have hxx : ceCond n n = ceNoise n + ceWeight (2 * n + 1) := by
        rw [ceCond_of_ne_zero hn0]
        have h1 : ¬ (n = n - 1) := by omega
        have h2 : ¬ (n + 1 ≤ n ∧ n ≤ n + 5) := by omega
        simp only [h1, h2, ↓reduceIte, add_zero]
      rw [hxx, hrb]
      linarith [ceWeight_lt_succ (2 * n + 1)]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hne1 : ¬ (x = n - 1) := by omega
      have hne2 : ¬ (x = n) := fun h ↦ hnx h.symm
      have hle_tail : ceCond n x ≤ ceNoise x + ceTail n := by
        rw [ceCond_of_ne_zero hn0]
        simp only [hne1, hne2, ↓reduceIte, add_zero]
        split_ifs
        · exact le_rfl
        · linarith [(ceTail_bounds hn1).1]
      have htail_lt := (ceTail_bounds hn1).2
      linarith

private lemma ce_priorPred_sum (x : ℕ) : Summable (fun n ↦ cePrior n * ceCond n x) :=
  Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (cePrior_pos n).le (ceCond_pos n x).le)
    (fun n ↦ mul_le_of_le_one_right (cePrior_pos n).le (ceCond_le_one n x))
    cePrior_hasSum.summable

private lemma ce_priorPred_pos (x : ℕ) :
    0 < priorPredictiveDensity Measure.count cePrior ceCond x := by
  have hint : Integrable (fun n ↦ cePrior n * ceCond n x) Measure.count := by
    rw [integrable_count_iff]
    exact (ce_priorPred_sum x).congr fun n ↦
      (Real.norm_of_nonneg (mul_nonneg (cePrior_pos n).le (ceCond_pos n x).le)).symm
  rw [priorPredictiveDensity_apply, integral_countable hint]
  have hsum_count :
      Summable (fun n ↦ (Measure.count : Measure ℕ).real {n} • (cePrior n * ceCond n x)) := by
    simpa [measureReal_def, Measure.count_singleton] using ce_priorPred_sum x
  refine lt_of_lt_of_le ?_ (Summable.le_tsum hsum_count x fun n _ ↦ ?_)
  · simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, smul_eq_mul, one_mul]
    exact mul_pos (cePrior_pos x) (ceCond_pos x x)
  · simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, smul_eq_mul, one_mul]
    exact mul_nonneg (cePrior_pos n).le (ceCond_pos n x).le

private lemma ce_rb_uniq (x : ℕ) : IsUniqueRelativeBeliefEstimate cePrior
    (fun n ↦ posteriorDensity Measure.count cePrior ceCond n x) (x + 1) := by
  have hm := ce_priorPred_pos x
  have hrb : ∀ n : ℕ, relativeBeliefRatio cePrior
      (fun k ↦ posteriorDensity Measure.count cePrior ceCond k x) n =
      ceCond n x / priorPredictiveDensity Measure.count cePrior ceCond x := fun n ↦ by
    rw [relativeBeliefRatio_apply, posteriorDensity_apply]
    field_simp [(cePrior_pos n).ne', hm.ne']
  rw [isUniqueRelativeBeliefEstimate_iff, isRelativeBeliefEstimate_iff]
  refine ⟨fun n ↦ ?_, fun n hn ↦ ?_⟩
  · rw [hrb n, hrb (x + 1)]
    refine div_le_div_of_nonneg_right ?_ hm.le
    by_cases h : n = x + 1
    · rw [h]
    · exact (ceCond_strictMax x n h).le
  · rw [hrb n, hrb (x + 1)]
    exact div_lt_div_of_pos_right (ceCond_strictMax x n hn) hm

private lemma ce_isMarkovKernel :
    IsMarkovKernel (samplingKernel (Measure.count : Measure ℕ) ceCond Measurable.of_discrete) := by
  refine isMarkovKernel_samplingKernel Measure.count Measurable.of_discrete
    (fun n x ↦ (ceCond_pos n x).le) fun n ↦ ?_
  have hint : Integrable (ceCond n) Measure.count := by
    rw [integrable_count_iff]
    exact (ceCond_hasSum n).summable.congr fun x ↦ (Real.norm_of_nonneg (ceCond_pos n x).le).symm
  rw [integral_countable hint]
  simpa [measureReal_def, Measure.count_singleton] using (ceCond_hasSum n).tsum_eq

private lemma ce_estimatorRisk_det {η : ℝ} (hη : 0 < η) (g : ℕ → ℕ) (n : ℕ) :
    estimatorRisk (fun n d ↦ ENNReal.ofReal (rbTruncLoss η id cePrior n d))
      (samplingKernel (Measure.count : Measure ℕ) ceCond Measurable.of_discrete)
      (Kernel.deterministic g Measurable.of_discrete) n =
      ENNReal.ofReal ((max η (cePrior n))⁻¹ *
        ∑' x : ℕ, if g x = n then 0 else ceCond n x) := by
  rw [estimatorRisk_def, Kernel.deterministic_comp_eq_map,
    Kernel.map_apply _ Measurable.of_discrete, samplingKernel_apply,
    lintegral_map (Measurable.of_discrete (α := ℕ)).ennreal_ofReal Measurable.of_discrete,
    lintegral_densityMeasure Measurable.of_discrete
      ((Measurable.of_discrete (α := ℕ)).ennreal_ofReal),
    lintegral_countable']
  simp_rw [Measure.count_singleton, mul_one]
  have hterm : ∀ x : ℕ, ENNReal.ofReal (ceCond n x) *
      ENNReal.ofReal (rbTruncLoss η id cePrior n (g x)) =
      ENNReal.ofReal ((max η (cePrior n))⁻¹ *
        if g x = n then 0 else ceCond n x) := fun x ↦ by
    by_cases hx : g x = n
    · simp [rbTruncLoss_apply, hx]
    · have hne : n ≠ g x := fun h ↦ hx h.symm
      rw [rbTruncLoss_apply, id_eq]
      simp only [hne, hx, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (ceCond_pos n x).le, mul_comm]
  simp_rw [hterm]
  have hsum_ite : Summable (fun x : ℕ ↦ if g x = n then 0 else ceCond n x) :=
    Summable.of_nonneg_of_le (fun x ↦ by split_ifs <;> linarith [ceCond_pos n x])
      (fun x ↦ by split_ifs <;> linarith [ceCond_pos n x]) (ceCond_hasSum n).summable
  rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg]
  · refine fun x ↦ mul_nonneg (inv_nonneg.mpr (le_trans hη.le (le_max_left _ _))) ?_
    split_ifs <;> linarith [ceCond_pos n x]
  · exact hsum_ite.mul_left _

private lemma ceCond_succ_step_lt (k : ℕ) : ceCond (k + 1) k < ceCond (k + 1) (k + 1) := by
  have hk0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
  have h1 : ceCond (k + 1) k = ceNoise k + ceWeight (2 * k + 2) := by
    rw [ceCond_of_ne_zero hk0]
    have ha : k = k + 1 - 1 := by omega
    have hb : ¬ (k = k + 1) := by omega
    have hc : ¬ (k + 1 + 1 ≤ k ∧ k ≤ k + 1 + 5) := by omega
    simp only [← ha, hb, hc, ↓reduceIte, add_zero]
    rw [show 2 * (k + 1) = 2 * k + 2 by omega]
  have h2 : ceCond (k + 1) (k + 1) = ceNoise (k + 1) + ceWeight (2 * k + 3) := by
    rw [ceCond_of_ne_zero hk0]
    have ha : ¬ (k + 1 = k + 1 - 1) := by omega
    have hc : ¬ (k + 1 + 1 ≤ k + 1 ∧ k + 1 ≤ k + 1 + 5) := by omega
    simp only [ha, hc, ↓reduceIte, add_zero]
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega]
  rw [h1, h2]
  dsimp [ceNoise, ceWeight]
  have h4s : (1 / 4 : ℝ) ^ (k + 1) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by ring
  have h2a : (1 / 2 : ℝ) ^ (2 * k + 2) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by
    have : (1 / 2 : ℝ) ^ (2 * k + 2) = ((1 / 2 : ℝ) ^ 2) ^ (k + 1) := by
      rw [← pow_mul]; ring_nf
    rw [this]; norm_num; ring
  have h2b : (1 / 2 : ℝ) ^ (2 * k + 3) = (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ k := by
    rw [pow_succ', h2a]; ring
  have hp : 0 < (1 / 4 : ℝ) ^ k := by positivity
  rw [h4s, h2a, h2b]
  linarith

private lemma ce_miss_lt (n : ℕ) :
    (∑' x : ℕ, if x = n then 0 else ceCond n x) <
      ∑' x : ℕ, if x + 1 = n then 0 else ceCond n x := by
  have hid_eq : (∑' x : ℕ, if x = n then 0 else ceCond n x) = 1 - ceCond n n := by
    have hsplit := (ceCond_hasSum n).summable.tsum_eq_add_tsum_ite n
    rw [(ceCond_hasSum n).tsum_eq] at hsplit
    linarith
  rw [hid_eq]
  rcases n with _ | k
  · have hrb0 : (∑' x : ℕ, if x + 1 = 0 then 0 else ceCond 0 x) = 1 := by
      have hfun : (fun x : ℕ ↦ if x + 1 = 0 then 0 else ceCond 0 x) = ceCond 0 := by
        ext x; simp
      rw [hfun, (ceCond_hasSum 0).tsum_eq]
    rw [hrb0]
    have h00 : 0 < ceCond 0 0 := ceCond_pos 0 0
    linarith
  · have hrb_eq : (∑' x : ℕ, if x + 1 = k + 1 then 0 else ceCond (k + 1) x) =
        1 - ceCond (k + 1) k := by
      have hfun : (fun x : ℕ ↦ if x + 1 = k + 1 then 0 else ceCond (k + 1) x) =
          fun x : ℕ ↦ if x = k then 0 else ceCond (k + 1) x := by
        ext x; simp [Nat.add_right_cancel_iff]
      rw [hfun]
      have hsplit := (ceCond_hasSum (k + 1)).summable.tsum_eq_add_tsum_ite k
      rw [(ceCond_hasSum (k + 1)).tsum_eq] at hsplit
      linarith
    rw [hrb_eq]
    linarith [ceCond_succ_step_lt k]

/-- Countable-space admissibility counterexample: there exist a strictly positive probability
prior $\pi_\Psi$ on $\mathbb{N}$ and a strictly positive Markov sampling kernel $m(x \mid n)$ on
$\mathcal{X} = \mathbb{N}$ whose unique relative belief estimator is $\psi_{RB}(x) = x + 1$,
such that for every $\eta > 0$, $\psi_{RB}$ is inadmissible with respect to the truncated
relative belief loss $L_{RB,\eta}$. -/
theorem exists_countable_not_isAdmissibleEstimator_rbEstimator :
    ∃ (πΨ : ℕ → ℝ) (mCond : ℕ → ℕ → ℝ) (ψRB : ℕ → ℕ),
      (∀ n, 0 < πΨ n) ∧ (∑' n : ℕ, πΨ n = 1) ∧
      (∀ n x, 0 < mCond n x) ∧ (∀ n, ∑' x : ℕ, mCond n x = 1) ∧
      (∀ x : ℕ, 0 < priorPredictiveDensity Measure.count πΨ mCond x) ∧
      (∀ x : ℕ, IsUniqueRelativeBeliefEstimate πΨ
        (fun n ↦ posteriorDensity Measure.count πΨ mCond n x) (ψRB x)) ∧
      IsMarkovKernel (samplingKernel (Measure.count : Measure ℕ) mCond Measurable.of_discrete) ∧
      ∀ η : ℝ, 0 < η →
        ¬ IsAdmissibleEstimator (fun n d ↦ ENNReal.ofReal (rbTruncLoss η id πΨ n d))
          (samplingKernel (Measure.count : Measure ℕ) mCond Measurable.of_discrete)
          (Kernel.deterministic ψRB Measurable.of_discrete) := by
  refine ⟨cePrior, ceCond, fun x ↦ x + 1, cePrior_pos, cePrior_hasSum.tsum_eq, ceCond_pos,
    fun n ↦ (ceCond_hasSum n).tsum_eq, ce_priorPred_pos, ce_rb_uniq, ce_isMarkovKernel,
    fun η hη hadm ↦ ?_⟩
  let ℓ : ℕ → ℕ → ℝ≥0∞ := fun n d ↦ ENNReal.ofReal (rbTruncLoss η id cePrior n d)
  let P : Kernel ℕ ℕ := samplingKernel (Measure.count : Measure ℕ) ceCond Measurable.of_discrete
  let κDom : Kernel ℕ ℕ := Kernel.deterministic id Measurable.of_discrete
  let κRB : Kernel ℕ ℕ := Kernel.deterministic (fun x ↦ x + 1) Measurable.of_discrete
  have hlt : ∀ n : ℕ, estimatorRisk ℓ P κDom n < estimatorRisk ℓ P κRB n := fun n ↦ by
    dsimp [ℓ, P, κDom, κRB]
    rw [ce_estimatorRisk_det hη id n, ce_estimatorRisk_det hη (fun x ↦ x + 1) n]
    have hc_pos : 0 < (max η (cePrior n))⁻¹ := inv_pos.mpr (lt_of_lt_of_le hη (le_max_left _ _))
    have hsum_pos : 0 < ∑' x : ℕ, if x + 1 = n then 0 else ceCond n x := by
      have h_nonneg : 0 ≤ ∑' x : ℕ, if x = n then 0 else ceCond n x :=
        tsum_nonneg fun x ↦ by split_ifs <;> linarith [ceCond_pos n x]
      exact lt_of_le_of_lt h_nonneg (ce_miss_lt n)
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hc_pos hsum_pos)).mpr
      (mul_lt_mul_of_pos_left (ce_miss_lt n) hc_pos)
  have hstrict : StrictlyRiskDominates ℓ P κDom κRB :=
    strictlyRiskDominates_iff.mpr ⟨riskDominates_iff.mpr fun n ↦ (hlt n).le, 0, hlt 0⟩
  exact hadm.not_strictlyRiskDominates hstrict

end CountableAdmissibilityCounterexample

end Papers.arxiv_2406_08732
