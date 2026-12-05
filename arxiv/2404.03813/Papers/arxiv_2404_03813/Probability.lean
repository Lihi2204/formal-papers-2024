module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabee Grewal, Vishnu Iyer, William
   Kretschmer, Daniel Liang, "Agnostic Tomography of Stabilizer Product States",
   arXiv:2404.03813, https://arxiv.org/abs/2404.03813, DOI:
   https://doi.org/10.22331/q-2026-03-13-2027. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Papers.arxiv_2404_03813.DKW
public import Papers.arxiv_2404_03813.BinomialMedian
import CslibFrontier.Probability.Chernoff

/-!
# Probability Preliminaries

This module collects Section 2.1 of Grewal–Iyer–Kretschmer–Liang (`arXiv:2404.03813`):
binary entropy in bits, Fact 2.1 (Chernoff bound), Fact 2.2 (DKW inequality, in `DKW.lean`),
Lemma 2.3 (`ℓ_∞` estimation, in `DKW.lean`), and the Kaas–Buhrman binomial median bound (in
`BinomialMedian.lean`).

## Main definitions

* `Papers.arxiv_2404_03813.binEntropyBits`

## Main results

* `Papers.arxiv_2404_03813.le_of_binEntropyBits_le`
* `Papers.arxiv_2404_03813.chernoff_lower_tail` (Fact 2.1)

## References

* S. Grewal, V. Iyer, W. Kretschmer, D. Liang, *Agnostic Tomography of Stabilizer Product States*,
  `arXiv:2404.03813`, DOI `10.22331/q-2026-03-13-2027`, Section 2.1.
-/

public section

namespace Papers.arxiv_2404_03813

open Finset BigOperators

/-! ### Binary entropy in bits -/

/-- Binary entropy of a Bernoulli parameter `p` in bits:
`H(p) = (-p log p - (1 - p) log (1 - p)) / log 2`. -/
noncomputable def binEntropyBits (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

lemma binEntropyBits_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binEntropyBits p :=
  div_nonneg (Real.binEntropy_nonneg hp0 hp1) (Real.log_pos one_lt_two).le

lemma binEntropyBits_le_one (p : ℝ) : binEntropyBits p ≤ 1 := by
  rw [binEntropyBits, div_le_one (Real.log_pos one_lt_two)]
  exact Real.binEntropy_le_log_two

lemma binEntropyBits_lt_one {p : ℝ} (hp : p ≠ 1 / 2) : binEntropyBits p < 1 := by
  rw [binEntropyBits, div_lt_one (Real.log_pos one_lt_two), Real.binEntropy_lt_log_two]
  simpa [one_div] using hp

lemma binEntropyBits_one_sub (p : ℝ) : binEntropyBits (1 - p) = binEntropyBits p := by
  simp [binEntropyBits, Real.binEntropy_one_sub]

lemma real_binEntropy_one_sub_div_log_two (p : ℝ) :
    Real.binEntropy (1 - p) / Real.log 2 = binEntropyBits p := by
  rw [Real.binEntropy_one_sub]; rfl

/-- If `1 / 2 < p < 1` and `q ≤ 1` satisfies `H(p) ≤ H(q)`, then `q ≤ p`. -/
lemma le_of_binEntropyBits_le {p q : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1)
    (hq1 : q ≤ 1) (hH : binEntropyBits p ≤ binEntropyBits q) : q ≤ p := by
  by_contra hlt
  push Not at hlt
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hltE : Real.binEntropy q < Real.binEntropy p :=
    Real.binEntropy_strictAntiOn ⟨by linarith, hp1.le⟩ ⟨by linarith, hq1⟩ hlt
  have hleE : Real.binEntropy p ≤ Real.binEntropy q := by
    rw [binEntropyBits, binEntropyBits, div_le_div_iff_of_pos_right hlog] at hH
    exact hH
  linarith

/-! ### Fact 2.1: Chernoff bound -/

/-- **Fact 2.1 (Chernoff bound)**: For i.i.d. `{0, 1}`-valued random variables `X₁, …, Xₙ` with
sum `X` and mean `μ = E[X]`, for any `γ > 0`, `Pr[X ≤ (1 - γ) μ] ≤ exp(-γ² μ / 2)`. -/
theorem chernoff_lower_tail {α : Type*} [Fintype α] (p : PMF α) (X : α → ℝ)
    (hX : ∀ a, X a = 0 ∨ X a = 1) (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    let μ : ℝ := (n : ℝ) * ∑ a, (p a).toReal * X a
    ((Cslib.Probability.PMF.iid p n).toOuterMeasure
      {ω : Fin n → α | ∑ i, X (ω i) ≤ (1 - γ) * μ}).toReal ≤
      Real.exp (-(γ ^ 2 * μ / 2)) := by
  intro μ
  rw [Cslib.Probability.PMF.iid_eq_pi]
  refine Cslib.Probability.PMF.pi_sum_le_one_sub_mul (fun _ : Fin n => p) (fun _ => X) ?_ ?_ hγ.le
  · intro _ a _
    rcases hX a with h0 | h1
    · simp [h0]
    · simp [h1]
  · simp [μ]

end Papers.arxiv_2404_03813
