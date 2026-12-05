module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saiyam Sakhuja, S. Balakrishnan,
   "Quantum-Enhanced Secure Approval Voting Protocol", arXiv:2406.19730,
   https://arxiv.org/abs/2406.19730. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2406_19730.AmplitudeEncoding

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Readout Noise and Noise-State Susceptibility Analysis

This module formalizes the measurement-error susceptibility analysis in Section 6 of
Saiyam Sakhuja and S. Balakrishnan, *"Quantum-Enhanced Secure Approval Voting Protocol"*
(`arXiv:2406.19730`, `main.tex:209–232`):

## Main definitions

* `readoutTransitionProb`: independent symmetric single-qubit bit-flip readout channel with
  per-qubit error probability `p`, defined via `hammingDist` on `n`-bit strings
  `Fin n → Fin 2`: `P(y | x) = p^{d_H(x, y)} (1 - p)^{n - d_H(x, y)}`.
* `noisyOutcomeProb`: output distribution induced by applying `readoutTransitionProb` to the
  Born-rule measurement probabilities of an `n`-qubit state `ψ`.

## Main results

* `readoutTransitionProb_nonneg`, `sum_readoutTransitionProb_eq_one`,
  `sum_noisyOutcomeProb_eq_one`: stochasticity of the readout error channel.
* `noise10_transition_00_eq`, `noise10_transition_11_eq`, `noise10_transition_01_eq`,
  `noise10_00_11_strictly_more_susceptible_than_01`: under constant per-qubit measurement error
  `p ∈ (0, 1/2)`, transitions from `|00⟩` and `|11⟩` (Hamming distance 1, probability `p(1 - p)`)
  contribute strictly more to the disapproved noise state `|10⟩` than transitions from `|01⟩`
  (Hamming distance 2, probability `p²`), directly formalizing `main.tex:211`.
* `noisyOutcomeProb_alice_10`: exact closed form
  `P_p(|10⟩ | ψ_{1101}) = (1 / 3) p (2 - p) = (2 / 3) p - (1 / 3) p²`.
* `noisyOutcomeProb_alice_10_strictMono`, `noisyOutcomeProb_alice_10_linear_approx`:
  strict monotonicity on `[0, 1]` and explicit linear-regime bound
  `|P_p(|10⟩) - (2 / 3) p| ≤ 1 / 300` for `p ∈ [0, 1 / 10]` (`0%` to `10%`; `main.tex:211`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2406_19730

open scoped BigOperators

/-! ### 1. Independent symmetric single-qubit readout error channel -/

/-- Independent symmetric single-qubit bit-flip readout transition probability from `n`-bit string
`x` to `y` at per-qubit error probability `p`. -/
def readoutTransitionProb (n : ℕ) (p : ℝ) (x y : Fin n → Fin 2) : ℝ :=
  p ^ hammingDist x y * (1 - p) ^ (n - hammingDist x y)

/-- Readout transition probabilities are nonnegative for `p ∈ [0, 1]`. -/
theorem readoutTransitionProb_nonneg (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x y : Fin n → Fin 2) :
    0 ≤ readoutTransitionProb n p x y := by
  unfold readoutTransitionProb
  have h1 : 0 ≤ 1 - p := by linarith
  positivity

private lemma readoutTransitionProb_eq_prod (n : ℕ) (p : ℝ) (x y : Fin n → Fin 2) :
    readoutTransitionProb n p x y =
      ∏ i : Fin n, if x i ≠ y i then p else 1 - p := by
  unfold readoutTransitionProb
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i).card = hammingDist x y := rfl
  have h2 : (Finset.univ.filter fun i : Fin n ↦ ¬ x i ≠ y i).card = n - hammingDist x y := by
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n ↦ x i ≠ y i)
    rw [Finset.card_univ, Fintype.card_fin, h1] at hadd
    omega
  rw [h1, h2]

/-- Readout transition probabilities sum to `1` over all `n`-bit outcomes `y`. -/
theorem sum_readoutTransitionProb_eq_one (n : ℕ) (p : ℝ) (x : Fin n → Fin 2) :
    ∑ y : Fin n → Fin 2, readoutTransitionProb n p x y = 1 := by
  simp_rw [readoutTransitionProb_eq_prod]
  rw [← Fintype.prod_sum fun (i : Fin n) (b : Fin 2) ↦ if x i ≠ b then p else 1 - p]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [Fin.sum_univ_two]
  generalize x i = b
  fin_cases b <;> simp

/-- Output measurement probability of outcome `y : Fin (2 ^ n)` after applying independent
symmetric readout error `p` to the computational-basis Born distribution of `ψ : QubitState n`. -/
noncomputable def noisyOutcomeProb {n : ℕ} (p : ℝ) (ψ : QubitState n) (y : Fin (2 ^ n)) : ℝ :=
  ∑ x : Fin (2 ^ n),
    bornProb ψ x * readoutTransitionProb n p ((Matrix.bitsEquiv n).symm x)
      ((Matrix.bitsEquiv n).symm y)

/-- Noisy measurement probabilities of a unit state sum to `1`. -/
theorem sum_noisyOutcomeProb_eq_one {n : ℕ} (p : ℝ) {ψ : QubitState n} (hψ : ‖ψ‖ = 1) :
    ∑ y : Fin (2 ^ n), noisyOutcomeProb p ψ y = 1 := by
  unfold noisyOutcomeProb
  rw [Finset.sum_comm]
  have hinner : ∀ x : Fin (2 ^ n),
      (∑ y : Fin (2 ^ n), bornProb ψ x *
        readoutTransitionProb n p ((Matrix.bitsEquiv n).symm x) ((Matrix.bitsEquiv n).symm y)) =
      bornProb ψ x := by
    intro x
    rw [← Finset.mul_sum]
    have hsum :
        (∑ y : Fin (2 ^ n),
          readoutTransitionProb n p ((Matrix.bitsEquiv n).symm x) ((Matrix.bitsEquiv n).symm y)) =
        1 := by
      rw [Equiv.sum_comp (Matrix.bitsEquiv n).symm
        (fun b ↦ readoutTransitionProb n p ((Matrix.bitsEquiv n).symm x) b)]
      exact sum_readoutTransitionProb_eq_one n p _
    rw [hsum, mul_one]
  simp_rw [hinner, sum_bornProb_eq_norm_sq, hψ, one_pow]

/-! ### 2. Exact `|10⟩` noise-state analysis for Alice's `'1101'` vote (`main.tex:211`) -/

private lemma symm_bitsEquiv_two_vals :
    (Matrix.bitsEquiv 2).symm 0 = ![0, 0] ∧
      (Matrix.bitsEquiv 2).symm 1 = ![0, 1] ∧
      (Matrix.bitsEquiv 2).symm 2 = ![1, 0] ∧
      (Matrix.bitsEquiv 2).symm 3 = ![1, 1] := by
  have htab := table1_basis_correspondence
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Matrix.bitsEquiv 2).symm_apply_eq.mpr htab.1.symm
  · exact (Matrix.bitsEquiv 2).symm_apply_eq.mpr htab.2.1.symm
  · exact (Matrix.bitsEquiv 2).symm_apply_eq.mpr htab.2.2.1.symm
  · exact (Matrix.bitsEquiv 2).symm_apply_eq.mpr htab.2.2.2.symm

/-- Single-bit transition `|00⟩ → |10⟩` has Hamming distance `1`, hence probability `p (1 - p)`. -/
theorem noise10_transition_00_eq (p : ℝ) :
    readoutTransitionProb 2 p ![0, 0] ![1, 0] = p * (1 - p) := by
  have hd : hammingDist (![0, 0] : Fin 2 → Fin 2) ![1, 0] = 1 := by decide
  simp [readoutTransitionProb, hd]

/-- Single-bit transition `|11⟩ → |10⟩` has Hamming distance `1`, hence probability `p (1 - p)`. -/
theorem noise10_transition_11_eq (p : ℝ) :
    readoutTransitionProb 2 p ![1, 1] ![1, 0] = p * (1 - p) := by
  have hd : hammingDist (![1, 1] : Fin 2 → Fin 2) ![1, 0] = 1 := by decide
  simp [readoutTransitionProb, hd]

/-- Double-bit transition `|01⟩ → |10⟩` has Hamming distance `2`, hence probability `p ^ 2`. -/
theorem noise10_transition_01_eq (p : ℝ) :
    readoutTransitionProb 2 p ![0, 1] ![1, 0] = p ^ 2 := by
  have hd : hammingDist (![0, 1] : Fin 2 → Fin 2) ![1, 0] = 2 := by decide
  simp [readoutTransitionProb, hd]

/-- Section 6 susceptibility theorem (`main.tex:211`): for any constant per-qubit measurement error
`0 < p < 1 / 2`, the error contributions into the disapproved noise state `|10⟩` originating from
`|00⟩` and `|11⟩` are strictly greater than the contribution originating from `|01⟩`. -/
theorem noise10_00_11_strictly_more_susceptible_than_01 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    bornProb (amplitudeEncode four_le_two_pow_two aliceFourCandidateBallot) 1 *
        readoutTransitionProb 2 p ![0, 1] ![1, 0] <
      bornProb (amplitudeEncode four_le_two_pow_two aliceFourCandidateBallot) 0 *
        readoutTransitionProb 2 p ![0, 0] ![1, 0] ∧
    bornProb (amplitudeEncode four_le_two_pow_two aliceFourCandidateBallot) 1 *
        readoutTransitionProb 2 p ![0, 1] ![1, 0] <
      bornProb (amplitudeEncode four_le_two_pow_two aliceFourCandidateBallot) 3 *
        readoutTransitionProb 2 p ![1, 1] ![1, 0] := by
  have hb := aliceFourCandidate_bornProbs
  rw [hb.1, hb.2.1, hb.2.2.2, noise10_transition_00_eq, noise10_transition_11_eq,
    noise10_transition_01_eq]
  constructor <;> nlinarith

/-- Exact probability of observing the disapproved noise state `|10⟩` (`2 : Fin 4`) for Alice's
`'1101'` vote under independent per-qubit readout error `p` (`main.tex:211`):
`P_p(|10⟩ | ψ_{1101}) = (1 / 3) p (2 - p)`. -/
theorem noisyOutcomeProb_alice_10 (p : ℝ) :
    noisyOutcomeProb p (amplitudeEncode four_le_two_pow_two aliceFourCandidateBallot) 2 =
      (1 / 3 : ℝ) * p * (2 - p) := by
  unfold noisyOutcomeProb
  change ∑ x : Fin 4, _ = _
  rw [Fin.sum_univ_four]
  have hs := symm_bitsEquiv_two_vals
  have hb := aliceFourCandidate_bornProbs
  rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2,
    noise10_transition_00_eq, noise10_transition_01_eq, noise10_transition_11_eq]
  ring

/-- The noise-state probability `P_p(|10⟩ | ψ_{1101})` is strictly increasing in the readout error
probability `p` for `p ≤ 1` (in particular on `[0, 1]`, `main.tex:211`). -/
theorem noisyOutcomeProb_alice_10_strictMono {p₁ p₂ : ℝ}
    (hp2 : p₂ ≤ 1) (hlt : p₁ < p₂) :
    noisyOutcomeProb p₁ (amplitudeEncode four_le_two_pow_two aliceFourCandidateBallot) 2 <
      noisyOutcomeProb p₂ (amplitudeEncode four_le_two_pow_two aliceFourCandidateBallot) 2 := by
  rw [noisyOutcomeProb_alice_10, noisyOutcomeProb_alice_10]
  nlinarith

/-- Linear-regime approximation (`main.tex:211`): for readout error `p ∈ [0, 1 / 10]`
(`0%` to `10%`), `P_p(|10⟩ | ψ_{1101})` tracks the linear slope `(2 / 3) p` with exact quadratic
deviation `(1 / 3) p² ≤ 1 / 300`. -/
theorem noisyOutcomeProb_alice_10_linear_approx {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 10) :
    |noisyOutcomeProb p (amplitudeEncode four_le_two_pow_two aliceFourCandidateBallot) 2 -
        (2 / 3 : ℝ) * p| ≤ 1 / 300 := by
  rw [noisyOutcomeProb_alice_10]
  have hdiff : (1 / 3 : ℝ) * p * (2 - p) - (2 / 3 : ℝ) * p = -((1 / 3 : ℝ) * p ^ 2) := by ring
  rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]
  nlinarith

end Papers.arxiv_2406_19730
