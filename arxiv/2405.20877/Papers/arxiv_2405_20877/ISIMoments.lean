module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikos G. Evgenidis, Nikos A. Mitsiou,
   Sotiris A. Tegos, Panagiotis D. Diamantoulakis, Panagiotis Sarigiannidis, Ioannis T. Rekanos,
   George K. Karagiannidis, "Waveform Design for Over-the-Air Computing", arXiv:2405.20877 (v2),
   https://arxiv.org/abs/2405.20877v2, DOI: https://doi.org/10.1109/TWC.2025.3613838. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20877.Waveforms
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

import TauCeti.Probability.Distributions.Gaussian.Moments
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian Second Moments of Zero-Roll-Off Inter-Symbol Interference

This module formalizes the shifted normalized sinc power series, its Cauchy-product squared
expansion, and the exact Gaussian second moment at adjacent symbol offsets `q = ± 1` for the
zero-roll-off (`α = 0`) raised cosine waveform under zero-mean Gaussian timing synchronization
errors, together with formal counterexamples pinpointing two issues in the published closed-form
formula.

## Main declarations

* `isiOddCoeff`, `isiOddCoeff_def`, `isiOddCoeff_zero`, `isiOddCoeff_even`, `isiOddCoeff_odd`,
  `isiOddCoeff_one`, `isiEvenCoeff`, `isiEvenCoeff_def`, `isiEvenCoeff_zero`,
  `isiEvenCoeff_odd`, `isiEvenCoeff_one`, `isiEvenCoeff_even`, `isiOddCoeff_add_isiEvenCoeff_eq`,
  `summable_isiCoeffTerm`, `abs_isiOddCoeff_add_isiEvenCoeff_le`: odd- and even-indexed Taylor
  coefficients `Aₙ`, `Bₙ` of `normSinc (1 + ε)` and their sharp factorial bounds.
* `hasSum_normSinc_one_add`, `normSinc_one_add_eq_tsum`, `hasSum_normSinc_one_sub`: power series
  expansion of `normSinc (1 + ε)` obtained via Fubini's theorem on the binomial expansion.
* `isiSqCoeff`, `isiSqCoeff_def`, `isiSqCoeff_zero`, `isiSqCoeff_one`,
  `hasSum_normSinc_sq_evenPart`, `normSinc_sq_evenPart_eq_tsum`, `abs_isiSqCoeff_le`,
  `summable_isiSqCoeff_moment`: even-part Taylor series of `(normSinc (1 + ε) ^ 2 +
  normSinc (1 - ε) ^ 2) / 2` and absolute summability of its Gaussian moment series.
* `integral_normSinc_one_add_sq_gaussianReal`, `hasLaw_integral_normSinc_one_add_sq`,
  `integral_rcWaveform_alpha_zero_one_add_sq_gaussianReal`,
  `integral_normSinc_neg_one_add_sq_eq`, `integral_rcWaveform_alpha_zero_neg_one_add_sq_eq`:
  repaired Gaussian second-moment series for `q = 1` and reflection symmetry `q = -1` vs `q = 1`
  under standard Lean axioms.
* `isiEvenCoeff_zero_sq_ne_one`, `prop2_literal_parenthesized_false`,
  `prop2_literal_unparenthesized_at_zero_eq`, `prop2_literal_unparenthesized_at_zero_ne`,
  `prop2_literal_unparenthesized_false`, `rcWaveform_alpha_zero_prop2_literal_false`:
  compiled counterexamples to the published literal expressions for every `σEps : ℝ`.

## Source correspondence

* `arXiv:2405.20877v2` Section III-B Proposition 2 (`\label{lemma:lemma2}`, Eqs. (28)–(29),
  `\label{eq:alpha0}` and `\label{eq:coefficientsInitial}`), and Appendix B (`\label{app:lemma2}`,
  Eqs. (55)–(58)).

## Formalization Notes

In `arXiv:2405.20877v2`, Proposition 2 (`\label{lemma:lemma2}`, Eq. (28)) and
Appendix B assert `B₀^2 = 1` and write a leading `1 +` term alongside an
unparenthesized summand `Aₙ A_{2m-n} + Bₙ B_{2m-n} σ_ε^{2m} (2m-1)!!`. In fact `B₀ = sinc(1) = 0`,
so the constant `m = 0` term vanishes and the repaired series starts at `m = 1` with no leading
`1 +` and with `(Aₙ A_{2m-n} + Bₙ B_{2m-n})` grouped before multiplying `σ_ε^{2m} (2m-1)!!`.
-/

open Approximation MeasureTheory ProbabilityTheory
open scoped Nat NNReal Real MeasureTheory ProbabilityTheory

public section

noncomputable section

namespace Papers.arxiv_2405_20877

/-! ### Shifted Sinc Taylor Coefficients -/

/-- Odd-indexed series coefficient `Aₙ` in the expansion of `normSinc (1 + ε)` around `ε = 0`. -/
def isiOddCoeff (n : ℕ) : ℝ :=
  if Odd n then
    ∑' l : ℕ,
      (if (n + 1) / 2 ≤ l then
        (-1 : ℝ) ^ l * Real.pi ^ (2 * l) / ((2 * l + 1)! : ℝ) * (Nat.choose (2 * l) n : ℝ)
      else 0)
  else 0

/-- Unfolding identity for `isiOddCoeff`. -/
theorem isiOddCoeff_def (n : ℕ) :
    isiOddCoeff n =
      if Odd n then
        ∑' l : ℕ,
          (if (n + 1) / 2 ≤ l then
            (-1 : ℝ) ^ l * Real.pi ^ (2 * l) / ((2 * l + 1)! : ℝ) *
              (Nat.choose (2 * l) n : ℝ)
          else 0)
      else 0 := by
  rfl

/-- Even-indexed series coefficient `Bₙ` in the expansion of `normSinc (1 + ε)` around `ε = 0`. -/
def isiEvenCoeff (n : ℕ) : ℝ :=
  if Even n then
    ∑' l : ℕ,
      (if n / 2 ≤ l then
        (-1 : ℝ) ^ l * Real.pi ^ (2 * l) / ((2 * l + 1)! : ℝ) * (Nat.choose (2 * l) n : ℝ)
      else 0)
  else 0

/-- Unfolding identity for `isiEvenCoeff`. -/
theorem isiEvenCoeff_def (n : ℕ) :
    isiEvenCoeff n =
      if Even n then
        ∑' l : ℕ,
          (if n / 2 ≤ l then
            (-1 : ℝ) ^ l * Real.pi ^ (2 * l) / ((2 * l + 1)! : ℝ) *
              (Nat.choose (2 * l) n : ℝ)
          else 0)
      else 0 := by
  rfl

section CoeffHelpers

private def isiCoeffTerm (n l : ℕ) : ℝ :=
  (-1 : ℝ) ^ l * Real.pi ^ (2 * l) / ((2 * l + 1)! : ℝ) * (Nat.choose (2 * l) n : ℝ)

private lemma isiCoeffTerm_eq_zero_of_lt {n l : ℕ} (h : 2 * l < n) : isiCoeffTerm n l = 0 := by
  simp [isiCoeffTerm, Nat.choose_eq_zero_of_lt h]

private lemma norm_isiCoeffTerm_le {n l : ℕ} (hnl : n ≤ 2 * l) :
    ‖isiCoeffTerm n l‖ ≤
      (Real.pi ^ n / (n ! : ℝ)) * (Real.pi ^ (2 * l - n) / ((2 * l - n)! : ℝ)) := by
  rw [Real.norm_eq_abs, isiCoeffTerm, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_pos (pow_pos Real.pi_pos _), Nat.abs_cast, Nat.abs_cast]
  have hfac_le : ((2 * l)! : ℝ) ≤ ((2 * l + 1)! : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (by omega))
  have hfac_pos : (0 : ℝ) < ((2 * l)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hdiv :
      Real.pi ^ (2 * l) / ((2 * l + 1)! : ℝ) * (Nat.choose (2 * l) n : ℝ) ≤
        Real.pi ^ (2 * l) / ((2 * l)! : ℝ) * (Nat.choose (2 * l) n : ℝ) :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (pow_nonneg Real.pi_pos.le _) hfac_pos hfac_le)
      (Nat.cast_nonneg _)
  refine hdiv.trans_eq ?_
  have hchoose_pos : (0 : ℝ) < (Nat.choose (2 * l) n : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hnl)
  have hreal : ((2 * l)! : ℝ) =
      (Nat.choose (2 * l) n : ℝ) * (n ! : ℝ) * ((2 * l - n)! : ℝ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hnl).symm
  have hpi : Real.pi ^ (2 * l) = Real.pi ^ n * Real.pi ^ (2 * l - n) := by
    rw [← pow_add, Nat.add_sub_cancel' hnl]
  have hn_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hsub_pos : (0 : ℝ) < ((2 * l - n)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [hreal, hpi]
  field_simp

private lemma summable_norm_isiCoeffTerm (n : ℕ) :
    Summable (fun l : ℕ ↦ ‖isiCoeffTerm n l‖) := by
  let s : ℕ := (n + 1) / 2
  let idx : ℕ → ℕ := fun j ↦ 2 * (j + s) - n
  have hidx_inj : Function.Injective idx := fun j₁ j₂ hj ↦ by dsimp [idx] at hj; omega
  have h_maj : Summable (fun j : ℕ ↦
      (Real.pi ^ n / (n ! : ℝ)) * (Real.pi ^ (idx j) / ((idx j)! : ℝ))) := by
    simpa [smul_eq_mul] using
      ((Real.summable_pow_div_factorial Real.pi).comp_injective hidx_inj).const_smul
        (Real.pi ^ n / (n ! : ℝ))
  have h_shift : Summable (fun j : ℕ ↦ ‖isiCoeffTerm n (j + s)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun j ↦ norm_isiCoeffTerm_le (by dsimp [s]; omega)) h_maj
  exact (summable_nat_add_iff s).mp h_shift

end CoeffHelpers

/-- Vanishing of `isiOddCoeff n` for even indices `n`. -/
theorem isiOddCoeff_even {n : ℕ} (hn : Even n) : isiOddCoeff n = 0 := by
  rw [isiOddCoeff_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_odd_iff_even.mpr hn)

/-- Vanishing of `isiOddCoeff` at index `0`. -/
@[simp]
theorem isiOddCoeff_zero : isiOddCoeff 0 = 0 :=
  isiOddCoeff_even (by decide)

/-- Unconstrained series form of `isiOddCoeff n` when `n` is odd. -/
theorem isiOddCoeff_odd {n : ℕ} (hn : Odd n) :
    isiOddCoeff n =
      ∑' l : ℕ, (-1 : ℝ) ^ l * Real.pi ^ (2 * l) / ((2 * l + 1)! : ℝ) *
        (Nat.choose (2 * l) n : ℝ) := by
  rw [isiOddCoeff_def, ite_eq_left_iff.mpr fun h ↦ absurd hn h]
  refine tsum_congr fun l ↦ ite_eq_left_iff.mpr fun hl ↦ ?_
  obtain ⟨k, rfl⟩ := hn
  exact (isiCoeffTerm_eq_zero_of_lt (by omega)).symm

/-- Vanishing of `isiEvenCoeff n` for odd indices `n`. -/
theorem isiEvenCoeff_odd {n : ℕ} (hn : Odd n) : isiEvenCoeff n = 0 := by
  rw [isiEvenCoeff_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hn)

/-- Vanishing of `isiEvenCoeff` at index `1`. -/
@[simp]
theorem isiEvenCoeff_one : isiEvenCoeff 1 = 0 :=
  isiEvenCoeff_odd odd_one

/-- Unconstrained series form of `isiEvenCoeff n` when `n` is even. -/
theorem isiEvenCoeff_even {n : ℕ} (hn : Even n) :
    isiEvenCoeff n =
      ∑' l : ℕ, (-1 : ℝ) ^ l * Real.pi ^ (2 * l) / ((2 * l + 1)! : ℝ) *
        (Nat.choose (2 * l) n : ℝ) := by
  rw [isiEvenCoeff_def, ite_eq_left_iff.mpr fun h ↦ absurd hn h]
  refine tsum_congr fun l ↦ ite_eq_left_iff.mpr fun hl ↦ ?_
  obtain ⟨k, rfl⟩ := hn
  exact (isiCoeffTerm_eq_zero_of_lt (by omega)).symm

/-- Combined odd/even shifted-sinc Taylor coefficient formula for every `n : ℕ`. -/
theorem isiOddCoeff_add_isiEvenCoeff_eq (n : ℕ) :
    isiOddCoeff n + isiEvenCoeff n =
      ∑' l : ℕ, (-1 : ℝ) ^ l * Real.pi ^ (2 * l) / ((2 * l + 1)! : ℝ) *
        (Nat.choose (2 * l) n : ℝ) := by
  rcases Nat.even_or_odd n with hn | hn
  · rw [isiOddCoeff_even hn, zero_add, isiEvenCoeff_even hn]
  · rw [isiEvenCoeff_odd hn, add_zero, isiOddCoeff_odd hn]

/-- Summability of the shifted-sinc coefficient series for every `n : ℕ`. -/
theorem summable_isiCoeffTerm (n : ℕ) :
    Summable (fun l : ℕ ↦
      (-1 : ℝ) ^ l * Real.pi ^ (2 * l) / ((2 * l + 1)! : ℝ) * (Nat.choose (2 * l) n : ℝ)) :=
  (summable_norm_isiCoeffTerm n).of_norm

/-- Sharp factorial upper bound `|isiOddCoeff n + isiEvenCoeff n| ≤ exp π * π ^ n / n !`. -/
theorem abs_isiOddCoeff_add_isiEvenCoeff_le (n : ℕ) :
    |isiOddCoeff n + isiEvenCoeff n| ≤ Real.exp Real.pi * Real.pi ^ n / (n ! : ℝ) := by
  let s : ℕ := (n + 1) / 2
  let idx : ℕ → ℕ := fun j ↦ 2 * (j + s) - n
  have hidx_inj : Function.Injective idx := fun j₁ j₂ hj ↦ by dsimp [idx] at hj; omega
  have h_sum : Summable (isiCoeffTerm n) := summable_isiCoeffTerm n
  have h_shift_eq : ∑' l : ℕ, isiCoeffTerm n l = ∑' j : ℕ, isiCoeffTerm n (j + s) := by
    have hsplit := h_sum.sum_add_tsum_nat_add s
    have hzero : ∑ l ∈ Finset.range s, isiCoeffTerm n l = 0 :=
      Finset.sum_eq_zero fun l hl ↦
        isiCoeffTerm_eq_zero_of_lt (by have := Finset.mem_range.mp hl; dsimp [s] at this; omega)
    rw [hzero, zero_add] at hsplit
    exact hsplit.symm
  have h_norm_shift : Summable (fun j : ℕ ↦ ‖isiCoeffTerm n (j + s)‖) :=
    (summable_nat_add_iff s).mpr (summable_norm_isiCoeffTerm n)
  have h_inj_sum : Summable (fun j : ℕ ↦ Real.pi ^ (idx j) / ((idx j)! : ℝ)) :=
    (Real.summable_pow_div_factorial Real.pi).comp_injective hidx_inj
  have h_exp : ∑' k : ℕ, Real.pi ^ k / (k ! : ℝ) = Real.exp Real.pi := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [isiOddCoeff_add_isiEvenCoeff_eq n]
  change |∑' l : ℕ, isiCoeffTerm n l| ≤ Real.exp Real.pi * Real.pi ^ n / (n ! : ℝ)
  rw [h_shift_eq, ← Real.norm_eq_abs]
  calc
    ‖∑' j : ℕ, isiCoeffTerm n (j + s)‖
        ≤ ∑' j : ℕ, ‖isiCoeffTerm n (j + s)‖ := norm_tsum_le_tsum_norm h_norm_shift
    _ ≤ ∑' j : ℕ, (Real.pi ^ n / (n ! : ℝ)) * (Real.pi ^ (idx j) / ((idx j)! : ℝ)) :=
        h_norm_shift.tsum_le_tsum (fun j ↦ norm_isiCoeffTerm_le (by dsimp [s]; omega))
          (h_inj_sum.mul_left _)
    _ = (Real.pi ^ n / (n ! : ℝ)) * ∑' j : ℕ, (Real.pi ^ (idx j) / ((idx j)! : ℝ)) :=
        tsum_mul_left
    _ ≤ (Real.pi ^ n / (n ! : ℝ)) * ∑' k : ℕ, (Real.pi ^ k / (k ! : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact h_inj_sum.tsum_le_tsum_of_inj idx hidx_inj (fun _ _ ↦ by positivity)
          (fun _ ↦ le_rfl) (Real.summable_pow_div_factorial Real.pi)
    _ = Real.exp Real.pi * Real.pi ^ n / (n ! : ℝ) := by rw [h_exp]; ring

/-- Sharp factorial upper bound for `|isiOddCoeff n|`. -/
theorem abs_isiOddCoeff_le (n : ℕ) :
    |isiOddCoeff n| ≤ Real.exp Real.pi * Real.pi ^ n / (n ! : ℝ) := by
  rcases Nat.even_or_odd n with hn | hn
  · rw [isiOddCoeff_even hn, abs_zero]
    positivity
  · rw [← add_zero (isiOddCoeff n), ← isiEvenCoeff_odd hn]
    exact abs_isiOddCoeff_add_isiEvenCoeff_le n

/-- Sharp factorial upper bound for `|isiEvenCoeff n|`. -/
theorem abs_isiEvenCoeff_le (n : ℕ) :
    |isiEvenCoeff n| ≤ Real.exp Real.pi * Real.pi ^ n / (n ! : ℝ) := by
  rcases Nat.even_or_odd n with hn | hn
  · rw [← zero_add (isiEvenCoeff n), ← isiOddCoeff_even hn]
    exact abs_isiOddCoeff_add_isiEvenCoeff_le n
  · rw [isiEvenCoeff_odd hn, abs_zero]
    positivity

/-! ### Shifted Sinc Power Series and Exact Base Coefficients -/

/-- Power series expansion of `normSinc (1 + ε)` in powers of `ε`. -/
theorem hasSum_normSinc_one_add (ε : ℝ) :
    HasSum (fun n : ℕ ↦ (isiOddCoeff n + isiEvenCoeff n) * ε ^ n) (normSinc (1 + ε)) := by
  let G : ℕ → ℕ → ℝ := fun l n ↦ isiCoeffTerm n l * ε ^ n
  have hrow_norm_sum : ∀ l : ℕ, Summable (fun n : ℕ ↦ ‖G l n‖) := by
    intro l
    refine summable_of_ne_finset_zero (s := Finset.range (2 * l + 1)) fun n hn ↦ ?_
    have hlt : 2 * l < n := by rw [Finset.mem_range, not_lt] at hn; exact hn
    simp [G, isiCoeffTerm_eq_zero_of_lt hlt]
  have hrow_norm_tsum : ∀ l : ℕ,
      ∑' n : ℕ, ‖G l n‖ = (Real.pi * (1 + |ε|)) ^ (2 * l) / ((2 * l + 1)! : ℝ) := by
    intro l
    rw [tsum_eq_sum (s := Finset.range (2 * l + 1)) fun n hn ↦ ?_]
    · have hterm : ∀ n : ℕ, ‖G l n‖ = (Real.pi ^ (2 * l) / ((2 * l + 1)! : ℝ)) *
          (|ε| ^ n * (1 : ℝ) ^ (2 * l - n) * (Nat.choose (2 * l) n : ℝ)) := fun n ↦ by
        dsimp only [G, isiCoeffTerm]
        rw [norm_mul, Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
          one_pow, one_mul, abs_of_nonneg (pow_nonneg Real.pi_pos.le _),
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _),
          Real.norm_eq_abs, abs_pow, one_pow, mul_one]
        ring
      simp_rw [hterm]
      rw [← Finset.mul_sum, ← add_pow |ε| 1 (2 * l), add_comm |ε| 1, mul_pow]
      ring
    · have hlt : 2 * l < n := by rw [Finset.mem_range, not_lt] at hn; exact hn
      simp [G, isiCoeffTerm_eq_zero_of_lt hlt]
  have hcol_norm_sum : Summable (fun l : ℕ ↦ ∑' n : ℕ, ‖G l n‖) := by
    simp_rw [hrow_norm_tsum]
    have hmaj : Summable (fun l : ℕ ↦ (Real.pi * (1 + |ε|)) ^ (2 * l) / ((2 * l)! : ℝ)) :=
      (Real.summable_pow_div_factorial (Real.pi * (1 + |ε|))).comp_injective
        (mul_right_injective₀ two_ne_zero)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun l ↦ ?_) hmaj
    have hfac : ((2 * l)! : ℝ) ≤ ((2 * l + 1)! : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (by omega))
    exact div_le_div_of_nonneg_left (by positivity)
      (Nat.cast_pos.mpr (Nat.factorial_pos _)) hfac
  have hprod_norm : Summable (fun p : ℕ × ℕ ↦ ‖Function.uncurry G p‖) :=
    (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨hrow_norm_sum, hcol_norm_sum⟩
  have hG : Summable (Function.uncurry G) := hprod_norm.of_norm
  have hrow_eq : ∀ l : ℕ, ∑' n : ℕ, G l n =
      (-1 : ℝ) ^ l * (Real.pi * (1 + ε)) ^ (2 * l) / ((2 * l + 1)! : ℝ) := by
    intro l
    rw [tsum_eq_sum (s := Finset.range (2 * l + 1)) fun n hn ↦ ?_]
    · have hterm : ∀ n : ℕ,
          G l n = ((-1 : ℝ) ^ l * Real.pi ^ (2 * l) / ((2 * l + 1)! : ℝ)) *
            (ε ^ n * (1 : ℝ) ^ (2 * l - n) * (Nat.choose (2 * l) n : ℝ)) := fun n ↦ by
        dsimp only [G, isiCoeffTerm]; rw [one_pow, mul_one]; ring
      simp_rw [hterm]
      rw [← Finset.mul_sum, ← add_pow ε 1 (2 * l), add_comm ε 1, mul_pow]
      ring
    · have hlt : 2 * l < n := by rw [Finset.mem_range, not_lt] at hn; exact hn
      simp [G, isiCoeffTerm_eq_zero_of_lt hlt]
  have hcol_eq : ∀ n : ℕ, ∑' l : ℕ, G l n = (isiOddCoeff n + isiEvenCoeff n) * ε ^ n := fun n ↦ by
    dsimp only [G]; rw [tsum_mul_right, isiOddCoeff_add_isiEvenCoeff_eq n]; rfl
  have hcomm : ∑' n : ℕ, ∑' l : ℕ, G l n = normSinc (1 + ε) := by
    rw [hG.tsum_comm]; simp_rw [hrow_eq]; exact (hasSum_normSinc (1 + ε)).tsum_eq
  have hsum : HasSum (fun n : ℕ ↦ ∑' l : ℕ, G l n) (normSinc (1 + ε)) := by
    rw [← hcomm]; exact hG.prod_symm.prod.hasSum
  exact hsum.congr_fun fun n ↦ (hcol_eq n).symm

/-- Infinite series identity for `normSinc (1 + ε)`. -/
theorem normSinc_one_add_eq_tsum (ε : ℝ) :
    normSinc (1 + ε) = ∑' n : ℕ, (isiOddCoeff n + isiEvenCoeff n) * ε ^ n :=
  (hasSum_normSinc_one_add ε).tsum_eq.symm

/-- Power series expansion of `normSinc (1 - ε)` in powers of `ε`. -/
theorem hasSum_normSinc_one_sub (ε : ℝ) :
    HasSum (fun n : ℕ ↦ (isiOddCoeff n + isiEvenCoeff n) * (-ε) ^ n) (normSinc (1 - ε)) := by
  simpa [sub_eq_add_neg] using hasSum_normSinc_one_add (-ε)

/-- Exact evaluation `isiEvenCoeff 0 = 0` (`B₀ = sinc(1) = 0`). -/
@[simp]
theorem isiEvenCoeff_zero : isiEvenCoeff 0 = 0 := by
  have h0 := hasSum_normSinc_one_add 0
  have hterm : (fun n : ℕ ↦ (isiOddCoeff n + isiEvenCoeff n) * (0 : ℝ) ^ n) =
      fun n : ℕ ↦ if n = 0 then isiOddCoeff 0 + isiEvenCoeff 0 else 0 := by
    ext n; cases n <;> simp
  rw [hterm] at h0
  have h_eq := h0.unique (hasSum_ite_eq 0 (isiOddCoeff 0 + isiEvenCoeff 0))
  rw [isiOddCoeff_zero, zero_add, add_zero] at h_eq
  exact h_eq.symm.trans (by simpa using normSinc_intCast 1)

/-- Refutation of the claim `B₀ ^ 2 = 1`: in fact `isiEvenCoeff 0 ^ 2 ≠ 1`. -/
theorem isiEvenCoeff_zero_sq_ne_one : isiEvenCoeff 0 ^ 2 ≠ 1 := by
  rw [isiEvenCoeff_zero]
  norm_num

/-- Exact evaluation `isiOddCoeff 1 = -1` (`A₁ = cos π - sinc(1) = -1`). -/
@[simp]
theorem isiOddCoeff_one : isiOddCoeff 1 = -1 := by
  rw [isiOddCoeff_odd odd_one]
  have hcos : HasSum (fun l : ℕ ↦ (-1 : ℝ) ^ l * Real.pi ^ (2 * l) / ((2 * l)! : ℝ))
      (Real.cos Real.pi) := Real.hasSum_cos Real.pi
  have hsinc : HasSum (fun l : ℕ ↦ (-1 : ℝ) ^ l * Real.pi ^ (2 * l) / ((2 * l + 1)! : ℝ))
      (normSinc 1) := by simpa [mul_one] using hasSum_normSinc 1
  have hdiff := hcos.sub hsinc
  have hval : Real.cos Real.pi - normSinc 1 = -1 := by
    have h1 : normSinc 1 = 0 := by simpa using normSinc_intCast 1
    rw [Real.cos_pi, h1, sub_zero]
  rw [hval] at hdiff
  refine (tsum_congr fun l ↦ ?_).trans hdiff.tsum_eq
  rw [Nat.choose_one_right, Nat.cast_mul, Nat.cast_ofNat]
  have hfac : ((2 * l + 1)! : ℝ) = ((2 * l : ℝ) + 1) * ((2 * l)! : ℝ) := by
    exact_mod_cast Nat.factorial_succ (2 * l)
  have hpos1 : (0 : ℝ) < (2 * l : ℝ) + 1 := by positivity
  have hpos2 : (0 : ℝ) < ((2 * l)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [hfac]
  field_simp
  ring

/-! ### Squared Shifted Sinc Power Series -/

/-- Even-indexed Cauchy-product coefficient `∑ n ≤ 2m, (Aₙ A_{2m-n} + Bₙ B_{2m-n})` for the
mean-squared shifted sinc series. -/
def isiSqCoeff (m : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (2 * m + 1),
    (isiOddCoeff n * isiOddCoeff (2 * m - n) + isiEvenCoeff n * isiEvenCoeff (2 * m - n))

/-- Unfolding identity for `isiSqCoeff`. -/
theorem isiSqCoeff_def (m : ℕ) :
    isiSqCoeff m =
      ∑ n ∈ Finset.range (2 * m + 1), (isiOddCoeff n * isiOddCoeff (2 * m - n) +
        isiEvenCoeff n * isiEvenCoeff (2 * m - n)) := by
  rfl

/-- Zeroth squared coefficient `isiSqCoeff 0 = 0` (since `A₀ = 0` and `B₀ = 0`). -/
@[simp]
theorem isiSqCoeff_zero : isiSqCoeff 0 = 0 := by
  rw [isiSqCoeff_def]
  simp

/-- First squared coefficient `isiSqCoeff 1 = 1`. -/
@[simp]
theorem isiSqCoeff_one : isiSqCoeff 1 = 1 := by
  rw [isiSqCoeff_def]
  have h2 : isiOddCoeff 2 = 0 := isiOddCoeff_even (by decide)
  simp [Finset.sum_range_succ, h2]

section SqHelpers

private lemma summable_norm_shiftedSincTerm (ε : ℝ) :
    Summable (fun n : ℕ ↦ ‖(isiOddCoeff n + isiEvenCoeff n) * ε ^ n‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((Real.summable_pow_div_factorial (Real.pi * |ε|)).const_smul (Real.exp Real.pi))
  rw [Real.norm_eq_abs, abs_mul, abs_pow, smul_eq_mul, mul_pow]
  calc
    |isiOddCoeff n + isiEvenCoeff n| * |ε| ^ n
        ≤ (Real.exp Real.pi * Real.pi ^ n / (n ! : ℝ)) * |ε| ^ n :=
          mul_le_mul_of_nonneg_right (abs_isiOddCoeff_add_isiEvenCoeff_le n) (by positivity)
    _ = Real.exp Real.pi * (Real.pi ^ n * |ε| ^ n / (n ! : ℝ)) := by ring

private lemma isiSqCoeff_eq_sum_combined (m : ℕ) :
    isiSqCoeff m =
      ∑ n ∈ Finset.range (2 * m + 1),
        (isiOddCoeff n + isiEvenCoeff n) *
          (isiOddCoeff (2 * m - n) + isiEvenCoeff (2 * m - n)) := by
  rw [isiSqCoeff_def]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnm : n ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rcases Nat.even_or_odd n with hev | hodd
  · obtain ⟨k, rfl⟩ := hev
    rw [isiOddCoeff_even ⟨k, rfl⟩, isiOddCoeff_even ⟨m - k, by omega⟩, zero_mul, zero_add,
      zero_add, zero_add]
  · obtain ⟨k, rfl⟩ := hodd
    have hodd2 : Odd (2 * m - (2 * k + 1)) := by
      cases m with
      | zero => omega
      | succ j => exact ⟨j - k, by omega⟩
    rw [isiEvenCoeff_odd ⟨k, rfl⟩, isiEvenCoeff_odd hodd2, zero_mul, add_zero, add_zero, add_zero]

end SqHelpers

/-- Even-part Cauchy-product power series for `(normSinc (1 + ε) ^ 2 + normSinc (1 - ε) ^ 2) / 2`.
-/
theorem hasSum_normSinc_sq_evenPart (ε : ℝ) :
    HasSum (fun m : ℕ ↦ isiSqCoeff m * ε ^ (2 * m))
      ((normSinc (1 + ε) ^ 2 + normSinc (1 - ε) ^ 2) / 2) := by
  let a : ℕ → ℝ := fun n ↦ isiOddCoeff n + isiEvenCoeff n
  let c : ℕ → ℝ := fun k ↦ ∑ n ∈ Finset.range (k + 1), a n * a (k - n)
  have hpos_sum : Summable (fun n : ℕ ↦ ‖a n * ε ^ n‖) := summable_norm_shiftedSincTerm ε
  have hneg_sum : Summable (fun n : ℕ ↦ ‖a n * (-ε) ^ n‖) := summable_norm_shiftedSincTerm (-ε)
  have hpow_sum : ∀ r : ℝ,
      HasSum (fun n : ℕ ↦ a n * r ^ n) (normSinc (1 + r)) →
      Summable (fun n : ℕ ↦ ‖a n * r ^ n‖) →
      HasSum (fun k : ℕ ↦ c k * r ^ k) (normSinc (1 + r) ^ 2) := by
    intro r hr hrs
    have hmul := hasSum_sum_range_mul_of_summable_norm hrs hrs
    rw [hr.tsum_eq, ← sq] at hmul
    refine hmul.congr_fun fun k ↦ ?_
    dsimp only [c]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hpow : r ^ n * r ^ (k - n) = r ^ k := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]
    rw [← hpow]
    ring
  have hpos := hpow_sum ε (hasSum_normSinc_one_add ε) hpos_sum
  have hneg : HasSum (fun k : ℕ ↦ c k * (-ε) ^ k) (normSinc (1 - ε) ^ 2) := by
    simpa [sub_eq_add_neg] using hpow_sum (-ε) (hasSum_normSinc_one_add (-ε)) hneg_sum
  have havg : HasSum (fun k : ℕ ↦ (c k * ε ^ k + c k * (-ε) ^ k) / 2)
      ((normSinc (1 + ε) ^ 2 + normSinc (1 - ε) ^ 2) / 2) := (hpos.add hneg).div_const 2
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := mul_right_injective₀ two_ne_zero
  let avg : ℕ → ℝ := fun k ↦ (c k * ε ^ k + c k * (-ε) ^ k) / 2
  have hiff :
      HasSum (avg ∘ fun m : ℕ ↦ 2 * m) ((normSinc (1 + ε) ^ 2 + normSinc (1 - ε) ^ 2) / 2) ↔
        HasSum avg ((normSinc (1 + ε) ^ 2 + normSinc (1 - ε) ^ 2) / 2) := by
    refine hinj.hasSum_iff fun k hk ↦ ?_
    have hodd : Odd k := Nat.not_even_iff_odd.mp fun hev ↦ by
      obtain ⟨m, rfl⟩ := hev; exact hk ⟨m, two_mul m⟩
    dsimp only [avg]
    rw [hodd.neg_pow]
    ring
  refine (hiff.mpr havg).congr_fun fun m ↦ ?_
  dsimp only [Function.comp_def, avg, c]
  rw [(even_two_mul m).neg_pow ε, ← isiSqCoeff_eq_sum_combined m]
  ring

/-- Infinite series identity for `(normSinc (1 + ε) ^ 2 + normSinc (1 - ε) ^ 2) / 2`. -/
theorem normSinc_sq_evenPart_eq_tsum (ε : ℝ) :
    (normSinc (1 + ε) ^ 2 + normSinc (1 - ε) ^ 2) / 2 =
      ∑' m : ℕ, isiSqCoeff m * ε ^ (2 * m) :=
  (hasSum_normSinc_sq_evenPart ε).tsum_eq.symm

/-- Sharp factorial bound `|isiSqCoeff m| ≤ exp (2 * π) * (2 * π) ^ (2 * m) / (2 * m)!`. -/
theorem abs_isiSqCoeff_le (m : ℕ) :
    |isiSqCoeff m| ≤ Real.exp (2 * Real.pi) * (2 * Real.pi) ^ (2 * m) / ((2 * m)! : ℝ) := by
  rw [isiSqCoeff_eq_sum_combined m]
  have hterm : ∀ n ∈ Finset.range (2 * m + 1),
      |(isiOddCoeff n + isiEvenCoeff n) *
        (isiOddCoeff (2 * m - n) + isiEvenCoeff (2 * m - n))| ≤
        Real.exp (2 * Real.pi) * Real.pi ^ (2 * m) / ((2 * m)! : ℝ) *
          (Nat.choose (2 * m) n : ℝ) := by
    intro n hn
    have hnm : n ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [abs_mul]
    have hmul := mul_le_mul (abs_isiOddCoeff_add_isiEvenCoeff_le n)
      (abs_isiOddCoeff_add_isiEvenCoeff_le (2 * m - n)) (abs_nonneg _) (by positivity)
    refine hmul.trans_eq ?_
    have hreal : ((2 * m)! : ℝ) =
        (Nat.choose (2 * m) n : ℝ) * (n ! : ℝ) * ((2 * m - n)! : ℝ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hnm).symm
    have hpi : Real.pi ^ (2 * m) = Real.pi ^ n * Real.pi ^ (2 * m - n) := by
      rw [← pow_add, Nat.add_sub_cancel' hnm]
    have hexp : Real.exp (2 * Real.pi) = Real.exp Real.pi * Real.exp Real.pi := by
      rw [two_mul, Real.exp_add]
    have hpos1 : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hpos2 : (0 : ℝ) < ((2 * m - n)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hpos3 : (0 : ℝ) < (Nat.choose (2 * m) n : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hnm)
    rw [hreal, hpi, hexp]
    field_simp
  calc
    |∑ n ∈ Finset.range (2 * m + 1), (isiOddCoeff n + isiEvenCoeff n) *
        (isiOddCoeff (2 * m - n) + isiEvenCoeff (2 * m - n))|
        ≤ ∑ n ∈ Finset.range (2 * m + 1), |(isiOddCoeff n + isiEvenCoeff n) *
            (isiOddCoeff (2 * m - n) + isiEvenCoeff (2 * m - n))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.range (2 * m + 1), Real.exp (2 * Real.pi) * Real.pi ^ (2 * m) /
          ((2 * m)! : ℝ) * (Nat.choose (2 * m) n : ℝ) := Finset.sum_le_sum hterm
    _ = Real.exp (2 * Real.pi) * Real.pi ^ (2 * m) / ((2 * m)! : ℝ) *
          ∑ n ∈ Finset.range (2 * m + 1), (Nat.choose (2 * m) n : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ = Real.exp (2 * Real.pi) * Real.pi ^ (2 * m) / ((2 * m)! : ℝ) * ((2 : ℝ) ^ (2 * m)) := by
        have hchoose : ∑ n ∈ Finset.range (2 * m + 1), (Nat.choose (2 * m) n : ℝ) =
            (2 : ℝ) ^ (2 * m) := by exact_mod_cast Nat.sum_range_choose (2 * m)
        rw [hchoose]
    _ = Real.exp (2 * Real.pi) * (2 * Real.pi) ^ (2 * m) / ((2 * m)! : ℝ) := by
        rw [mul_pow]; ring

section MomentHelpers

private lemma two_pow_mul_factorial_mul_doubleFactorial (m : ℕ) :
    2 ^ m * m ! * (2 * m - 1)‼ = (2 * m)! := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hdf : (2 * (k + 1) - 1)‼ = (2 * k + 1) * (2 * k - 1)‼ := by
      cases k with
      | zero => simp
      | succ j =>
        have heq : 2 * (j + 1 + 1) - 1 = (2 * j + 1) + 2 := by omega
        have heq2 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
        rw [heq, heq2, Nat.doubleFactorial_add_two]
        ring
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hdf, h2, Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k),
      pow_succ, Nat.factorial_succ k]
    calc
      2 ^ k * 2 * ((k + 1) * k !) * ((2 * k + 1) * (2 * k - 1)‼)
          = (2 * k + 2) * (2 * k + 1) * (2 ^ k * k ! * (2 * k - 1)‼) := by ring
      _ = (2 * k + 2) * (2 * k + 1) * (2 * k)! := by rw [ih]
      _ = (2 * k + 1 + 1) * ((2 * k + 1) * (2 * k)!) := by ring

private lemma doubleFactorial_div_two_mul_factorial (m : ℕ) :
    ((2 * m - 1 : ℕ)‼ : ℝ) / ((2 * m)! : ℝ) = 1 / ((2 : ℝ) ^ m * (m ! : ℝ)) := by
  have hnat : ((2 ^ m * m ! * (2 * m - 1)‼ : ℕ) : ℝ) = ((2 * m)! : ℝ) := by
    exact_mod_cast two_pow_mul_factorial_mul_doubleFactorial m
  push_cast at hnat
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ m * (m ! : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < ((2 * m)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [div_eq_div_iff hpos2.ne' hpos1.ne', one_mul, mul_comm ((2 * m - 1 : ℕ)‼ : ℝ)]
  exact hnat

private lemma integrable_pow_gaussianReal (v : ℝ≥0) (k : ℕ) :
    Integrable (fun ε : ℝ ↦ ε ^ k) (gaussianReal 0 v) := by
  have hmem := memLp_id_gaussianReal' (μ := 0) (v := v) k (by simp)
  have hnorm : Integrable (fun ε : ℝ ↦ ‖ε‖ ^ k) (gaussianReal 0 v) := by
    simpa using hmem.integrable_norm_pow'
  refine hnorm.mono' (by fun_prop) (ae_of_all _ fun ε ↦ ?_)
  rw [norm_pow]

private lemma integral_pow_two_mul_gaussianReal (σEps : ℝ) (m : ℕ) :
    (∫ ε : ℝ, ε ^ (2 * m) ∂gaussianReal 0 ⟨σEps ^ 2, sq_nonneg σEps⟩) =
      σEps ^ (2 * m) * ((2 * m - 1 : ℕ)‼ : ℝ) := by
  let v : ℝ≥0 := ⟨σEps ^ 2, sq_nonneg σEps⟩
  have h := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v m
  have hv : (v : ℝ) = σEps ^ 2 := rfl
  simp only [sub_zero] at h
  change ∫ ε : ℝ, ε ^ (2 * m) ∂gaussianReal 0 v = σEps ^ (2 * m) * ((2 * m - 1 : ℕ)‼ : ℝ)
  rw [h, hv, ← pow_mul]

end MomentHelpers

/-- Absolute summability of the Gaussian moment series for `normSinc (1 + ε) ^ 2`. -/
theorem summable_isiSqCoeff_moment (σEps : ℝ) :
    Summable (fun m : ℕ ↦ ‖isiSqCoeff m * σEps ^ (2 * m) * ((2 * m - 1 : ℕ)‼ : ℝ)‖) := by
  set C := 2 * Real.pi ^ 2 * σEps ^ 2
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((Real.summable_pow_div_factorial C).const_smul (Real.exp (2 * Real.pi)))
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast, smul_eq_mul]
  have h1 := abs_isiSqCoeff_le m
  have h2 := doubleFactorial_div_two_mul_factorial m
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  calc
    |isiSqCoeff m| * |σEps| ^ (2 * m) * ((2 * m - 1 : ℕ)‼ : ℝ)
        ≤ (Real.exp (2 * Real.pi) * (2 * Real.pi) ^ (2 * m) / ((2 * m)! : ℝ)) *
            (|σEps| ^ (2 * m) * ((2 * m - 1 : ℕ)‼ : ℝ)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = Real.exp (2 * Real.pi) * (2 * Real.pi) ^ (2 * m) * (σEps ^ 2) ^ m *
          (((2 * m - 1 : ℕ)‼ : ℝ) / ((2 * m)! : ℝ)) := by
        rw [pow_mul |σEps| 2 m, sq_abs]
        ring
    _ = Real.exp (2 * Real.pi) * (2 * Real.pi) ^ (2 * m) * (σEps ^ 2) ^ m *
          (1 / ((2 : ℝ) ^ m * (m ! : ℝ))) := by rw [h2]
    _ = Real.exp (2 * Real.pi) * (C ^ m / (m ! : ℝ)) := by
        dsimp only [C]
        have hpow : (2 * Real.pi) ^ (2 * m) = (2 : ℝ) ^ m * (2 * Real.pi ^ 2) ^ m := by
          rw [pow_mul, mul_pow, show (2 : ℝ) ^ 2 * Real.pi ^ 2 = 2 * (2 * Real.pi ^ 2) by ring,
            mul_pow]
        have hC : C ^ m = (2 * Real.pi ^ 2) ^ m * (σEps ^ 2) ^ m := by
          dsimp only [C]
          rw [mul_pow]
        rw [hpow, hC]
        field_simp

/-! ### Gaussian Second Moment and Reflection Symmetry -/

/-- Repaired Gaussian second-moment formula for `normSinc (1 + ε) ^ 2` under `N(0, σEps ^ 2)`:
the series starts at `m + 1` with no leading `1 +` term. -/
theorem integral_normSinc_one_add_sq_gaussianReal (σEps : ℝ) :
    ∫ ε, normSinc (1 + ε) ^ 2 ∂(gaussianReal 0 ⟨σEps ^ 2, sq_nonneg σEps⟩) =
      ∑' m : ℕ, isiSqCoeff (m + 1) * σEps ^ (2 * (m + 1)) * ((2 * (m + 1) - 1 : ℕ)‼ : ℝ) := by
  let v : ℝ≥0 := ⟨σEps ^ 2, sq_nonneg σEps⟩
  have hcont_pos : Continuous (fun ε : ℝ ↦ normSinc (1 + ε) ^ 2) :=
    (continuous_normSinc.comp (continuous_const.add continuous_id)).pow 2
  have hcont_neg : Continuous (fun ε : ℝ ↦ normSinc (1 - ε) ^ 2) :=
    (continuous_normSinc.comp (continuous_const.sub continuous_id)).pow 2
  have hint_pos : Integrable (fun ε : ℝ ↦ normSinc (1 + ε) ^ 2) (gaussianReal 0 v) := by
    refine Integrable.of_bound hcont_pos.aestronglyMeasurable 1 (ae_of_all _ fun ε ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow, ← one_pow 2]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_normSinc_le_one _) 2
  have hint_neg : Integrable (fun ε : ℝ ↦ normSinc (1 - ε) ^ 2) (gaussianReal 0 v) := by
    refine Integrable.of_bound hcont_neg.aestronglyMeasurable 1 (ae_of_all _ fun ε ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow, ← one_pow 2]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_normSinc_le_one _) 2
  have hmap : (gaussianReal 0 v).map (fun ε : ℝ ↦ -ε) = gaussianReal 0 v := by
    simpa using (gaussianReal_map_neg (μ := 0) (v := v))
  have hsymm :
      ∫ ε, normSinc (1 - ε) ^ 2 ∂gaussianReal 0 v =
        ∫ ε, normSinc (1 + ε) ^ 2 ∂gaussianReal 0 v := by
    conv_rhs => rw [← hmap, integral_map (by fun_prop) hcont_pos.aestronglyMeasurable]
    simp [sub_eq_add_neg]
  have havg :
      ∫ ε, (normSinc (1 + ε) ^ 2 + normSinc (1 - ε) ^ 2) / 2 ∂gaussianReal 0 v =
        ∫ ε, normSinc (1 + ε) ^ 2 ∂gaussianReal 0 v := by
    rw [integral_div, integral_add hint_pos hint_neg, hsymm]
    ring
  change ∫ ε, normSinc (1 + ε) ^ 2 ∂gaussianReal 0 v = _
  rw [← havg]
  let H : ℕ → ℝ → ℝ := fun m ε ↦ isiSqCoeff m * ε ^ (2 * m)
  have hH_int : ∀ m : ℕ, Integrable (H m) (gaussianReal 0 v) :=
    fun m ↦ (integrable_pow_gaussianReal v (2 * m)).const_mul _
  have hH_mom : ∀ m : ℕ,
      ∫ ε, H m ε ∂gaussianReal 0 v =
        isiSqCoeff m * σEps ^ (2 * m) * ((2 * m - 1 : ℕ)‼ : ℝ) := by
    intro m
    dsimp only [H]
    rw [integral_const_mul, integral_pow_two_mul_gaussianReal σEps m, mul_assoc]
  have hH_sum : Summable (fun m : ℕ ↦ ∫ ε, ‖H m ε‖ ∂gaussianReal 0 v) := by
    refine (summable_isiSqCoeff_moment σEps).congr fun m ↦ ?_
    have hnorm : (fun ε : ℝ ↦ ‖H m ε‖) = fun ε : ℝ ↦ |isiSqCoeff m| * ε ^ (2 * m) := by
      ext ε
      dsimp only [H]
      have hev : 0 ≤ ε ^ (2 * m) := Even.pow_nonneg (even_two_mul m) ε
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hev]
    have habs : |σEps| ^ (2 * m) = σEps ^ (2 * m) := by
      rw [pow_mul, sq_abs, ← pow_mul]
    rw [hnorm, integral_const_mul, integral_pow_two_mul_gaussianReal σEps m,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast, habs, mul_assoc]
  have htsum_int :
      (∑' m : ℕ, ∫ ε, H m ε ∂gaussianReal 0 v) = ∫ ε, ∑' m : ℕ, H m ε ∂gaussianReal 0 v :=
    integral_tsum_of_summable_integral_norm hH_int hH_sum
  have hpt :
      (fun ε : ℝ ↦ ∑' m : ℕ, H m ε) =
        fun ε : ℝ ↦ (normSinc (1 + ε) ^ 2 + normSinc (1 - ε) ^ 2) / 2 := by
    ext ε
    exact (normSinc_sq_evenPart_eq_tsum ε).symm
  rw [hpt] at htsum_int
  rw [← htsum_int]
  simp_rw [hH_mom]
  have hsum_mom :
      Summable (fun m : ℕ ↦ isiSqCoeff m * σEps ^ (2 * m) * ((2 * m - 1 : ℕ)‼ : ℝ)) :=
    (summable_isiSqCoeff_moment σEps).of_norm
  rw [hsum_mom.tsum_eq_zero_add]
  simp

/-- Repaired Gaussian second-moment formula for `normSinc (1 + ε ω) ^ 2` under any random
variable `ε` distributed as `N(0, σEps ^ 2)`. -/
theorem hasLaw_integral_normSinc_one_add_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Ω → ℝ} {σEps : ℝ}
    (hLaw : HasLaw ε (gaussianReal 0 ⟨σEps ^ 2, sq_nonneg σEps⟩) P) :
    ∫ ω, normSinc (1 + ε ω) ^ 2 ∂P =
      ∑' m : ℕ, isiSqCoeff (m + 1) * σEps ^ (2 * (m + 1)) * ((2 * (m + 1) - 1 : ℕ)‼ : ℝ) := by
  have hcont : Continuous (fun x : ℝ ↦ normSinc (1 + x) ^ 2) :=
    (continuous_normSinc.comp (continuous_const.add continuous_id)).pow 2
  rw [← integral_map hLaw.aemeasurable hcont.aestronglyMeasurable, hLaw.map_eq,
    integral_normSinc_one_add_sq_gaussianReal]

/-- Repaired Gaussian second-moment formula for the zero-roll-off raised cosine waveform
`rcWaveform T 0 (T * ((1 : ℤ) + ε)) ^ 2` for `T ≠ 0`. -/
theorem integral_rcWaveform_alpha_zero_one_add_sq_gaussianReal {T : ℝ} (hT : T ≠ 0) (σEps : ℝ) :
    ∫ ε, rcWaveform T 0 (T * ((1 : ℤ) + ε)) ^ 2 ∂(gaussianReal 0 ⟨σEps ^ 2, sq_nonneg σEps⟩) =
      (1 / T ^ 2) *
        ∑' m : ℕ, isiSqCoeff (m + 1) * σEps ^ (2 * (m + 1)) * ((2 * (m + 1) - 1 : ℕ)‼ : ℝ) := by
  have heq :
      (fun ε : ℝ ↦ rcWaveform T 0 (T * ((1 : ℤ) + ε)) ^ 2) =
        fun ε : ℝ ↦ (1 / T ^ 2) * normSinc (1 + ε) ^ 2 := by
    ext ε
    rw [rcWaveform_alpha_zero, Int.cast_one, mul_div_cancel_left₀ _ hT]
    ring
  rw [heq, integral_const_mul, integral_normSinc_one_add_sq_gaussianReal]

/-- Reflection symmetry `E[normSinc (-1 + ε) ^ 2] = E[normSinc (1 + ε) ^ 2]` under zero-mean
Gaussian timing errors. -/
theorem integral_normSinc_neg_one_add_sq_eq (σEps : ℝ) :
    ∫ ε, normSinc (-1 + ε) ^ 2 ∂(gaussianReal 0 ⟨σEps ^ 2, sq_nonneg σEps⟩) =
      ∫ ε, normSinc (1 + ε) ^ 2 ∂(gaussianReal 0 ⟨σEps ^ 2, sq_nonneg σEps⟩) := by
  let v : ℝ≥0 := ⟨σEps ^ 2, sq_nonneg σEps⟩
  have hcont : Continuous (fun x : ℝ ↦ normSinc (1 + x) ^ 2) :=
    (continuous_normSinc.comp (continuous_const.add continuous_id)).pow 2
  have hmap : (gaussianReal 0 v).map (fun ε : ℝ ↦ -ε) = gaussianReal 0 v := by
    simpa using (gaussianReal_map_neg (μ := 0) (v := v))
  change ∫ ε, normSinc (-1 + ε) ^ 2 ∂gaussianReal 0 v =
    ∫ ε, normSinc (1 + ε) ^ 2 ∂gaussianReal 0 v
  conv_rhs => rw [← hmap, integral_map (by fun_prop) hcont.aestronglyMeasurable]
  congr 1
  ext ε
  have harg : -1 + ε = -(1 + -ε) := by ring
  rw [harg, normSinc_neg]

/-- Reflection symmetry for the zero-roll-off raised cosine waveform at symbol offsets `q = -1`
and `q = 1`. -/
theorem integral_rcWaveform_alpha_zero_neg_one_add_sq_eq (T σEps : ℝ) :
    ∫ ε, rcWaveform T 0 (T * ((-1 : ℤ) + ε)) ^ 2 ∂(gaussianReal 0 ⟨σEps ^ 2, sq_nonneg σEps⟩) =
      ∫ ε, rcWaveform T 0 (T * ((1 : ℤ) + ε)) ^ 2
        ∂(gaussianReal 0 ⟨σEps ^ 2, sq_nonneg σEps⟩) := by
  let v : ℝ≥0 := ⟨σEps ^ 2, sq_nonneg σEps⟩
  have hcont : Continuous (fun x : ℝ ↦ rcWaveform T 0 (T * ((1 : ℤ) + x)) ^ 2) := by
    have hrw :
        (fun x : ℝ ↦ rcWaveform T 0 (T * ((1 : ℤ) + x)) ^ 2) =
          fun x : ℝ ↦ ((1 / T) * normSinc (T * ((1 : ℤ) + x) / T)) ^ 2 := by
      ext x
      rw [rcWaveform_alpha_zero]
    rw [hrw]
    exact (continuous_const.mul (continuous_normSinc.comp
      ((continuous_const.mul (continuous_const.add continuous_id)).div_const T))).pow 2
  have hmap : (gaussianReal 0 v).map (fun ε : ℝ ↦ -ε) = gaussianReal 0 v := by
    simpa using (gaussianReal_map_neg (μ := 0) (v := v))
  change ∫ ε, rcWaveform T 0 (T * ((-1 : ℤ) + ε)) ^ 2 ∂gaussianReal 0 v =
    ∫ ε, rcWaveform T 0 (T * ((1 : ℤ) + ε)) ^ 2 ∂gaussianReal 0 v
  conv_rhs => rw [← hmap, integral_map (by fun_prop) hcont.aestronglyMeasurable]
  congr 1
  ext ε
  have harg : T * (((-1 : ℤ) : ℝ) + ε) = -(T * (((1 : ℤ) : ℝ) + -ε)) := by
    simp
    ring
  rw [harg, rcWaveform_neg]

/-! ### Compiled Counterexamples to Literal Source Expressions -/

/-- Counterexample showing that adding the spurious leading `1 +` makes the parenthesized series
differ from `E[normSinc (1 + ε) ^ 2]` for every `σEps : ℝ`. -/
theorem prop2_literal_parenthesized_false (σEps : ℝ) :
    ∫ ε, normSinc (1 + ε) ^ 2 ∂(gaussianReal 0 ⟨σEps ^ 2, sq_nonneg σEps⟩) ≠
      1 + ∑' m : ℕ, isiSqCoeff (m + 1) * σEps ^ (2 * (m + 1)) * ((2 * (m + 1) - 1 : ℕ)‼ : ℝ) := by
  rw [integral_normSinc_one_add_sq_gaussianReal]
  linarith

private lemma hasSum_isiOddSqCoeff :
    HasSum (fun m : ℕ ↦
      ∑ n ∈ Finset.range (2 * (m + 1) + 1), isiOddCoeff n * isiOddCoeff (2 * (m + 1) - n))
      (1 / 4) := by
  have h1 : HasSum (fun n : ℕ ↦ isiOddCoeff n + isiEvenCoeff n) 0 := by
    have hs := hasSum_normSinc_one_add 1
    have hzero : normSinc (1 + 1) = 0 := by
      simpa [one_add_one_eq_two] using normSinc_intCast 2
    rw [hzero] at hs
    exact hs.congr_fun fun n ↦ by rw [one_pow, mul_one]
  have hm1 : HasSum (fun n : ℕ ↦ (isiOddCoeff n + isiEvenCoeff n) * (-1 : ℝ) ^ n) 1 := by
    have hs := hasSum_normSinc_one_add (-1)
    have hone : normSinc (1 + (-1)) = 1 := by rw [add_neg_cancel, normSinc_zero]
    rwa [hone] at hs
  have hodd_sum : HasSum isiOddCoeff (-1 / 2) := by
    have hdiff := (h1.sub hm1).div_const 2
    have hval : (0 - 1 : ℝ) / 2 = -1 / 2 := by norm_num
    rw [hval] at hdiff
    refine hdiff.congr_fun fun n ↦ ?_
    rcases Nat.even_or_odd n with hev | hodd
    · rw [isiOddCoeff_even hev, hev.neg_pow]; ring
    · rw [isiEvenCoeff_odd hodd, hodd.neg_pow]; ring
  have hodd_norm : Summable (fun n : ℕ ↦ ‖isiOddCoeff n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((Real.summable_pow_div_factorial Real.pi).const_smul (Real.exp Real.pi))
    rw [Real.norm_eq_abs, smul_eq_mul, mul_div_assoc']
    exact abs_isiOddCoeff_le n
  let F : ℕ → ℝ := fun k ↦ ∑ n ∈ Finset.range (k + 1), isiOddCoeff n * isiOddCoeff (k - n)
  have hcauchy : HasSum F (1 / 4) := by
    have hmul := hasSum_sum_range_mul_of_summable_norm hodd_norm hodd_norm
    rw [hodd_sum.tsum_eq] at hmul
    have hsq : (-1 / 2 : ℝ) * (-1 / 2) = 1 / 4 := by norm_num
    rw [hsq] at hmul
    exact hmul
  let g : ℕ → ℕ := fun m ↦ 2 * (m + 1)
  have hg_inj : Function.Injective g := fun m₁ m₂ hm ↦ by dsimp only [g] at hm; omega
  have hcomp : HasSum (F ∘ g) (1 / 4) := by
    refine (hg_inj.hasSum_iff fun k hk ↦ ?_).mpr hcauchy
    dsimp only [F]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hnk : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rcases Nat.even_or_odd k with hev | hodd
    · obtain ⟨j, rfl⟩ := hev
      have hj0 : j = 0 := by
        by_contra hne
        exact hk ⟨j - 1, by dsimp only [g]; omega⟩
      subst hj0
      have hn0 : n = 0 := by omega
      subst hn0
      rw [isiOddCoeff_zero, zero_mul]
    · rcases Nat.even_or_odd n with hev_n | hodd_n
      · rw [isiOddCoeff_even hev_n, zero_mul]
      · have hev_sub : Even (k - n) := by
          obtain ⟨a, rfl⟩ := hodd
          obtain ⟨b, rfl⟩ := hodd_n
          exact ⟨a - b, by omega⟩
        rw [isiOddCoeff_even hev_sub, mul_zero]
  exact hcomp.congr_fun fun _ ↦ rfl

private def isiEvenSqCoeff (m : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (2 * m + 1), isiEvenCoeff n * isiEvenCoeff (2 * m - n)

private lemma hasSum_isiEvenSqCoeff (ε : ℝ) :
    HasSum (fun m : ℕ ↦ isiEvenSqCoeff m * ε ^ (2 * m))
      (((normSinc (1 + ε) + normSinc (1 - ε)) / 2) ^ 2) := by
  have hev_lin : HasSum (fun n : ℕ ↦ isiEvenCoeff n * ε ^ n)
      ((normSinc (1 + ε) + normSinc (1 - ε)) / 2) := by
    have hpos := hasSum_normSinc_one_add ε
    have hneg : HasSum (fun n : ℕ ↦ (isiOddCoeff n + isiEvenCoeff n) * (-ε) ^ n)
        (normSinc (1 - ε)) := by simpa [sub_eq_add_neg] using hasSum_normSinc_one_add (-ε)
    refine ((hpos.add hneg).div_const 2).congr_fun fun n ↦ ?_
    rcases Nat.even_or_odd n with hev | hodd
    · rw [isiOddCoeff_even hev, hev.neg_pow]; ring
    · rw [isiEvenCoeff_odd hodd, hodd.neg_pow]; ring
  have hev_norm : Summable (fun n : ℕ ↦ ‖isiEvenCoeff n * ε ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((Real.summable_pow_div_factorial (Real.pi * |ε|)).const_smul (Real.exp Real.pi))
    rw [Real.norm_eq_abs, abs_mul, abs_pow, smul_eq_mul, mul_pow]
    calc |isiEvenCoeff n| * |ε| ^ n
        ≤ (Real.exp Real.pi * Real.pi ^ n / (n ! : ℝ)) * |ε| ^ n :=
          mul_le_mul_of_nonneg_right (abs_isiEvenCoeff_le n) (by positivity)
      _ = Real.exp Real.pi * (Real.pi ^ n * |ε| ^ n / (n ! : ℝ)) := by ring
  let c : ℕ → ℝ := fun k ↦ ∑ n ∈ Finset.range (k + 1), isiEvenCoeff n * isiEvenCoeff (k - n)
  have hcauchy : HasSum (fun k : ℕ ↦ c k * ε ^ k)
      (((normSinc (1 + ε) + normSinc (1 - ε)) / 2) ^ 2) := by
    have hmul := hasSum_sum_range_mul_of_summable_norm hev_norm hev_norm
    rw [hev_lin.tsum_eq, ← sq] at hmul
    refine hmul.congr_fun fun k ↦ ?_
    dsimp only [c]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hpow : ε ^ n * ε ^ (k - n) = ε ^ k := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]
    rw [← hpow]; ring
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := mul_right_injective₀ two_ne_zero
  have hcomp : HasSum ((fun k : ℕ ↦ c k * ε ^ k) ∘ fun m : ℕ ↦ 2 * m)
      (((normSinc (1 + ε) + normSinc (1 - ε)) / 2) ^ 2) := by
    refine (hinj.hasSum_iff fun k hk ↦ ?_).mpr hcauchy
    have hodd : Odd k := Nat.not_even_iff_odd.mp fun hev ↦ by
      obtain ⟨m, rfl⟩ := hev; exact hk ⟨m, two_mul m⟩
    dsimp only [c]
    have hzero : (∑ n ∈ Finset.range (k + 1), isiEvenCoeff n * isiEvenCoeff (k - n)) = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hnk : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      rcases Nat.even_or_odd n with hev_n | hodd_n
      · obtain ⟨a, rfl⟩ := hodd; obtain ⟨b, rfl⟩ := hev_n
        have hodd_sub : Odd (2 * a + 1 - (b + b)) := ⟨a - b, by omega⟩
        rw [isiEvenCoeff_odd hodd_sub, mul_zero]
      · rw [isiEvenCoeff_odd hodd_n, zero_mul]
    rw [hzero, zero_mul]
  exact hcomp.congr_fun fun m ↦ rfl

private lemma abs_isiEvenSqCoeff_le (m : ℕ) :
    |isiEvenSqCoeff m| ≤ Real.exp (2 * Real.pi) * (2 * Real.pi) ^ (2 * m) / ((2 * m)! : ℝ) := by
  dsimp only [isiEvenSqCoeff]
  have hterm : ∀ n ∈ Finset.range (2 * m + 1),
      |isiEvenCoeff n * isiEvenCoeff (2 * m - n)| ≤
        Real.exp (2 * Real.pi) * Real.pi ^ (2 * m) / ((2 * m)! : ℝ) *
          (Nat.choose (2 * m) n : ℝ) := by
    intro n hn
    have hnm : n ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [abs_mul]
    have hmul := mul_le_mul (abs_isiEvenCoeff_le n) (abs_isiEvenCoeff_le (2 * m - n))
      (abs_nonneg _) (by positivity)
    refine hmul.trans_eq ?_
    have hreal : ((2 * m)! : ℝ) =
        (Nat.choose (2 * m) n : ℝ) * (n ! : ℝ) * ((2 * m - n)! : ℝ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hnm).symm
    have hpi : Real.pi ^ (2 * m) = Real.pi ^ n * Real.pi ^ (2 * m - n) := by
      rw [← pow_add, Nat.add_sub_cancel' hnm]
    have hexp : Real.exp (2 * Real.pi) = Real.exp Real.pi * Real.exp Real.pi := by
      rw [two_mul, Real.exp_add]
    have hpos1 : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hpos2 : (0 : ℝ) < ((2 * m - n)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hpos3 : (0 : ℝ) < (Nat.choose (2 * m) n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hnm)
    rw [hreal, hpi, hexp]; field_simp
  calc
    |∑ n ∈ Finset.range (2 * m + 1), isiEvenCoeff n * isiEvenCoeff (2 * m - n)|
        ≤ ∑ n ∈ Finset.range (2 * m + 1), |isiEvenCoeff n * isiEvenCoeff (2 * m - n)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.range (2 * m + 1), Real.exp (2 * Real.pi) * Real.pi ^ (2 * m) /
          ((2 * m)! : ℝ) * (Nat.choose (2 * m) n : ℝ) := Finset.sum_le_sum hterm
    _ = Real.exp (2 * Real.pi) * Real.pi ^ (2 * m) / ((2 * m)! : ℝ) *
          ((2 : ℝ) ^ (2 * m)) := by
        rw [← Finset.mul_sum]
        have hchoose : ∑ n ∈ Finset.range (2 * m + 1), (Nat.choose (2 * m) n : ℝ) =
            (2 : ℝ) ^ (2 * m) := by exact_mod_cast Nat.sum_range_choose (2 * m)
        rw [hchoose]
    _ = Real.exp (2 * Real.pi) * (2 * Real.pi) ^ (2 * m) / ((2 * m)! : ℝ) := by
        rw [mul_pow]; ring

private lemma summable_isiEvenSqCoeff_moment (σEps : ℝ) :
    Summable (fun m : ℕ ↦ ‖isiEvenSqCoeff m * σEps ^ (2 * m) * ((2 * m - 1 : ℕ)‼ : ℝ)‖) := by
  set C := 2 * Real.pi ^ 2 * σEps ^ 2
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((Real.summable_pow_div_factorial C).const_smul (Real.exp (2 * Real.pi)))
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast, smul_eq_mul]
  have h1 := abs_isiEvenSqCoeff_le m
  have h2 := doubleFactorial_div_two_mul_factorial m
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  calc
    |isiEvenSqCoeff m| * |σEps| ^ (2 * m) * ((2 * m - 1 : ℕ)‼ : ℝ)
        ≤ (Real.exp (2 * Real.pi) * (2 * Real.pi) ^ (2 * m) / ((2 * m)! : ℝ)) *
            (|σEps| ^ (2 * m) * ((2 * m - 1 : ℕ)‼ : ℝ)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = Real.exp (2 * Real.pi) * (2 * Real.pi) ^ (2 * m) * (σEps ^ 2) ^ m *
          (1 / ((2 : ℝ) ^ m * (m ! : ℝ))) := by
        rw [pow_mul |σEps| 2 m, sq_abs, ← h2]; ring
    _ = Real.exp (2 * Real.pi) * (C ^ m / (m ! : ℝ)) := by
        dsimp only [C]
        have hpow : (2 * Real.pi) ^ (2 * m) = (2 : ℝ) ^ m * (2 * Real.pi ^ 2) ^ m := by
          rw [pow_mul, mul_pow, show (2 : ℝ) ^ 2 * Real.pi ^ 2 = 2 * (2 * Real.pi ^ 2) by ring,
            mul_pow]
        rw [hpow]; field_simp; rw [← mul_pow]

private lemma tsum_isiEvenSqCoeff_moment_nonneg (σEps : ℝ) :
    0 ≤ ∑' m : ℕ, isiEvenSqCoeff (m + 1) * σEps ^ (2 * (m + 1)) * ((2 * (m + 1) - 1 : ℕ)‼ : ℝ) := by
  let v : ℝ≥0 := ⟨σEps ^ 2, sq_nonneg σEps⟩
  let H : ℕ → ℝ → ℝ := fun m ε ↦ isiEvenSqCoeff m * ε ^ (2 * m)
  have hH_int : ∀ m : ℕ, Integrable (H m) (gaussianReal 0 v) :=
    fun m ↦ (integrable_pow_gaussianReal v (2 * m)).const_mul _
  have hH_mom : ∀ m : ℕ, ∫ ε, H m ε ∂gaussianReal 0 v =
      isiEvenSqCoeff m * σEps ^ (2 * m) * ((2 * m - 1 : ℕ)‼ : ℝ) := fun m ↦ by
    dsimp only [H]; rw [integral_const_mul, integral_pow_two_mul_gaussianReal σEps m, mul_assoc]
  have hH_sum : Summable (fun m : ℕ ↦ ∫ ε, ‖H m ε‖ ∂gaussianReal 0 v) := by
    refine (summable_isiEvenSqCoeff_moment σEps).congr fun m ↦ ?_
    have hnorm : (fun ε : ℝ ↦ ‖H m ε‖) = fun ε : ℝ ↦ |isiEvenSqCoeff m| * ε ^ (2 * m) := by
      ext ε; dsimp only [H]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Even.pow_nonneg (even_two_mul m) ε)]
    have habs : |σEps| ^ (2 * m) = σEps ^ (2 * m) := by rw [pow_mul, sq_abs, ← pow_mul]
    rw [hnorm, integral_const_mul, integral_pow_two_mul_gaussianReal σEps m,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast, habs, mul_assoc]
  have htsum_int := integral_tsum_of_summable_integral_norm hH_int hH_sum
  have hpt : (fun ε : ℝ ↦ ∑' m : ℕ, H m ε) =
      fun ε : ℝ ↦ ((normSinc (1 + ε) + normSinc (1 - ε)) / 2) ^ 2 :=
    funext fun ε ↦ (hasSum_isiEvenSqCoeff ε).tsum_eq
  rw [hpt] at htsum_int
  have hsum_mom :
      Summable (fun m : ℕ ↦ isiEvenSqCoeff m * σEps ^ (2 * m) * ((2 * m - 1 : ℕ)‼ : ℝ)) :=
    (summable_isiEvenSqCoeff_moment σEps).of_norm
  have h0 : isiEvenSqCoeff 0 = 0 := by simp [isiEvenSqCoeff]
  have heq : (∑' m : ℕ, isiEvenSqCoeff (m + 1) * σEps ^ (2 * (m + 1)) *
        ((2 * (m + 1) - 1 : ℕ)‼ : ℝ)) =
      ∫ ε, ((normSinc (1 + ε) + normSinc (1 - ε)) / 2) ^ 2 ∂gaussianReal 0 v := by
    rw [← htsum_int]; simp_rw [hH_mom]; rw [hsum_mom.tsum_eq_zero_add, h0]; simp
  rw [heq]
  exact integral_nonneg fun ε ↦ sq_nonneg _

/-- Exact evaluation of the unparenthesized literal right-hand side at `σEps = 0`:
by operator precedence the `Bₙ B_{2m-n} 0^{2m} (2m-1)!!` product vanishes, leaving
`1 + (∑' n, isiOddCoeff n) ^ 2 = 1 + (-1 / 2) ^ 2 = 5 / 4`. -/
theorem prop2_literal_unparenthesized_at_zero_eq :
    1 + ∑' m : ℕ, ∑ n ∈ Finset.range (2 * (m + 1) + 1),
      (isiOddCoeff n * isiOddCoeff (2 * (m + 1) - n) +
        isiEvenCoeff n * isiEvenCoeff (2 * (m + 1) - n) *
          (0 : ℝ) ^ (2 * (m + 1)) * ((2 * (m + 1) - 1 : ℕ)‼ : ℝ)) = 5 / 4 := by
  have htsum_eq :
      (∑' m : ℕ, ∑ n ∈ Finset.range (2 * (m + 1) + 1),
        (isiOddCoeff n * isiOddCoeff (2 * (m + 1) - n) +
          isiEvenCoeff n * isiEvenCoeff (2 * (m + 1) - n) *
            (0 : ℝ) ^ (2 * (m + 1)) * ((2 * (m + 1) - 1 : ℕ)‼ : ℝ))) = 1 / 4 := by
    refine (tsum_congr fun m ↦ ?_).trans hasSum_isiOddSqCoeff.tsum_eq
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [zero_pow (by positivity)]; ring
  rw [htsum_eq]; norm_num

/-- For every `σEps : ℝ` (including all `σEps > 0`), the unparenthesized series
`1 + ∑' m, ∑ n ≤ 2(m+1), (A_n A_{2(m+1)-n} + B_n B_{2(m+1)-n} σEps^{2(m+1)} (2m+1)!!)` is at
least `5 / 4`, whereas `E[normSinc (1 + ε) ^ 2] ≤ 1`. -/
theorem prop2_literal_unparenthesized_false (σEps : ℝ) :
    ∫ ε, normSinc (1 + ε) ^ 2 ∂(gaussianReal 0 ⟨σEps ^ 2, sq_nonneg σEps⟩) ≠
      1 + ∑' m : ℕ, ∑ n ∈ Finset.range (2 * (m + 1) + 1),
        (isiOddCoeff n * isiOddCoeff (2 * (m + 1) - n) +
          isiEvenCoeff n * isiEvenCoeff (2 * (m + 1) - n) *
            σEps ^ (2 * (m + 1)) * ((2 * (m + 1) - 1 : ℕ)‼ : ℝ)) := by
  let v : ℝ≥0 := ⟨σEps ^ 2, sq_nonneg σEps⟩
  have hcont : Continuous (fun ε : ℝ ↦ normSinc (1 + ε) ^ 2) :=
    (continuous_normSinc.comp (continuous_const.add continuous_id)).pow 2
  have hint : Integrable (fun ε : ℝ ↦ normSinc (1 + ε) ^ 2) (gaussianReal 0 v) := by
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 (ae_of_all _ fun ε ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow, ← one_pow 2]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_normSinc_le_one _) 2
  have hlhs_le : (∫ ε, normSinc (1 + ε) ^ 2 ∂gaussianReal 0 v) ≤ 1 := by
    calc (∫ ε, normSinc (1 + ε) ^ 2 ∂gaussianReal 0 v)
        ≤ ∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 v := by
          refine integral_mono hint (integrable_const 1) fun ε ↦ ?_
          calc normSinc (1 + ε) ^ 2 = |normSinc (1 + ε)| ^ 2 := (sq_abs _).symm
            _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_normSinc_le_one _) 2
            _ = 1 := one_pow 2
      _ = 1 := by simp
  have hsum_even : Summable (fun m : ℕ ↦
      isiEvenSqCoeff (m + 1) * σEps ^ (2 * (m + 1)) * ((2 * (m + 1) - 1 : ℕ)‼ : ℝ)) :=
    ((summable_isiEvenSqCoeff_moment σEps).of_norm).comp_injective Nat.succ_injective
  have hsplit : (∑' m : ℕ, ∑ n ∈ Finset.range (2 * (m + 1) + 1),
        (isiOddCoeff n * isiOddCoeff (2 * (m + 1) - n) +
          isiEvenCoeff n * isiEvenCoeff (2 * (m + 1) - n) *
            σEps ^ (2 * (m + 1)) * ((2 * (m + 1) - 1 : ℕ)‼ : ℝ))) =
      1 / 4 + ∑' m : ℕ, isiEvenSqCoeff (m + 1) * σEps ^ (2 * (m + 1)) *
        ((2 * (m + 1) - 1 : ℕ)‼ : ℝ) := by
    have hcongr : (fun m : ℕ ↦ ∑ n ∈ Finset.range (2 * (m + 1) + 1),
          (isiOddCoeff n * isiOddCoeff (2 * (m + 1) - n) +
            isiEvenCoeff n * isiEvenCoeff (2 * (m + 1) - n) *
              σEps ^ (2 * (m + 1)) * ((2 * (m + 1) - 1 : ℕ)‼ : ℝ))) =
        fun m : ℕ ↦ (∑ n ∈ Finset.range (2 * (m + 1) + 1),
            isiOddCoeff n * isiOddCoeff (2 * (m + 1) - n)) +
          isiEvenSqCoeff (m + 1) * σEps ^ (2 * (m + 1)) * ((2 * (m + 1) - 1 : ℕ)‼ : ℝ) := by
      ext m
      rw [Finset.sum_add_distrib]
      congr 1
      dsimp only [isiEvenSqCoeff]
      rw [Finset.sum_mul, Finset.sum_mul]
    rw [hcongr, hasSum_isiOddSqCoeff.summable.tsum_add hsum_even, hasSum_isiOddSqCoeff.tsum_eq]
  have hev_nonneg := tsum_isiEvenSqCoeff_moment_nonneg σEps
  change (∫ ε, normSinc (1 + ε) ^ 2 ∂gaussianReal 0 v) ≠ _
  rw [hsplit]
  linarith

/-- Specialization of `prop2_literal_unparenthesized_false` at `σEps = 0`. -/
theorem prop2_literal_unparenthesized_at_zero_ne :
    ∫ ε, normSinc (1 + ε) ^ 2 ∂(gaussianReal 0 0) ≠
      1 + ∑' m : ℕ, ∑ n ∈ Finset.range (2 * (m + 1) + 1),
        (isiOddCoeff n * isiOddCoeff (2 * (m + 1) - n) +
          isiEvenCoeff n * isiEvenCoeff (2 * (m + 1) - n) *
            (0 : ℝ) ^ (2 * (m + 1)) * ((2 * (m + 1) - 1 : ℕ)‼ : ℝ)) := by
  have hv : (⟨(0 : ℝ) ^ 2, sq_nonneg 0⟩ : ℝ≥0) = 0 := by ext; simp
  have h := prop2_literal_unparenthesized_false 0
  rwa [hv] at h

/-- For `rcWaveform T 0` at unit symbol period `T = 1` and every Gaussian timing standard
deviation `σEps : ℝ` (in particular every `σEps > 0`), both the parenthesized and unparenthesized
`1 + ∑_{m ≥ 1} ...` series disagree with `∫ ε, rcWaveform 1 0 (1 * (1 + ε)) ^ 2 ∂N(0, σEps^2)`. -/
theorem rcWaveform_alpha_zero_prop2_literal_false (σEps : ℝ) :
    (∫ ε, rcWaveform 1 0 (1 * ((1 : ℤ) + ε)) ^ 2 ∂(gaussianReal 0 ⟨σEps ^ 2, sq_nonneg σEps⟩) ≠
      1 + ∑' m : ℕ, isiSqCoeff (m + 1) * σEps ^ (2 * (m + 1)) * ((2 * (m + 1) - 1 : ℕ)‼ : ℝ)) ∧
    (∫ ε, rcWaveform 1 0 (1 * ((1 : ℤ) + ε)) ^ 2 ∂(gaussianReal 0 ⟨σEps ^ 2, sq_nonneg σEps⟩) ≠
      1 + ∑' m : ℕ, ∑ n ∈ Finset.range (2 * (m + 1) + 1),
        (isiOddCoeff n * isiOddCoeff (2 * (m + 1) - n) +
          isiEvenCoeff n * isiEvenCoeff (2 * (m + 1) - n) *
            σEps ^ (2 * (m + 1)) * ((2 * (m + 1) - 1 : ℕ)‼ : ℝ))) := by
  have hrc : (fun ε : ℝ ↦ rcWaveform 1 0 (1 * ((1 : ℤ) + ε)) ^ 2) =
      fun ε : ℝ ↦ normSinc (1 + ε) ^ 2 := by
    ext ε; rw [rcWaveform_alpha_zero]; simp
  rw [hrc]
  exact ⟨prop2_literal_parenthesized_false σEps, prop2_literal_unparenthesized_false σEps⟩

end Papers.arxiv_2405_20877
