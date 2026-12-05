module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noam Levi, "A Simple Model of Inference
   Scaling Laws", arXiv:2410.16377 (v1), https://arxiv.org/abs/2410.16377. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Notation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Memorizing Model and Empirical Pass@k Inference Scaling

This module formalizes the Hutter memorizing baseline and the perfect-sample-memorization,
imperfect-inference `pass@k` model from Section 3 and Section 3.1 of Noam Levi,
*A Simple Model of Inference Scaling Laws* (`arXiv:2410.16377v1`).

## Main declarations

- Hutter baseline: `hutterExpectedError`, `zipfFeatureProb`, `normalizedZipfProb`,
  `summable_hutterExpectedError`, `hutterExpectedError_nonneg`, `hutterExpectedError_le_tsum`,
  `hutterExpectedError_antitone`.
- Hutter Zipf bounds `Θ(n ^ (-(α / (1 + α))))` and counterexamples:
  `exists_pos_mul_rpow_le_hutterExpectedError_zipf`, `exists_hutterExpectedError_zipf_le_mul_rpow`,
  `exists_pos_mul_rpow_le_hutterExpectedError_normalizedZipf`,
  `exists_hutterExpectedError_normalizedZipf_le_mul_rpow`,
  `exists_pos_mul_rpow_le_hutterExpectedError_zipf_of_le_one`,
  `exists_hutterExpectedError_zipf_le_mul_rpow_of_one_le`,
  `not_exists_pos_mul_rpow_le_hutterExpectedError_zipf_of_one_lt`,
  `not_exists_hutterExpectedError_zipf_le_mul_rpow_of_lt_one`,
  `not_exists_pos_mul_rpow_le_hutterExpectedError_normalizedZipf_two`,
  `not_exists_hutterExpectedError_normalizedZipf_le_mul_rpow_half`.
- Memorizing `pass@k` & witnesses: `MemorizingModel`, `accuracyIndicator`, `empPassAtK`,
  `scaledPassAtK`, `tendsto_empPassAtK_atTop`, `tendsto_scaledPassAtK_atTop`,
  `prob_all_trials_fail`, `prob_exists_trial_succeeds`, `expectation_empPassAtK_eq`,
  `euclideanMemorizingModel`, `euclideanMemorizingModel4`, `bernoulliBoolMeasure`,
  `exists_iid_product_space_expectation_empPassAtK`.

## Source correspondence

- `main.tex` Section 3, `\label{eq:hutter}` (lines 208–220):
  Hutter expected error and Zipf power-law scaling bounds and counterexamples.
- `main.tex` Section 3.1 (lines 228–260): `MemorizingModel`,
  `accuracyIndicator`, `empPassAtK`, `scaledPassAtK`, `prob_all_trials_fail`,
  `prob_exists_trial_succeeds`, and `expectation_empPassAtK_eq`.

## Formalization Notes

- In `main.tex` (`arXiv:2410.16377v1`, Section 3, line 219), when feature encounter
  probabilities decay as
  `θ_i ∝ i ^ (-(1 + α))` (`α > 0`), the expected single-feature error `∑' i, θ_i * (1 - θ_i) ^ n`
  scales as `Θ(n ^ (-(α / (1 + α))))` rather than `n ^ (-(1 / (1 + α)))`. The two exponents
  coincide only at `α = 1`; for `α > 1` the lower bound with exponent `-(1 / (1 + α))` fails
  (`not_exists_pos_mul_rpow_le_hutterExpectedError_zipf_of_one_lt`,
  `not_exists_pos_mul_rpow_le_hutterExpectedError_normalizedZipf_two`), and for `0 < α < 1` the
  upper bound with exponent `-(1 / (1 + α))` fails
  (`not_exists_hutterExpectedError_zipf_le_mul_rpow_of_lt_one`,
  `not_exists_hutterExpectedError_normalizedZipf_le_mul_rpow_half`).
-/

@[expose] public section

open scoped BigOperators MeasureTheory ProbabilityTheory Topology
open MeasureTheory ProbabilityTheory Filter

namespace Papers.arxiv_2410_16377

/-! ### Hutter Memorizing Model and Zipf Power-Law Scaling -/

/-- Expected single-feature error after `n` training samples in the Hutter memorizing model:
`∑' i : ℕ, θ i * (1 - θ i) ^ n`, where `θ i` is the encounter probability of feature `i`. -/
noncomputable def hutterExpectedError (θ : ℕ → ℝ) (n : ℕ) : ℝ := ∑' i : ℕ, θ i * (1 - θ i) ^ n

/-- Unfolding lemma for `hutterExpectedError`. -/
theorem hutterExpectedError_def (θ : ℕ → ℝ) (n : ℕ) : hutterExpectedError θ n =
    ∑' i : ℕ, θ i * (1 - θ i) ^ n := rfl

/-- At `n = 0` training samples, `hutterExpectedError θ 0` equals the total feature mass. -/
@[simp] theorem hutterExpectedError_zero (θ : ℕ → ℝ) :
    hutterExpectedError θ 0 = ∑' i : ℕ, θ i := by simp [hutterExpectedError_def]

/-- For identically zero feature probabilities, `hutterExpectedError 0 n` vanishes. -/
@[simp] theorem hutterExpectedError_fun_zero (n : ℕ) :
    hutterExpectedError 0 n = 0 := by simp [hutterExpectedError_def]

/-- Unnormalized Zipf feature encounter probability `c * (i + 1) ^ (-(1 + α))` with scale `c`
and decay parameter `α`. -/
noncomputable def zipfFeatureProb (c α : ℝ) (i : ℕ) : ℝ := c * ((i + 1 : ℕ) : ℝ) ^ (-(1 + α))

/-- Unfolding lemma for `zipfFeatureProb`. -/
theorem zipfFeatureProb_def (c α : ℝ) (i : ℕ) : zipfFeatureProb c α i =
    c * ((i + 1 : ℕ) : ℝ) ^ (-(1 + α)) := rfl

/-- Zero scale yields identically zero Zipf feature probabilities. -/
@[simp] theorem zipfFeatureProb_zero_left (α : ℝ) (i : ℕ) :
    zipfFeatureProb 0 α i = 0 := by simp [zipfFeatureProb_def]

/-- At rank index `0`, `zipfFeatureProb c α 0` equals `c`. -/
@[simp] theorem zipfFeatureProb_zero_arg (c α : ℝ) :
    zipfFeatureProb c α 0 = c := by simp [zipfFeatureProb_def]

/-- Zeta-normalized Zipf feature probability distribution on `ℕ`:
`((i + 1 : ℕ) : ℝ) ^ (-(1 + α)) / (riemannZeta ((1 + α : ℝ) : ℂ)).re`. -/
noncomputable def normalizedZipfProb (α : ℝ) (i : ℕ) : ℝ :=
  ((i + 1 : ℕ) : ℝ) ^ (-(1 + α)) / (riemannZeta ((1 + α : ℝ) : ℂ)).re

/-- Unfolding lemma for `normalizedZipfProb`. -/
theorem normalizedZipfProb_def (α : ℝ) (i : ℕ) : normalizedZipfProb α i =
    ((i + 1 : ℕ) : ℝ) ^ (-(1 + α)) / (riemannZeta ((1 + α : ℝ) : ℂ)).re := rfl

/-- At rank index `0`, `normalizedZipfProb α 0` equals the reciprocal of
`(riemannZeta ((1 + α : ℝ) : ℂ)).re`. -/
@[simp] theorem normalizedZipfProb_zero_arg (α : ℝ) : normalizedZipfProb α 0 =
    1 / (riemannZeta ((1 + α : ℝ) : ℂ)).re := by simp [normalizedZipfProb_def]

/-- Nonnegativity of `zipfFeatureProb c α i` whenever `0 ≤ c`. -/
theorem zipfFeatureProb_nonneg {c α : ℝ} (hc : 0 ≤ c) (i : ℕ) : 0 ≤ zipfFeatureProb c α i :=
  mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Positivity of `zipfFeatureProb c α i` whenever `0 < c`. -/
theorem zipfFeatureProb_pos {c α : ℝ} (hc : 0 < c) (i : ℕ) : 0 < zipfFeatureProb c α i :=
  mul_pos hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos i)) _)

/-- Upper bound `zipfFeatureProb c α i ≤ 1` when `c ≤ 1` and `-1 ≤ α`. -/
theorem zipfFeatureProb_le_one {c α : ℝ} (hc1 : c ≤ 1) (hα : -1 ≤ α) (i : ℕ) :
    zipfFeatureProb c α i ≤ 1 := by
  have h1 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
  exact (mul_le_mul hc1 (Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) zero_le_one).trans_eq (one_mul 1)

/-- Summability of `zipfFeatureProb c α` for any `α > 0`. -/
theorem summable_zipfFeatureProb {c α : ℝ} (hα : 0 < α) : Summable (zipfFeatureProb c α) := by
  have hs := Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + α)
  have hs' : Summable (fun i : ℕ ↦ ((i : ℝ) ^ (-(1 + α)))) :=
    hs.congr fun i ↦ (Real.rpow_neg (Nat.cast_nonneg _) _).symm
  have hs_shift : Summable (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) ^ (-(1 + α))) := by
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hs'
  exact hs_shift.mul_left c

/-- Real-series identity for `(riemannZeta ((1 + α : ℝ) : ℂ)).re` when `0 < α`. -/
theorem riemannZeta_one_add_re_eq_tsum {α : ℝ} (hα : 0 < α) :
    (riemannZeta ((1 + α : ℝ) : ℂ)).re = ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) ^ (-(1 + α)) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by rw [Complex.ofReal_re]; linarith)]
  have hterm : ∀ i : ℕ, 1 / (i + 1 : ℂ) ^ ((1 + α : ℝ) : ℂ) =
      ((((i + 1 : ℕ) : ℝ) ^ (-(1 + α)) : ℝ) : ℂ) := fun i ↦ by
    rw [show (i + 1 : ℂ) = (((i + 1 : ℕ) : ℝ) : ℂ) from by push_cast; rfl,
      ← Complex.ofReal_cpow (Nat.cast_nonneg _) (1 + α), Real.rpow_neg (Nat.cast_nonneg _),
      one_div]; push_cast; rfl
  simp_rw [hterm]; rw [← Complex.ofReal_tsum, Complex.ofReal_re]

/-- For `0 < α`, `(riemannZeta ((1 + α : ℝ) : ℂ)).re ≥ 1`. -/
theorem one_le_riemannZeta_one_add_re {α : ℝ} (hα : 0 < α) :
    1 ≤ (riemannZeta ((1 + α : ℝ) : ℂ)).re := by
  rw [riemannZeta_one_add_re_eq_tsum hα]; have hsum : Summable (fun i : ℕ ↦
    ((i + 1 : ℕ) : ℝ) ^ (-(1 + α))) := (summable_zipfFeatureProb (c := 1) hα).congr
    fun i ↦ by simp [zipfFeatureProb_def]
  exact le_trans (by norm_num) (hsum.le_tsum 0 (fun j _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- Expresses `normalizedZipfProb α` as `zipfFeatureProb c α` with
`c = 1 / (riemannZeta ((1 + α : ℝ) : ℂ)).re`. -/
theorem normalizedZipfProb_eq_zipfFeatureProb (α : ℝ) :
    normalizedZipfProb α = zipfFeatureProb (1 / (riemannZeta ((1 + α : ℝ) : ℂ)).re) α := by
  ext i; simp [normalizedZipfProb_def, zipfFeatureProb_def, div_eq_inv_mul]

/-- Nonnegativity of `normalizedZipfProb α i` for `0 < α`. -/
theorem normalizedZipfProb_nonneg {α : ℝ} (hα : 0 < α) (i : ℕ) : 0 ≤ normalizedZipfProb α i := by
  rw [normalizedZipfProb_eq_zipfFeatureProb]; exact zipfFeatureProb_nonneg
    (one_div_nonneg.mpr (zero_le_one.trans (one_le_riemannZeta_one_add_re hα))) i

/-- Upper bound `normalizedZipfProb α i ≤ 1` for `0 < α`. -/
theorem normalizedZipfProb_le_one {α : ℝ} (hα : 0 < α) (i : ℕ) : normalizedZipfProb α i ≤ 1 := by
  rw [normalizedZipfProb_eq_zipfFeatureProb]; have hz := one_le_riemannZeta_one_add_re hα
  exact zipfFeatureProb_le_one ((div_le_one (zero_lt_one.trans_le hz)).mpr hz) (by linarith) i

/-- Summability of `normalizedZipfProb α` for `0 < α`. -/
theorem summable_normalizedZipfProb {α : ℝ} (hα : 0 < α) : Summable (normalizedZipfProb α) := by
  rw [normalizedZipfProb_eq_zipfFeatureProb]; exact summable_zipfFeatureProb hα

/-- The zeta-normalized Zipf feature probabilities sum to `1` for every `α > 0`. -/
theorem tsum_normalizedZipfProb {α : ℝ} (hα : 0 < α) : ∑' i : ℕ, normalizedZipfProb α i = 1 := by
  simp_rw [normalizedZipfProb_def, tsum_div_const, ← riemannZeta_one_add_re_eq_tsum hα]
  exact div_self (zero_lt_one.trans_le (one_le_riemannZeta_one_add_re hα)).ne'

/-- Summability of the Hutter expected error series whenever `θ i ∈ [0, 1]` and `Summable θ`. -/
theorem summable_hutterExpectedError {θ : ℕ → ℝ} (h0 : ∀ i, 0 ≤ θ i) (h1 : ∀ i, θ i ≤ 1)
    (hs : Summable θ) (n : ℕ) : Summable (fun i : ℕ ↦ θ i * (1 - θ i) ^ n) :=
  Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (h0 i) (pow_nonneg (sub_nonneg.mpr (h1 i)) n))
    (fun i ↦ mul_le_of_le_one_right (h0 i) (pow_le_one₀ (sub_nonneg.mpr (h1 i))
      (sub_le_self _ (h0 i)))) hs

/-- Nonnegativity of `hutterExpectedError θ n` when `θ i ∈ [0, 1]`. -/
theorem hutterExpectedError_nonneg {θ : ℕ → ℝ} (h0 : ∀ i, 0 ≤ θ i) (h1 : ∀ i, θ i ≤ 1) (n : ℕ) :
    0 ≤ hutterExpectedError θ n :=
  tsum_nonneg fun i ↦ mul_nonneg (h0 i) (pow_nonneg (sub_nonneg.mpr (h1 i)) n)

/-- Upper bound `hutterExpectedError θ n ≤ ∑' i, θ i` when `θ i ∈ [0, 1]` and `Summable θ`. -/
theorem hutterExpectedError_le_tsum {θ : ℕ → ℝ} (h0 : ∀ i, 0 ≤ θ i) (h1 : ∀ i, θ i ≤ 1)
    (hs : Summable θ) (n : ℕ) : hutterExpectedError θ n ≤ ∑' i : ℕ, θ i :=
  (summable_hutterExpectedError h0 h1 hs n).tsum_le_tsum (fun i ↦ mul_le_of_le_one_right (h0 i)
    (pow_le_one₀ (sub_nonneg.mpr (h1 i)) (sub_le_self _ (h0 i)))) hs

/-- Antitonicity of `hutterExpectedError θ` in the sample count `n` when `θ i ∈ [0, 1]` and
`Summable θ`. -/
theorem hutterExpectedError_antitone {θ : ℕ → ℝ} (h0 : ∀ i, 0 ≤ θ i) (h1 : ∀ i, θ i ≤ 1)
    (hs : Summable θ) : Antitone (hutterExpectedError θ) := fun m n hmn ↦
  (summable_hutterExpectedError h0 h1 hs n).tsum_le_tsum (fun i ↦ mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (sub_nonneg.mpr (h1 i)) (sub_le_self _ (h0 i)) hmn) (h0 i))
    (summable_hutterExpectedError h0 h1 hs m)

/-! #### Two-Sided Power-Law Bounds for the Hutter Zipf Model -/

/-- Lower power-law bound for the Hutter Zipf model: for `0 < α` and `0 < c ≤ 1`, there exists
`C₁ > 0` such that `C₁ * n ^ (-(α / (1 + α))) ≤ hutterExpectedError (zipfFeatureProb c α) n` for
all `n ≥ 1`. -/
theorem exists_pos_mul_rpow_le_hutterExpectedError_zipf {c α : ℝ} (hα : 0 < α)
    (hc0 : 0 < c) (hc1 : c ≤ 1) : ∃ C₁ > 0, ∀ n : ℕ, 1 ≤ n →
      C₁ * (n : ℝ) ^ (-(α / (1 + α))) ≤ hutterExpectedError (zipfFeatureProb c α) n := by
  set p : ℝ := 1 + α; have hp_pos : 0 < p := (by linarith); set β : ℝ := 1 / p
  set K : ℝ := max 1 (2 * (2 * c) ^ β)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  refine ⟨(c * (3 : ℝ) ^ (-p) / 2) * K ^ (-α), by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge_one : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set A : ℝ := (2 * c * (n : ℝ)) ^ β; have hA_pos : 0 < A := Real.rpow_pos_of_pos (by positivity) β
  set M : ℕ := ⌈A⌉₊; have hM_pos : 0 < M := Nat.ceil_pos.mpr hA_pos
  have hM_pos_real : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hsum := summable_hutterExpectedError (zipfFeatureProb_nonneg hc0.le)
    (zipfFeatureProb_le_one hc1 (by linarith)) (summable_zipfFeatureProb hα) n
  have h_sum_le := hsum.sum_le_tsum (Finset.Icc M (2 * M)) fun i _ ↦ mul_nonneg
    (zipfFeatureProb_nonneg hc0.le i) (pow_nonneg (sub_nonneg.mpr
      (zipfFeatureProb_le_one hc1 (by linarith) i)) n)
  have h_term_lb : ∀ i ∈ Finset.Icc M (2 * M), (c * (3 : ℝ) ^ (-p) / 2) * (M : ℝ) ^ (-p) ≤
      zipfFeatureProb c α i * (1 - zipfFeatureProb c α i) ^ n := by
    intro i hi; rw [Finset.mem_Icc] at hi
    have hi1_pos : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos i)
    have h_pow_lb : 2 * c * (n : ℝ) ≤ ((i + 1 : ℕ) : ℝ) ^ p := (by dsimp [A]; rw [← Real.rpow_mul
      (by positivity) β p, one_div_mul_cancel hp_pos.ne', Real.rpow_one] : 2 * c * (n : ℝ) =
      A ^ p) ▸ Real.rpow_le_rpow hA_pos.le ((Nat.le_ceil A).trans
      (by exact_mod_cast Nat.le_succ_of_le hi.1)) hp_pos.le
    have hθ_ub : zipfFeatureProb c α i ≤ 1 / (2 * (n : ℝ)) := by
      rw [zipfFeatureProb_def, Real.rpow_neg hi1_pos.le, ← div_eq_mul_inv,
        div_le_div_iff₀ (Real.rpow_pos_of_pos hi1_pos p) (by positivity)]; linarith
    have h_pow_one_sub : (1 / 2 : ℝ) ≤ (1 - zipfFeatureProb c α i) ^ n := by
      have h_half : (1 / (2 * (n : ℝ))) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have h_bern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -zipfFeatureProb c α i) n
      rw [← sub_eq_add_neg] at h_bern; have h_mul : (n : ℝ) * zipfFeatureProb c α i ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left hθ_ub hn_pos.le).trans_eq (by field_simp); linarith
    have hθ_lb : c * (3 : ℝ) ^ (-p) * (M : ℝ) ^ (-p) ≤ zipfFeatureProb c α i := by
      rw [zipfFeatureProb_def]; have hrpow := Real.rpow_le_rpow_of_nonpos hi1_pos
        (by exact_mod_cast (by lia : i + 1 ≤ 3 * M) : ((i + 1 : ℕ) : ℝ) ≤ 3 * (M : ℝ))
        (by linarith : -p ≤ 0)
      rw [Real.mul_rpow (by positivity) hM_pos_real.le] at hrpow
      exact (mul_le_mul_of_nonneg_left hrpow hc0.le).trans_eq' (by ring)
    exact (mul_le_mul hθ_lb h_pow_one_sub (by positivity)
      (zipfFeatureProb_nonneg hc0.le i)).trans_eq' (by ring)
  have h_card : (M : ℝ) ≤ ((Finset.Icc M (2 * M)).card : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by lia : M ≤ 2 * M + 1 - M)
  have h_M_sum : (c * (3 : ℝ) ^ (-p) / 2) * (M : ℝ) ^ (-α) ≤ ∑ i ∈ Finset.Icc M (2 * M),
      zipfFeatureProb c α i * (1 - zipfFeatureProb c α i) ^ n := by
    have hM_rpow : (M : ℝ) * (M : ℝ) ^ (-p) = (M : ℝ) ^ (-α) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (M : ℝ)]
      rw [← Real.rpow_add hM_pos_real, show (1 : ℝ) + -p = -α from by dsimp [p]; ring]
    exact (mul_le_mul_of_nonneg_right h_card (by positivity : 0 ≤ (c * (3 : ℝ) ^ (-p) / 2) *
      (M : ℝ) ^ (-p))).trans_eq' (by rw [mul_left_comm, hM_rpow]) |>.trans
      ((Finset.sum_le_sum h_term_lb).trans_eq' (by rw [Finset.sum_const, nsmul_eq_mul]))
  have h_M_ub : (M : ℝ) ≤ K * (n : ℝ) ^ β := by
    have hn_rpow_ge := Real.one_le_rpow hn_ge_one (one_div_pos.mpr hp_pos).le
    by_cases hA1 : A ≤ 1
    · have hM_eq_one : M = 1 := le_antisymm ((Nat.ceil_mono hA1).trans_eq Nat.ceil_one) hM_pos
      rw [hM_eq_one, Nat.cast_one]
      exact one_le_mul_of_one_le_of_one_le (le_max_left 1 _) hn_rpow_ge
    · push Not at hA1; have h2A : 2 * A ≤ K * (n : ℝ) ^ β := (mul_le_mul_of_nonneg_right
        (le_max_right 1 _) (Real.rpow_nonneg hn_pos.le β)).trans_eq' (by rw [show A =
          (2 * c * (n : ℝ)) ^ β from rfl, Real.mul_rpow (by positivity) hn_pos.le,
          ← mul_assoc]); linarith [Nat.ceil_lt_add_one hA_pos.le]
  have h_rpow_M : K ^ (-α) * (n : ℝ) ^ (-(α / (1 + α))) ≤ (M : ℝ) ^ (-α) := by
    have h1 := Real.rpow_le_rpow_of_nonpos hM_pos_real h_M_ub (by linarith : -α ≤ 0)
    rwa [Real.mul_rpow hK_pos.le (Real.rpow_nonneg hn_pos.le β), ← Real.rpow_mul hn_pos.le β
      (-α), show β * (-α) = -(α / (1 + α)) from by dsimp [β, p]; ring] at h1
  exact (mul_le_mul_of_nonneg_left h_rpow_M (by positivity)).trans_eq' (by ring) |>.trans
    (h_M_sum.trans h_sum_le)

/-- Elementary exponential decay bound `Real.exp (-u) ≤ 4 / u ^ 2` for `u > 0`. -/
private lemma exp_neg_le_four_div_sq {u : ℝ} (hu : 0 < u) : Real.exp (-u) ≤ 4 / u ^ 2 := by
  have h2 := pow_le_pow_left₀ (by positivity)
    (by linarith [Real.add_one_le_exp (u / 2)] : u / 2 ≤ Real.exp (u / 2)) 2
  rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (u / 2) = u from by norm_num; ring] at h2
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos u) (by positivity)]; nlinarith

/-- Pointwise `1 / n` bound `θ * (1 - θ) ^ n ≤ 1 / n` for `0 ≤ θ ≤ 1` and `1 ≤ n`. -/
private lemma mul_one_sub_pow_le_inv {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {n : ℕ}
    (hn : 1 ≤ n) : θ * (1 - θ) ^ n ≤ 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h_exp : (1 - θ) ^ n ≤ Real.exp (-(n : ℝ) * θ) :=
    (pow_le_pow_left₀ (sub_nonneg.mpr hθ1) (Real.one_sub_le_exp_neg θ) n).trans_eq
      (by rw [← Real.exp_nat_mul]; ring_nf)
  have h_prod : (n : ℝ) * θ * Real.exp (-(n : ℝ) * θ) ≤ 1 := by
    rw [show -(n : ℝ) * θ = -((n : ℝ) * θ) from by ring, Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).mpr (by linarith [Real.add_one_le_exp ((n : ℝ) * θ)])
  exact (mul_le_mul_of_nonneg_left h_exp hθ0).trans_eq (by field_simp) |>.trans
    (div_le_div_of_nonneg_right h_prod hn_pos.le)

/-- Tail bound for `zipfFeatureProb c α` above threshold `M ≥ 1`. -/
private lemma tsum_zipfFeatureProb_add_le {c α : ℝ} (hα : 0 < α) (hc0 : 0 ≤ c) {M : ℕ}
    (hM : 1 ≤ M) : ∑' j : ℕ, zipfFeatureProb c α (j + M) ≤ (c / α) * (M : ℝ) ^ (-α) := by
  have hsum_shift : Summable (fun j : ℕ ↦ ((j + M + 1 : ℕ) : ℝ) ^ (-(1 + α))) :=
    ((summable_nat_add_iff M).mpr (summable_zipfFeatureProb (c := 1) hα)).congr
      fun j ↦ by simp [zipfFeatureProb_def]
  have h_mvt : ∀ j : ℕ, ((j + M + 1 : ℕ) : ℝ) ^ (-(1 + α)) ≤
      (((j + M : ℕ) : ℝ) ^ (-α) - ((j + M + 1 : ℕ) : ℝ) ^ (-α)) / α := fun j ↦ by
    set a : ℝ := ((j + M : ℕ) : ℝ); set b : ℝ := ((j + M + 1 : ℕ) : ℝ)
    have ha_pos : 0 < a := Nat.cast_pos.mpr (by lia)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (-α))
      (fun x ↦ (-α) * x ^ (-α - 1))
      (by dsimp [a, b]; exact_mod_cast Nat.lt_succ_self (j + M) : a < b)
      (continuousOn_id.rpow_const fun x hx ↦ Or.inl (ha_pos.trans_le hx.1).ne')
      (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (ha_pos.trans hx.1).ne'))
    rw [show b - a = 1 from by simp [a, b], div_one] at hslope
    have hrpow_le := Real.rpow_le_rpow_of_nonpos (ha_pos.trans hξ.1) hξ.2.le
      (by linarith : (-α - 1 : ℝ) ≤ 0)
    rw [le_div_iff₀ hα, show a ^ (-α) - b ^ (-α) = ξ ^ (-α - 1) * α from by linarith]
    exact mul_le_mul_of_nonneg_right
      (by simpa [show (-α - 1 : ℝ) = -(1 + α) from by ring] using hrpow_le) hα.le
  have h_tsum_le : ∑' j : ℕ, ((j + M + 1 : ℕ) : ℝ) ^ (-(1 + α)) ≤ (M : ℝ) ^ (-α) / α := by
    refine hsum_shift.tsum_le_of_sum_range_le fun N ↦ (Finset.sum_le_sum fun j _ ↦ h_mvt j).trans ?_
    rw [← Finset.sum_div]; simp_rw [Nat.add_right_comm _ M 1]
    rw [Finset.sum_range_sub' (fun j : ℕ ↦ ((j + M : ℕ) : ℝ) ^ (-α)) N, zero_add]
    exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hα.le
  simp_rw [zipfFeatureProb_def]; rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left h_tsum_le hc0).trans_eq (by ring)

/-- Dyadic-shell bound on `[1, A]` for the Hutter Zipf error sum. -/
private lemma hutter_dyadic_head_le {c α : ℝ} (hα : 0 < α) (hc0 : 0 < c) (hc1 : c ≤ 1)
    {n M : ℕ} (hn : 1 ≤ n) (hA_le_M : (c * (n : ℝ)) ^ (1 / (1 + α)) ≤ (M : ℝ)) :
    ∑ i ∈ (Finset.range M).filter (fun i ↦ ((i + 1 : ℕ) : ℝ) ≤ (c * (n : ℝ)) ^ (1 / (1 + α))),
      zipfFeatureProb c α i * (1 - zipfFeatureProb c α i) ^ n ≤
      8 * (2 : ℝ) ^ (1 + α) * c ^ (1 / (1 + α)) * (n : ℝ) ^ (-(α / (1 + α))) := by
  set p : ℝ := 1 + α; have hp_pos : 0 < p := (by linarith); set β : ℝ := 1 / p
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set A : ℝ := (c * (n : ℝ)) ^ β; have hA_pos : 0 < A := Real.rpow_pos_of_pos (by positivity) β
  set f : ℕ → ℝ := fun i ↦ zipfFeatureProb c α i * (1 - zipfFeatureProb c α i) ^ n
  set S_dyad := (Finset.range M).filter (fun i ↦ ((i + 1 : ℕ) : ℝ) ≤ A); set K : ℕ := M + 1
  set B : ℕ → Finset ℕ := fun k ↦ (Finset.range M).filter
    (fun i ↦ ((i + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k ≤ A ∧ A < ((i + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1))
  have h_dyad_sub : S_dyad ⊆ (Finset.range K).biUnion B := by
    intro i hi; simp only [Finset.mem_filter, Finset.mem_range, S_dyad] at hi
    have h_not_K : ¬ (((i + 1 : ℕ) : ℝ) * (2 : ℝ) ^ K ≤ A) := by
      have hM_lt_pow : (M : ℝ) < (2 : ℝ) ^ K := by
        exact_mod_cast Nat.lt_of_lt_of_le Nat.lt_two_pow_self
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ M))
      have h_le_mul := le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ K)
        (by exact_mod_cast Nat.succ_pos i : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ))
      linarith [lt_of_le_of_lt hA_le_M hM_lt_pow]
    set S_k := (Finset.range K).filter (fun k ↦ ((i + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k ≤ A)
    have h0 : 0 ∈ S_k := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.succ_pos M), by simpa using hi.2⟩
    set k : ℕ := S_k.max' ⟨0, h0⟩
    have hk_mem := Finset.max'_mem S_k ⟨0, h0⟩; rw [Finset.mem_filter, Finset.mem_range] at hk_mem
    have hk2 : A < ((i + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) := by
      by_contra hle; push Not at hle
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hk_mem.1) with hlt | heq
      · exact absurd (Finset.le_max' S_k (k + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hle⟩)) (by omega)
      · exact h_not_K (heq ▸ hle)
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_mem.1,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi.1, hk_mem.2, hk2⟩⟩
  have h_disj : Set.PairwiseDisjoint (Finset.range K : Set ℕ) B := by
    intro k₁ _ k₂ _ hne; change Disjoint (B k₁) (B k₂); rw [Finset.disjoint_left]
    intro i hi₁ hi₂; simp only [Finset.mem_filter, Finset.mem_range, B] at hi₁ hi₂
    have hi1_nonneg : (0 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hpow : (2 : ℝ) ^ (k₁ + 1) ≤ (2 : ℝ) ^ k₂ := pow_le_pow_right₀ (by norm_num) hlt
      nlinarith [hi₁.2.2, hi₂.2.1]
    · have hpow : (2 : ℝ) ^ (k₂ + 1) ≤ (2 : ℝ) ^ k₁ := pow_le_pow_right₀ (by norm_num) hlt
      nlinarith [hi₂.2.2, hi₁.2.1]
  have h_Ap : A ^ p = c * (n : ℝ) := by dsimp [A]; rw [← Real.rpow_mul (by positivity) β p,
    one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have h_Bk_bound : ∀ k : ℕ, ∑ i ∈ B k, f i ≤ (4 * (2 : ℝ) ^ p * (A / (n : ℝ))) *
      (1 / 2 : ℝ) ^ k := by
    intro k; have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h_card : ((B k).card : ℝ) ≤ A / (2 : ℝ) ^ k := by
      have h_sub : B k ⊆ Finset.range ⌊A / (2 : ℝ) ^ k⌋₊ := fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_range, B] at hi
        exact Finset.mem_range.mpr (Nat.lt_of_succ_le (Nat.le_floor
          ((le_div_iff₀ h2k_pos).mpr hi.2.1)))
      exact (by exact_mod_cast Finset.card_le_card h_sub : ((B k).card : ℝ) ≤
        ((Finset.range ⌊A / (2 : ℝ) ^ k⌋₊).card : ℝ)).trans
        (by rw [Finset.card_range]; exact Nat.floor_le (div_nonneg hA_pos.le h2k_pos.le))
    have h_term : ∀ i ∈ B k, f i ≤ (4 * (2 : ℝ) ^ p / (n : ℝ)) * (2 : ℝ) ^ (-((k : ℝ) * p)) := by
      intro i hi; simp only [Finset.mem_filter, Finset.mem_range, B] at hi
      have hi1_pos : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos i)
      have hθ_ub : zipfFeatureProb c α i ≤ ((2 : ℝ) ^ (((k : ℝ) + 1) * p)) / (n : ℝ) := by
        have hrpow := Real.rpow_le_rpow_of_nonpos (by positivity)
          ((div_le_iff₀ (by positivity)).mpr hi.2.2.le) (by linarith : -p ≤ 0)
        rw [Real.div_rpow hA_pos.le (by positivity), ← Real.rpow_natCast (2 : ℝ) (k + 1),
          ← Real.rpow_mul (by norm_num) (k + 1 : ℕ) (-p), Real.rpow_neg hA_pos.le, h_Ap] at hrpow
        rw [zipfFeatureProb_def]; refine (mul_le_mul_of_nonneg_left hrpow hc0.le).trans_eq ?_
        rw [Nat.cast_add, Nat.cast_one, show ((k : ℝ) + 1) * (-p) = -(((k : ℝ) + 1) * p) from
          by ring, Real.rpow_neg (by norm_num)]; field_simp
      have hnθ_lb : (2 : ℝ) ^ ((k : ℝ) * p) ≤ (n : ℝ) * zipfFeatureProb c α i := by
        have hrpow := Real.rpow_le_rpow_of_nonpos hi1_pos
          ((le_div_iff₀ h2k_pos).mpr hi.2.1) (by linarith : -p ≤ 0)
        rw [Real.div_rpow hA_pos.le h2k_pos.le, ← Real.rpow_natCast (2 : ℝ) k,
          ← Real.rpow_mul (by norm_num) (k : ℕ) (-p), Real.rpow_neg hA_pos.le, h_Ap] at hrpow
        rw [zipfFeatureProb_def]; refine (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hrpow hc0.le) hn_pos.le).trans_eq' ?_
        rw [show (k : ℝ) * (-p) = -((k : ℝ) * p) from by ring, Real.rpow_neg (by norm_num)]
        field_simp
      have h_pow_ub : (1 - zipfFeatureProb c α i) ^ n ≤ 4 * (2 : ℝ) ^ (-2 * ((k : ℝ) * p)) := by
        have h1 : (1 - zipfFeatureProb c α i) ^ n ≤ Real.exp (-(n : ℝ) * zipfFeatureProb c α i) :=
          (pow_le_pow_left₀ (sub_nonneg.mpr (zipfFeatureProb_le_one hc1 (by linarith) i))
            (Real.one_sub_le_exp_neg _) n).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)
        exact h1.trans ((Real.exp_le_exp.mpr (by linarith : -(n : ℝ) * zipfFeatureProb c α i ≤
          -((2 : ℝ) ^ ((k : ℝ) * p)))).trans ((exp_neg_le_four_div_sq (Real.rpow_pos_of_pos
            (by norm_num : (0 : ℝ) < 2) ((k : ℝ) * p))).trans_eq (by rw [div_eq_mul_inv,
              ← Real.rpow_natCast ((2 : ℝ) ^ ((k : ℝ) * p)) 2, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_neg (by norm_num), show -(((k : ℝ) * p) * ((2 : ℕ) : ℝ)) =
                -2 * ((k : ℝ) * p) from by norm_num; ring])))
      refine (mul_le_mul hθ_ub h_pow_ub (pow_nonneg (sub_nonneg.mpr (zipfFeatureProb_le_one hc1
        (by linarith) i)) n) (by positivity)).trans_eq ?_; rw [show (((2 : ℝ) ^ (((k : ℝ) + 1) *
          p)) / (n : ℝ)) * (4 * (2 : ℝ) ^ (-2 * ((k : ℝ) * p))) = (4 / (n : ℝ)) *
          ((2 : ℝ) ^ (((k : ℝ) + 1) * p) * (2 : ℝ) ^ (-2 * ((k : ℝ) * p))) from by ring,
        ← Real.rpow_add (by norm_num), show ((k : ℝ) + 1) * p + -2 * ((k : ℝ) * p) =
          p + -((k : ℝ) * p) from by ring, Real.rpow_add (by norm_num)]; ring
    calc ∑ i ∈ B k, f i ≤ (4 * (2 : ℝ) ^ p * (A / (n : ℝ))) *
          ((2 : ℝ) ^ (-(k : ℝ)) * (2 : ℝ) ^ (-((k : ℝ) * p))) :=
        (Finset.sum_le_sum h_term).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]) |>.trans
          (mul_le_mul_of_nonneg_right h_card (by positivity)) |>.trans_eq (by
            rw [div_eq_mul_inv, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_neg (by norm_num)]
            ring)
      _ ≤ (4 * (2 : ℝ) ^ p * (A / (n : ℝ))) * (1 / 2 : ℝ) ^ k := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Real.rpow_add (by norm_num), one_div, ← Real.rpow_neg_one (2 : ℝ),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-1 : ℝ)) k, ← Real.rpow_mul (by norm_num)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by linarith [mul_nonneg (Nat.cast_nonneg k) hp_pos.le])
  have h_geo : ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have : 0 ≤ (1 / 2 : ℝ) ^ K := by positivity
    ring_nf; linarith
  have hf_nonneg : ∀ i, 0 ≤ f i := fun i ↦ mul_nonneg (zipfFeatureProb_nonneg hc0.le i)
    (pow_nonneg (sub_nonneg.mpr (zipfFeatureProb_le_one hc1 (by linarith) i)) n)
  have h_An_eq : A / (n : ℝ) = c ^ β * (n : ℝ) ^ (-(α / (1 + α))) := by
    dsimp [A]; rw [Real.mul_rpow hc0.le hn_pos.le, mul_div_assoc, div_eq_mul_inv,
      ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]; congr 2; dsimp [β, p]; field_simp; ring
  exact ((Finset.sum_le_sum_of_subset_of_nonneg h_dyad_sub fun i _ _ ↦ hf_nonneg i).trans_eq
    (Finset.sum_biUnion h_disj)).trans (((Finset.sum_le_sum fun k _ ↦ h_Bk_bound k).trans_eq
      (Finset.mul_sum _ _ _).symm).trans ((mul_le_mul_of_nonneg_left h_geo
        (by positivity)).trans_eq (by rw [h_An_eq]; ring)))

/-- Upper power-law bound for the Hutter Zipf model: for `0 < α` and `0 < c ≤ 1`, there exists
`C₂ > 0` such that `hutterExpectedError (zipfFeatureProb c α) n ≤ C₂ * n ^ (-(α / (1 + α)))` for
all `n ≥ 1`. -/
theorem exists_hutterExpectedError_zipf_le_mul_rpow {c α : ℝ} (hα : 0 < α)
    (hc0 : 0 < c) (hc1 : c ≤ 1) : ∃ C₂ > 0, ∀ n : ℕ, 1 ≤ n →
      hutterExpectedError (zipfFeatureProb c α) n ≤ C₂ * (n : ℝ) ^ (-(α / (1 + α))) := by
  set p : ℝ := 1 + α; have hp_pos : 0 < p := (by linarith); set β : ℝ := 1 / p
  refine ⟨8 * (2 : ℝ) ^ p * c ^ β + 1 + c ^ β / α, by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set A : ℝ := (c * (n : ℝ)) ^ β; have hA_pos : 0 < A := Real.rpow_pos_of_pos (by positivity) β
  set M : ℕ := ⌈A⌉₊; have hM_pos : 0 < M := Nat.ceil_pos.mpr hA_pos
  set f : ℕ → ℝ := fun i ↦ zipfFeatureProb c α i * (1 - zipfFeatureProb c α i) ^ n
  have hsum := summable_hutterExpectedError (zipfFeatureProb_nonneg hc0.le)
    (zipfFeatureProb_le_one hc1 (by linarith)) (summable_zipfFeatureProb hα) n
  have h_inv_n_le : 1 / (n : ℝ) ≤ (n : ℝ) ^ (-(α / (1 + α))) := by
    rw [one_div, ← Real.rpow_neg_one (n : ℝ)]; exact Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hn : (1 : ℝ) ≤ n) (neg_le_neg ((div_le_one hp_pos).mpr (by linarith)))
  have h_tail : ∑' j : ℕ, f (j + M) ≤ (c ^ β / α) * (n : ℝ) ^ (-(α / (1 + α))) := by
    have h_le_z : ∑' j : ℕ, f (j + M) ≤ ∑' j : ℕ, zipfFeatureProb c α (j + M) :=
      ((summable_nat_add_iff M).mpr hsum).tsum_le_tsum (fun j ↦ mul_le_of_le_one_right
        (zipfFeatureProb_nonneg hc0.le _) (pow_le_one₀ (sub_nonneg.mpr
          (zipfFeatureProb_le_one hc1 (by linarith) _)) (sub_le_self _
          (zipfFeatureProb_nonneg hc0.le _))))
        ((summable_nat_add_iff M).mpr (summable_zipfFeatureProb hα))
    have h3 : (c / α) * A ^ (-α) = (c ^ β / α) * (n : ℝ) ^ (-(α / (1 + α))) := by
      dsimp [A]; rw [Real.mul_rpow hc0.le hn_pos.le, Real.mul_rpow (Real.rpow_nonneg hc0.le β)
        (Real.rpow_nonneg hn_pos.le β), ← Real.rpow_mul hc0.le β (-α), ← Real.rpow_mul hn_pos.le
        β (-α), show β * (-α) = -(α / (1 + α)) from by dsimp [β, p]; ring, show (c / α) * (c ^
        (-(α / (1 + α))) * (n : ℝ) ^ (-(α / (1 + α)))) = ((c ^ (1 : ℝ) * c ^ (-(α / (1 + α)))) /
        α) * (n : ℝ) ^ (-(α / (1 + α))) from by rw [Real.rpow_one]; ring, ← Real.rpow_add hc0,
        show (1 : ℝ) + -(α / (1 + α)) = β from by dsimp [β, p]; field_simp; ring]
    exact h_le_z.trans ((tsum_zipfFeatureProb_add_le hα hc0.le hM_pos).trans
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hA_pos (Nat.le_ceil A)
        (by linarith : -α ≤ 0)) (by positivity)).trans_eq h3))
  set S_top := (Finset.range M).filter (fun i ↦ A < ((i + 1 : ℕ) : ℝ))
  set S_dyad := (Finset.range M).filter (fun i ↦ ((i + 1 : ℕ) : ℝ) ≤ A)
  have h_head_split : ∑ i ∈ Finset.range M, f i = (∑ i ∈ S_dyad, f i) + ∑ i ∈ S_top, f i := by
    rw [add_comm]; refine (Finset.sum_filter_add_sum_filter_not (Finset.range M)
      (fun i ↦ A < ((i + 1 : ℕ) : ℝ)) f).symm.trans ?_
    congr 1; exact Finset.sum_congr (Finset.ext fun i ↦ by simp [S_dyad]) fun _ _ ↦ rfl
  have h_top_sub : (S_top : Set ℕ).Subsingleton := fun i₁ hi₁ i₂ hi₂ ↦ by
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, S_top] at hi₁ hi₂
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
    · linarith [hi₁.2, Nat.lt_ceil.mp hi₂.1, (by exact_mod_cast hlt : ((i₁ + 1 : ℕ) : ℝ) ≤ i₂)]
    · linarith [hi₂.2, Nat.lt_ceil.mp hi₁.1, (by exact_mod_cast hlt : ((i₂ + 1 : ℕ) : ℝ) ≤ i₁)]
  have h_top_sum : ∑ i ∈ S_top, f i ≤ (n : ℝ) ^ (-(α / (1 + α))) := by
    by_cases hne : S_top.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hne; have h_eq : S_top = {i₀} :=
        Finset.coe_injective (by simpa using h_top_sub.eq_singleton_of_mem hi₀)
      rw [h_eq, Finset.sum_singleton]; exact (mul_one_sub_pow_le_inv
        (zipfFeatureProb_nonneg hc0.le i₀) (zipfFeatureProb_le_one hc1 (by linarith) i₀)
        hn).trans h_inv_n_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact Real.rpow_nonneg hn_pos.le _
  have h_dyad_sum := hutter_dyadic_head_le hα hc0 hc1 hn (Nat.le_ceil A)
  rw [hutterExpectedError_def, ← hsum.sum_add_tsum_nat_add M, h_head_split]; linarith

/-- Lower power-law bound for the zeta-normalized Zipf model (`0 < α`). -/
theorem exists_pos_mul_rpow_le_hutterExpectedError_normalizedZipf {α : ℝ} (hα : 0 < α) :
    ∃ C₁ > 0, ∀ n : ℕ, 1 ≤ n →
      C₁ * (n : ℝ) ^ (-(α / (1 + α))) ≤ hutterExpectedError (normalizedZipfProb α) n := by
  rw [normalizedZipfProb_eq_zipfFeatureProb]; have hz := one_le_riemannZeta_one_add_re hα
  exact exists_pos_mul_rpow_le_hutterExpectedError_zipf hα
    (one_div_pos.mpr (zero_lt_one.trans_le hz)) ((div_le_one (zero_lt_one.trans_le hz)).mpr hz)

/-- Upper power-law bound for the zeta-normalized Zipf model (`0 < α`). -/
theorem exists_hutterExpectedError_normalizedZipf_le_mul_rpow {α : ℝ} (hα : 0 < α) :
    ∃ C₂ > 0, ∀ n : ℕ, 1 ≤ n →
      hutterExpectedError (normalizedZipfProb α) n ≤ C₂ * (n : ℝ) ^ (-(α / (1 + α))) := by
  rw [normalizedZipfProb_eq_zipfFeatureProb]; have hz := one_le_riemannZeta_one_add_re hα
  exact exists_hutterExpectedError_zipf_le_mul_rpow hα
    (one_div_pos.mpr (zero_lt_one.trans_le hz)) ((div_le_one (zero_lt_one.trans_le hz)).mpr hz)

/-- When `0 < α ≤ 1`, the lower bound with exponent `-(1 / (1 + α))` holds for
`zipfFeatureProb c α`. -/
theorem exists_pos_mul_rpow_le_hutterExpectedError_zipf_of_le_one {c α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hc0 : 0 < c) (hc1 : c ≤ 1) : ∃ C₁ > 0, ∀ n : ℕ, 1 ≤ n →
      C₁ * (n : ℝ) ^ (-(1 / (1 + α))) ≤ hutterExpectedError (zipfFeatureProb c α) n := by
  obtain ⟨C₁, hC₁, hlb⟩ := exists_pos_mul_rpow_le_hutterExpectedError_zipf hα0 hc0 hc1
  exact ⟨C₁, hC₁, fun n hn ↦ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hn) (neg_le_neg (div_le_div_of_nonneg_right hα1 (by linarith))))
    hC₁.le).trans (hlb n hn)⟩

/-- When `1 ≤ α`, the upper bound with exponent `-(1 / (1 + α))` holds for
`zipfFeatureProb c α`. -/
theorem exists_hutterExpectedError_zipf_le_mul_rpow_of_one_le {c α : ℝ} (hα : 1 ≤ α)
    (hc0 : 0 < c) (hc1 : c ≤ 1) : ∃ C₂ > 0, ∀ n : ℕ, 1 ≤ n →
      hutterExpectedError (zipfFeatureProb c α) n ≤ C₂ * (n : ℝ) ^ (-(1 / (1 + α))) := by
  obtain ⟨C₂, hC₂, hub⟩ := exists_hutterExpectedError_zipf_le_mul_rpow
    (zero_lt_one.trans_le hα) hc0 hc1
  exact ⟨C₂, hC₂, fun n hn ↦ (hub n hn).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
      (neg_le_neg (div_le_div_of_nonneg_right hα (by linarith)))) hC₂.le)⟩

/-- No positive constant `C₁` can dominate `C₂ * n ^ (-b)` by `C₁ * n ^ (-a)` for all `n ≥ 1`
when `a < b`. -/
private lemma no_rpow_domination {C₁ C₂ a b : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hab : a < b) :
    ¬ ∀ n : ℕ, 1 ≤ n → C₁ * (n : ℝ) ^ (-a) ≤ C₂ * (n : ℝ) ^ (-b) := by
  intro hle; set δ : ℝ := b - a; have hδ : 0 < δ := sub_pos.mpr hab
  obtain ⟨n, hn_gt⟩ := exists_nat_gt ((C₂ / C₁) ^ (1 / δ))
  have hn1 : 1 ≤ n := by
    by_contra h0; have hn0 : n = 0 := by omega
    have hnonneg : 0 ≤ (C₂ / C₁) ^ (1 / δ) := Real.rpow_nonneg (div_nonneg hC₂.le hC₁.le) _
    linarith [show (n : ℝ) = 0 by simp [hn0]]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hmul : (n : ℝ) ^ δ * C₁ ≤ C₂ :=
    (by rw [mul_left_comm, ← Real.rpow_add hn_pos, show b + -a = δ from rfl]; ring :
      (n : ℝ) ^ δ * C₁ = (n : ℝ) ^ b * (C₁ * (n : ℝ) ^ (-a))) ▸
      (mul_le_mul_of_nonneg_left (hle n hn1) (Real.rpow_nonneg hn_pos.le _)).trans_eq
        (by rw [mul_left_comm, ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, mul_one])
  have h_n_le : (n : ℝ) ≤ (C₂ / C₁) ^ (1 / δ) :=
    (by rw [← Real.rpow_mul hn_pos.le, mul_one_div_cancel hδ.ne', Real.rpow_one] :
      (n : ℝ) = ((n : ℝ) ^ δ) ^ (1 / δ)) ▸ Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le δ)
      ((le_div_iff₀ hC₁).mpr hmul) (one_div_pos.mpr hδ).le
  linarith

/-- Refutation of the lower bound with exponent `-(1 / (1 + α))` whenever `1 < α` and
`0 < c ≤ 1`. -/
theorem not_exists_pos_mul_rpow_le_hutterExpectedError_zipf_of_one_lt {c α : ℝ} (hα : 1 < α)
    (hc0 : 0 < c) (hc1 : c ≤ 1) : ¬ ∃ C₁ > 0, ∀ n : ℕ, 1 ≤ n →
      C₁ * (n : ℝ) ^ (-(1 / (1 + α))) ≤ hutterExpectedError (zipfFeatureProb c α) n := by
  rintro ⟨C₁, hC₁, hlb⟩; obtain ⟨C₂, hC₂, hub⟩ := exists_hutterExpectedError_zipf_le_mul_rpow
    (zero_lt_one.trans hα) hc0 hc1
  exact no_rpow_domination hC₁ hC₂
    (div_lt_div_of_pos_right hα (by linarith)) fun n hn ↦ (hlb n hn).trans (hub n hn)

/-- Refutation of the upper bound with exponent `-(1 / (1 + α))` whenever `0 < α < 1` and
`0 < c ≤ 1`. -/
theorem not_exists_hutterExpectedError_zipf_le_mul_rpow_of_lt_one {c α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hc0 : 0 < c) (hc1 : c ≤ 1) : ¬ ∃ C₂ > 0, ∀ n : ℕ, 1 ≤ n →
      hutterExpectedError (zipfFeatureProb c α) n ≤ C₂ * (n : ℝ) ^ (-(1 / (1 + α))) := by
  rintro ⟨C₂, hC₂, hub⟩; obtain ⟨C₁, hC₁, hlb⟩ :=
    exists_pos_mul_rpow_le_hutterExpectedError_zipf hα0 hc0 hc1
  exact no_rpow_domination hC₁ hC₂
    (div_lt_div_of_pos_right hα1 (by linarith)) fun n hn ↦ (hlb n hn).trans (hub n hn)

/-- Concrete counterexample on the normalized Zipf probability distribution (`α = 2`):
no positive constant `C₁` satisfies
`C₁ * n ^ (-(1 / 3)) ≤ hutterExpectedError (normalizedZipfProb 2) n` for all `n ≥ 1`. -/
theorem not_exists_pos_mul_rpow_le_hutterExpectedError_normalizedZipf_two : ¬ ∃ C₁ > 0,
    ∀ n : ℕ, 1 ≤ n → C₁ * (n : ℝ) ^ (-(1 / (1 + (2 : ℝ)))) ≤
      hutterExpectedError (normalizedZipfProb 2) n := by
  rw [normalizedZipfProb_eq_zipfFeatureProb]; have hz := one_le_riemannZeta_one_add_re
    (by norm_num : (0 : ℝ) < 2); exact
    not_exists_pos_mul_rpow_le_hutterExpectedError_zipf_of_one_lt (by norm_num) (one_div_pos.mpr
      (zero_lt_one.trans_le hz)) ((div_le_one (zero_lt_one.trans_le hz)).mpr hz)

/-- Concrete counterexample on the normalized Zipf probability distribution (`α = 1 / 2`):
no positive constant `C₂` satisfies
`hutterExpectedError (normalizedZipfProb (1 / 2)) n ≤ C₂ * n ^ (-(2 / 3))` for all `n ≥ 1`. -/
theorem not_exists_hutterExpectedError_normalizedZipf_le_mul_rpow_half : ¬ ∃ C₂ > 0,
    ∀ n : ℕ, 1 ≤ n → hutterExpectedError (normalizedZipfProb (1 / 2)) n ≤
      C₂ * (n : ℝ) ^ (-(1 / (1 + (1 / 2 : ℝ)))) := by
  rw [normalizedZipfProb_eq_zipfFeatureProb]; have hz := one_le_riemannZeta_one_add_re
    (by norm_num : (0 : ℝ) < 1 / 2); exact
    not_exists_hutterExpectedError_zipf_le_mul_rpow_of_lt_one (by norm_num) (by norm_num)
      (one_div_pos.mpr (zero_lt_one.trans_le hz)) ((div_le_one (zero_lt_one.trans_le hz)).mpr hz)

/-! ### Perfect Sample Memorization and Empirical `pass@k` -/

/-- A model with a memory map `memory : X → Y` that perfectly recalls the target label `labels i`
for every training sample `samples i` (`i : Fin n`). -/
@[ext] structure MemorizingModel (X Y : Type*) (n : ℕ) where
  /-- Stored memory map from inputs `X` to outputs `Y`. -/
  memory : X → Y
  /-- Indexed dataset of `n` training inputs. -/
  samples : Fin n → X
  /-- Ground-truth memorized labels corresponding to `samples`. -/
  labels : Fin n → Y
  /-- Perfect memorization condition on all `n` training samples. -/
  memorized : ∀ i, memory (samples i) = labels i

/-- Rewriting lemma for the memorization property of a `MemorizingModel`. -/
@[simp] theorem MemorizingModel.memorized_apply {X Y : Type*} {n : ℕ} (M : MemorizingModel X Y n)
    (i : Fin n) : M.memory (M.samples i) = M.labels i := M.memorized i

/-- Exact-match accuracy indicator `1` if `pred = target` and `0` otherwise. -/
def accuracyIndicator {Y : Type*} [DecidableEq Y] (target pred : Y) : ℝ :=
  if pred = target then 1 else 0

/-- Unfolding lemma for `accuracyIndicator`. -/
theorem accuracyIndicator_def {Y : Type*} [DecidableEq Y] (target pred : Y) :
    accuracyIndicator target pred = if pred = target then 1 else 0 := rfl

/-- Exact match gives indicator `1`. -/
@[simp] theorem accuracyIndicator_self {Y : Type*} [DecidableEq Y] (y : Y) :
    accuracyIndicator y y = 1 := ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)

/-- Mismatch gives indicator `0`. -/
@[simp] theorem accuracyIndicator_of_ne {Y : Type*} [DecidableEq Y] {target pred : Y}
    (h : pred ≠ target) : accuracyIndicator target pred = 0 :=
  ite_eq_right_iff.mpr fun heq ↦ False.elim (h heq)

/-- Complement indicator `1 - accuracyIndicator target pred`. -/
@[simp] theorem one_sub_accuracyIndicator {Y : Type*} [DecidableEq Y] (target pred : Y) :
    1 - accuracyIndicator target pred = if pred = target then 0 else 1 := by
  by_cases h : pred = target <;> simp [h]

/-- Nonnegativity of `accuracyIndicator`. -/
@[simp] theorem accuracyIndicator_nonneg {Y : Type*} [DecidableEq Y] (target pred : Y) :
    0 ≤ accuracyIndicator target pred := by by_cases h : pred = target <;> simp [h]

/-- Upper bound `accuracyIndicator target pred ≤ 1`. -/
@[simp] theorem accuracyIndicator_le_one {Y : Type*} [DecidableEq Y] (target pred : Y) :
    accuracyIndicator target pred ≤ 1 := by by_cases h : pred = target <;> simp [h]

/-- Empirical single-attempt accuracy of predictions `pred : Fin n → Y` against `M.labels`. -/
noncomputable def MemorizingModel.empiricalAccuracy {X Y : Type*} {n : ℕ}
    (M : MemorizingModel X Y n) [DecidableEq Y] (pred : Fin n → Y) : ℝ :=
  (∑ i : Fin n, accuracyIndicator (M.labels i) (pred i)) / (n : ℝ)

/-- Unfolding lemma for `MemorizingModel.empiricalAccuracy`. -/
theorem MemorizingModel.empiricalAccuracy_def {X Y : Type*} {n : ℕ} (M : MemorizingModel X Y n)
    [DecidableEq Y] (pred : Fin n → Y) : M.empiricalAccuracy pred =
    (∑ i : Fin n, accuracyIndicator (M.labels i) (pred i)) / (n : ℝ) := rfl

/-- Evaluating a `MemorizingModel`'s empirical accuracy directly on its `n ≥ 1` ground-truth
labels yields `1`. -/
@[simp] theorem MemorizingModel.empiricalAccuracy_labels {X Y : Type*} {n : ℕ}
    (M : MemorizingModel X Y n) [DecidableEq Y] (hn : 0 < n) :
    M.empiricalAccuracy M.labels = 1 := by
  rw [MemorizingModel.empiricalAccuracy_def]
  simp only [accuracyIndicator_self, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  exact div_self (Nat.cast_ne_zero.mpr hn.ne')

/-- Evaluating a `MemorizingModel`'s memory directly on its `n ≥ 1` training samples yields
empirical accuracy `1`. -/
theorem MemorizingModel.empiricalAccuracy_memory {X Y : Type*} {n : ℕ}
    (M : MemorizingModel X Y n) [DecidableEq Y] (hn : 0 < n) :
    M.empiricalAccuracy (fun i ↦ M.memory (M.samples i)) = 1 := by
  simp [hn]

/-- Empirical `pass@k` coverage across `n` samples with per-sample single-trial failure
probabilities `p : Fin n → ℝ`: `1 - (∑ i : Fin n, p i ^ k) / n`. -/
noncomputable def empPassAtK {n : ℕ} (p : Fin n → ℝ) (k : ℕ) : ℝ :=
  1 - (∑ i : Fin n, p i ^ k) / (n : ℝ)

/-- Unfolding lemma for `empPassAtK`. -/
theorem empPassAtK_def {n : ℕ} (p : Fin n → ℝ) (k : ℕ) :
    empPassAtK p k = 1 - (∑ i : Fin n, p i ^ k) / (n : ℝ) := rfl

/-- Scaled empirical `pass@k` coverage `A * empPassAtK p k` with maximal recall factor `A`. -/
noncomputable def scaledPassAtK {n : ℕ} (A : ℝ) (p : Fin n → ℝ) (k : ℕ) : ℝ := A * empPassAtK p k

/-- Unfolding lemma for `scaledPassAtK`. -/
theorem scaledPassAtK_def {n : ℕ} (A : ℝ) (p : Fin n → ℝ) (k : ℕ) :
    scaledPassAtK A p k = A * empPassAtK p k := rfl

/-- Unit scaling recovers `empPassAtK`. -/
@[simp] theorem scaledPassAtK_one {n : ℕ} (p : Fin n → ℝ) (k : ℕ) :
    scaledPassAtK 1 p k = empPassAtK p k := one_mul _

/-- Zero scaling vanishes identically. -/
@[simp] theorem scaledPassAtK_zero {n : ℕ} (p : Fin n → ℝ) (k : ℕ) :
    scaledPassAtK 0 p k = 0 := zero_mul _

/-- With `k = 0` inference attempts on `n ≥ 1` samples, `empPassAtK p 0 = 0`. -/
theorem empPassAtK_zero {n : ℕ} (p : Fin n → ℝ) (hn : 0 < n) : empPassAtK p 0 = 0 := by
  rw [empPassAtK_def]; simp only [pow_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_one]; rw [div_self (Nat.cast_ne_zero.mpr hn.ne'), sub_self]

/-- With `k = 1` inference attempt, `empPassAtK p 1 = 1 - (∑ i : Fin n, p i) / n`. -/
theorem empPassAtK_one {n : ℕ} (p : Fin n → ℝ) :
    empPassAtK p 1 = 1 - (∑ i : Fin n, p i) / (n : ℝ) := by simp [empPassAtK_def]

/-- Nonnegativity of `empPassAtK p k` when `0 ≤ p i ≤ 1` for all `i`. -/
theorem empPassAtK_nonneg {n : ℕ} {p : Fin n → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (k : ℕ) : 0 ≤ empPassAtK p k := by
  rw [empPassAtK_def, sub_nonneg]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
    exact (Finset.sum_le_sum fun i _ ↦ pow_le_one₀ (hp0 i) (hp1 i)).trans_eq (by simp)

/-- Upper bound `empPassAtK p k ≤ 1` when `0 ≤ p i` for all `i`. -/
theorem empPassAtK_le_one {n : ℕ} {p : Fin n → ℝ} (hp0 : ∀ i, 0 ≤ p i) (k : ℕ) :
    empPassAtK p k ≤ 1 := by
  rw [empPassAtK_def, sub_le_self_iff]; exact div_nonneg
    (Finset.sum_nonneg fun i _ ↦ pow_nonneg (hp0 i) k) (Nat.cast_nonneg n)

/-- Monotonicity of `empPassAtK p` in the number of attempts `k` when `p i ∈ [0, 1]`. -/
theorem empPassAtK_monotone_in_k {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    Monotone (empPassAtK p) := fun _ _ hk ↦ by
  rw [empPassAtK_def, empPassAtK_def, sub_le_sub_iff_left]; exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ ↦ pow_le_pow_of_le_one (hp i).1 (hp i).2 hk) (Nat.cast_nonneg n)

/-- Antitonicity of `empPassAtK p k` in the per-sample failure probabilities `p` (for `0 ≤ p`). -/
theorem empPassAtK_antitone_in_p {n : ℕ} {p q : Fin n → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hpq : p ≤ q) (k : ℕ) : empPassAtK q k ≤ empPassAtK p k := by
  rw [empPassAtK_def, empPassAtK_def, sub_le_sub_iff_left]; exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (hp0 i) (hpq i) k) (Nat.cast_nonneg n)

/-- Nonnegativity of `scaledPassAtK A p k` when `0 ≤ A` and `0 ≤ p i ≤ 1`. -/
theorem scaledPassAtK_nonneg {n : ℕ} {A : ℝ} (hA : 0 ≤ A) {p : Fin n → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (k : ℕ) :
    0 ≤ scaledPassAtK A p k := mul_nonneg hA (empPassAtK_nonneg hp0 hp1 k)

/-- Upper bound `scaledPassAtK A p k ≤ A` when `0 ≤ A` and `0 ≤ p i`. -/
theorem scaledPassAtK_le {n : ℕ} {A : ℝ} (hA : 0 ≤ A) {p : Fin n → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (k : ℕ) : scaledPassAtK A p k ≤ A := mul_le_of_le_one_right hA (empPassAtK_le_one hp0 k)

/-- Monotonicity of `scaledPassAtK A p` in `k` when `0 ≤ A` and `p i ∈ [0, 1]`. -/
theorem scaledPassAtK_monotone_in_k {n : ℕ} {A : ℝ} (hA : 0 ≤ A) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) : Monotone (scaledPassAtK A p) :=
  fun _ _ hk ↦ mul_le_mul_of_nonneg_left (empPassAtK_monotone_in_k hp hk) hA

/-- Finite sum of sequences converging to `0` converges to `0`. -/
private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) : Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Asymptotic limit `empPassAtK p k → 1` as `k → ∞` when `n ≥ 1` and `p i ∈ [0, 1)` for all
samples `i`. -/
theorem tendsto_empPassAtK_atTop {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Set.Ico (0 : ℝ) 1) : Tendsto (empPassAtK p) atTop (𝓝 1) := by
  have h_sum := tendsto_sum_finset Finset.univ (fun i k ↦ p i ^ k) fun i _ ↦
    tendsto_pow_atTop_nhds_zero_of_lt_one (hp i).1 (hp i).2
  have h1 : (1 : ℝ) = (n : ℝ) / (n : ℝ) := (div_self (Nat.cast_ne_zero.mpr hn.ne')).symm
  have h_sub := (tendsto_const_nhds (x := (n : ℝ) / (n : ℝ))).sub
    (by simpa using h_sum.div_const (n : ℝ)); rwa [← h1, sub_zero] at h_sub

/-- Asymptotic limit `scaledPassAtK A p k → A` as `k → ∞` when `n ≥ 1` and `p i ∈ [0, 1)`. -/
theorem tendsto_scaledPassAtK_atTop {n : ℕ} (hn : 0 < n) (A : ℝ) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Set.Ico (0 : ℝ) 1) : Tendsto (scaledPassAtK A p) atTop (𝓝 A) := by
  have h := (tendsto_empPassAtK_atTop hn hp).const_mul A; rw [mul_one] at h; exact h

/-! ### Measure-Theoretic Derivation over Independent Inference Trials -/

/-- Under `k` mutually independent inference trials for sample `i` with single-trial failure
probability `p i`, the probability that all `k` trials fail equals `ENNReal.ofReal (p i ^ k)`. -/
theorem prob_all_trials_fail {Ω Y : Type*} [MeasureSpace Ω]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {n k : ℕ} {p : Fin n → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    {y : Fin n → Y} {I : Fin k → Fin n → Ω → Y} (hindep : ∀ i, iIndepFun (fun t ω ↦ I t i ω) ℙ)
    (hprob : ∀ t i, ℙ {ω | I t i ω ≠ y i} = ENNReal.ofReal (p i)) (i : Fin n) :
    ℙ (⋂ t : Fin k, {ω | I t i ω ≠ y i}) = ENNReal.ofReal (p i ^ k) := by
  have hs_meas : ∀ t : Fin k, MeasurableSet[MeasurableSpace.comap (fun ω ↦ I t i ω)
      inferInstance] {ω | I t i ω ≠ y i} := fun t ↦ ⟨{y i}ᶜ, (measurableSet_singleton
        (y i)).compl, rfl⟩; rw [(hindep i).meas_iInter hs_meas]
  simp_rw [hprob _ i, Finset.prod_const, Finset.card_fin, ← ENNReal.ofReal_pow (hp0 i) k]

/-- Complement event probability: under `k` mutually independent trials with failure probability
`p i`, at least one trial succeeds with probability `ENNReal.ofReal (1 - p i ^ k)`. -/
theorem prob_exists_trial_succeeds {Ω Y : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n k : ℕ} {p : Fin n → ℝ} (hp0 : ∀ i, 0 ≤ p i) {y : Fin n → Y} {I : Fin k → Fin n → Ω → Y}
    (hmeas : ∀ t i, Measurable (I t i)) (hindep : ∀ i, iIndepFun (fun t ω ↦ I t i ω) ℙ)
    (hprob : ∀ t i, ℙ {ω | I t i ω ≠ y i} = ENNReal.ofReal (p i)) (i : Fin n) :
    ℙ {ω | ∃ t : Fin k, I t i ω = y i} = ENNReal.ofReal (1 - p i ^ k) := by
  have h_compl : {ω | ∃ t : Fin k, I t i ω = y i} =
      (⋂ t : Fin k, {ω | I t i ω ≠ y i})ᶜ := by ext ω; simp
  have h_meas_inter : MeasurableSet (⋂ t : Fin k, {ω | I t i ω ≠ y i}) := MeasurableSet.iInter
    fun t ↦ (measurableSet_singleton (y i)).compl.preimage (hmeas t i)
  rw [h_compl, prob_compl_eq_one_sub h_meas_inter, prob_all_trials_fail hp0 hindep hprob i,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (pow_nonneg (hp0 i) k)]

/-- Finite sum of integrable real-valued functions is integrable and its integral commutes with
the sum. -/
private lemma integrable_and_integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun ω ↦
      ∑ i ∈ s, f i ω) μ ∧ ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have ha_int := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]; exact ⟨ha_int.add hs_int, (integral_add ha_int
      hs_int).trans (by rw [hs_eq])⟩

/-- Expected empirical coverage over `k` independent inference attempts equals `empPassAtK p k`. -/
theorem expectation_empPassAtK_eq {Ω Y : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [DecidableEq Y] {n k : ℕ} (hn : 0 < n) {p : Fin n → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    {y : Fin n → Y} {I : Fin k → Fin n → Ω → Y} (hmeas : ∀ t i, Measurable (I t i))
    (hindep : ∀ i, iIndepFun (fun t ω ↦ I t i ω) ℙ)
    (hprob : ∀ t i, ℙ {ω | I t i ω ≠ y i} = ENNReal.ofReal (p i)) :
    ∫ ω, (1 - (∑ i : Fin n, ∏ t : Fin k, (1 - accuracyIndicator (y i) (I t i ω))) /
      (n : ℝ)) ∂ℙ = empPassAtK p k := by
  set E : Fin n → Set Ω := fun i ↦ ⋂ t : Fin k, {ω | I t i ω ≠ y i}
  have hE_meas : ∀ i : Fin n, MeasurableSet (E i) := fun i ↦ MeasurableSet.iInter fun t ↦
    (measurableSet_singleton (y i)).compl.preimage (hmeas t i)
  have h_prod_ind : ∀ (i : Fin n) (ω : Ω), ∏ t : Fin k, (1 - accuracyIndicator (y i) (I t i ω))
      = (E i).indicator (fun _ ↦ (1 : ℝ)) ω := fun i ω ↦ by
    by_cases hω : ω ∈ E i
    · rw [Set.indicator_of_mem hω]; simp [show ∀ t : Fin k, I t i ω ≠ y i by simpa [E] using hω]
    · rw [Set.indicator_of_notMem hω]; obtain ⟨t₀, ht₀⟩ : ∃ t : Fin k, I t i ω = y i := by
        by_contra hno; push Not at hno; exact hω (by simpa [E] using hno)
      exact Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp [ht₀])
  obtain ⟨hsum_int, hsum_eq⟩ := integrable_and_integral_sum_finset Finset.univ
    (fun i ω ↦ (E i).indicator (fun _ ↦ (1 : ℝ)) ω) fun i _ ↦
    (integrable_const (μ := ℙ) (1 : ℝ)).indicator (hE_meas i)
  have h1 : (1 : ℝ) = (n : ℝ) / (n : ℝ) := (div_self (Nat.cast_ne_zero.mpr hn.ne')).symm
  rw [show (fun ω ↦ 1 - (∑ i : Fin n, ∏ t : Fin k, (1 - accuracyIndicator (y i) (I t i ω))) /
      (n : ℝ)) = fun ω ↦ 1 - (∑ i : Fin n, (E i).indicator (fun _ ↦ (1 : ℝ)) ω) / (n : ℝ) from
      funext fun ω ↦ by simp_rw [h_prod_ind], integral_sub (integrable_const 1)
      (hsum_int.div_const (n : ℝ)), integral_const, smul_eq_mul, mul_one, probReal_univ.trans h1,
    integral_div, hsum_eq]
  have h_int_E : ∀ i : Fin n, ∫ ω, (E i).indicator (fun _ ↦ (1 : ℝ)) ω ∂ℙ = p i ^ k := fun i ↦ by
    change ∫ ω, (E i).indicator 1 ω ∂ℙ = p i ^ k; rw [integral_indicator_one (hE_meas i),
      Measure.real, prob_all_trials_fail hp0 hindep hprob i,
      ENNReal.toReal_ofReal (pow_nonneg (hp0 i) k)]
  simp_rw [h_int_E, empPassAtK_def, ← h1]

/-! ### Concrete Intended-Domain Witnesses -/

/-- Constructs a `MemorizingModel` on `EuclideanSpace ℝ (Fin 4)` from any injective family of
`n` feature vectors and corresponding `n` target vectors. -/
noncomputable def euclideanMemorizingModel (n : ℕ) (samples : Fin n → EuclideanSpace ℝ (Fin 4))
    (h_inj : Function.Injective samples) (labels : Fin n → EuclideanSpace ℝ (Fin 4)) :
    MemorizingModel (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) n where
  memory x := if h : ∃ i, samples i = x then labels h.choose else 0
  samples := samples; labels := labels
  memorized i := by
    split_ifs with h
    · exact congrArg labels (h_inj h.choose_spec)
    · exact False.elim (h ⟨i, rfl⟩)

/-- Unfolding lemma for `euclideanMemorizingModel`. -/
theorem euclideanMemorizingModel_def (n : ℕ) (samples : Fin n → EuclideanSpace ℝ (Fin 4))
    (h_inj : Function.Injective samples) (labels : Fin n → EuclideanSpace ℝ (Fin 4)) :
    (euclideanMemorizingModel n samples h_inj labels).memory =
      fun x ↦ if h : ∃ i, samples i = x then labels h.choose else 0 := rfl

/-- Sample projection of `euclideanMemorizingModel`. -/
@[simp] theorem euclideanMemorizingModel_samples (n : ℕ) (samples : Fin n → EuclideanSpace ℝ
    (Fin 4)) (h_inj : Function.Injective samples) (labels : Fin n → EuclideanSpace ℝ (Fin 4)) :
    (euclideanMemorizingModel n samples h_inj labels).samples = samples := rfl

/-- Label projection of `euclideanMemorizingModel`. -/
@[simp] theorem euclideanMemorizingModel_labels (n : ℕ) (samples : Fin n → EuclideanSpace ℝ
    (Fin 4)) (h_inj : Function.Injective samples) (labels : Fin n → EuclideanSpace ℝ (Fin 4)) :
    (euclideanMemorizingModel n samples h_inj labels).labels = labels := rfl

/-- Concrete 4-sample memorizing model on `EuclideanSpace ℝ (Fin 4)` mapping the four standard
orthonormal basis vectors `e_i` to `(i + 1) • e_i`. -/
noncomputable def euclideanMemorizingModel4 : MemorizingModel (EuclideanSpace ℝ (Fin 4))
    (EuclideanSpace ℝ (Fin 4)) 4 := euclideanMemorizingModel 4
  (fun i ↦ EuclideanSpace.single i (1 : ℝ)) (fun i j hij ↦ by
    by_contra hne; have hcoord := congrArg (fun v ↦ v i) hij
    rw [PiLp.single_apply, PiLp.single_apply] at hcoord; simp [hne] at hcoord)
  (fun i ↦ ((i.val + 1 : ℕ) : ℝ) • EuclideanSpace.single i (1 : ℝ))

/-- Distinct indices yield distinct training vectors in `euclideanMemorizingModel4`. -/
theorem euclideanMemorizingModel4_samples_ne {i j : Fin 4} (hij : i ≠ j) :
    euclideanMemorizingModel4.samples i ≠ euclideanMemorizingModel4.samples j := by
  intro h; have hcoord : (EuclideanSpace.single i (1 : ℝ)) i =
    (EuclideanSpace.single j (1 : ℝ)) i := congrArg (fun v ↦ v i) h
  rw [PiLp.single_apply, PiLp.single_apply] at hcoord; simp [hij] at hcoord

/-- Bernoulli probability measure on `Bool` assigning mass `1 - q` to `true` (success) and
`q` to `false` (failure). -/
noncomputable def bernoulliBoolMeasure (q : ℝ) : Measure Bool :=
  ENNReal.ofReal (1 - q) • Measure.dirac true + ENNReal.ofReal q • Measure.dirac false

/-- Unfolding lemma for `bernoulliBoolMeasure`. -/
theorem bernoulliBoolMeasure_def (q : ℝ) : bernoulliBoolMeasure q =
    ENNReal.ofReal (1 - q) • Measure.dirac true + ENNReal.ofReal q • Measure.dirac false := rfl

/-- Measure of `{true}` under `bernoulliBoolMeasure q`. -/
@[simp] theorem bernoulliBoolMeasure_singleton_true (q : ℝ) :
    bernoulliBoolMeasure q {true} = ENNReal.ofReal (1 - q) := by simp [bernoulliBoolMeasure_def]

/-- Measure of `{false}` under `bernoulliBoolMeasure q`. -/
@[simp] theorem bernoulliBoolMeasure_singleton_false (q : ℝ) :
    bernoulliBoolMeasure q {false} = ENNReal.ofReal q := by simp [bernoulliBoolMeasure_def]

/-- `bernoulliBoolMeasure q` is a probability measure whenever `q ∈ [0, 1]`. -/
theorem isProbabilityMeasure_bernoulliBoolMeasure {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure q) where
  measure_univ := by
    rw [bernoulliBoolMeasure_def, add_apply, smul_apply, smul_apply, measure_univ,
      measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hq1) hq0, sub_add_cancel, ENNReal.ofReal_one]

/-- Factor probability measure on `Bool` for trial-sample pair `(t, i)`. -/
private noncomputable def trialFactorMeasure {k n : ℕ} (p : Fin n → Set.Icc (0 : ℝ) 1)
    (e : Fin k × Fin n) : Measure Bool := bernoulliBoolMeasure (p e.2 : ℝ)

/-- Each factor `trialFactorMeasure p e` is a probability measure. -/
private instance instIsProbabilityMeasureTrialFactor {k n : ℕ} (p : Fin n → Set.Icc (0 : ℝ) 1)
    (e : Fin k × Fin n) : IsProbabilityMeasure (trialFactorMeasure p e) :=
  isProbabilityMeasure_bernoulliBoolMeasure (p e.2).2.1 (p e.2).2.2

/-- Helper bundling the `MeasureSpace` witness conclusion for `expectation_empPassAtK_eq`. -/
private theorem product_space_expectation_helper {n k : ℕ} (hn : 0 < n) (p : Fin n →
    Set.Icc (0 : ℝ) 1) (M : MemorizingModel (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))
    n) {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)] (I : Fin k → Fin n →
    Ω → EuclideanSpace ℝ (Fin 4)) (hmeas : ∀ t i, Measurable (I t i)) (hindep : ∀ i,
    iIndepFun (fun t ω ↦ I t i ω) ℙ) (hprob : ∀ t i, ℙ {ω | I t i ω ≠ M.labels i} =
    ENNReal.ofReal (p i : ℝ)) : (∀ t i, Measurable (I t i)) ∧ (∀ i, iIndepFun (fun t ω ↦
    I t i ω) ℙ) ∧ (∀ t i, ℙ {ω | I t i ω ≠ M.labels i} = ENNReal.ofReal (p i : ℝ)) ∧ (∫ ω, (1 -
    (∑ i : Fin n, ∏ t : Fin k, (1 - accuracyIndicator (M.labels i) (I t i ω))) / (n : ℝ)) ∂ℙ
    = empPassAtK (fun i ↦ (p i : ℝ)) k) :=
  ⟨hmeas, hindep, hprob, expectation_empPassAtK_eq hn (fun i ↦ (p i).2.1) hmeas hindep hprob⟩

/-- Explicit product probability space (`Measure.pi` of `bernoulliBoolMeasure`) with
`EuclideanSpace ℝ (Fin 4)` targets and `MemorizingModel` memory witnessing joint satisfiability of
all hypotheses and conclusions of `prob_all_trials_fail`, `prob_exists_trial_succeeds`, and
`expectation_empPassAtK_eq` for any `n ≥ 1`, `k : ℕ`, and `p : Fin n → Set.Icc (0 : ℝ) 1`. -/
theorem exists_iid_product_space_expectation_empPassAtK {n k : ℕ} (hn : 0 < n) (p : Fin n →
    Set.Icc (0 : ℝ) 1) (M : MemorizingModel (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))
    n) : ∃ (Ω : Type) (instMS : MeasureSpace Ω) (_ : @IsProbabilityMeasure Ω
    instMS.toMeasurableSpace ℙ) (I : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin 4)), (∀ t i,
    @Measurable Ω (EuclideanSpace ℝ (Fin 4)) instMS.toMeasurableSpace inferInstance (I t i)) ∧
    (∀ i, @ProbabilityTheory.iIndepFun Ω (Fin k) instMS.toMeasurableSpace (fun _ ↦
    EuclideanSpace ℝ (Fin 4)) (fun _ ↦ inferInstance) (fun t ω ↦ I t i ω) ℙ) ∧ (∀ t i,
    ℙ {ω | I t i ω ≠ M.labels i} = ENNReal.ofReal (p i : ℝ)) ∧ (@MeasureTheory.integral Ω ℝ
    inferInstance inferInstance instMS.toMeasurableSpace ℙ (fun ω ↦ 1 - (∑ i : Fin n,
    ∏ t : Fin k, (1 - accuracyIndicator (M.labels i) (I t i ω))) / (n : ℝ)) = empPassAtK
    (fun i ↦ (p i : ℝ)) k) := by
  let Ω := (Fin k × Fin n) → Bool; let μ : (Fin k × Fin n) → Measure Bool := trialFactorMeasure p
  let instMS : MeasureSpace Ω := ⟨Measure.pi μ⟩; have hprob_pi : @IsProbabilityMeasure Ω
    instMS.toMeasurableSpace ℙ := Measure.pi.instIsProbabilityMeasure μ
  let err : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 (1 : ℝ); have herr_ne : err ≠ 0 :=
    fun h ↦ by have h0 := congrArg (fun v ↦ v 0) h; rw [PiLp.single_apply] at h0; simp at h0
  let I : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin 4) := fun t i ω ↦
    if ω (t, i) then M.memory (M.samples i) else M.labels i + err
  have hmeas : ∀ t i, @Measurable Ω (EuclideanSpace ℝ (Fin 4)) instMS.toMeasurableSpace
      inferInstance (I t i) := fun t i ↦ (measurable_of_countable (fun b : Bool ↦
        if b then M.memory (M.samples i) else M.labels i + err)).comp (measurable_pi_apply (t, i))
  have hindep : ∀ i, @ProbabilityTheory.iIndepFun Ω (Fin k) instMS.toMeasurableSpace
      (fun _ ↦ EuclideanSpace ℝ (Fin 4)) (fun _ ↦ inferInstance) (fun t ω ↦ I t i ω) ℙ :=
    fun i ↦ ((ProbabilityTheory.iIndepFun_pi (μ := μ) fun _ ↦ measurable_id.aemeasurable).precomp
      (fun t₁ t₂ h ↦ (Prod.mk.inj h).1 : Function.Injective (fun t : Fin k ↦ (t, i)))).comp
      (fun _ b ↦ if b then M.memory (M.samples i) else M.labels i + err) (fun _ ↦
        measurable_of_countable _)
  have hprob : ∀ t i, (Measure.pi μ) {ω | I t i ω ≠ M.labels i} = ENNReal.ofReal (p i : ℝ) :=
    fun t i ↦ by
      have hset : {ω : Ω | I t i ω ≠ M.labels i} = (fun ω : Ω ↦ ω (t, i)) ⁻¹' {false} := by
        ext ω; cases h : ω (t, i) <;> simp [I, h, herr_ne]
      rw [hset, (measurePreserving_eval μ (t, i)).measure_preimage (measurableSet_singleton
        false).nullMeasurableSet]; exact bernoulliBoolMeasure_singleton_false (p i : ℝ)
  exact ⟨Ω, instMS, hprob_pi, I, @product_space_expectation_helper n k hn p M Ω instMS hprob_pi
    I hmeas hindep hprob⟩

end Papers.arxiv_2410_16377
