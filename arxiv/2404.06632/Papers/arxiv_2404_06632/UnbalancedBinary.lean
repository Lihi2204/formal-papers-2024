

/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Johnson, Lampros Gavalakis, Ioannis
   Kontoyiannis, "Relative entropy bounds for sampling with and without replacement",
   arXiv:2404.06632v1, https://arxiv.org/abs/2404.06632v1, DOI: https://doi.org/10.1017/jpr.2025.27.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06632.SamplingDistributions

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Inverse-Count Sums, Unbalanced Binary Limit, and Crossover

Inverse-count asymmetry quantities, exact relative entropy on the unbalanced binary urn
`(1, n - 1)`, its scaling limit, and the unique crossover fraction `s* ∈ (0.883, 0.884)` from the
introduction of Oliver Johnson, Lampros Gavalakis, and Ioannis Kontoyiannis,
*Relative entropy bounds for sampling with and without replacement* (arXiv:2404.06632v1).

All declarations reside in `namespace Papers.arxiv_2404_06632`.

## Main declarations

* `invCountSum1`, `invCountSum3`: inverse-count sums `Σ₁ = ∑ r, n / ℓ r` and
  `Σ₂ = ∑ r, (n / ℓ r) ^ 3`.
* `card_sq_le_invCountSum1`, `invCountSum1_const`, `invCountSum3_const`,
  `invCountSum1_le_of_forall_ge`, `invCountSum3_le_of_forall_ge`, `invCountSum1_lt_of_robinHood`,
  `invCountSum3_lt_of_robinHood`, `invCountSum1_unbalanced`, `invCountSum3_unbalanced`,
  `invCountSum1_unbalanced_ne_typographical`: extremal, bounded-proportion, Schur-convexity,
  unbalanced-urn, and counterexample identities for `invCountSum1` and `invCountSum3`.
* `samplingRelEntropy_fin_two_one`, `tendsto_samplingRelEntropy_fin_two_one`,
  `existsUnique_binaryCrossoverPoint`, `binaryCrossoverPoint`, `binaryCrossoverPoint_bounds`,
  `lt_unbalancedLimit_of_lt_binaryCrossoverPoint`, `unbalancedLimit_lt_of_binaryCrossoverPoint_lt`,
  `samplingRelEntropy_fin_two_pos`: exact unbalanced binary relative entropy, scaling limit, and
  crossover threshold.

## Source correspondence

`main.tex`:
* Equation (12), Remark 1, Remark 3 (Equation (13)), Remark 4: all declarations in this module.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped Topology

namespace Papers.arxiv_2404_06632

section InverseCountSums

variable {ι : Type*} [Fintype ι]

/-- First inverse-count sum `Σ₁(n, c, ℓ) = ∑ r, (∑ j, ℓ j) / ℓ r`. -/
def invCountSum1 (ℓ : ι → ℕ) : ℝ := ∑ r, (∑ j, (ℓ j : ℝ)) / (ℓ r : ℝ)

/-- Definitional formula for `invCountSum1`. -/
theorem invCountSum1_def (ℓ : ι → ℕ) : invCountSum1 ℓ = ∑ r, (∑ j, (ℓ j : ℝ)) / (ℓ r : ℝ) := (rfl)

/-- Third-power inverse-count sum `Σ₂(n, c, ℓ) = ∑ r, ((∑ j, ℓ j) / ℓ r) ^ 3`. -/
def invCountSum3 (ℓ : ι → ℕ) : ℝ := ∑ r, ((∑ j, (ℓ j : ℝ)) / (ℓ r : ℝ)) ^ 3

/-- Definitional formula for `invCountSum3`. -/
theorem invCountSum3_def (ℓ : ι → ℕ) :
    invCountSum3 ℓ = ∑ r, ((∑ j, (ℓ j : ℝ)) / (ℓ r : ℝ)) ^ 3 := (rfl)

/-- Cauchy–Schwarz / Jensen lower bound `c ^ 2 ≤ Σ₁(n, c, ℓ)` when all counts are positive. -/
theorem card_sq_le_invCountSum1 {ℓ : ι → ℕ} (hℓ : ∀ r, 0 < ℓ r) :
    (Fintype.card ι : ℝ) ^ 2 ≤ invCountSum1 ℓ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun r : ι ↦ √(ℓ r : ℝ)) (fun r : ι ↦ 1 / √(ℓ r : ℝ))
  have h1 : ∀ r : ι, √(ℓ r : ℝ) * (1 / √(ℓ r : ℝ)) = 1 := fun r ↦ by
    have : 0 < √(ℓ r : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hℓ r)); field_simp
  have hlhs : (∑ r : ι, √(ℓ r : ℝ) * (1 / √(ℓ r : ℝ))) ^ 2 = (Fintype.card ι : ℝ) ^ 2 := by
    simp_rw [h1]; simp
  have hrhs : (∑ r : ι, √(ℓ r : ℝ) ^ 2) * (∑ r : ι, (1 / √(ℓ r : ℝ)) ^ 2) = invCountSum1 ℓ := by
    simp_rw [Real.sq_sqrt (Nat.cast_nonneg _), div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [invCountSum1_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_one_div _ _
  linarith

/-- On a balanced urn with constant positive count `m`, `invCountSum1` attains `c ^ 2`. -/
theorem invCountSum1_const {m : ℕ} (hm : 0 < m) :
    invCountSum1 (fun _ : ι ↦ m) = (Fintype.card ι : ℝ) ^ 2 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [invCountSum1_def]; simp [hm0, sq]

/-- On a balanced urn with constant positive count `m`, `invCountSum3` attains `c ^ 4`. -/
theorem invCountSum3_const {m : ℕ} (hm : 0 < m) :
    invCountSum3 (fun _ : ι ↦ m) = (Fintype.card ι : ℝ) ^ 4 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [invCountSum3_def]; simp [hm0]; ring

/-- When every category has proportion at least `ε > 0`, `invCountSum1 ℓ ≤ c / ε`. -/
theorem invCountSum1_le_of_forall_ge {ℓ : ι → ℕ} {ε : ℝ} (hε : 0 < ε)
    (hℓ : ∀ r, ε * ∑ j, (ℓ j : ℝ) ≤ ℓ r) : invCountSum1 ℓ ≤ (Fintype.card ι : ℝ) / ε := by
  rw [invCountSum1_def]; set S : ℝ := ∑ j, (ℓ j : ℝ)
  rcases (show 0 ≤ S from Finset.sum_nonneg fun j _ ↦ Nat.cast_nonneg (ℓ j)).eq_or_lt with h0 | hSp
  · simp only [← h0, zero_div, Finset.sum_const_zero]; positivity
  · have hterm (r : ι) : S / (ℓ r : ℝ) ≤ 1 / ε := by
      refine (div_le_div_of_nonneg_left hSp.le (mul_pos hε hSp) (hℓ r)).trans_eq ?_
      field_simp [hSp.ne', hε.ne']
    exact (Finset.sum_le_sum fun r _ ↦ hterm r).trans_eq (by simp [div_eq_mul_inv])

/-- When every category has proportion at least `ε > 0`, `invCountSum3 ℓ ≤ c / ε ^ 3`. -/
theorem invCountSum3_le_of_forall_ge {ℓ : ι → ℕ} {ε : ℝ} (hε : 0 < ε)
    (hℓ : ∀ r, ε * ∑ j, (ℓ j : ℝ) ≤ ℓ r) : invCountSum3 ℓ ≤ (Fintype.card ι : ℝ) / ε ^ 3 := by
  rw [invCountSum3_def]; set S : ℝ := ∑ j, (ℓ j : ℝ)
  rcases (show 0 ≤ S from Finset.sum_nonneg fun j _ ↦ Nat.cast_nonneg (ℓ j)).eq_or_lt with h0 | hSp
  · simp only [← h0, zero_div, zero_pow (by norm_num : 3 ≠ 0), Finset.sum_const_zero]; positivity
  · have hterm (r : ι) : (S / (ℓ r : ℝ)) ^ 3 ≤ (1 / ε) ^ 3 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 3
      refine (div_le_div_of_nonneg_left hSp.le (mul_pos hε hSp) (hℓ r)).trans_eq ?_
      field_simp [hSp.ne', hε.ne']
    exact (Finset.sum_le_sum fun r _ ↦ hterm r).trans_eq (by simp [div_eq_mul_inv])

private lemma robinHood_sum_sub {ℓ₁ ℓ₂ : ι → ℕ} {i j : ι} (hij : i ≠ j)
    (hrest : ∀ r, r ≠ i → r ≠ j → ℓ₂ r = ℓ₁ r) (g : ℕ → ℝ) :
    ∑ r : ι, g (ℓ₁ r) - ∑ r : ι, g (ℓ₂ r) =
      (g (ℓ₁ i) + g (ℓ₁ j)) - (g (ℓ₂ i) + g (ℓ₂ j)) := by
  classical
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase Finset.univ (fun r ↦ g (ℓ₁ r)) (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) (fun r ↦ g (ℓ₁ r)) hj_mem,
    ← Finset.add_sum_erase Finset.univ (fun r ↦ g (ℓ₂ r)) (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) (fun r ↦ g (ℓ₂ r)) hj_mem]
  have heq : ∑ r ∈ (Finset.univ.erase i).erase j, g (ℓ₁ r) =
      ∑ r ∈ (Finset.univ.erase i).erase j, g (ℓ₂ r) := Finset.sum_congr rfl fun r hr ↦ by
    obtain ⟨hrj, hri⟩ := Finset.mem_erase.mp hr
    rw [hrest r (Finset.mem_erase.mp hri).1 hrj]
  linarith

/-- Strict Schur convexity of `invCountSum1` under a Robin-Hood transfer (`ℓ₁ i + d < ℓ₁ j`). -/
theorem invCountSum1_lt_of_robinHood {ℓ₁ ℓ₂ : ι → ℕ} {i j : ι} {d : ℕ}
    (hij : i ≠ j) (hd : 0 < d) (hi_pos : 0 < ℓ₁ i) (hgap : ℓ₁ i + d < ℓ₁ j)
    (hi : ℓ₂ i = ℓ₁ i + d) (hj : ℓ₂ j = ℓ₁ j - d) (hrest : ∀ r, r ≠ i → r ≠ j → ℓ₂ r = ℓ₁ r) :
    invCountSum1 ℓ₂ < invCountSum1 ℓ₁ := by
  have hd_le : d ≤ ℓ₁ j := by omega
  have hS_sub := robinHood_sum_sub hij hrest fun m ↦ (m : ℝ)
  rw [hi, hj, Nat.cast_add, Nat.cast_sub hd_le] at hS_sub
  have hS_eq : ∑ r : ι, (ℓ₂ r : ℝ) = ∑ r : ι, (ℓ₁ r : ℝ) := by linarith
  set S : ℝ := ∑ r : ι, (ℓ₁ r : ℝ)
  have hS_pos : 0 < S := lt_of_lt_of_le (Nat.cast_pos.mpr hi_pos)
    (Finset.single_le_sum (fun r _ ↦ Nat.cast_nonneg (ℓ₁ r)) (Finset.mem_univ i))
  have hdiff := robinHood_sum_sub hij hrest fun m ↦ S / (m : ℝ)
  rw [invCountSum1_def, invCountSum1_def, hS_eq]
  set a : ℝ := (ℓ₁ i : ℝ); set b : ℝ := (ℓ₁ j : ℝ); set δ : ℝ := (d : ℝ)
  have ha : 0 < a := Nat.cast_pos.mpr hi_pos
  have hδ : 0 < δ := Nat.cast_pos.mpr hd
  have hab : a + δ < b := by dsimp [a, b, δ]; exact_mod_cast hgap
  have hbd : 0 < b - δ := by linarith
  rw [hi, hj, Nat.cast_add, Nat.cast_sub hd_le] at hdiff
  have halg : (S / a + S / b) - (S / (a + δ) + S / (b - δ)) =
      S * δ * (a + b) * (b - a - δ) / (a * b * (a + δ) * (b - δ)) := by
    field_simp [ha.ne', (by linarith : b ≠ 0), (by linarith : a + δ ≠ 0), hbd.ne']; ring
  have hpos := div_pos (mul_pos (mul_pos (mul_pos hS_pos hδ) (by linarith : 0 < a + b))
    (by linarith : 0 < b - a - δ))
    (mul_pos (mul_pos (mul_pos ha (by linarith : 0 < b)) (by linarith : 0 < a + δ)) hbd)
  linarith

/-- Strict Schur convexity of `invCountSum3` under a Robin-Hood transfer (`ℓ₁ i + d < ℓ₁ j`). -/
theorem invCountSum3_lt_of_robinHood {ℓ₁ ℓ₂ : ι → ℕ} {i j : ι} {d : ℕ}
    (hij : i ≠ j) (hd : 0 < d) (hi_pos : 0 < ℓ₁ i) (hgap : ℓ₁ i + d < ℓ₁ j)
    (hi : ℓ₂ i = ℓ₁ i + d) (hj : ℓ₂ j = ℓ₁ j - d) (hrest : ∀ r, r ≠ i → r ≠ j → ℓ₂ r = ℓ₁ r) :
    invCountSum3 ℓ₂ < invCountSum3 ℓ₁ := by
  have hd_le : d ≤ ℓ₁ j := by omega
  have hS_sub := robinHood_sum_sub hij hrest fun m ↦ (m : ℝ)
  rw [hi, hj, Nat.cast_add, Nat.cast_sub hd_le] at hS_sub
  have hS_eq : ∑ r : ι, (ℓ₂ r : ℝ) = ∑ r : ι, (ℓ₁ r : ℝ) := by linarith
  set S : ℝ := ∑ r : ι, (ℓ₁ r : ℝ)
  have hS_pos : 0 < S := lt_of_lt_of_le (Nat.cast_pos.mpr hi_pos)
    (Finset.single_le_sum (fun r _ ↦ Nat.cast_nonneg (ℓ₁ r)) (Finset.mem_univ i))
  have hdiff := robinHood_sum_sub hij hrest fun m ↦ (S / (m : ℝ)) ^ 3
  rw [invCountSum3_def, invCountSum3_def, hS_eq]
  set a : ℝ := (ℓ₁ i : ℝ); set b : ℝ := (ℓ₁ j : ℝ); set δ : ℝ := (d : ℝ)
  have ha : 0 < a := Nat.cast_pos.mpr hi_pos
  have hδ : 0 < δ := Nat.cast_pos.mpr hd
  have hab_add : a + δ < b := by dsimp [a, b, δ]; exact_mod_cast hgap
  have hab : a < b - δ := by linarith
  rw [hi, hj, Nat.cast_add, Nat.cast_sub hd_le] at hdiff
  have hstep (x : ℝ) (hx : 0 < x) : 1 / x ^ 3 - 1 / (x + δ) ^ 3 =
      δ * (1 / (x ^ 3 * (x + δ)) + 1 / (x ^ 2 * (x + δ) ^ 2) + 1 / (x * (x + δ) ^ 3)) := by
    field_simp [hx.ne', (by linarith : x + δ ≠ 0)]; ring
  have hlt1 : 1 / ((b - δ) ^ 3 * b) < 1 / (a ^ 3 * (a + δ)) :=
    one_div_lt_one_div_of_lt (by positivity) (by gcongr)
  have hlt2 : 1 / ((b - δ) ^ 2 * b ^ 2) < 1 / (a ^ 2 * (a + δ) ^ 2) :=
    one_div_lt_one_div_of_lt (by positivity) (by gcongr)
  have hlt3 : 1 / ((b - δ) * b ^ 3) < 1 / (a * (a + δ) ^ 3) :=
    one_div_lt_one_div_of_lt (by positivity) (by gcongr)
  have hb_step := hstep (b - δ) (by linarith); rw [sub_add_cancel] at hb_step
  have hcub : 0 < (1 / a ^ 3 - 1 / (a + δ) ^ 3) - (1 / (b - δ) ^ 3 - 1 / b ^ 3) := by
    rw [hstep a ha, hb_step]; nlinarith
  have hrew : ((S / a) ^ 3 + (S / b) ^ 3) - ((S / (a + δ)) ^ 3 + (S / (b - δ)) ^ 3) =
      S ^ 3 * ((1 / a ^ 3 - 1 / (a + δ) ^ 3) - (1 / (b - δ) ^ 3 - 1 / b ^ 3)) := by
    simp_rw [div_pow, div_eq_mul_inv]; ring
  linarith [mul_pos (pow_pos hS_pos 3) hcub]

private lemma unbalanced_sum_eval {ℓ : ι → ℕ} {r₀ : ι} {n : ℕ} (hr₀ : ℓ r₀ = n - Fintype.card ι + 1)
    (hother : ∀ r, r ≠ r₀ → ℓ r = 1) (g : ℕ → ℝ) :
    ∑ r : ι, g (ℓ r) = g (n - Fintype.card ι + 1) + ((Fintype.card ι : ℝ) - 1) * g 1 := by
  classical
  rw [← Finset.add_sum_erase Finset.univ (fun r ↦ g (ℓ r)) (Finset.mem_univ r₀), hr₀,
    Finset.sum_congr rfl fun r hr ↦ by rw [hother r (Finset.mem_erase.mp hr).1], Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ, nsmul_eq_mul,
    Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨r₀⟩), Nat.cast_one]

/-- Exact evaluation of `invCountSum1` on `(1, ..., 1, n - c + 1)`:
`Σ₁ = (c - 1) * n + n / (n - c + 1)`. -/
theorem invCountSum1_unbalanced {ℓ : ι → ℕ} {r₀ : ι} {n : ℕ} (hc : Fintype.card ι ≤ n)
    (hr₀ : ℓ r₀ = n - Fintype.card ι + 1) (hother : ∀ r, r ≠ r₀ → ℓ r = 1) :
    invCountSum1 ℓ =
      ((Fintype.card ι : ℝ) - 1) * n + (n : ℝ) / ((n : ℝ) - Fintype.card ι + 1) := by
  have hS : ∑ j : ι, (ℓ j : ℝ) = n := by
    rw [unbalanced_sum_eval hr₀ hother fun m ↦ (m : ℝ), Nat.cast_add, Nat.cast_sub hc,
      Nat.cast_one]; ring
  rw [invCountSum1_def, hS, unbalanced_sum_eval hr₀ hother fun m ↦ (n : ℝ) / m,
    Nat.cast_add, Nat.cast_sub hc, Nat.cast_one, div_one]; ring

/-- Exact evaluation of `invCountSum3` on `(1, ..., 1, n - c + 1)`:
`Σ₂ = (c - 1) * n ^ 3 + (n / (n - c + 1)) ^ 3`. -/
theorem invCountSum3_unbalanced {ℓ : ι → ℕ} {r₀ : ι} {n : ℕ} (hc : Fintype.card ι ≤ n)
    (hr₀ : ℓ r₀ = n - Fintype.card ι + 1) (hother : ∀ r, r ≠ r₀ → ℓ r = 1) :
    invCountSum3 ℓ =
      ((Fintype.card ι : ℝ) - 1) * (n : ℝ) ^ 3 +
        ((n : ℝ) / ((n : ℝ) - Fintype.card ι + 1)) ^ 3 := by
  have hS : ∑ j : ι, (ℓ j : ℝ) = n := by
    rw [unbalanced_sum_eval hr₀ hother fun m ↦ (m : ℝ), Nat.cast_add, Nat.cast_sub hc,
      Nat.cast_one]; ring
  rw [invCountSum3_def, hS, unbalanced_sum_eval hr₀ hother fun m ↦ ((n : ℝ) / m) ^ 3,
    Nat.cast_add, Nat.cast_sub hc, Nat.cast_one, div_one]; ring

/-- Explicit counterexample at `n = 3, c = 2, ℓ = ![1, 2]` distinguishing
`invCountSum1 ℓ = (c - 1) * n + n / (n - c + 1)` from `(c - 1) * n + 1 / (n - c + 1)`. -/
theorem invCountSum1_unbalanced_ne_typographical :
    let ℓ : Fin 2 → ℕ := ![1, 2]
    (∑ i : Fin 2, ℓ i = 3) ∧ (∀ i : Fin 2, 1 ≤ ℓ i) ∧ ℓ 0 = 1 ∧
      ℓ 1 = 3 - Fintype.card (Fin 2) + 1 ∧
      invCountSum1 ℓ = (Fintype.card (Fin 2) - 1 : ℝ) * 3 +
        (3 : ℝ) / (3 - Fintype.card (Fin 2) + 1) ∧
      invCountSum1 ℓ ≠ (Fintype.card (Fin 2) - 1 : ℝ) * 3 +
        (1 : ℝ) / (3 - Fintype.card (Fin 2) + 1) := by
  refine ⟨by decide, fun i ↦ by fin_cases i <;> decide, rfl, rfl, ?_, ?_⟩
  · simpa using invCountSum1_unbalanced (ℓ := (![1, 2] : Fin 2 → ℕ)) (r₀ := 1) (n := 3)
      (by decide) rfl fun r hr ↦ by fin_cases r <;> simp_all
  · rw [invCountSum1_unbalanced (ℓ := (![1, 2] : Fin 2 → ℕ)) (r₀ := 1) (n := 3)
      (by decide) rfl fun r hr ↦ by fin_cases r <;> simp_all]
    norm_num

end InverseCountSums

/-- Exact relative entropy `D(n, k, (1, n - 1))` on `Fin 2` for `2 ≤ n` and `k ≤ n`:
`(1 - k / n) * log (1 - k / n) - k * (1 - 1 / n) * log (1 - 1 / n)`. -/
theorem samplingRelEntropy_fin_two_one {ℓ : Fin 2 → ℕ} {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n)
    (h0 : ℓ 0 = 1) (h1 : ℓ 1 = n - 1) :
    samplingRelEntropy ℓ k =
      (1 - (k : ℝ) / n) * Real.log (1 - (k : ℝ) / n) -
        (k : ℝ) * (1 - 1 / (n : ℝ)) * Real.log (1 - 1 / (n : ℝ)) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  have hsum_ℓ : ∑ i : Fin 2, ℓ i = n := by rw [Fin.sum_univ_two, h0, h1]; omega
  have hpos_ℓ : 0 < ∑ i : Fin 2, ℓ i := by omega
  rw [samplingRelEntropy_eq_sum (hsum_ℓ ▸ hk)]
  set H := multivariateHypergeometricMeasure ℓ k
  set B := urnWithReplacementMeasure ℓ k
  let s0 : Fin 2 → ℕ := ![0, k]; let s1 : Fin 2 → ℕ := ![1, k - 1]
  have hs01 : s0 ≠ s1 := fun h ↦ by simpa [s0, s1] using congrFun h 0
  trans H.real {s0} * Real.log (H.real {s0} / B.real {s0}) +
      H.real {s1} * Real.log (H.real {s1} / B.real {s1})
  · refine (Finset.sum_subset (s₁ := {s0, s1}) ?_ ?_).symm.trans (Finset.sum_pair hs01)
    · intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact Finset.mem_piAntidiag.mpr ⟨by simp [Fin.sum_univ_two, s0],
          fun _ _ ↦ Finset.mem_univ _⟩
      · exact Finset.mem_piAntidiag.mpr ⟨by simp [Fin.sum_univ_two, s1]; omega,
          fun _ _ ↦ Finset.mem_univ _⟩
    · intro s hs hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hs_sum : ∑ i, s i = k := (Finset.mem_piAntidiag.mp hs).1
      have hsum_s : s 0 + s 1 = k := by simpa [Fin.sum_univ_two] using hs_sum
      have hs0_ge2 : 2 ≤ s 0 := by
        by_contra hlt; interval_cases hs0_val : s 0
        · have hs1_val : s 1 = k := by omega
          exact hnot.1 (funext fun i ↦ by fin_cases i <;> simp [s0, hs0_val, hs1_val])
        · have hs1_val : s 1 = k - 1 := by omega
          exact hnot.2 (funext fun i ↦ by fin_cases i <;> simp [s1, hs0_val, hs1_val])
      rw [multivariateHypergeometricMeasure_real_singleton, ite_eq_left hs_sum, Fin.prod_univ_two,
        h0, Nat.choose_eq_zero_of_lt (by omega : 1 < s 0)]; simp
  have hn_nz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_r : (∑ j : Fin 2, (ℓ j : ℝ)) = n := mod_cast hsum_ℓ
  have hcnz : (n.choose k : ℝ) ≠ 0 := mod_cast Nat.choose_ne_zero hk
  have hp : 0 < (1 : ℝ) - 1 / n := by
    have : (2 : ℝ) ≤ n := mod_cast hn; rw [sub_pos, div_lt_one (by positivity)]; linarith
  have h_n1_div : ((n - 1 : ℕ) : ℝ) / n = 1 - 1 / (n : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_div, div_self hn_nz]
  have hHs0 : H.real {s0} = 1 - (k : ℝ) / n := by
    rw [multivariateHypergeometricMeasure_real_singleton,
      ite_eq_left (by simp [Fin.sum_univ_two, s0]), hsum_ℓ, Fin.prod_univ_two, h0, h1]
    simp only [s0, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.choose_zero_right, Nat.cast_one,
      one_mul]
    have hnat := Nat.choose_mul_succ_eq (n - 1) k; rw [Nat.sub_add_cancel (by omega)] at hnat
    have hc : ((n - 1).choose k : ℝ) * n = (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) := mod_cast hnat
    rw [Nat.cast_sub hk] at hc; field_simp [hcnz, hn_nz]; linarith
  have hBs0 : B.real {s0} = (1 - 1 / (n : ℝ)) ^ k := by
    have hsp := Nat.multinomial_spec Finset.univ s0
    simp only [Fin.prod_univ_two, Fin.sum_univ_two, s0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Nat.factorial_zero, one_mul, zero_add] at hsp
    rw [urnWithReplacementMeasure_real_singleton hpos_ℓ,
      ite_eq_left (by simp [Fin.sum_univ_two, s0]), (Nat.mul_eq_left (Nat.factorial_ne_zero k)).mp
        hsp, Fin.prod_univ_two, h1, hsum_r, h_n1_div]; simp [s0]
  have hHs1 : H.real {s1} = (k : ℝ) / n := by
    rw [multivariateHypergeometricMeasure_real_singleton,
      ite_eq_left (by simp [Fin.sum_univ_two, s1]; omega), hsum_ℓ, Fin.prod_univ_two, h0, h1]
    simp only [s1, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.choose_self, Nat.cast_one,
      one_mul]
    have hnat := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
    rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel hk1] at hnat
    have hid : (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) = (n.choose k : ℝ) * k := mod_cast hnat
    field_simp [hcnz, hn_nz]; linarith
  have hBs1 : B.real {s1} = ((k : ℝ) / n) * (1 - 1 / (n : ℝ)) ^ (k - 1) := by
    have hsp := Nat.multinomial_spec Finset.univ s1
    simp only [Fin.prod_univ_two, Fin.sum_univ_two, s1, Matrix.cons_val_zero, Matrix.cons_val_one,
      Nat.factorial_one, one_mul, Nat.add_sub_of_le hk1] at hsp
    have hfk : k.factorial = (k - 1).factorial * k := by
      rcases k with _ | k; · omega
      simp [Nat.factorial_succ, mul_comm]
    rw [urnWithReplacementMeasure_real_singleton hpos_ℓ,
      ite_eq_left (by simp [Fin.sum_univ_two, s1]; omega),
      Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) (hsp.trans hfk), Fin.prod_univ_two, h0, h1,
      hsum_r, h_n1_div]
    simp only [s1, Matrix.cons_val_zero, Matrix.cons_val_one, pow_one, Nat.cast_one]; ring
  rw [hHs0, hBs0, hHs1, hBs1]
  rcases hk.eq_or_lt with rfl | hk_lt
  · rw [div_self hn_nz, sub_self, zero_mul, zero_add, one_mul, one_mul,
      one_div ((1 - 1 / (k : ℝ)) ^ _), Real.log_inv, Real.log_pow, Nat.cast_sub hk1, Nat.cast_one]
    field_simp [hn_nz]; ring
  · have h1kn : 0 < 1 - (k : ℝ) / n := by
      rw [sub_pos, div_lt_one (by positivity)]; exact_mod_cast hk_lt
    have hkn_pos : 0 < (k : ℝ) / n := by positivity
    rw [Real.log_div h1kn.ne' (pow_pos hp k).ne', Real.log_pow, div_mul_cancel_left₀ hkn_pos.ne',
      Real.log_inv, Real.log_pow, Nat.cast_sub hk1, Nat.cast_one]; field_simp [hn_nz]; ring

/-- Scaling limit `D(n, k_n, (1, n - 1)) → s + (1 - s) * log (1 - s)` as `n → ∞` and
`k_n / n → s ∈ [0, 1)`. -/
theorem tendsto_samplingRelEntropy_fin_two_one {ℓ : ℕ → Fin 2 → ℕ} {k : ℕ → ℕ} {s : ℝ}
    (h0 : ∀ n, ℓ n 0 = 1) (h1 : ∀ n, ℓ n 1 = n - 1) (hs : s ∈ Ico 0 1)
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ samplingRelEntropy (ℓ n) (k n)) atTop
      (𝓝 (s + (1 - s) * Real.log (1 - s))) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      samplingRelEntropy (ℓ n) (k n) =
        (1 - (k n : ℝ) / n) * Real.log (1 - (k n : ℝ) / n) +
          ((k n : ℝ) / n) * (1 - 1 / (n : ℝ)) * (-(n : ℝ) * Real.log (1 - 1 / (n : ℝ))) := by
    filter_upwards [eventually_ge_atTop 2, hk.eventually (gt_mem_nhds hs.2)] with n hn2 hlt
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [samplingRelEntropy_fin_two_one hn2 (Nat.le_of_lt (mod_cast (div_lt_one hn_pos).mp hlt))
      (h0 n) (h1 n)]; field_simp [hn_pos.ne']; ring
  rw [tendsto_congr' hev, add_comm s _]; refine Tendsto.add ?_ ?_
  · have hsub : Tendsto (fun n : ℕ ↦ 1 - (k n : ℝ) / n) atTop (𝓝 (1 - s)) :=
      tendsto_const_nhds.sub hk
    exact hsub.mul ((Real.continuousAt_log (sub_pos.mpr hs.2).ne').tendsto.comp hsub)
  · have h1n : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
    have hnlog : Tendsto (fun n : ℕ ↦ -(n : ℝ) * Real.log (1 - 1 / (n : ℝ))) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using h1n.inv₀ one_ne_zero :
          Tendsto (fun n : ℕ ↦ ((1 : ℝ) - 1 / (n : ℝ))⁻¹) atTop (𝓝 1)) ?_ ?_
      · filter_upwards [eventually_ge_atTop 2] with n hn2
        have hn_pos : (0 : ℝ) < n := by positivity
        have hu : 0 < 1 - 1 / (n : ℝ) := by
          have : (2 : ℝ) ≤ n := mod_cast hn2; rw [sub_pos, div_lt_one hn_pos]; linarith
        have := mul_le_mul_of_nonpos_left (Real.log_le_sub_one_of_pos hu) (neg_nonpos.mpr hn_pos.le)
        nlinarith [mul_one_div_cancel hn_pos.ne']
      · filter_upwards [eventually_ge_atTop 2] with n hn2
        have hn_pos : (0 : ℝ) < n := by positivity
        have hn1_nz : (n : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ n := mod_cast hn2; linarith
        have hu : 0 < 1 - 1 / (n : ℝ) := by
          have : (2 : ℝ) ≤ n := mod_cast hn2; rw [sub_pos, div_lt_one hn_pos]; linarith
        have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hu); rw [Real.log_inv] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hn_pos.le
        have hident : (n : ℝ) * ((1 - 1 / (n : ℝ))⁻¹ - 1) = ((1 : ℝ) - 1 / (n : ℝ))⁻¹ := by
          field_simp [hn_pos.ne', hu.ne', hn1_nz]; ring
        linarith
    simpa using (hk.mul h1n).mul hnlog

private def crossoverAux (x : ℝ) : ℝ := 3 * (1 - x) / (2 * x + 1) + Real.log x

private lemma crossoverGap_eq_mul {s : ℝ} (hs : s < 3 / 2) :
    (s + (1 - s) * Real.log (1 - s)) - (1 / 2) * (-Real.log (1 - s) - s) =
      ((3 - 2 * s) / 2) * crossoverAux (1 - s) := by
  have hne : 3 - 2 * s ≠ 0 := by linarith
  rw [crossoverAux, sub_sub_cancel, show 2 * (1 - s) + 1 = 3 - 2 * s by ring, mul_add,
    show (3 - 2 * s) / 2 * (3 * s / (3 - 2 * s)) = 3 * s / 2 by
      rw [div_mul_div_comm, mul_comm (3 - 2 * s), mul_div_mul_right _ _ hne]]
  ring

private lemma hasDerivAt_crossoverAux {x : ℝ} (hx : 0 < x) :
    HasDerivAt crossoverAux ((4 * x - 1) * (x - 1) / (x * (2 * x + 1) ^ 2)) x := by
  have hd_num : HasDerivAt (fun y : ℝ ↦ 3 * (1 - y)) (-3) x := by
    simpa using ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).const_mul 3
  have hd_den : HasDerivAt (fun y : ℝ ↦ 2 * y + 1) 2 x := by
    simpa using ((hasDerivAt_id x).const_mul 2).add_const 1
  have h2x : 2 * x + 1 ≠ 0 := by positivity
  refine ((hd_num.div hd_den h2x).add (Real.hasDerivAt_log hx.ne')).congr_deriv ?_
  field_simp [hx.ne', h2x]; ring

private lemma crossoverAux_sign {xStar x : ℝ} (hxs : xStar ∈ Ioo (29 / 250 : ℝ) (117 / 1000))
    (hx0 : crossoverAux xStar = 0) :
    (x ∈ Ioo 0 xStar → crossoverAux x < 0) ∧ (x ∈ Ioo xStar 1 → 0 < crossoverAux x) := by
  have hmono : StrictMonoOn crossoverAux (Ioc 0 (1 / 4)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (1 / 4))
      (ContinuousOn.add (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦ by linarith [hy.1])
        (Real.continuousOn_log.mono fun y hy ↦ hy.1.ne')) fun y hy ↦ ?_
    rw [interior_Ioc] at hy; rw [(hasDerivAt_crossoverAux hy.1).deriv]
    exact div_pos (mul_pos_of_neg_of_neg (by linarith [hy.2]) (by linarith [hy.2]))
      (mul_pos hy.1 (sq_pos_of_pos (by linarith [hy.1])))
  have hxs_mem : xStar ∈ Ioc 0 (1 / 4) := ⟨by linarith [hxs.1], by linarith [hxs.2]⟩
  refine ⟨fun hx ↦ hx0 ▸ hmono ⟨hx.1, by linarith [hx.2, hxs.2]⟩ hxs_mem hx.2, fun hx ↦ ?_⟩
  rcases lt_or_ge x (1 / 4) with hlt | hge
  · exact hx0 ▸ hmono hxs_mem ⟨by linarith [hxs.1, hx.1], hlt.le⟩ hx.1
  · have hanti : StrictAntiOn crossoverAux (Icc (1 / 4) 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc (1 / 4) 1)
        (ContinuousOn.add (ContinuousOn.div (by fun_prop) (by fun_prop)
          fun y hy ↦ by linarith [hy.1])
          (Real.continuousOn_log.mono fun y hy ↦ ne_of_gt (by linarith [hy.1]))) fun y hy ↦ ?_
      rw [interior_Icc] at hy; have hy0 : 0 < y := by linarith [hy.1]
      rw [(hasDerivAt_crossoverAux hy0).deriv]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith [hy.1]) (by linarith [hy.2]))
        (mul_pos hy0 (sq_pos_of_pos (by linarith [hy0])))
    exact (show crossoverAux 1 = 0 by simp [crossoverAux]) ▸
      hanti ⟨hge, hx.2.le⟩ ⟨by norm_num, le_rfl⟩ hx.2

private lemma exists_crossoverAux_root :
    ∃ xStar ∈ Ioo (29 / 250 : ℝ) (117 / 1000 : ℝ), crossoverAux xStar = 0 := by
  have hneg : crossoverAux (29 / 250) < 0 := by
    have hexp : Real.exp (663 / 308) < 250 / 29 := by
      rw [show (663 / 308 : ℝ) = 1 + 1 + 47 / 308 by norm_num, Real.exp_add, Real.exp_add]
      have he1 := Real.exp_one_lt_d9
      have hb := (Real.exp_bound' (x := 47 / 308) (by norm_num) (by norm_num) (n := 3)
        (by norm_num)).trans (by norm_num [Finset.sum_range_succ, Nat.factorial] : _ ≤ (1.166 : ℝ))
      have hp1 := mul_lt_mul'' he1 he1 (Real.exp_pos 1).le (Real.exp_pos 1).le
      exact (mul_le_mul hp1.le hb (Real.exp_pos _).le (by norm_num)).trans_lt (by norm_num)
    have hlog := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
    have hinv : Real.log (29 / 250) = -Real.log (250 / 29) := by rw [← Real.log_inv]; norm_num
    rw [crossoverAux]; linarith
  have hpos : 0 < crossoverAux (117 / 1000) := by
    have hexp : (1000 / 117 : ℝ) < Real.exp (2649 / 1234) := by
      rw [show (2649 / 1234 : ℝ) = 1 + 1 + 181 / 1234 by norm_num, Real.exp_add, Real.exp_add]
      have he1 := Real.exp_one_gt_d9
      have hb : (1.157 : ℝ) ≤ Real.exp (181 / 1234) :=
        (by norm_num [Finset.sum_range_succ, Nat.factorial] :
          (1.157 : ℝ) ≤ ∑ m ∈ Finset.range 3, (181 / 1234 : ℝ) ^ m / m.factorial).trans
          (Real.sum_le_exp_of_nonneg (by norm_num) 3)
      exact (by norm_num : (1000 / 117 : ℝ) < 2.7182818283 * 2.7182818283 * 1.157).trans_le
        (mul_le_mul (mul_le_mul he1.le he1.le (by norm_num) (Real.exp_pos 1).le) hb
          (by norm_num) (mul_pos (Real.exp_pos 1) (Real.exp_pos 1)).le)
    have hlog := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp
    have hinv : Real.log (117 / 1000) = -Real.log (1000 / 117) := by rw [← Real.log_inv]; norm_num
    rw [crossoverAux]; linarith
  have hcont : ContinuousOn crossoverAux (Icc (29 / 250) (117 / 1000)) :=
    ContinuousOn.add (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ by linarith [hx.1])
      (Real.continuousOn_log.mono fun x hx ↦ ne_of_gt (by linarith [hx.1]))
  rcases intermediate_value_Icc (by norm_num) hcont ⟨hneg.le, hpos.le⟩ with ⟨x, hx, hx0⟩
  have hne1 : x ≠ 29 / 250 := fun h ↦ (h ▸ hx0 ▸ hneg).false
  have hne2 : x ≠ 117 / 1000 := fun h ↦ (h ▸ hx0 ▸ hpos).false
  exact ⟨x, ⟨lt_of_le_of_ne hx.1 hne1.symm, lt_of_le_of_ne hx.2 hne2⟩, hx0⟩

/-- Existence and uniqueness of the crossover sampling fraction `s* ∈ (0, 1)` where
`s + (1 - s) * log (1 - s) = (1 / 2) * (-log (1 - s) - s)`. -/
theorem existsUnique_binaryCrossoverPoint :
    ∃! sStar : ℝ, sStar ∈ Ioo 0 1 ∧
      sStar + (1 - sStar) * Real.log (1 - sStar) = (1 / 2) * (-Real.log (1 - sStar) - sStar) := by
  obtain ⟨xStar, hxs, hx0⟩ := exists_crossoverAux_root
  have heq_iff {s : ℝ} (hs : s ∈ Ioo 0 1) :
      (s + (1 - s) * Real.log (1 - s) = (1 / 2) * (-Real.log (1 - s) - s)) ↔
        crossoverAux (1 - s) = 0 := by
    rw [← sub_eq_zero, crossoverGap_eq_mul (by linarith [hs.2]), mul_eq_zero]
    exact ⟨fun h ↦ h.resolve_left (by linarith [hs.2]), Or.inr⟩
  have hs_mem : 1 - xStar ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hxs.2], by linarith [hxs.1]⟩
  refine ⟨1 - xStar, ⟨hs_mem, (heq_iff hs_mem).mpr (by simpa using hx0)⟩, fun s ⟨hsI, hseq⟩ ↦ ?_⟩
  have hs0 : crossoverAux (1 - s) = 0 := (heq_iff hsI).mp hseq
  rcases lt_trichotomy (1 - s) xStar with hlt | heq | hgt
  · exact (((crossoverAux_sign hxs hx0).1 ⟨by linarith [hsI.2], hlt⟩).ne hs0).elim
  · linarith
  · exact (((crossoverAux_sign hxs hx0).2 ⟨hgt, by linarith [hsI.1]⟩).ne' hs0).elim

/-- The unique crossover sampling fraction `s* ∈ (0, 1)` where
`s* + (1 - s*) * log (1 - s*) = (1 / 2) * (-log (1 - s*) - s*)`. -/
def binaryCrossoverPoint : ℝ := existsUnique_binaryCrossoverPoint.choose

/-- Definitional characterization of `binaryCrossoverPoint` via `ExistsUnique.choose`. -/
theorem binaryCrossoverPoint_def :
    binaryCrossoverPoint = existsUnique_binaryCrossoverPoint.choose := (rfl)

/-- `binaryCrossoverPoint` lies in `(0, 1)` and satisfies the crossover equation. -/
theorem binaryCrossoverPoint_spec :
    binaryCrossoverPoint ∈ Ioo 0 1 ∧
      binaryCrossoverPoint + (1 - binaryCrossoverPoint) * Real.log (1 - binaryCrossoverPoint) =
        (1 / 2) * (-Real.log (1 - binaryCrossoverPoint) - binaryCrossoverPoint) :=
  existsUnique_binaryCrossoverPoint.choose_spec.1

private lemma binaryCrossoverPoint_eq_one_sub {xStar : ℝ}
    (hxs : xStar ∈ Ioo (29 / 250 : ℝ) (117 / 1000)) (hx0 : crossoverAux xStar = 0) :
    binaryCrossoverPoint = 1 - xStar := by
  refine (existsUnique_binaryCrossoverPoint.choose_spec.2 (1 - xStar)
    ⟨⟨by linarith [hxs.2], by linarith [hxs.1]⟩, ?_⟩).symm
  have hgap := crossoverGap_eq_mul (s := 1 - xStar) (by linarith [hxs.1])
  simp only [sub_sub_cancel, hx0, mul_zero] at hgap ⊢; linarith

/-- Tight numerical enclosure `0.883 < binaryCrossoverPoint < 0.884`. -/
theorem binaryCrossoverPoint_bounds :
    0.883 < binaryCrossoverPoint ∧ binaryCrossoverPoint < 0.884 := by
  obtain ⟨xStar, hxs, hx0⟩ := exists_crossoverAux_root
  rw [binaryCrossoverPoint_eq_one_sub hxs hx0]; constructor <;> linarith [hxs.1, hxs.2]

/-- On `(0, binaryCrossoverPoint)`, the unbalanced binary limit strictly exceeds the balanced
limit `(1 / 2) * (-log (1 - s) - s)`. -/
theorem lt_unbalancedLimit_of_lt_binaryCrossoverPoint {s : ℝ}
    (hs : s ∈ Ioo 0 binaryCrossoverPoint) :
    (1 / 2) * (-Real.log (1 - s) - s) < s + (1 - s) * Real.log (1 - s) := by
  obtain ⟨xStar, hxs, hx0⟩ := exists_crossoverAux_root
  have heq := binaryCrossoverPoint_eq_one_sub hxs hx0
  have h1s : 1 - s ∈ Ioo xStar 1 := ⟨by linarith [hs.1, hs.2], by linarith [hs.1]⟩
  have hpos := mul_pos (show 0 < (3 - 2 * s) / 2 by linarith [hs.2, hxs.1])
    ((crossoverAux_sign hxs hx0).2 h1s)
  linarith [crossoverGap_eq_mul (s := s) (by linarith [hs.2, hxs.1])]

/-- On `(binaryCrossoverPoint, 1)`, the unbalanced binary limit is strictly smaller than the
balanced limit `(1 / 2) * (-log (1 - s) - s)`. -/
theorem unbalancedLimit_lt_of_binaryCrossoverPoint_lt {s : ℝ}
    (hs : s ∈ Ioo binaryCrossoverPoint 1) :
    s + (1 - s) * Real.log (1 - s) < (1 / 2) * (-Real.log (1 - s) - s) := by
  obtain ⟨xStar, hxs, hx0⟩ := exists_crossoverAux_root
  have heq := binaryCrossoverPoint_eq_one_sub hxs hx0
  have h1s : 1 - s ∈ Ioo 0 xStar := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hneg := mul_neg_of_pos_of_neg (show 0 < (3 - 2 * s) / 2 by linarith [hs.2])
    ((crossoverAux_sign hxs hx0).1 h1s)
  linarith [crossoverGap_eq_mul (s := s) (by linarith [hs.2])]

/-- Non-vacuity witness: drawing `2` balls from a balanced binary urn `![1, 1]` has strictly
positive relative entropy `Real.log 2 > 0`. -/
theorem samplingRelEntropy_fin_two_pos : 0 < samplingRelEntropy ![1, 1] 2 := by
  rw [samplingRelEntropy_fin_two_one (n := 2) le_rfl le_rfl rfl rfl]; push_cast
  rw [show (1 - (2 : ℝ) / 2) * Real.log (1 - (2 : ℝ) / 2) -
      2 * (1 - 1 / (2 : ℝ)) * Real.log (1 - 1 / (2 : ℝ)) = Real.log 2 by
    rw [show (1 - 1 / (2 : ℝ)) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]; norm_num]
  exact Real.log_pos one_lt_two

end Papers.arxiv_2404_06632
