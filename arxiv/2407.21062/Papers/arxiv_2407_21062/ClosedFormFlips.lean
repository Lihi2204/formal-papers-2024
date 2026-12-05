module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bahram Alidaee, Haibo Wang, Lutfu S. Sua,
   Wade W. Liu, "Hybrid Heuristic Algorithms for Adiabatic Quantum Machine Learning Models",
   arXiv:2407.21062, https://arxiv.org/abs/2407.21062. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21062.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed-Form 1-Flip and `r`-Flip Formulas (`arXiv:2407.21062`, Section 2)

Formalizes the closed-form objective-difference and discrete-derivative update formulas for
1-flip and `r`-flip moves from Section 2 of Bahram Alidaee, Haibo Wang, Lutfu S. Sua, and
Wade W. Liu, *Hybrid Heuristic Algorithms for Adiabatic Quantum Machine Learning Models*
(`arXiv:2407.21062`).

## Main results

- `eq7_rFlip_change`: closed-form `r`-flip objective change `Δf` (Section 2, Eq. 7).
- `fact1_oneFlip_change`: Fact 1 / Eq. (4) 1-flip objective change (Section 2).
- `eq5_isOneFlipLocalOpt_iff_cases`, `eq5_isOneFlipLocalOpt_iff_imp`: 1-flip local optimality
  characterizations (Sections 2–3, Eq. 5).
- `eq6_oneFlip_deriv_update_lt`, `eq6_oneFlip_deriv_update_gt`,
  `eq6_oneFlip_deriv_update_self`: 1-flip derivative updates (Section 2, Eq. 6).
- `eq8_rFlip_deriv_update_not_mem`, `eq8_rFlip_deriv_update`: `r`-flip derivative updates
  (Section 2, Eq. 8).
- `eq10_rFlip_change_alt`, `eq10_twoFlip_change_alt`: reduced-derivative `E'` formulations of
  `Δf` (Section 2, Eqs. 9–10).
-/

public section

namespace Papers.arxiv_2407_21062

/-! ### Closed-Form `r`-Flip and 1-Flip Objective Change (Eq. 7 & Fact 1) -/

/-- **Equation (7)** (Section 2, `paper.tex`): closed-form objective function change under flipping
a subset `S ⊆ Fin n` of coordinates (in particular, an `r`-flip when `|S| = r`):
`f(x') - f(x) = ∑_{i ∈ S} (x'_i - x_i) E(x_i) +`
`∑_{i,j ∈ S, i < j} (x'_i - x_i)(x'_j - x_j) q_{i,j}`. -/
theorem eq7_rFlip_change {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (x : Fin n → Bool) (S : Finset (Fin n)) :
    quboObj Q (flipSet x S) - quboObj Q x =
      (∑ i ∈ S, flipDelta (x i) * quboDeriv Q x i) + rFlipQuadTerm Q x S := by
  let δ : Fin n → ℝ := fun i ↦ if i ∈ S then flipDelta (x i) else 0
  have hbit : ∀ i : Fin n, bitVal (flipSet x S i) = bitVal (x i) + δ i := by
    intro i
    by_cases hi : i ∈ S
    · simp only [flipSet_apply_mem _ hi, δ, hi, ite_true]
      exact (bitVal_add_flipDelta (x i)).symm
    · simp only [flipSet_apply_not_mem _ hi, δ, hi, ite_false, add_zero]
  rw [quboObj_eq_sum_orderedPairs hQ (flipSet x S), quboObj_eq_sum_orderedPairs hQ x]
  have hlin :
      (∑ i : Fin n, Q i i * bitVal (flipSet x S i)) - (∑ i : Fin n, Q i i * bitVal (x i)) =
        ∑ i : Fin n, δ i * Q i i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hbit i]
    ring
  have hquad :
      (∑ p ∈ orderedPairs (Finset.univ : Finset (Fin n)),
          Q p.1 p.2 * bitVal (flipSet x S p.1) * bitVal (flipSet x S p.2)) -
        (∑ p ∈ orderedPairs (Finset.univ : Finset (Fin n)),
          Q p.1 p.2 * bitVal (x p.1) * bitVal (x p.2)) =
        (∑ p ∈ orderedPairs (Finset.univ : Finset (Fin n)),
            δ p.1 * (Q p.1 p.2 * bitVal (x p.2))) +
          (∑ p ∈ orderedPairs (Finset.univ : Finset (Fin n)),
            δ p.2 * (Q p.1 p.2 * bitVal (x p.1))) +
          ∑ p ∈ orderedPairs (Finset.univ : Finset (Fin n)),
            δ p.1 * δ p.2 * Q p.1 p.2 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hbit p.1, hbit p.2]
    ring
  have hcross₁ :
      (∑ p ∈ orderedPairs (Finset.univ : Finset (Fin n)),
          δ p.1 * (Q p.1 p.2 * bitVal (x p.2))) =
        ∑ i : Fin n, δ i * ∑ j ∈ Finset.univ.filter (i < ·), Q i j * bitVal (x j) := by
    rw [sum_orderedPairs_eq_sum_filter_gt Finset.univ (fun i j ↦ δ i * (Q i j * bitVal (x j)))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  have hcross₂ :
      (∑ p ∈ orderedPairs (Finset.univ : Finset (Fin n)),
          δ p.2 * (Q p.1 p.2 * bitVal (x p.1))) =
        ∑ i : Fin n, δ i * ∑ j ∈ Finset.univ.filter (· < i), Q j i * bitVal (x j) := by
    rw [sum_orderedPairs_eq_sum_filter_lt Finset.univ (fun j i ↦ δ i * (Q j i * bitVal (x j)))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  have hderiv_sum :
      (∑ i : Fin n, δ i * Q i i) +
          (∑ i : Fin n, δ i * ∑ j ∈ Finset.univ.filter (i < ·), Q i j * bitVal (x j)) +
          (∑ i : Fin n, δ i * ∑ j ∈ Finset.univ.filter (· < i), Q j i * bitVal (x j)) =
        ∑ i ∈ S, flipDelta (x i) * quboDeriv Q x i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hrew :
        (∑ i : Fin n,
            (δ i * Q i i +
              δ i * ∑ j ∈ Finset.univ.filter (i < ·), Q i j * bitVal (x j) +
              δ i * ∑ j ∈ Finset.univ.filter (· < i), Q j i * bitVal (x j))) =
          ∑ i : Fin n, if i ∈ S then flipDelta (x i) * quboDeriv Q x i else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [quboDeriv_eq]
      by_cases hi : i ∈ S
      · simp only [δ, hi, ite_true]
        ring
      · simp only [δ, hi, ite_false, zero_mul, add_zero]
    rw [hrew, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext i
    simp
  have hquad_S :
      (∑ p ∈ orderedPairs (Finset.univ : Finset (Fin n)), δ p.1 * δ p.2 * Q p.1 p.2) =
        rFlipQuadTerm Q x S := by
    rw [rFlipQuadTerm_eq]
    have hsub : orderedPairs S ⊆ orderedPairs (Finset.univ : Finset (Fin n)) := by
      intro p hp
      rw [mem_orderedPairs_iff] at hp ⊢
      exact ⟨Finset.mem_univ _, Finset.mem_univ _, hp.2.2⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      rcases mem_orderedPairs_iff.mp hp with ⟨h1, h2, _⟩
      simp only [δ, h1, h2, ite_true]
    · intro p hp hnot
      have hlt : p.1 < p.2 := (mem_orderedPairs_iff.mp hp).2.2
      by_cases h1 : p.1 ∈ S
      · have h2 : p.2 ∉ S := fun h2 ↦ hnot (mem_orderedPairs_iff.mpr ⟨h1, h2, hlt⟩)
        simp only [δ, h1, h2, ite_true, ite_false, mul_zero, zero_mul]
      · simp only [δ, h1, ite_false, zero_mul]
  calc
    (∑ i : Fin n, Q i i * bitVal (flipSet x S i)) +
        (∑ p ∈ orderedPairs (Finset.univ : Finset (Fin n)),
          Q p.1 p.2 * bitVal (flipSet x S p.1) * bitVal (flipSet x S p.2)) -
        ((∑ i : Fin n, Q i i * bitVal (x i)) +
          ∑ p ∈ orderedPairs (Finset.univ : Finset (Fin n)),
            Q p.1 p.2 * bitVal (x p.1) * bitVal (x p.2))
      = ((∑ i : Fin n, Q i i * bitVal (flipSet x S i)) -
            (∑ i : Fin n, Q i i * bitVal (x i))) +
          ((∑ p ∈ orderedPairs (Finset.univ : Finset (Fin n)),
              Q p.1 p.2 * bitVal (flipSet x S p.1) * bitVal (flipSet x S p.2)) -
            (∑ p ∈ orderedPairs (Finset.univ : Finset (Fin n)),
              Q p.1 p.2 * bitVal (x p.1) * bitVal (x p.2))) := by ring
    _ = (∑ i : Fin n, δ i * Q i i) +
          ((∑ i : Fin n, δ i * ∑ j ∈ Finset.univ.filter (i < ·), Q i j * bitVal (x j)) +
            (∑ i : Fin n, δ i * ∑ j ∈ Finset.univ.filter (· < i), Q j i * bitVal (x j)) +
            rFlipQuadTerm Q x S) := by rw [hlin, hquad, hcross₁, hcross₂, hquad_S]
    _ = ((∑ i : Fin n, δ i * Q i i) +
          (∑ i : Fin n, δ i * ∑ j ∈ Finset.univ.filter (i < ·), Q i j * bitVal (x j)) +
          (∑ i : Fin n, δ i * ∑ j ∈ Finset.univ.filter (· < i), Q j i * bitVal (x j))) +
          rFlipQuadTerm Q x S := by ring
    _ = (∑ i ∈ S, flipDelta (x i) * quboDeriv Q x i) + rFlipQuadTerm Q x S := by rw [hderiv_sum]

/-- **Fact 1 / Equation (4)** (Section 2, `paper.tex`): flipping the `i`-th coordinate changes the
objective function by `Δf = (x'_i - x_i) E(x_i)`. -/
theorem fact1_oneFlip_change {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (x : Fin n → Bool) (i : Fin n) :
    quboObj Q (flipOne x i) - quboObj Q x = flipDelta (x i) * quboDeriv Q x i := by
  have h := eq7_rFlip_change hQ x {i}
  rw [flipSet_singleton, Finset.sum_singleton, rFlipQuadTerm_eq, orderedPairs_singleton,
    Finset.sum_empty, add_zero] at h
  exact h

/-- Fact 1 written explicitly with `1 - 2 x_i` (Section 2, Eq. 4). -/
theorem fact1_oneFlip_change_one_sub_two {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (x : Fin n → Bool) (i : Fin n) :
    quboObj Q (flipOne x i) - quboObj Q x = (1 - 2 * bitVal (x i)) * quboDeriv Q x i := by
  rw [fact1_oneFlip_change hQ x i, flipDelta_eq_one_sub_two_mul]

/-! ### 1-Flip Local Optimality Characterizations (Eq. 5) -/

/-- A binary vector `x` is 1-flip locally optimal iff `(x'_i - x_i) E(x_i) ≤ 0` for every `i`. -/
theorem isOneFlipLocalOpt_iff_flipDelta_mul_nonpos {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (x : Fin n → Bool) :
    IsOneFlipLocalOpt Q x ↔ ∀ i : Fin n, flipDelta (x i) * quboDeriv Q x i ≤ 0 := by
  rw [isOneFlipLocalOpt_iff]
  refine forall_congr' fun i ↦ ?_
  rw [← sub_nonpos, fact1_oneFlip_change hQ x i]

/-- **Equation (5)** (Section 2, `paper.tex`): `x` is 1-flip locally optimal iff for every
coordinate
`i`, either `x_i = 0` with `E(x_i) ≤ 0`, or `x_i = 1` with `E(x_i) ≥ 0`. -/
theorem eq5_isOneFlipLocalOpt_iff_cases {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (x : Fin n → Bool) :
    IsOneFlipLocalOpt Q x ↔
      ∀ i : Fin n,
        (x i = false ∧ quboDeriv Q x i ≤ 0) ∨ (x i = true ∧ 0 ≤ quboDeriv Q x i) := by
  rw [isOneFlipLocalOpt_iff_flipDelta_mul_nonpos hQ]
  refine forall_congr' fun i ↦ ?_
  cases hx : x i <;> simp

/-- Implication form of Equation (5) (Section 3, `paper.tex`): `x` is 1-flip locally optimal iff
`(x_i = 0 → E(x_i) ≤ 0)` and `(x_i = 1 → E(x_i) ≥ 0)` for every `i`. -/
theorem eq5_isOneFlipLocalOpt_iff_imp {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (x : Fin n → Bool) :
    IsOneFlipLocalOpt Q x ↔
      ∀ i : Fin n,
        (x i = false → quboDeriv Q x i ≤ 0) ∧ (x i = true → 0 ≤ quboDeriv Q x i) := by
  rw [eq5_isOneFlipLocalOpt_iff_cases hQ]
  refine forall_congr' fun i ↦ ?_
  cases hx : x i <;> simp

/-! ### 1-Flip and `r`-Flip Derivative Updates (Eqs. 6 & 8) -/

/-- **Equation (6), case `j < i`** (Section 2, `paper.tex`): flipping coordinate `i` updates
`E(x_j)` by `q_{j,i} (x'_i - x_i)`. -/
theorem eq6_oneFlip_deriv_update_lt {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool)
    {i j : Fin n} (hji : j < i) :
    quboDeriv Q (flipOne x i) j = quboDeriv Q x j + Q j i * flipDelta (x i) := by
  rw [quboDeriv_eq, quboDeriv_eq]
  have hlt :
      (∑ k ∈ Finset.univ.filter (· < j), Q k j * bitVal (flipOne x i k)) =
        ∑ k ∈ Finset.univ.filter (· < j), Q k j * bitVal (x k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k < j := (Finset.mem_filter.mp hk).2
    have hki : k ≠ i := ne_of_lt (lt_trans hkj hji)
    rw [flipOne_apply_ne _ hki]
  have hmem : i ∈ Finset.univ.filter (j < ·) := by simp [hji]
  have hgt :
      (∑ k ∈ Finset.univ.filter (j < ·), Q j k * bitVal (flipOne x i k)) =
        (∑ k ∈ Finset.univ.filter (j < ·), Q j k * bitVal (x k)) + Q j i * flipDelta (x i) := by
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
    have herase :
        (∑ k ∈ (Finset.univ.filter (j < ·)).erase i, Q j k * bitVal (flipOne x i k)) =
          ∑ k ∈ (Finset.univ.filter (j < ·)).erase i, Q j k * bitVal (x k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [flipOne_apply_ne _ (Finset.mem_erase.mp hk).1]
    rw [herase, flipOne_apply_self, flipDelta_eq_sub]
    ring
  rw [hlt, hgt]
  ring

/-- **Equation (6), case `j > i`** (Section 2, `paper.tex`): flipping coordinate `i` updates
`E(x_j)` by `q_{i,j} (x'_i - x_i)`. -/
theorem eq6_oneFlip_deriv_update_gt {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool)
    {i j : Fin n} (hij : i < j) :
    quboDeriv Q (flipOne x i) j = quboDeriv Q x j + Q i j * flipDelta (x i) := by
  rw [quboDeriv_eq, quboDeriv_eq]
  have hgt :
      (∑ k ∈ Finset.univ.filter (j < ·), Q j k * bitVal (flipOne x i k)) =
        ∑ k ∈ Finset.univ.filter (j < ·), Q j k * bitVal (x k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hjk : j < k := (Finset.mem_filter.mp hk).2
    have hki : k ≠ i := ne_of_gt (lt_trans hij hjk)
    rw [flipOne_apply_ne _ hki]
  have hmem : i ∈ Finset.univ.filter (· < j) := by simp [hij]
  have hlt :
      (∑ k ∈ Finset.univ.filter (· < j), Q k j * bitVal (flipOne x i k)) =
        (∑ k ∈ Finset.univ.filter (· < j), Q k j * bitVal (x k)) + Q i j * flipDelta (x i) := by
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
    have herase :
        (∑ k ∈ (Finset.univ.filter (· < j)).erase i, Q k j * bitVal (flipOne x i k)) =
          ∑ k ∈ (Finset.univ.filter (· < j)).erase i, Q k j * bitVal (x k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [flipOne_apply_ne _ (Finset.mem_erase.mp hk).1]
    rw [herase, flipOne_apply_self, flipDelta_eq_sub]
    ring
  rw [hlt, hgt]
  ring

/-- **Equation (6), case `j = i`** (Section 2, `paper.tex`): flipping coordinate `i` leaves
`E(x_i)` unchanged because `E(x_i)` does not depend on `x_i`. -/
theorem eq6_oneFlip_deriv_update_self {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool)
    (i : Fin n) : quboDeriv Q (flipOne x i) i = quboDeriv Q x i := by
  rw [quboDeriv_eq, quboDeriv_eq]
  have hlt :
      (∑ k ∈ Finset.univ.filter (· < i), Q k i * bitVal (flipOne x i k)) =
        ∑ k ∈ Finset.univ.filter (· < i), Q k i * bitVal (x k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [flipOne_apply_ne _ (ne_of_lt (Finset.mem_filter.mp hk).2)]
  have hgt :
      (∑ k ∈ Finset.univ.filter (i < ·), Q i k * bitVal (flipOne x i k)) =
        ∑ k ∈ Finset.univ.filter (i < ·), Q i k * bitVal (x k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [flipOne_apply_ne _ (ne_of_gt (Finset.mem_filter.mp hk).2)]
  rw [hlt, hgt]

/-- **Equation (8), unified form (in particular `j ∈ S`)** (Section 2, `paper.tex`):
flipping `S` updates `E(x_j)` by `∑_{i ∈ S \ {j}} (x'_i - x_i) q_{i,j}` for every `j`. -/
theorem eq8_rFlip_deriv_update {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (x : Fin n → Bool) (S : Finset (Fin n)) (j : Fin n) :
    quboDeriv Q (flipSet x S) j =
      quboDeriv Q x j + ∑ i ∈ S.erase j, flipDelta (x i) * Q i j := by
  rw [quboDeriv_eq_sum_erase hQ (flipSet x S) j, quboDeriv_eq_sum_erase hQ x j]
  have hdiff :
      (∑ i ∈ Finset.univ.erase j, Q j i * bitVal (flipSet x S i)) -
        (∑ i ∈ Finset.univ.erase j, Q j i * bitVal (x i)) =
        ∑ i ∈ S.erase j, flipDelta (x i) * Q i j := by
    rw [← Finset.sum_sub_distrib]
    have hsub : S.erase j ⊆ Finset.univ.erase j :=
      Finset.erase_subset_erase j (Finset.subset_univ S)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiS : i ∈ S := (Finset.mem_erase.mp hi).2
      rw [flipSet_apply_mem _ hiS, hQ.apply i j, flipDelta_eq_sub]
      ring
    · intro i hi hnot
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      have hiS : i ∉ S := fun hmem ↦ hnot (Finset.mem_erase.mpr ⟨hij, hmem⟩)
      rw [flipSet_apply_not_mem _ hiS]
      ring
  linarith

/-- **Equation (8), case `j ∉ S`** (Section 2, `paper.tex`): flipping `S` updates `E(x_j)` by
`∑_{i ∈ S} (x'_i - x_i) q_{i,j}`. -/
theorem eq8_rFlip_deriv_update_not_mem {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (x : Fin n → Bool) (S : Finset (Fin n)) {j : Fin n} (hj : j ∉ S) :
    quboDeriv Q (flipSet x S) j = quboDeriv Q x j + ∑ i ∈ S, flipDelta (x i) * Q i j := by
  rw [eq8_rFlip_deriv_update hQ x S j, Finset.erase_eq_of_notMem hj]

/-! ### Reduced-Derivative `E'` Formulation (Eqs. 9 & 10) -/

/-- **Equation (10)** (Section 2, `paper.tex`): general subset identity expressing `Δf` in terms of
the reduced derivative `E'_S(x_i) = E(x_i) - q_i - ∑_{j ∈ S \ {i}} q_{i,j} x_j` and the lower
sum `j ∈ S, j ≤ i` (using `q_{i,i} = q_i`). -/
theorem eq10_rFlip_change_alt {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (x : Fin n → Bool) (S : Finset (Fin n)) :
    quboObj Q (flipSet x S) - quboObj Q x =
      ∑ i ∈ S,
        ((1 - 2 * bitVal (x i)) * setReducedDeriv Q x S i +
          ∑ j ∈ S.filter (· ≤ i), (1 - bitVal (x i) - bitVal (x j)) * Q i j) := by
  rw [eq7_rFlip_change hQ x S]
  have hinner :
      ∀ i ∈ S,
        (1 - 2 * bitVal (x i)) * setReducedDeriv Q x S i +
            ∑ j ∈ S.filter (· ≤ i), (1 - bitVal (x i) - bitVal (x j)) * Q i j =
          flipDelta (x i) * quboDeriv Q x i -
            (∑ j ∈ S.erase i, (1 - 2 * bitVal (x i)) * bitVal (x j) * Q i j) +
            ∑ j ∈ S.filter (· < i), (1 - bitVal (x i) - bitVal (x j)) * Q i j := by
    intro i hi
    have hsplit : S.filter (· ≤ i) = insert i (S.filter (· < i)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hj, hji⟩
        rcases eq_or_lt_of_le hji with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hj, hlt⟩
      · rintro (rfl | ⟨hj, hlt⟩)
        · exact ⟨hi, le_refl _⟩
        · exact ⟨hj, le_of_lt hlt⟩
    have hnotmem : i ∉ S.filter (· < i) := by simp
    rw [hsplit, Finset.sum_insert hnotmem, setReducedDeriv_eq, flipDelta_eq_one_sub_two_mul,
      mul_sub, mul_sub, Finset.mul_sum]
    have hsum_eq :
        (∑ j ∈ S.erase i, (1 - 2 * bitVal (x i)) * (Q i j * bitVal (x j))) =
          ∑ j ∈ S.erase i, (1 - 2 * bitVal (x i)) * bitVal (x j) * Q i j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum_eq]
    ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hpair_sub :
      (∑ i ∈ S, ∑ j ∈ S.erase i, (1 - 2 * bitVal (x i)) * bitVal (x j) * Q i j) =
        ∑ p ∈ orderedPairs S,
          ((1 - 2 * bitVal (x p.1)) * bitVal (x p.2) +
            (1 - 2 * bitVal (x p.2)) * bitVal (x p.1)) * Q p.1 p.2 := by
    rw [sum_erase_eq_sum_orderedPairs_add_swap S
      (fun i j ↦ (1 - 2 * bitVal (x i)) * bitVal (x j) * Q i j)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hQ.apply p.1 p.2]
    ring
  have hlower :
      (∑ i ∈ S, ∑ j ∈ S.filter (· < i), (1 - bitVal (x i) - bitVal (x j)) * Q i j) =
        ∑ p ∈ orderedPairs S, (1 - bitVal (x p.1) - bitVal (x p.2)) * Q p.1 p.2 := by
    rw [← sum_orderedPairs_eq_sum_filter_lt S
      (fun j i ↦ (1 - bitVal (x i) - bitVal (x j)) * Q i j)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hQ.apply p.1 p.2]
    ring
  rw [hpair_sub, hlower, rFlipQuadTerm_eq]
  have hquad_eq :
      (∑ p ∈ orderedPairs S, (1 - bitVal (x p.1) - bitVal (x p.2)) * Q p.1 p.2) -
        (∑ p ∈ orderedPairs S,
          ((1 - 2 * bitVal (x p.1)) * bitVal (x p.2) +
            (1 - 2 * bitVal (x p.2)) * bitVal (x p.1)) * Q p.1 p.2) =
        ∑ p ∈ orderedPairs S, flipDelta (x p.1) * flipDelta (x p.2) * Q p.1 p.2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [flipDelta_eq_one_sub_two_mul, flipDelta_eq_one_sub_two_mul]
    ring
  linarith

/-- **Equations (9) and (10), explicit 2-flip specialization** (Section 2, `paper.tex`):
for `i < j`, `Δf` on `S = {i, j}` expressed directly using the pairwise reduced derivatives
`pairReducedDeriv Q x i j = E(x_i) - q_i - q_{i,j} x_j` and
`pairReducedDeriv Q x j i = E(x_j) - q_j - q_{i,j} x_i`. -/
theorem eq10_twoFlip_change_alt {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (x : Fin n → Bool) {i j : Fin n} (hij : i < j) :
    quboObj Q (flipSet x {i, j}) - quboObj Q x =
      ((1 - 2 * bitVal (x i)) * pairReducedDeriv Q x i j + (1 - 2 * bitVal (x i)) * Q i i) +
        ((1 - 2 * bitVal (x j)) * pairReducedDeriv Q x j i +
          (1 - bitVal (x j) - bitVal (x i)) * Q i j +
          (1 - 2 * bitVal (x j)) * Q j j) := by
  have hne : i ≠ j := ne_of_lt hij
  rw [eq10_rFlip_change_alt hQ x {i, j}, Finset.sum_pair hne,
    setReducedDeriv_pair_left Q x hne, setReducedDeriv_pair_right Q x hne]
  have hfi : ({i, j} : Finset (Fin n)).filter (· ≤ i) = {i} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hk⟩
      · rfl
      · exact (not_le_of_gt hij hk).elim
    · rintro rfl
      exact ⟨Or.inl rfl, le_refl _⟩
  have hfj : ({i, j} : Finset (Fin n)).filter (· ≤ j) = {i, j} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro (rfl | rfl)
    · exact le_of_lt hij
    · exact le_refl _
  rw [hfi, hfj, Finset.sum_singleton, Finset.sum_pair hne, hQ.apply i j]
  ring

end Papers.arxiv_2407_21062

end
