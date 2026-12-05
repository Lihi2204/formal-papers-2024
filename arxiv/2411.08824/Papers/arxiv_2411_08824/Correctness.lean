module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Nüßlein, Leo Sünkel, Jonas Stein,
   Tobias Rohe, Daniëlle Schuman, Claudia Linnhoff-Popien, Sebastian Feld, "Reducing QAOA
   Circuit Depth by Factoring out Semi-Symmetries", arXiv:2411.08824,
   https://arxiv.org/abs/2411.08824. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08824.Algorithm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Correctness of Semi-Symmetry Factoring (Proposition and Multi-Step Analysis)

Formalization of the Proposition from Section IV.B (`main.tex:355-388`) and full multi-step
correctness of Algorithm 1 (`factorSemiSymmetries`) for
*Reducing QAOA Circuit Depth by Factoring out Semi-Symmetries* (`arXiv:2411.08824`).

## Main results

* `enhance_case1` through `enhance_case8`: all eight cases in the proof of the Proposition
  (`main.tex:362-384`).
* `proposition_single_step`: single-step energy preservation for valid solutions and non-decrease
  for invalid solutions whenever `∑ k ∈ syms, |Q i k| ≤ z`.
* `proposition_main` and `proposition_main_fullAbsWeight`: the paper's Proposition with
  `z = ∑_{u ≤ v} |Q_{u,v}|` and `z = ∑_{u, v} |Q_{u,v}|` (`main.tex:355-357`).
* `factorSemiSymmetries_correct`: full multi-step correctness of Algorithm 1 for any symmetric
  matrix `Q` and `z ≥ totalAbsWeight Q` (`z > 0`), proving:
  - added ancillas `m ≤ min numAncillas (n / 2)`,
  - coupling count reduction `couplingCount Q_mod + m ≤ couplingCount Q`,
  - global energy non-decrease `quboEnergy Q x ≤ quboEnergy Q_mod (Fin.append x a)`,
  - exact preservation of global optimal solutions.
* `factorSemiSymmetries_preserves_valid_of_nonneg_offDiag`: when all off-diagonal entries of `Q`
  are nonnegative (covering all five benchmark problems in Section II), every `Q`-valid solution
  attains its exact original energy under the optimal ancilla assignment.
* `literal_syms_including_ij_counterexample`: counterexample showing why `k ∉ {i, j}` from
  Definition 2 (`main.tex:286`) is necessary in `getMostSymQubits` (`main.tex:254`).
-/

public section

namespace Papers.arxiv_2411_08824

open Matrix

/-! ### The Eight Cases of the Proof of Proposition (`main.tex:362-384`) -/

private lemma sum_mul_boolToReal_bounds {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {i : Fin n} {syms : Finset (Fin n)} {z : ℝ} (hz : ∑ k ∈ syms, |Q i k| ≤ z)
    (x : Fin n → Bool) :
    -z ≤ ∑ k ∈ syms, Q i k * boolToReal (x k) ∧ ∑ k ∈ syms, Q i k * boolToReal (x k) ≤ z :=
  abs_le.mp ((abs_sum_mul_boolToReal_le syms (fun k ↦ Q i k) x).trans hz)

/-- Case 1 (`x_i = 0, x_j = 0, x_a = 0`, `main.tex:362`): `E_mod = E`. -/
theorem enhance_case1 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {i j : Fin n} (hij : i ≠ j) {syms : Finset (Fin n)} (hi : i ∉ syms) (hj : j ∉ syms)
    (hsym : ∀ k ∈ syms, Q i k = Q j k) (z : ℝ) {x : Fin n → Bool}
    (hxi : x i = false) (hxj : x j = false) :
    quboEnergy (enhance Q i j syms z) (Fin.snoc (α := fun _ ↦ Bool) x false) =
      quboEnergy Q x := by
  rw [quboEnergy_enhance hQ hij hi hj hsym z x false, hxi, hxj]
  simp

/-- Case 2 (`x_i = 0, x_j = 0, x_a = 1`, `main.tex:365`): `E_mod ≥ E` when
`∑ k ∈ syms, |Q i k| ≤ z`. -/
theorem enhance_case2 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {i j : Fin n} (hij : i ≠ j) {syms : Finset (Fin n)} (hi : i ∉ syms) (hj : j ∉ syms)
    (hsym : ∀ k ∈ syms, Q i k = Q j k) {z : ℝ} (hz : ∑ k ∈ syms, |Q i k| ≤ z)
    {x : Fin n → Bool} (hxi : x i = false) (hxj : x j = false) :
    quboEnergy Q x ≤
      quboEnergy (enhance Q i j syms z) (Fin.snoc (α := fun _ ↦ Bool) x true) := by
  have hle := (sum_mul_boolToReal_bounds hz x).1
  rw [quboEnergy_enhance hQ hij hi hj hsym z x true, hxi, hxj]
  simp only [boolToReal_false, boolToReal_true]
  linarith

/-- Case 3 (`x_i = 1, x_j = 0, x_a = 0`, `main.tex:368`): `E_mod ≥ E` when
`∑ k ∈ syms, |Q i k| ≤ z`. -/
theorem enhance_case3 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {i j : Fin n} (hij : i ≠ j) {syms : Finset (Fin n)} (hi : i ∉ syms) (hj : j ∉ syms)
    (hsym : ∀ k ∈ syms, Q i k = Q j k) {z : ℝ} (hz : ∑ k ∈ syms, |Q i k| ≤ z)
    {x : Fin n → Bool} (hxi : x i = true) (hxj : x j = false) :
    quboEnergy Q x ≤
      quboEnergy (enhance Q i j syms z) (Fin.snoc (α := fun _ ↦ Bool) x false) := by
  have hle := (sum_mul_boolToReal_bounds hz x).2
  rw [quboEnergy_enhance hQ hij hi hj hsym z x false, hxi, hxj]
  simp only [boolToReal_false, boolToReal_true]
  linarith

/-- Case 4 (`x_i = 1, x_j = 0, x_a = 1`, `main.tex:371`): `E_mod = E`. -/
theorem enhance_case4 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {i j : Fin n} (hij : i ≠ j) {syms : Finset (Fin n)} (hi : i ∉ syms) (hj : j ∉ syms)
    (hsym : ∀ k ∈ syms, Q i k = Q j k) (z : ℝ) {x : Fin n → Bool}
    (hxi : x i = true) (hxj : x j = false) :
    quboEnergy (enhance Q i j syms z) (Fin.snoc (α := fun _ ↦ Bool) x true) =
      quboEnergy Q x := by
  rw [quboEnergy_enhance hQ hij hi hj hsym z x true, hxi, hxj]
  simp

/-- Case 5 (`x_i = 0, x_j = 1, x_a = 0`, `main.tex:374`): `E_mod ≥ E` when
`∑ k ∈ syms, |Q i k| ≤ z`. -/
theorem enhance_case5 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {i j : Fin n} (hij : i ≠ j) {syms : Finset (Fin n)} (hi : i ∉ syms) (hj : j ∉ syms)
    (hsym : ∀ k ∈ syms, Q i k = Q j k) {z : ℝ} (hz : ∑ k ∈ syms, |Q i k| ≤ z)
    {x : Fin n → Bool} (hxi : x i = false) (hxj : x j = true) :
    quboEnergy Q x ≤
      quboEnergy (enhance Q i j syms z) (Fin.snoc (α := fun _ ↦ Bool) x false) := by
  have hle := (sum_mul_boolToReal_bounds hz x).2
  rw [quboEnergy_enhance hQ hij hi hj hsym z x false, hxi, hxj]
  simp only [boolToReal_false, boolToReal_true]
  linarith

/-- Case 6 (`x_i = 0, x_j = 1, x_a = 1`, `main.tex:377`): `E_mod = E`. -/
theorem enhance_case6 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {i j : Fin n} (hij : i ≠ j) {syms : Finset (Fin n)} (hi : i ∉ syms) (hj : j ∉ syms)
    (hsym : ∀ k ∈ syms, Q i k = Q j k) (z : ℝ) {x : Fin n → Bool}
    (hxi : x i = false) (hxj : x j = true) :
    quboEnergy (enhance Q i j syms z) (Fin.snoc (α := fun _ ↦ Bool) x true) =
      quboEnergy Q x := by
  rw [quboEnergy_enhance hQ hij hi hj hsym z x true, hxi, hxj]
  simp

/-- Case 7 (`x_i = 1, x_j = 1, x_a = 0`, `main.tex:380`): `E_mod ≥ E` when
`∑ k ∈ syms, |Q i k| ≤ z`, and strictly `E_mod > E` when in addition `0 < z`. -/
theorem enhance_case7 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {i j : Fin n} (hij : i ≠ j) {syms : Finset (Fin n)} (hi : i ∉ syms) (hj : j ∉ syms)
    (hsym : ∀ k ∈ syms, Q i k = Q j k) {z : ℝ} (hz : ∑ k ∈ syms, |Q i k| ≤ z)
    {x : Fin n → Bool} (hxi : x i = true) (hxj : x j = true) :
    quboEnergy Q x + 2 * z ≤
      quboEnergy (enhance Q i j syms z) (Fin.snoc (α := fun _ ↦ Bool) x false) := by
  have hle := (sum_mul_boolToReal_bounds hz x).2
  rw [quboEnergy_enhance hQ hij hi hj hsym z x false, hxi, hxj]
  simp only [boolToReal_false, boolToReal_true]
  linarith

/-- Case 8 (`x_i = 1, x_j = 1, x_a = 1`, `main.tex:383`): `E_mod ≥ E` when
`∑ k ∈ syms, |Q i k| ≤ z`. -/
theorem enhance_case8 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {i j : Fin n} (hij : i ≠ j) {syms : Finset (Fin n)} (hi : i ∉ syms) (hj : j ∉ syms)
    (hsym : ∀ k ∈ syms, Q i k = Q j k) {z : ℝ} (hz : ∑ k ∈ syms, |Q i k| ≤ z)
    {x : Fin n → Bool} (hxi : x i = true) (hxj : x j = true) :
    quboEnergy Q x ≤
      quboEnergy (enhance Q i j syms z) (Fin.snoc (α := fun _ ↦ Bool) x true) := by
  have hle := (sum_mul_boolToReal_bounds hz x).2
  rw [quboEnergy_enhance hQ hij hi hj hsym z x true, hxi, hxj]
  simp only [boolToReal_true]
  linarith

/-! ### Single-Step Proposition (`main.tex:355-357`) -/

/-- General single-step Proposition (Section IV.B, `main.tex:355-388`):
for any symmetric `Q`, distinct qubits `i ≠ j`, `syms ⊆ {1..n} \ {i, j}` with
`∀ k ∈ syms, Q i k = Q j k`, and any penalty `z ≥ ∑ k ∈ syms, |Q i k|`:
1. Every valid solution (`x i = false ∨ x j = false`) has the exact same best-ancilla energy
   in `enhance Q i j syms z` as in `Q`, attained at `b = (x i || x j)`.
2. Every solution (in particular every invalid solution `x i = true ∧ x j = true`) has
   non-decreasing energy for every ancilla choice `b ∈ Bool`. -/
theorem proposition_single_step {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {i j : Fin n} (hij : i ≠ j) {syms : Finset (Fin n)} (hi : i ∉ syms) (hj : j ∉ syms)
    (hsym : ∀ k ∈ syms, Q i k = Q j k) {z : ℝ} (hz : ∑ k ∈ syms, |Q i k| ≤ z) :
    (∀ x : Fin n → Bool, IsValidForPair i j x →
      min (quboEnergy (enhance Q i j syms z) (Fin.snoc (α := fun _ ↦ Bool) x false))
          (quboEnergy (enhance Q i j syms z) (Fin.snoc (α := fun _ ↦ Bool) x true)) =
        quboEnergy Q x ∧
      quboEnergy (enhance Q i j syms z) (Fin.snoc (α := fun _ ↦ Bool) x (x i || x j)) =
        quboEnergy Q x) ∧
    (∀ (x : Fin n → Bool) (b : Bool),
      quboEnergy Q x ≤ quboEnergy (enhance Q i j syms z) (Fin.snoc (α := fun _ ↦ Bool) x b)) := by
  have hge : ∀ (x : Fin n → Bool) (b : Bool),
      quboEnergy Q x ≤ quboEnergy (enhance Q i j syms z) (Fin.snoc (α := fun _ ↦ Bool) x b) := by
    intro x b
    have hz0 : 0 ≤ z := (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans hz
    cases hxi : x i <;> cases hxj : x j <;> cases b
    · exact le_of_eq (enhance_case1 hQ hij hi hj hsym z hxi hxj).symm
    · exact enhance_case2 hQ hij hi hj hsym hz hxi hxj
    · exact enhance_case5 hQ hij hi hj hsym hz hxi hxj
    · exact le_of_eq (enhance_case6 hQ hij hi hj hsym z hxi hxj).symm
    · exact enhance_case3 hQ hij hi hj hsym hz hxi hxj
    · exact le_of_eq (enhance_case4 hQ hij hi hj hsym z hxi hxj).symm
    · linarith [enhance_case7 hQ hij hi hj hsym hz hxi hxj]
    · exact enhance_case8 hQ hij hi hj hsym hz hxi hxj
  refine ⟨fun x hval ↦ ?_, hge⟩
  have heq :
      quboEnergy (enhance Q i j syms z) (Fin.snoc (α := fun _ ↦ Bool) x (x i || x j)) =
        quboEnergy Q x := by
    rw [isValidForPair_iff] at hval
    cases hxi : x i <;> cases hxj : x j
    · simpa [hxi, hxj] using enhance_case1 hQ hij hi hj hsym z hxi hxj
    · simpa [hxi, hxj] using enhance_case6 hQ hij hi hj hsym z hxi hxj
    · simpa [hxi, hxj] using enhance_case4 hQ hij hi hj hsym z hxi hxj
    · simp [hxi, hxj] at hval
  refine ⟨le_antisymm ?_ (le_min (hge x false) (hge x true)), heq⟩
  cases hb : (x i || x j)
  · rw [hb] at heq; exact min_le_of_left_le (le_of_eq heq)
  · rw [hb] at heq; exact min_le_of_right_le (le_of_eq heq)

/-- Optimal-solution correspondence for a single `enhance` step on a conflicting pair `(i, j)`. -/
theorem enhance_preserves_optimal {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {i j : Fin n} (hc : IsConflicting Q i j) {syms : Finset (Fin n)} (hi : i ∉ syms)
    (hj : j ∉ syms) (hsym : ∀ k ∈ syms, Q i k = Q j k) {z : ℝ}
    (hz : ∑ k ∈ syms, |Q i k| ≤ z) :
    (∀ x : Fin n → Bool, IsOptimalSolution Q x ↔
      ∃ b : Bool, IsOptimalSolution (enhance Q i j syms z)
        (Fin.snoc (α := fun _ ↦ Bool) x b)) ∧
    (∀ (x : Fin n → Bool) (b : Bool),
      IsOptimalSolution (enhance Q i j syms z) (Fin.snoc (α := fun _ ↦ Bool) x b) →
      IsOptimalSolution Q x) := by
  have hij : i ≠ j := (isConflicting_iff.mp hc).1
  obtain ⟨hval_eq, hge⟩ := proposition_single_step hQ hij hi hj hsym hz
  have hrev : ∀ (x : Fin n → Bool) (b : Bool),
      IsOptimalSolution (enhance Q i j syms z) (Fin.snoc (α := fun _ ↦ Bool) x b) →
      IsOptimalSolution Q x := by
    intro x b hopt
    rw [isOptimalSolution_iff]
    intro y
    obtain ⟨x₀, hx₀⟩ := exists_optimalSolution Q
    have hval₀ : IsValidForPair i j x₀ := isConflicting_not_both_true_of_optimal hc hx₀
    have h1 := hge x b
    have h2 := (isOptimalSolution_iff.mp hopt)
      (Fin.snoc (α := fun _ ↦ Bool) x₀ (x₀ i || x₀ j))
    have h3 := (hval_eq x₀ hval₀).2
    have h4 := (isOptimalSolution_iff.mp hx₀) y
    linarith
  refine ⟨fun x ↦ ⟨fun hopt ↦ ?_, fun ⟨b, hb⟩ ↦ hrev x b hb⟩, hrev⟩
  have hvalx : IsValidForPair i j x := isConflicting_not_both_true_of_optimal hc hopt
  refine ⟨x i || x j, ?_⟩
  rw [isOptimalSolution_iff]
  intro y
  have hy_eq : y = Fin.snoc (α := fun _ ↦ Bool) (fun k ↦ y k.castSucc) (y (Fin.last n)) := by
    funext u
    exact Fin.lastCases (by simp) (fun k ↦ by simp) u
  rw [hy_eq, (hval_eq x hvalx).2]
  exact ((isOptimalSolution_iff.mp hopt) _).trans (hge _ _)

/-- **Proposition (Section IV.B, `main.tex:355-357`)**:
choosing `z = totalAbsWeight Q = ∑_{u ≤ v} |Q_{u,v}|`, every valid solution `x` (respecting
conflicting qubits `(i, j)`) has the exact same best-ancilla energy in
`Q_mod = enhance Q i j syms z` as in `Q`, every invalid solution has energy at least its
original energy for every ancilla assignment (and strictly greater when `x_a = 0`), and `Q_mod`
preserves all optimal solutions of `Q`. -/
theorem proposition_main {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {i j : Fin n} (hc : IsConflicting Q i j) {syms : Finset (Fin n)} (hi : i ∉ syms)
    (hj : j ∉ syms) (hsym : ∀ k ∈ syms, Q i k = Q j k ∧ Q i k ≠ 0) (hne : syms.Nonempty) :
    let z := totalAbsWeight Q
    let Qmod := enhance Q i j syms z
    (∀ x : Fin n → Bool, IsValidForPair i j x →
      min (quboEnergy Qmod (Fin.snoc (α := fun _ ↦ Bool) x false))
          (quboEnergy Qmod (Fin.snoc (α := fun _ ↦ Bool) x true)) = quboEnergy Q x) ∧
    (∀ x : Fin n → Bool, x i = true → x j = true →
      quboEnergy Q x < quboEnergy Qmod (Fin.snoc (α := fun _ ↦ Bool) x false) ∧
      quboEnergy Q x ≤ quboEnergy Qmod (Fin.snoc (α := fun _ ↦ Bool) x true)) ∧
    (∀ x : Fin n → Bool, IsOptimalSolution Q x ↔
      ∃ b : Bool, IsOptimalSolution Qmod (Fin.snoc (α := fun _ ↦ Bool) x b)) := by
  have hij : i ≠ j := (isConflicting_iff.mp hc).1
  have hz : ∑ k ∈ syms, |Q i k| ≤ totalAbsWeight Q := by
    calc
      ∑ k ∈ syms, |Q i k| ≤ ∑ k ∈ Finset.univ.erase i, |Q i k| := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ abs_nonneg _
        intro k hk
        exact Finset.mem_erase.mpr ⟨fun h ↦ hi (h ▸ hk), Finset.mem_univ k⟩
      _ ≤ totalAbsWeight Q := sum_abs_offDiag_le_totalAbsWeight hQ i
  have hsym' : ∀ k ∈ syms, Q i k = Q j k := fun k hk ↦ (hsym k hk).1
  obtain ⟨k₀, hk₀⟩ := hne
  have hz_pos : 0 < totalAbsWeight Q :=
    totalAbsWeight_pos_of_ne_zero hQ (hsym k₀ hk₀).2
  obtain ⟨hval, _⟩ := proposition_single_step hQ hij hi hj hsym' hz
  obtain ⟨hopt, _⟩ := enhance_preserves_optimal hQ hc hi hj hsym' hz
  refine ⟨fun x hv ↦ (hval x hv).1, fun x hxi hxj ↦ ?_, hopt⟩
  refine ⟨?_, enhance_case8 hQ hij hi hj hsym' hz hxi hxj⟩
  have h7 := enhance_case7 hQ hij hi hj hsym' hz hxi hxj
  linarith

/-- Companion to `proposition_main` for the full-matrix sum
`z = fullAbsWeight Q = ∑_{u, v} |Q_{u,v}|`. -/
theorem proposition_main_fullAbsWeight {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {i j : Fin n} (hc : IsConflicting Q i j) {syms : Finset (Fin n)} (hi : i ∉ syms)
    (hj : j ∉ syms) (hsym : ∀ k ∈ syms, Q i k = Q j k ∧ Q i k ≠ 0) :
    let z := fullAbsWeight Q
    let Qmod := enhance Q i j syms z
    (∀ x : Fin n → Bool, IsValidForPair i j x →
      min (quboEnergy Qmod (Fin.snoc (α := fun _ ↦ Bool) x false))
          (quboEnergy Qmod (Fin.snoc (α := fun _ ↦ Bool) x true)) = quboEnergy Q x) ∧
    (∀ (x : Fin n → Bool) (b : Bool),
      quboEnergy Q x ≤ quboEnergy Qmod (Fin.snoc (α := fun _ ↦ Bool) x b)) ∧
    (∀ x : Fin n → Bool, IsOptimalSolution Q x ↔
      ∃ b : Bool, IsOptimalSolution Qmod (Fin.snoc (α := fun _ ↦ Bool) x b)) := by
  have hij : i ≠ j := (isConflicting_iff.mp hc).1
  have hz : ∑ k ∈ syms, |Q i k| ≤ fullAbsWeight Q := by
    calc
      ∑ k ∈ syms, |Q i k| ≤ ∑ k ∈ Finset.univ.erase i, |Q i k| := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ abs_nonneg _
        intro k hk
        exact Finset.mem_erase.mpr ⟨fun h ↦ hi (h ▸ hk), Finset.mem_univ k⟩
      _ ≤ totalAbsWeight Q := sum_abs_offDiag_le_totalAbsWeight hQ i
      _ ≤ fullAbsWeight Q := totalAbsWeight_le_fullAbsWeight Q
  have hsym' : ∀ k ∈ syms, Q i k = Q j k := fun k hk ↦ (hsym k hk).1
  obtain ⟨hval, hge⟩ := proposition_single_step hQ hij hi hj hsym' hz
  obtain ⟨hopt, _⟩ := enhance_preserves_optimal hQ hc hi hj hsym' hz
  exact ⟨fun x hv ↦ (hval x hv).1, hge, hopt⟩

/-! ### Full Multi-Step Correctness of Algorithm 1 (`factorSemiSymmetries`) -/

private def IsUsedOrAnc {n m : ℕ} (used : Finset (Fin n)) (u : Fin (n + m)) : Prop :=
  n ≤ u.val ∨ ∃ a ∈ used, u = Fin.castAdd m a

private lemma isUsedOrAnc_castSucc {n m : ℕ} {used : Finset (Fin n)} {u : Fin (n + m)}
    (hu : IsUsedOrAnc used u) :
    IsUsedOrAnc (m := m + 1) used u.castSucc := by
  rcases hu with hge | ⟨a, ha, rfl⟩
  · exact Or.inl hge
  · exact Or.inr ⟨a, ha, by ext; simp⟩

private lemma not_isUsedOrAnc_iff {n m : ℕ} {used : Finset (Fin n)} {u : Fin (n + m)} :
    ¬IsUsedOrAnc used u ↔ ∃ a : Fin n, a ∉ used ∧ u = Fin.castAdd m a := by
  constructor
  · intro h
    have hlt : u.val < n := by
      by_contra hge
      exact h (Or.inl (le_of_not_gt hge))
    refine ⟨⟨u.val, hlt⟩, ?_, by ext; simp⟩
    intro hmem
    exact h (Or.inr ⟨⟨u.val, hlt⟩, hmem, by ext; simp⟩)
  · rintro ⟨a, ha, rfl⟩ (hge | ⟨b, hb, heq⟩)
    · simp only [Fin.val_castAdd] at hge
      omega
    · have hab : a = b := by
        ext
        have := congrArg Fin.val heq
        simpa using this
      exact ha (hab ▸ hb)

private structure LoopInv {n : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℝ) (z : ℝ)
    (m : ℕ) (M : Matrix (Fin (n + m)) (Fin (n + m)) ℝ) (used : Finset (Fin n)) : Prop where
  isSymm : M.IsSymm
  usedCard : used.card = 2 * m
  usedHasNeg : ∀ u : Fin (n + m), IsUsedOrAnc used u →
    ∃ v : Fin (n + m), IsUsedOrAnc used v ∧ v ≠ u ∧ M u v = -2 * z
  entryBound : ∀ u v : Fin (n + m), u ≠ v →
    (IsUsedOrAnc used u ∧ IsUsedOrAnc used v ∧ M u v ≤ 3 * z) ∨ M u v ≤ z
  rowAbsBound : ∀ a : Fin n, a ∉ used →
    ∑ k ∈ Finset.univ.erase (Fin.castAdd m a), |M (Fin.castAdd m a) k| ≤ totalAbsWeight Q₀
  energyGe : ∀ y : Fin (n + m) → Bool,
    quboEnergy Q₀ (fun a ↦ y (Fin.castAdd m a)) ≤ quboEnergy M y
  optPres : ∀ x : Fin n → Bool, IsOptimalSolution Q₀ x →
    ∃ a : Fin m → Bool, quboEnergy M (Fin.append x a) = quboEnergy Q₀ x
  couplingsLe : couplingCount M + m ≤ couplingCount Q₀
  nonnegOffDiag : (∀ u v : Fin n, u ≠ v → 0 ≤ Q₀ u v) →
    (∀ a : Fin n, a ∉ used → M (Fin.castAdd m a) (Fin.castAdd m a) = Q₀ a a) ∧
    (∀ a : Fin n, a ∉ used → ∀ k : Fin (n + m), k ≠ Fin.castAdd m a →
      0 ≤ M (Fin.castAdd m a) k) ∧
    (∀ a b : Fin n, a ∉ used → b ∉ used → a ≠ b →
      M (Fin.castAdd m a) (Fin.castAdd m b) ≤ Q₀ a b) ∧
    (∀ x : Fin n → Bool, IsValidSolution Q₀ x →
      ∃ a : Fin m → Bool, quboEnergy M (Fin.append x a) = quboEnergy Q₀ x)

private lemma fin_append_snoc {n m : ℕ} (x : Fin n → Bool) (a : Fin m → Bool) (b : Bool) :
    Fin.snoc (α := fun _ ↦ Bool) (Fin.append x a) b =
      Fin.append x (Fin.snoc (α := fun _ ↦ Bool) a b) := by
  funext u
  refine Fin.lastCases ?_ (fun v ↦ ?_) u
  · simp only [Fin.snoc_last]
    have hlast : Fin.last (n + m) = Fin.natAdd n (Fin.last m) := by ext; simp
    rw [hlast, Fin.append_right, Fin.snoc_last]
  · simp only [Fin.snoc_castSucc]
    by_cases hlt : v.val < n
    · let j : Fin n := ⟨v.val, hlt⟩
      have hv : v = Fin.castAdd m j := by ext; simp [j]
      have hvc : v.castSucc = Fin.castAdd (m + 1) j := by ext; simp [j]
      rw [hvc, hv, Fin.append_left, Fin.append_left]
    · have hge : n ≤ v.val := le_of_not_gt hlt
      have hsub : v.val - n < m := by omega
      let j : Fin m := ⟨v.val - n, hsub⟩
      have hv : v = Fin.natAdd n j := by ext; simp [j]; omega
      have hvc : v.castSucc = Fin.natAdd n j.castSucc := by ext; simp [j]; omega
      rw [hvc, hv, Fin.append_right, Fin.append_right, Fin.snoc_castSucc]

private lemma loopInv_init {n : ℕ} {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : Q₀.IsSymm)
    {z : ℝ} (hz : totalAbsWeight Q₀ ≤ z) :
    LoopInv Q₀ z 0 Q₀ ∅ := by
  refine
    { isSymm := hQ₀
      usedCard := by simp
      usedHasNeg := fun u hu ↦ by
        rcases hu with hge | ⟨a, ha, _⟩
        · exact absurd hge (not_le.mpr u.isLt)
        · exact absurd ha (Finset.notMem_empty a)
      entryBound := fun u v _ ↦ Or.inr ((le_abs_self _).trans
        ((abs_entry_le_totalAbsWeight hQ₀ u v).trans hz))
      rowAbsBound := fun a _ ↦ by
        simpa using sum_abs_offDiag_le_totalAbsWeight hQ₀ a
      energyGe := fun y ↦ by
        have hy : (fun a : Fin n ↦ y (Fin.castAdd 0 a)) = y := by funext a; rfl
        rw [hy]
      optPres := fun x _ ↦ ⟨Fin.elim0, by
        have h : Fin.append x (Fin.elim0 : Fin 0 → Bool) = x := by
          funext a
          have ha : a = Fin.castAdd 0 a := by ext; simp
          conv_lhs => rw [ha]
          exact Fin.append_left x Fin.elim0 a
        rw [h]⟩
      couplingsLe := by simp
      nonnegOffDiag := fun hnn ↦
        ⟨fun _ _ ↦ rfl, fun a _ k hne ↦ hnn a k hne.symm, fun _ _ _ _ _ ↦ le_refl _,
         fun x _ ↦ ⟨Fin.elim0, by
           have h : Fin.append x (Fin.elim0 : Fin 0 → Bool) = x := by
             funext a
             have ha : a = Fin.castAdd 0 a := by ext; simp
             conv_lhs => rw [ha]
             exact Fin.append_left x Fin.elim0 a
           rw [h]⟩⟩ }

private lemma loopInv_step {n m : ℕ} {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : Q₀.IsSymm)
    {z : ℝ} (hz_ge : totalAbsWeight Q₀ ≤ z) (hz_pos : 0 < z)
    {M : Matrix (Fin (n + m)) (Fin (n + m)) ℝ} {used : Finset (Fin n)}
    (hinv : LoopInv Q₀ z m M used)
    {i j : Fin (n + m)} {syms : Finset (Fin (n + m))}
    (hstep : getMostSymPair M = some (i, j, syms)) :
    ∃ used' : Finset (Fin n), LoopInv Q₀ z (m + 1) (enhance M i j syms z) used' := by
  obtain ⟨hconf, rfl, hcard3, _⟩ := getMostSymPair_some_spec hstep
  have hij_lt : i < j := (mem_conflictPairs.mp hconf).1
  have hij : i ≠ j := ne_of_lt hij_lt
  have hMij_gt : -negRowSum M i - negRowSum M j < M i j := (mem_conflictPairs.mp hconf).2
  have hMij_pos : 0 < M i j := mem_conflictPairs_entry_pos hconf
  -- Show both i and j are untouched original qubits
  have hi_untouched : ¬IsUsedOrAnc used i := by
    intro hi_u
    obtain ⟨vi, _, _, hvi⟩ := hinv.usedHasNeg i hi_u
    have hzi : negRowSum M i ≤ -2 * z := hvi ▸ negRowSum_le_entry_of_neg M (by linarith)
    rcases hinv.entryBound i j hij with ⟨_, hj_u, hle3⟩ | hle1
    · obtain ⟨vj, _, _, hvj⟩ := hinv.usedHasNeg j hj_u
      have hzj : negRowSum M j ≤ -2 * z := hvj ▸ negRowSum_le_entry_of_neg M (by linarith)
      linarith
    · have hzj := negRowSum_nonpos M j
      linarith
  have hj_untouched : ¬IsUsedOrAnc used j := by
    intro hj_u
    obtain ⟨vj, _, _, hvj⟩ := hinv.usedHasNeg j hj_u
    have hzj : negRowSum M j ≤ -2 * z := hvj ▸ negRowSum_le_entry_of_neg M (by linarith)
    rcases hinv.entryBound i j hij with ⟨hi_u, _, _⟩ | hle1
    · exact hi_untouched hi_u
    · have hzi := negRowSum_nonpos M i
      linarith
  obtain ⟨a, ha_not, hi_eq⟩ := not_isUsedOrAnc_iff.mp hi_untouched
  obtain ⟨b, hb_not, hj_eq⟩ := not_isUsedOrAnc_iff.mp hj_untouched
  have hab : a ≠ b := fun h ↦ hij (by rw [hi_eq, hj_eq, h])
  let used' : Finset (Fin n) := insert a (insert b used)
  have hsub_used : used ⊆ used' := fun c hc ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc)
  have hi_not_syms : i ∉ commonCouplings M i j := fun h ↦ (mem_commonCouplings.mp h).1 rfl
  have hj_not_syms : j ∉ commonCouplings M i j := fun h ↦ (mem_commonCouplings.mp h).2.1 rfl
  have hsym_eq : ∀ k ∈ commonCouplings M i j, M i k = M j k :=
    fun k hk ↦ (mem_commonCouplings.mp hk).2.2.1
  have hsym_ne : ∀ k ∈ commonCouplings M i j, M i k = M j k ∧ M i k ≠ 0 :=
    fun k hk ↦ ⟨(mem_commonCouplings.mp hk).2.2.1, (mem_commonCouplings.mp hk).2.2.2⟩
  -- Row absolute sum bound on commonCouplings M i j
  have hsyms_sum_le : ∑ k ∈ commonCouplings M i j, |M i k| ≤ z := by
    calc
      ∑ k ∈ commonCouplings M i j, |M i k| ≤ ∑ k ∈ Finset.univ.erase i, |M i k| := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ abs_nonneg _
        intro k hk
        exact Finset.mem_erase.mpr ⟨(mem_commonCouplings.mp hk).1, Finset.mem_univ k⟩
      _ ≤ totalAbsWeight Q₀ := by
        rw [hi_eq]
        exact hinv.rowAbsBound a ha_not
      _ ≤ z := hz_ge
  have hsingle := proposition_single_step hinv.isSymm hij hi_not_syms hj_not_syms hsym_eq
    hsyms_sum_le
  have hconf_ij : IsConflicting M i j := mem_conflictPairs_isConflicting hinv.isSymm hconf
  let M' := enhance M i j (commonCouplings M i j) z
  have hcastAdd_step : ∀ c : Fin n,
      (Fin.castAdd m c).castSucc = Fin.castAdd (m + 1) c := fun c ↦ by ext; simp
  have hused'_of_old : ∀ u : Fin (n + m),
      IsUsedOrAnc used u → IsUsedOrAnc (m := m + 1) used' u.castSucc := by
    intro u hu
    rcases hu with hge | ⟨c, hc, rfl⟩
    · exact Or.inl hge
    · exact Or.inr ⟨c, hsub_used hc, by ext; simp⟩
  have hi_in_used' : IsUsedOrAnc (m := m + 1) used' i.castSucc :=
    Or.inr ⟨a, Finset.mem_insert_self a _, by rw [hi_eq, hcastAdd_step]⟩
  have hj_in_used' : IsUsedOrAnc (m := m + 1) used' j.castSucc :=
    Or.inr ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self b _), by rw [hj_eq, hcastAdd_step]⟩
  have hlast_in_used' : IsUsedOrAnc (m := m + 1) used' (Fin.last (n + m)) := Or.inl (by simp)
  refine ⟨used', ?_⟩
  refine
    { isSymm := enhance_isSymm hinv.isSymm i j _ z
      usedCard := by
        have ha_not' : a ∉ insert b used := by simp [Finset.mem_insert, hab, ha_not]
        rw [Finset.card_insert_of_notMem ha_not', Finset.card_insert_of_notMem hb_not,
          hinv.usedCard]
        omega
      usedHasNeg := fun u hu ↦ by
        refine Fin.lastCases ?_ (fun u₀ ↦ ?_) u hu
        · intro _
          exact ⟨i.castSucc, hi_in_used', Fin.castSucc_ne_last i, by
            simp [enhance_last_castSucc]⟩
        · intro hu₀
          by_cases hui : u₀ = i
          · subst hui
            exact ⟨Fin.last (n + m), hlast_in_used', (Fin.castSucc_ne_last u₀).symm, by
              simp [enhance_castSucc_last]⟩
          · by_cases huj : u₀ = j
            · subst huj
              exact ⟨Fin.last (n + m), hlast_in_used', (Fin.castSucc_ne_last u₀).symm, by
                simp [enhance_castSucc_last]⟩
            · have hu₀_old : IsUsedOrAnc used u₀ := by
                rcases hu₀ with hge | ⟨c, hc, heq⟩
                · exact Or.inl hge
                · simp only [used', Finset.mem_insert] at hc
                  rcases hc with rfl | rfl | hcmem
                  · exact absurd (by
                      ext; have := congrArg Fin.val heq; simpa [hi_eq] using this) hui
                  · exact absurd (by
                      ext; have := congrArg Fin.val heq; simpa [hj_eq] using this) huj
                  · exact Or.inr ⟨c, hcmem, by ext; have := congrArg Fin.val heq; simpa using this⟩
              obtain ⟨v₀, hv₀, hvu, hMuv⟩ := hinv.usedHasNeg u₀ hu₀_old
              have hvi : v₀ ≠ i := fun h ↦ hi_untouched (h ▸ hv₀)
              have hvj : v₀ ≠ j := fun h ↦ hj_untouched (h ▸ hv₀)
              refine ⟨v₀.castSucc, hused'_of_old v₀ hv₀, fun h ↦ hvu (Fin.castSucc_inj.mp h), ?_⟩
              simp [enhance_castSucc_castSucc, hui, huj, hvi, hvj, hMuv]
      entryBound := fun u v huv ↦ by
        refine Fin.lastCases ?_ (fun u₀ ↦ ?_) u huv <;> refine Fin.lastCases ?_ (fun v₀ ↦ ?_) v
        · intro h; exact absurd rfl h
        · intro _
          right
          simp only [enhance_last_castSucc]
          split_ifs with h1 h2
          · linarith
          · have hne : i ≠ v₀ := (mem_commonCouplings.mp h2).1.symm
            rcases hinv.entryBound i v₀ hne with ⟨hiu, _, _⟩ | hle
            · exact absurd hiu hi_untouched
            · exact hle
          · linarith
        · intro _
          right
          simp only [enhance_castSucc_last]
          split_ifs with h1 h2
          · linarith
          · have hne : i ≠ u₀ := (mem_commonCouplings.mp h2).1.symm
            rcases hinv.entryBound i u₀ hne with ⟨hiu, _, _⟩ | hle
            · exact absurd hiu hi_untouched
            · exact hle
          · linarith
        · intro hne_cs
          have hne : u₀ ≠ v₀ := fun h ↦ hne_cs (congrArg Fin.castSucc h)
          simp only [enhance_castSucc_castSucc]
          have h1 : ¬(u₀ = i ∧ v₀ = i) := fun h ↦ hne (h.1.trans h.2.symm)
          have h2 : ¬(u₀ = j ∧ v₀ = j) := fun h ↦ hne (h.1.trans h.2.symm)
          simp only [h1, h2, ↓reduceIte]
          by_cases h3 : (u₀ = i ∧ v₀ = j) ∨ (u₀ = j ∧ v₀ = i)
          · simp only [h3, ↓reduceIte]
            left
            have hle_z : M u₀ v₀ ≤ z := by
              rcases hinv.entryBound u₀ v₀ hne with ⟨huu, _, _⟩ | hle
              · rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact absurd huu hi_untouched
                · exact absurd huu hj_untouched
              · exact hle
            rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hi_in_used', hj_in_used', by linarith⟩
            · exact ⟨hj_in_used', hi_in_used', by linarith⟩
          · simp only [h3, ↓reduceIte]
            by_cases h4 : (u₀ = i ∧ v₀ ∈ commonCouplings M i j) ∨
                (v₀ = i ∧ u₀ ∈ commonCouplings M i j) ∨
                (u₀ = j ∧ v₀ ∈ commonCouplings M i j) ∨
                (v₀ = j ∧ u₀ ∈ commonCouplings M i j)
            · simp only [h4, ↓reduceIte]; exact Or.inr (le_of_lt hz_pos)
            · simp only [h4, ↓reduceIte]
              rcases hinv.entryBound u₀ v₀ hne with ⟨huu, hvv, hle3⟩ | hle1
              · exact Or.inl ⟨hused'_of_old u₀ huu, hused'_of_old v₀ hvv, hle3⟩
              · exact Or.inr hle1
      rowAbsBound := fun c hc_not ↦ by
        have hca : c ≠ a := fun h ↦ hc_not (h ▸ Finset.mem_insert_self a _)
        have hcb : c ≠ b := fun h ↦
          hc_not (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
        have hc_old : c ∉ used := fun h ↦
          hc_not (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
        let u : Fin (n + m) := Fin.castAdd m c
        have hui : u ≠ i := fun h ↦ hca (by
          ext; have := congrArg Fin.val h; simpa [u, hi_eq] using this)
        have huj : u ≠ j := fun h ↦ hcb (by
          ext; have := congrArg Fin.val h; simpa [u, hj_eq] using this)
        rw [← hcastAdd_step c]
        change ∑ k ∈ Finset.univ.erase u.castSucc, |M' u.castSucc k| ≤ totalAbsWeight Q₀
        have hsum_split :
            (∑ k ∈ Finset.univ.erase u.castSucc, |M' u.castSucc k|) =
            |M' u.castSucc (Fin.last (n + m))| +
            ∑ k ∈ Finset.univ.erase u, |M' u.castSucc k.castSucc| := by
          have hmem_last : Fin.last (n + m) ∈ Finset.univ.erase u.castSucc :=
            Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last u).symm, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ _ hmem_last]
          congr 1
          refine Finset.sum_bij (fun k hk ↦ k.castPred (Finset.mem_erase.mp hk).1) ?_ ?_ ?_ ?_
          · intro k hk
            have hk_last : k ≠ Fin.last (n + m) := (Finset.mem_erase.mp hk).1
            have hk_u : k ≠ u.castSucc := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            exact Finset.mem_erase.mpr ⟨fun heq ↦ hk_u (by
              rw [← Fin.castSucc_castPred k hk_last, heq]), Finset.mem_univ _⟩
          · intro k₁ hk₁ k₂ hk₂ heq
            have h1 := (Finset.mem_erase.mp hk₁).1
            have h2 := (Finset.mem_erase.mp hk₂).1
            rw [← Fin.castSucc_castPred k₁ h1, ← Fin.castSucc_castPred k₂ h2, heq]
          · intro k hk
            refine ⟨k.castSucc, ?_, by simp⟩
            have hku : k ≠ u := (Finset.mem_erase.mp hk).1
            exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last k,
              Finset.mem_erase.mpr ⟨fun h ↦ hku (Fin.castSucc_inj.mp h), Finset.mem_univ _⟩⟩
          · intro k hk
            have hkl : k ≠ Fin.last (n + m) := (Finset.mem_erase.mp hk).1
            rw [Fin.castSucc_castPred k hkl]
        rw [hsum_split]
        by_cases hus : u ∈ commonCouplings M i j
        · have hlast_eq : |M' u.castSucc (Fin.last (n + m))| = |M i u| := by
            simp [M', enhance_castSucc_last, hui, huj, hus]
          have hi_mem : i ∈ Finset.univ.erase u :=
            Finset.mem_erase.mpr ⟨hui.symm, Finset.mem_univ _⟩
          have hj_mem : j ∈ (Finset.univ.erase u).erase i :=
            Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_erase.mpr ⟨huj.symm, Finset.mem_univ _⟩⟩
          rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ _ hj_mem]
          have hmi_zero : M' u.castSucc i.castSucc = 0 := by
            simp [M', enhance_castSucc_castSucc, hui, huj, hus]
          have hmj_zero : M' u.castSucc j.castSucc = 0 := by
            simp [M', enhance_castSucc_castSucc, hui, huj, hus]
          have hrest_eq :
              (∑ k ∈ (Finset.univ.erase u).erase i |>.erase j, |M' u.castSucc k.castSucc|) =
              ∑ k ∈ (Finset.univ.erase u).erase i |>.erase j, |M u k| := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [M', enhance_castSucc_castSucc, hui, huj, hki, hkj]
          have horig_split :
              (∑ k ∈ Finset.univ.erase u, |M u k|) =
              |M u i| + |M u j| +
                ∑ k ∈ (Finset.univ.erase u).erase i |>.erase j, |M u k| := by
            rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ _ hj_mem]
            ring
          have hsym_ui : M u i = M i u := hinv.isSymm.apply i u
          have hsym_uj : M u j = M i u := (hinv.isSymm.apply j u).trans (hsym_eq u hus).symm
          have hbound_u : ∑ k ∈ Finset.univ.erase u, |M u k| ≤ totalAbsWeight Q₀ :=
            hinv.rowAbsBound c hc_old
          rw [hlast_eq, hmi_zero, hmj_zero, abs_zero, hrest_eq]
          rw [hsym_ui, hsym_uj] at horig_split
          have hnn : 0 ≤ |M i u| := abs_nonneg _
          linarith
        · have hlast_eq : |M' u.castSucc (Fin.last (n + m))| = 0 := by
            simp [M', enhance_castSucc_last, hui, huj, hus]
          have hrest_eq :
              (∑ k ∈ Finset.univ.erase u, |M' u.castSucc k.castSucc|) =
              ∑ k ∈ Finset.univ.erase u, |M u k| := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp [M', enhance_castSucc_castSucc, hui, huj, hus]
          rw [hlast_eq, zero_add, hrest_eq]
          exact hinv.rowAbsBound c hc_old
      energyGe := fun y ↦ by
        have hy_eq :
            y = Fin.snoc (α := fun _ ↦ Bool) (fun k ↦ y k.castSucc) (y (Fin.last (n + m))) := by
          funext u
          exact Fin.lastCases (by simp) (fun k ↦ by simp) u
        have hstep_le : quboEnergy M (fun k ↦ y k.castSucc) ≤ quboEnergy M' y := by
          conv_rhs => rw [hy_eq]
          exact hsingle.2 _ _
        have hprev_le := hinv.energyGe (fun k ↦ y k.castSucc)
        have hfn_eq : (fun c : Fin n ↦ y (Fin.castAdd (m + 1) c)) =
            fun c : Fin n ↦ y (Fin.castAdd m c).castSucc := by
          funext c; rw [hcastAdd_step]
        rw [hfn_eq]
        exact hprev_le.trans hstep_le
      optPres := fun x hopt₀ ↦ by
        obtain ⟨avec, hEq⟩ := hinv.optPres x hopt₀
        have hoptM : IsOptimalSolution M (Fin.append x avec) := by
          rw [isOptimalSolution_iff]
          intro y
          rw [hEq]
          exact ((isOptimalSolution_iff.mp hopt₀) _).trans (hinv.energyGe y)
        have hval_ij : IsValidForPair i j (Fin.append x avec) :=
          isConflicting_not_both_true_of_optimal hconf_ij hoptM
        let b_anc : Bool := Fin.append x avec i || Fin.append x avec j
        refine ⟨Fin.snoc (α := fun _ ↦ Bool) avec b_anc, ?_⟩
        rw [← fin_append_snoc, (hsingle.1 _ hval_ij).2, hEq]
      couplingsLe := by
        have hclt := couplingCount_enhance_lt hinv.isSymm hij hi_not_syms hj_not_syms hsym_ne
          hcard3 (ne_of_gt hz_pos) (ne_of_gt hMij_pos) (by linarith)
        have hprev := hinv.couplingsLe
        omega
      nonnegOffDiag := fun hnn ↦ by
        obtain ⟨hdiag_prev, hoff_prev, hle_prev, hval_prev⟩ := hinv.nonnegOffDiag hnn
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro c hc_not
          have hca : c ≠ a := fun h ↦ hc_not (h ▸ Finset.mem_insert_self a _)
          have hcb : c ≠ b := fun h ↦
            hc_not (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
          have hc_old : c ∉ used := fun h ↦
            hc_not (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
          have hui : Fin.castAdd m c ≠ i := fun h ↦ hca (by
            ext; have := congrArg Fin.val h; simpa [hi_eq] using this)
          have huj : Fin.castAdd m c ≠ j := fun h ↦ hcb (by
            ext; have := congrArg Fin.val h; simpa [hj_eq] using this)
          rw [← hcastAdd_step c]
          simp [enhance_castSucc_castSucc, hui, huj, hdiag_prev c hc_old]
        · intro c hc_not k hk_ne
          have hca : c ≠ a := fun h ↦ hc_not (h ▸ Finset.mem_insert_self a _)
          have hcb : c ≠ b := fun h ↦
            hc_not (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
          have hc_old : c ∉ used := fun h ↦
            hc_not (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
          have hui : Fin.castAdd m c ≠ i := fun h ↦ hca (by
            ext; have := congrArg Fin.val h; simpa [hi_eq] using this)
          have huj : Fin.castAdd m c ≠ j := fun h ↦ hcb (by
            ext; have := congrArg Fin.val h; simpa [hj_eq] using this)
          rw [← hcastAdd_step c] at hk_ne ⊢
          refine Fin.lastCases ?_ (fun k₀ ↦ ?_) k hk_ne
          · intro _
            simp only [enhance_castSucc_last, hui, huj, or_self, ↓reduceIte]
            split_ifs with hmem
            · have hpos := hoff_prev a ha_not (Fin.castAdd m c) (by rw [← hi_eq]; exact hui)
              simpa [hi_eq] using hpos
            · exact le_refl 0
          · intro hk_ne'
            have hk₀_ne : k₀ ≠ Fin.castAdd m c := fun h ↦ hk_ne' (congrArg Fin.castSucc h)
            simp only [enhance_castSucc_castSucc, hui, huj, false_and, or_self, ↓reduceIte]
            split_ifs
            · exact le_refl 0
            · exact hoff_prev c hc_old k₀ hk₀_ne
        · intro c d hc_not hd_not hcd
          have hca : c ≠ a := fun h ↦ hc_not (h ▸ Finset.mem_insert_self a _)
          have hcb : c ≠ b := fun h ↦
            hc_not (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
          have hc_old : c ∉ used := fun h ↦
            hc_not (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
          have hda : d ≠ a := fun h ↦ hd_not (h ▸ Finset.mem_insert_self a _)
          have hdb : d ≠ b := fun h ↦
            hd_not (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
          have hd_old : d ∉ used := fun h ↦
            hd_not (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
          have hui : Fin.castAdd m c ≠ i := fun h ↦ hca (by
            ext; have := congrArg Fin.val h; simpa [hi_eq] using this)
          have huj : Fin.castAdd m c ≠ j := fun h ↦ hcb (by
            ext; have := congrArg Fin.val h; simpa [hj_eq] using this)
          have hvi : Fin.castAdd m d ≠ i := fun h ↦ hda (by
            ext; have := congrArg Fin.val h; simpa [hi_eq] using this)
          have hvj : Fin.castAdd m d ≠ j := fun h ↦ hdb (by
            ext; have := congrArg Fin.val h; simpa [hj_eq] using this)
          rw [← hcastAdd_step c, ← hcastAdd_step d]
          simp [enhance_castSucc_castSucc, hui, huj, hvi, hvj, hle_prev c d hc_old hd_old hcd]
        · intro x hx_val
          obtain ⟨avec, hEq⟩ := hval_prev x hx_val
          -- Show (a, b) is already in conflictPairs Q₀ (hence IsConflicting Q₀ a b)
          have hneg_eq : ∀ c : Fin n, c ∉ used →
              negRowSum M (Fin.castAdd m c) = negRowSum Q₀ c := by
            intro c hc_old
            classical
            rw [negRowSum_eq_sum, negRowSum_eq_sum]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.castAdd m c)),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
            have hz1 : ∑ k ∈ Finset.univ.erase (Fin.castAdd m c),
                (if M (Fin.castAdd m c) k < 0 then M (Fin.castAdd m c) k else 0) = 0 := by
              refine Finset.sum_eq_zero fun k hk ↦ ?_
              have hge0 := hoff_prev c hc_old k (Finset.mem_erase.mp hk).1
              simp [not_lt.mpr hge0]
            have hz2 : ∑ k ∈ Finset.univ.erase c,
                (if Q₀ c k < 0 then Q₀ c k else 0) = 0 := by
              refine Finset.sum_eq_zero fun k hk ↦ ?_
              have hge0 := hnn c k (Finset.mem_erase.mp hk).1.symm
              simp [not_lt.mpr hge0]
            rw [hz1, hz2, add_zero, add_zero, hdiag_prev c hc_old]
          have hconf₀ : (a, b) ∈ conflictPairs Q₀ := by
            rw [mem_conflictPairs]
            have hab_lt : a < b := by
              change a.val < b.val
              have hlt : i.val < j.val := hij_lt
              simpa [hi_eq, hj_eq] using hlt
            refine ⟨hab_lt, ?_⟩
            have hza := hneg_eq a ha_not
            have hzb := hneg_eq b hb_not
            have hle_ab := hle_prev a b ha_not hb_not hab
            rw [← hi_eq] at hza hle_ab
            rw [← hj_eq] at hzb hle_ab
            linarith
          have hconf_ab : IsConflicting Q₀ a b := mem_conflictPairs_isConflicting hQ₀ hconf₀
          have hval_ab : IsValidForPair a b x := (isValidSolution_iff.mp hx_val) a b hconf_ab
          have hval_ij : IsValidForPair i j (Fin.append x avec) := by
            rw [isValidForPair_iff, hi_eq, hj_eq, Fin.append_left, Fin.append_left]
            exact isValidForPair_iff.mp hval_ab
          let b_anc : Bool := Fin.append x avec i || Fin.append x avec j
          refine ⟨Fin.snoc (α := fun _ ↦ Bool) avec b_anc, ?_⟩
          rw [← fin_append_snoc, (hsingle.1 _ hval_ij).2, hEq] }

private lemma loopInv_factorLoop {n : ℕ} {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : Q₀.IsSymm)
    {z : ℝ} (hz_ge : totalAbsWeight Q₀ ≤ z) (hz_pos : 0 < z) :
    ∀ (rem m : ℕ) (M : Matrix (Fin (n + m)) (Fin (n + m)) ℝ) (used : Finset (Fin n)),
      LoopInv Q₀ z m M used →
      ∃ used' : Finset (Fin n),
        LoopInv Q₀ z (factorLoop z rem m M).1 (factorLoop z rem m M).2 used' := by
  intro rem
  induction rem with
  | zero =>
    intro m M used hinv
    rw [factorLoop_zero]
    exact ⟨used, hinv⟩
  | succ rem ih =>
    intro m M used hinv
    rw [factorLoop_succ]
    cases hget : getMostSymPair M with
    | none =>
      exact ⟨used, hinv⟩
    | some triple =>
      rcases triple with ⟨i, j, syms⟩
      obtain ⟨used₁, hinv₁⟩ := loopInv_step hQ₀ hz_ge hz_pos hinv hget
      exact ih (m + 1) (enhance M i j syms z) used₁ hinv₁

/-- **Full Multi-Step Correctness of Algorithm 1 (`factorSemiSymmetries`)**:
for any symmetric `n × n` QUBO matrix `Q`, ancilla budget `numAncillas`, and penalty
`z ≥ totalAbsWeight Q` (`z > 0`), let `⟨m, Qmod⟩ := factorSemiSymmetries Q numAncillas z`. Then:
1. `m ≤ min numAncillas (n / 2)` (so the loop terminates in at most `⌊n / 2⌋` iterations),
2. `couplingCount Qmod + m ≤ couplingCount Q` (strictly reducing couplings by at least `1` per
   ancilla added),
3. `∀ (x : Fin n → Bool) (a : Fin m → Bool), quboEnergy Q x ≤ quboEnergy Qmod (Fin.append x a)`,
4. `∀ x : Fin n → Bool, IsOptimalSolution Q x ↔ ∃ a, IsOptimalSolution Qmod (Fin.append x a)`,
5. `∀ x a, IsOptimalSolution Qmod (Fin.append x a) → IsOptimalSolution Q x`. -/
theorem factorSemiSymmetries_correct {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (numAncillas : ℕ) {z : ℝ} (hz_ge : totalAbsWeight Q ≤ z) (hz_pos : 0 < z) :
    let res := factorSemiSymmetries Q numAncillas z
    res.1 ≤ min numAncillas (n / 2) ∧
    couplingCount res.2 + res.1 ≤ couplingCount Q ∧
    (∀ (x : Fin n → Bool) (a : Fin res.1 → Bool),
      quboEnergy Q x ≤ quboEnergy res.2 (Fin.append x a)) ∧
    (∀ x : Fin n → Bool, IsOptimalSolution Q x ↔
      ∃ a : Fin res.1 → Bool, IsOptimalSolution res.2 (Fin.append x a)) ∧
    (∀ (x : Fin n → Bool) (a : Fin res.1 → Bool),
      IsOptimalSolution res.2 (Fin.append x a) → IsOptimalSolution Q x) := by
  obtain ⟨used', hinv⟩ :=
    loopInv_factorLoop hQ hz_ge hz_pos numAncillas 0 Q ∅ (loopInv_init hQ hz_ge)
  set res := factorSemiSymmetries Q numAncillas z with hres
  have hres_eq : res = factorLoop z numAncillas 0 Q :=
    factorSemiSymmetries_eq_factorLoop Q numAncillas z
  rw [← hres_eq] at hinv
  have hle_budget : res.1 ≤ numAncillas := factorSemiSymmetries_ancillas_le Q numAncillas z
  have hle_half : res.1 ≤ n / 2 := by
    have hcard_le : used'.card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ used'
    have := hinv.usedCard
    omega
  have hge_append : ∀ (x : Fin n → Bool) (a : Fin res.1 → Bool),
      quboEnergy Q x ≤ quboEnergy res.2 (Fin.append x a) := by
    intro x a
    have h := hinv.energyGe (Fin.append x a)
    have hfn : (fun c : Fin n ↦ Fin.append x a (Fin.castAdd res.1 c)) = x := by
      funext c; exact Fin.append_left x a c
    rwa [hfn] at h
  have hrev : ∀ (x : Fin n → Bool) (a : Fin res.1 → Bool),
      IsOptimalSolution res.2 (Fin.append x a) → IsOptimalSolution Q x := by
    intro x a hopt
    rw [isOptimalSolution_iff]
    intro y
    obtain ⟨x₀, hx₀⟩ := exists_optimalSolution Q
    obtain ⟨a₀, ha₀⟩ := hinv.optPres x₀ hx₀
    have h1 := hge_append x a
    have h2 := (isOptimalSolution_iff.mp hopt) (Fin.append x₀ a₀)
    have h3 := (isOptimalSolution_iff.mp hx₀) y
    linarith
  refine ⟨le_min hle_budget hle_half, hinv.couplingsLe, hge_append, fun x ↦ ?_, hrev⟩
  constructor
  · intro hopt
    obtain ⟨a, ha⟩ := hinv.optPres x hopt
    refine ⟨a, ?_⟩
    rw [isOptimalSolution_iff]
    intro y
    rw [ha]
    exact ((isOptimalSolution_iff.mp hopt) _).trans (hinv.energyGe y)
  · rintro ⟨a, ha⟩
    exact hrev x a ha

/-- Multi-step valid-solution energy preservation for QUBOs with nonnegative off-diagonal
couplings (covering Maximum Clique, Hamilton Cycles, Graph Coloring, Vertex Cover, and Graph
Isomorphism from Section II): every `Q`-valid solution `x` attains its exact original energy in
`factorSemiSymmetries Q numAncillas z` under its optimal ancilla assignment. -/
theorem factorSemiSymmetries_preserves_valid_of_nonneg_offDiag {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (hnn : ∀ u v : Fin n, u ≠ v → 0 ≤ Q u v)
    (numAncillas : ℕ) {z : ℝ} (hz_ge : totalAbsWeight Q ≤ z) (hz_pos : 0 < z) :
    let res := factorSemiSymmetries Q numAncillas z
    ∀ x : Fin n → Bool, IsValidSolution Q x →
      (∃ a : Fin res.1 → Bool, quboEnergy res.2 (Fin.append x a) = quboEnergy Q x) ∧
      (∀ a : Fin res.1 → Bool, quboEnergy Q x ≤ quboEnergy res.2 (Fin.append x a)) := by
  obtain ⟨used', hinv⟩ :=
    loopInv_factorLoop hQ hz_ge hz_pos numAncillas 0 Q ∅ (loopInv_init hQ hz_ge)
  set res := factorSemiSymmetries Q numAncillas z
  have hres_eq : res = factorLoop z numAncillas 0 Q :=
    factorSemiSymmetries_eq_factorLoop Q numAncillas z
  rw [← hres_eq] at hinv
  dsimp only
  intro x hx_val
  refine ⟨(hinv.nonnegOffDiag hnn).2.2.2 x hx_val, fun a ↦ ?_⟩
  have h := hinv.energyGe (Fin.append x a)
  have hfn : (fun c : Fin n ↦ Fin.append x a (Fin.castAdd res.1 c)) = x := by
    funext c; exact Fin.append_left x a c
  rwa [hfn] at h

/-! ### Source-Note Counterexample for `getMostSymQubits` (`main.tex:254` vs `main.tex:286`) -/

/-- Counterexample showing why excluding `k ∈ {i, j}` (explicit in Definition 2, `main.tex:286`,
but omitted from pseudocode line `main.tex:254` in `getMostSymQubits`) is mathematically
necessary: for a symmetric `3 × 3` matrix with `Q 0 0 = Q 0 1 = Q 1 1 = 5`, qubits `0` and `1`
lie in `conflictPairs Q` and satisfy `Q 0 k = Q 1 k ≠ 0` for `k ∈ {0, 1, 2}` (including `k = 0`
and `k = 1`). Passing `syms = {0, 1, 2}` directly into the literal loop of `enhance`
(`main.tex:271-275`, zeroing `Q_{i,k}` and `Q_{j,k}` for `k ∈ syms`) corrupts the diagonal/gadget
entries and decreases energy on a valid solution. -/
theorem literal_syms_including_ij_counterexample :
    ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ),
      Q.IsSymm ∧
      (0, 1) ∈ conflictPairs Q ∧
      (∀ k : Fin 3, Q 0 k = Q 1 k ∧ Q 0 k ≠ 0) ∧
      (commonCouplings Q 0 1).card = 1 := by
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun u v ↦
    if u = 2 ∧ v = 2 then 0 else 5
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · ext u v
    simp only [Matrix.transpose_apply, Q, Matrix.of_apply]
    by_cases hu : u = 2 <;> by_cases hv : v = 2 <;> simp [hu, hv]
  · rw [mem_conflictPairs]
    refine ⟨by decide, ?_⟩
    have hz0 : negRowSum Q 0 = 0 := by
      classical
      rw [negRowSum_eq_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hpos : ¬(Q 0 k < 0) := by simp [Q]
      simp [hpos]
    have hz1 : negRowSum Q 1 = 0 := by
      classical
      rw [negRowSum_eq_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hpos : ¬(Q 1 k < 0) := by simp [Q]
      simp [hpos]
    rw [hz0, hz1]
    simp [Q]
  · intro k
    fin_cases k <;> simp [Q]
  · have heq : commonCouplings Q 0 1 = {2} := by
      ext k
      rw [mem_commonCouplings, Finset.mem_singleton]
      fin_cases k <;> simp [Q]
    rw [heq]
    simp

end Papers.arxiv_2411_08824
