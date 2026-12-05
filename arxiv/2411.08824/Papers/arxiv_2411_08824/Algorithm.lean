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

public import Papers.arxiv_2411_08824.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithm 1: Identifying and Factoring out Semi-Symmetries

Formalization of Algorithm 1 (`getConflictList`, `getMostSymQubits`, `enhance`, and the main
factoring loop) from Section IV (`main.tex:217-296`) of
*Reducing QAOA Circuit Depth by Factoring out Semi-Symmetries* (`arXiv:2411.08824`).

## Main definitions

* `Papers.arxiv_2411_08824.negRowSum`: negative row sum `Z[i] = ∑_{Q_{i,j} < 0} Q_{i,j}`
  (`main.tex:240`).
* `Papers.arxiv_2411_08824.conflictPairs`: sufficient conflict-detection set `getConflictList`
  (`main.tex:238-247`).
* `Papers.arxiv_2411_08824.getMostSymPair`: selects a conflict pair maximizing
  `|(commonCouplings Q i j)|` when at least `3` (`main.tex:250-261`, with Definition 2's
  `k ∉ {i, j}`).
* `Papers.arxiv_2411_08824.enhance`: appends one ancilla qubit factoring out `syms` with
  penalty `z` (`main.tex:264-277`, using `Q_{i,j} + 2 * z` matching Table I and Section IV.B).
* `Papers.arxiv_2411_08824.factorSemiSymmetries`: iterative factoring loop (`main.tex:221-235`).

## Main results

* `mem_conflictPairs_isConflicting`: soundness of `getConflictList`.
* `isConflicting_not_both_true_of_optimal`: optimal solutions never violate a conflicting pair.
* `isConflicting_iff_exact`: exact algebraic characterization of conflicting qubits.
* `enhance_isSymm` and `quboEnergy_enhance`: symmetry preservation and exact master energy-delta
  identity for `enhance`.
* `couplingCount_enhance`: exact coupling-count reduction `C(Q_mod) + |syms| = C(Q) + 2`.
-/

public section

namespace Papers.arxiv_2411_08824

open Matrix

/-- Negative row sum `Z[i] = ∑_{j : Q_{i,j} < 0} Q_{i,j}` used in `getConflictList`
(Algorithm 1, `main.tex:240`). -/
noncomputable def negRowSum {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ := by
  classical
  exact ∑ j : Fin n, if Q i j < 0 then Q i j else 0

/-- Formula for `negRowSum`. -/
theorem negRowSum_eq_sum {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    [DecidablePred fun j : Fin n ↦ Q i j < 0] :
    negRowSum Q i = ∑ j : Fin n, if Q i j < 0 then Q i j else 0 := by
  classical
  unfold negRowSum
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> rfl

/-- `negRowSum Q i` is always nonpositive. -/
theorem negRowSum_nonpos {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    negRowSum Q i ≤ 0 := by
  classical
  rw [negRowSum_eq_sum]
  refine Finset.sum_nonpos fun j _ ↦ ?_
  split_ifs with h
  · exact le_of_lt h
  · exact le_refl 0

/-- Every single negative entry of row `i` is an upper bound on `negRowSum Q i`. -/
theorem negRowSum_le_entry_of_neg {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n}
    (hneg : Q i j < 0) :
    negRowSum Q i ≤ Q i j := by
  classical
  rw [negRowSum_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  simp only [hneg, ↓reduceIte]
  have hrest : ∑ k ∈ Finset.univ.erase j, (if Q i k < 0 then Q i k else 0) ≤ 0 := by
    refine Finset.sum_nonpos fun k _ ↦ ?_
    split_ifs with h
    · exact le_of_lt h
    · exact le_refl 0
  linarith

/-- Lower bound on the linear contribution of row `i` (excluding column `j`) via `negRowSum`. -/
theorem negRowSum_le_row_linear {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n}
    (hij : i ≠ j) (x : Fin n → Bool) :
    negRowSum Q i ≤ Q i i + ∑ k ∈ (Finset.univ.erase i).erase j, Q i k * boolToReal (x k) := by
  classical
  rw [negRowSum_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hi : (if Q i i < 0 then Q i i else 0) ≤ Q i i := by
    split_ifs with h
    · exact le_refl _
    · exact le_of_not_gt h
  have hj : (if Q i j < 0 then Q i j else 0) ≤ 0 := by
    split_ifs with h
    · exact le_of_lt h
    · exact le_refl 0
  have hrest :
      (∑ k ∈ (Finset.univ.erase i).erase j, if Q i k < 0 then Q i k else 0) ≤
      ∑ k ∈ (Finset.univ.erase i).erase j, Q i k * boolToReal (x k) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    cases x k
    · simp only [boolToReal_false, mul_zero]
      split_ifs with h
      · exact le_of_lt h
      · exact le_refl 0
    · simp only [boolToReal_true, mul_one]
      split_ifs with h
      · exact le_refl _
      · exact le_of_not_gt h
  linarith

/-- The set of candidate conflicting pairs computed by `getConflictList(Q, n)`
(Algorithm 1, `main.tex:238-247`): all `(i, j)` with `i < j` and `Q i j > -Z[i] - Z[j]`. -/
noncomputable def conflictPairs {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter (fun p ↦ p.1 < p.2 ∧ -negRowSum Q p.1 - negRowSum Q p.2 < Q p.1 p.2)

/-- Membership characterization for `conflictPairs`. -/
theorem mem_conflictPairs {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {i j : Fin n} :
    (i, j) ∈ conflictPairs Q ↔ i < j ∧ -negRowSum Q i - negRowSum Q j < Q i j := by
  classical
  simp [conflictPairs]

/-- Every pair in `conflictPairs Q` has a strictly positive coupling `Q i j > 0`. -/
theorem mem_conflictPairs_entry_pos {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {i j : Fin n}
    (h : (i, j) ∈ conflictPairs Q) : 0 < Q i j := by
  rw [mem_conflictPairs] at h
  have hzi := negRowSum_nonpos Q i
  have hzj := negRowSum_nonpos Q j
  linarith

/-- Soundness of `getConflictList` (Algorithm 1, `main.tex:238-247`): every pair `(i, j)` returned
by `conflictPairs Q` on a symmetric matrix `Q` is genuinely conflicting (Definition 1). -/
theorem mem_conflictPairs_isConflicting {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) {i j : Fin n} (h : (i, j) ∈ conflictPairs Q) :
    IsConflicting Q i j := by
  rw [mem_conflictPairs] at h
  have hij : i ≠ j := ne_of_lt h.1
  rw [isConflicting_iff]
  refine ⟨hij, fun x ↦ ?_⟩
  have hzi := negRowSum_nonpos Q i
  have hzj := negRowSum_nonpos Q j
  have hli := negRowSum_le_row_linear Q hij x
  have hlj := negRowSum_le_row_linear Q hij.symm x
  rw [Finset.erase_right_comm] at hlj
  have hs1 := quboEnergy_setPair_true_true_sub_true_false hQ x hij
  have hs2 := quboEnergy_setPair_true_true_sub_false_true hQ x hij
  have hs3 := quboEnergy_setPair_true_true_sub_false_false hQ x hij
  have hsum :
      (∑ k ∈ (Finset.univ.erase i).erase j, (Q i k + Q j k) * boolToReal (x k)) =
      (∑ k ∈ (Finset.univ.erase i).erase j, Q i k * boolToReal (x k)) +
      (∑ k ∈ (Finset.univ.erase i).erase j, Q j k * boolToReal (x k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- No global optimal solution of `Q` assigns `true` to both qubits of a conflicting pair. -/
theorem isConflicting_not_both_true_of_optimal {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {i j : Fin n} (hc : IsConflicting Q i j) {x : Fin n → Bool}
    (hopt : IsOptimalSolution Q x) :
    IsValidForPair i j x := by
  rw [isValidForPair_iff]
  by_contra h
  push Not at h
  have hxi : x i = true := by cases h1 : x i <;> simp_all
  have hxj : x j = true := by cases h2 : x j <;> simp_all
  have hlt := ((isConflicting_iff.mp hc).2 x).1
  have hself : setPair x i j true true = x := by
    simpa [hxi, hxj] using setPair_eq_self x i j
  rw [hself] at hlt
  have hle := (isOptimalSolution_iff.mp hopt) (setPair x i j true false)
  linarith

/-- Exact algebraic characterization of `IsConflicting Q i j` for a symmetric matrix `Q`. -/
theorem isConflicting_iff_exact {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {i j : Fin n} :
    IsConflicting Q i j ↔
      i ≠ j ∧
        0 < Q j j + Q i j + ∑ k ∈ (Finset.univ.erase i).erase j, min (Q j k) 0 ∧
        0 < Q i i + Q i j + ∑ k ∈ (Finset.univ.erase i).erase j, min (Q i k) 0 ∧
        0 < Q i i + Q j j + Q i j +
          ∑ k ∈ (Finset.univ.erase i).erase j, min (Q i k + Q j k) 0 := by
  classical
  rw [isConflicting_iff]
  constructor
  · rintro ⟨hij, hall⟩
    refine ⟨hij, ?_, ?_, ?_⟩
    · let x : Fin n → Bool := fun k ↦ decide (Q j k < 0)
      have h1 := (hall x).1
      have hs := quboEnergy_setPair_true_true_sub_true_false hQ x hij
      have hmin :
          (∑ k ∈ (Finset.univ.erase i).erase j, Q j k * boolToReal (x k)) =
          ∑ k ∈ (Finset.univ.erase i).erase j, min (Q j k) 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hlt : Q j k < 0
        · simp [x, hlt, min_eq_left (le_of_lt hlt)]
        · simp [x, hlt, min_eq_right (le_of_not_gt hlt)]
      linarith
    · let x : Fin n → Bool := fun k ↦ decide (Q i k < 0)
      have h2 := (hall x).2.1
      have hs := quboEnergy_setPair_true_true_sub_false_true hQ x hij
      have hmin :
          (∑ k ∈ (Finset.univ.erase i).erase j, Q i k * boolToReal (x k)) =
          ∑ k ∈ (Finset.univ.erase i).erase j, min (Q i k) 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hlt : Q i k < 0
        · simp [x, hlt, min_eq_left (le_of_lt hlt)]
        · simp [x, hlt, min_eq_right (le_of_not_gt hlt)]
      linarith
    · let x : Fin n → Bool := fun k ↦ decide (Q i k + Q j k < 0)
      have h3 := (hall x).2.2
      have hs := quboEnergy_setPair_true_true_sub_false_false hQ x hij
      have hmin :
          (∑ k ∈ (Finset.univ.erase i).erase j, (Q i k + Q j k) * boolToReal (x k)) =
          ∑ k ∈ (Finset.univ.erase i).erase j, min (Q i k + Q j k) 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hlt : Q i k + Q j k < 0
        · simp [x, hlt, min_eq_left (le_of_lt hlt)]
        · simp [x, hlt, min_eq_right (le_of_not_gt hlt)]
      linarith
  · rintro ⟨hij, h1, h2, h3⟩
    refine ⟨hij, fun x ↦ ?_⟩
    have hle : ∀ (c : Fin n → ℝ),
        (∑ k ∈ (Finset.univ.erase i).erase j, min (c k) 0) ≤
        ∑ k ∈ (Finset.univ.erase i).erase j, c k * boolToReal (x k) := fun c ↦ by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      cases x k
      · simp
      · simp
    have hs1 := quboEnergy_setPair_true_true_sub_true_false hQ x hij
    have hs2 := quboEnergy_setPair_true_true_sub_false_true hQ x hij
    have hs3 := quboEnergy_setPair_true_true_sub_false_false hQ x hij
    have hm1 := hle (fun k ↦ Q j k)
    have hm2 := hle (fun k ↦ Q i k)
    have hm3 := hle (fun k ↦ Q i k + Q j k)
    refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The `enhance` transformation of Algorithm 1 (`main.tex:264-277`, with `Q_{i,j} + 2 * z`
matching Table I and the Proposition proof in `main.tex:339, 380-383`):
appends a new ancilla qubit `Fin.last n`, adds the penalty `z (x_i + x_j - x_a)²`, and transfers
the common couplings of `i` and `j` to `syms` onto the ancilla qubit `Fin.last n`. -/
def enhance {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) (syms : Finset (Fin n))
    (z : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun u v ↦
    Fin.lastCases
      (Fin.lastCases z (fun b ↦ if b = i ∨ b = j then -2 * z else if b ∈ syms then Q i b else 0) v)
      (fun a ↦
        Fin.lastCases
          (if a = i ∨ a = j then -2 * z else if a ∈ syms then Q i a else 0)
          (fun b ↦
            if a = i ∧ b = i then Q i i + z
            else if a = j ∧ b = j then Q j j + z
            else if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then Q a b + 2 * z
            else if (a = i ∧ b ∈ syms) ∨ (b = i ∧ a ∈ syms) ∨
                    (a = j ∧ b ∈ syms) ∨ (b = j ∧ a ∈ syms) then 0
            else Q a b)
          v)
      u

/-- `enhance Q i j syms z` preserves symmetry of `Q`. -/
theorem enhance_isSymm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (i j : Fin n) (syms : Finset (Fin n)) (z : ℝ) :
    (enhance Q i j syms z).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, enhance, Matrix.of_apply]
  refine Fin.lastCases ?_ (fun a ↦ ?_) u <;> refine Fin.lastCases ?_ (fun b ↦ ?_) v
  · simp
  · simp
  · simp
  · simp only [Fin.lastCases_castSucc]
    by_cases h1 : a = i ∧ b = i
    · rcases h1 with ⟨rfl, rfl⟩; simp
    · have h1' : ¬(b = i ∧ a = i) := fun h ↦ h1 ⟨h.2, h.1⟩
      simp only [h1, h1', ↓reduceIte]
      by_cases h2 : a = j ∧ b = j
      · rcases h2 with ⟨rfl, rfl⟩; simp
      · have h2' : ¬(b = j ∧ a = j) := fun h ↦ h2 ⟨h.2, h.1⟩
        simp only [h2, h2', ↓reduceIte]
        by_cases h3 : (a = i ∧ b = j) ∨ (a = j ∧ b = i)
        · have h3' : (b = i ∧ a = j) ∨ (b = j ∧ a = i) :=
            h3.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩)
          simp only [h3, h3', ↓reduceIte, hQ.apply a b]
        · have h3' : ¬((b = i ∧ a = j) ∨ (b = j ∧ a = i)) :=
            fun h ↦ h3 (h.elim (fun p ↦ Or.inr ⟨p.2, p.1⟩) (fun p ↦ Or.inl ⟨p.2, p.1⟩))
          simp only [h3, h3', ↓reduceIte]
          by_cases h4 : (a = i ∧ b ∈ syms) ∨ (b = i ∧ a ∈ syms) ∨
              (a = j ∧ b ∈ syms) ∨ (b = j ∧ a ∈ syms)
          · have h4' : (b = i ∧ a ∈ syms) ∨ (a = i ∧ b ∈ syms) ∨
                (b = j ∧ a ∈ syms) ∨ (a = j ∧ b ∈ syms) := by
              rcases h4 with h | h | h | h
              · exact Or.inr (Or.inl h)
              · exact Or.inl h
              · exact Or.inr (Or.inr (Or.inr h))
              · exact Or.inr (Or.inr (Or.inl h))
            simp only [h4, h4', ↓reduceIte]
          · have h4' : ¬((b = i ∧ a ∈ syms) ∨ (a = i ∧ b ∈ syms) ∨
                (b = j ∧ a ∈ syms) ∨ (a = j ∧ b ∈ syms)) := by
              intro h
              apply h4
              rcases h with h | h | h | h
              · exact Or.inr (Or.inl h)
              · exact Or.inl h
              · exact Or.inr (Or.inr (Or.inr h))
              · exact Or.inr (Or.inr (Or.inl h))
            simp only [h4, h4', ↓reduceIte, hQ.apply a b]

/-- Ancilla diagonal entry of `enhance Q i j syms z`. -/
theorem enhance_last_last {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n)
    (syms : Finset (Fin n)) (z : ℝ) :
    enhance Q i j syms z (Fin.last n) (Fin.last n) = z := by
  simp [enhance]

/-- Ancilla-column entry `(a.castSucc, Fin.last n)` of `enhance Q i j syms z`. -/
theorem enhance_castSucc_last {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n)
    (syms : Finset (Fin n)) (z : ℝ) (a : Fin n) :
    enhance Q i j syms z a.castSucc (Fin.last n) =
      if a = i ∨ a = j then -2 * z else if a ∈ syms then Q i a else 0 := by
  simp [enhance]

/-- Ancilla-row entry `(Fin.last n, b.castSucc)` of `enhance Q i j syms z`. -/
theorem enhance_last_castSucc {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n)
    (syms : Finset (Fin n)) (z : ℝ) (b : Fin n) :
    enhance Q i j syms z (Fin.last n) b.castSucc =
      if b = i ∨ b = j then -2 * z else if b ∈ syms then Q i b else 0 := by
  simp [enhance]

/-- Original-block entry `(a.castSucc, b.castSucc)` of `enhance Q i j syms z`. -/
theorem enhance_castSucc_castSucc {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n)
    (syms : Finset (Fin n)) (z : ℝ) (a b : Fin n) :
    enhance Q i j syms z a.castSucc b.castSucc =
      if a = i ∧ b = i then Q i i + z
      else if a = j ∧ b = j then Q j j + z
      else if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then Q a b + 2 * z
      else if (a = i ∧ b ∈ syms) ∨ (b = i ∧ a ∈ syms) ∨
              (a = j ∧ b ∈ syms) ∨ (b = j ∧ a ∈ syms) then 0
      else Q a b := by
  simp [enhance]

/-- Master energy-delta identity for a single `enhance` step (Section IV.B, `main.tex:362-384`):
appending ancilla bit `b` changes the QUBO energy by
`z (x_i + x_j - b)² + (b - x_i - x_j) ∑_{k ∈ syms} Q_{i,k} x_k`. -/
theorem quboEnergy_enhance {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {i j : Fin n} (hij : i ≠ j) {syms : Finset (Fin n)} (hi : i ∉ syms) (hj : j ∉ syms)
    (hsym : ∀ k ∈ syms, Q i k = Q j k) (z : ℝ) (x : Fin n → Bool) (b : Bool) :
    quboEnergy (enhance Q i j syms z) (Fin.snoc (α := fun _ ↦ Bool) x b) =
      quboEnergy Q x +
        z * (boolToReal (x i) + boolToReal (x j) - boolToReal b) ^ 2 +
        (boolToReal b - boolToReal (x i) - boolToReal (x j)) *
          ∑ k ∈ syms, Q i k * boolToReal (x k) := by
  let xm : Fin (n + 1) → Bool := Fin.snoc (α := fun _ ↦ Bool) x b
  have hxm_cast : ∀ a : Fin n, xm a.castSucc = x a := fun a ↦ by simp [xm]
  have hxm_last : xm (Fin.last n) = b := by simp [xm]
  rw [quboEnergy_eq_diag_add_offDiag, quboEnergy_eq_diag_add_offDiag]
  -- Step 1: Diagonal contribution difference
  have hdiag :
      (∑ u : Fin (n + 1), boolToReal (xm u) * enhance Q i j syms z u u) -
      (∑ a : Fin n, boolToReal (x a) * Q a a) =
      z * (boolToReal (x i) + boolToReal (x j) + boolToReal b) := by
    rw [Fin.sum_univ_castSucc, hxm_last, enhance_last_last]
    have hdiff_orig :
        (∑ a : Fin n, boolToReal (xm a.castSucc) * enhance Q i j syms z a.castSucc a.castSucc) -
        (∑ a : Fin n, boolToReal (x a) * Q a a) =
        z * (boolToReal (x i) + boolToReal (x j)) := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ a : Fin n,
          boolToReal (xm a.castSucc) * enhance Q i j syms z a.castSucc a.castSucc -
            boolToReal (x a) * Q a a =
          (if a = i then z * boolToReal (x i) else 0) +
          (if a = j then z * boolToReal (x j) else 0) := fun a ↦ by
        rw [hxm_cast, enhance_castSucc_castSucc]
        by_cases hai : a = i
        · subst hai; simp only [and_self, ↓reduceIte, hij]; ring
        · by_cases haj : a = j
          · subst haj; simp only [hai, and_self, ↓reduceIte]; ring
          · simp [hai, haj]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    linarith
  -- Step 2: Ancilla off-diagonal column `(a.castSucc, Fin.last n)`
  have hanc :
      (∑ a : Fin n,
        if a.castSucc < Fin.last n then
          boolToReal (xm a.castSucc) * boolToReal (xm (Fin.last n)) *
            enhance Q i j syms z a.castSucc (Fin.last n)
        else 0) =
      -2 * z * boolToReal b * (boolToReal (x i) + boolToReal (x j)) +
        boolToReal b * ∑ k ∈ syms, Q i k * boolToReal (x k) := by
    have hterm : ∀ a : Fin n,
        (if a.castSucc < Fin.last n then
          boolToReal (xm a.castSucc) * boolToReal (xm (Fin.last n)) *
            enhance Q i j syms z a.castSucc (Fin.last n)
        else 0) =
        (if a = i then -2 * z * boolToReal b * boolToReal (x i) else 0) +
        (if a = j then -2 * z * boolToReal b * boolToReal (x j) else 0) +
        (if a ∈ syms then boolToReal b * (Q i a * boolToReal (x a)) else 0) := fun a ↦ by
      simp only [Fin.castSucc_lt_last, ↓reduceIte, hxm_cast, hxm_last, enhance_castSucc_last]
      by_cases hai : a = i
      · subst hai; simp only [true_or, ↓reduceIte, hij, hi]; ring
      · by_cases haj : a = j
        · subst haj; simp only [or_true, ↓reduceIte, hai, hj]; ring
        · by_cases has : a ∈ syms
          · simp only [hai, haj, or_self, ↓reduceIte, has]; ring
          · simp [hai, haj, has]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
    ring
  -- Step 3: Original-block off-diagonal difference
  have horig_off :
      (∑ a : Fin n, ∑ c : Fin n,
        if a.castSucc < c.castSucc then
          boolToReal (xm a.castSucc) * boolToReal (xm c.castSucc) *
            enhance Q i j syms z a.castSucc c.castSucc
        else 0) -
      (∑ a : Fin n, ∑ c : Fin n,
        if a < c then boolToReal (x a) * boolToReal (x c) * Q a c else 0) =
      2 * z * boolToReal (x i) * boolToReal (x j) -
        (boolToReal (x i) + boolToReal (x j)) * ∑ k ∈ syms, Q i k * boolToReal (x k) := by
    rw [← Finset.sum_sub_distrib]
    have hinner : ∀ a : Fin n,
        (∑ c : Fin n,
          if a.castSucc < c.castSucc then
            boolToReal (xm a.castSucc) * boolToReal (xm c.castSucc) *
              enhance Q i j syms z a.castSucc c.castSucc
          else 0) -
        (∑ c : Fin n,
          if a < c then boolToReal (x a) * boolToReal (x c) * Q a c else 0) =
        ∑ c : Fin n,
          if a < c then
            boolToReal (x a) * boolToReal (x c) *
              (enhance Q i j syms z a.castSucc c.castSucc - Q a c)
          else 0 := fun a ↦ by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [Fin.castSucc_lt_castSucc_iff, hxm_cast]
      split_ifs <;> ring
    simp_rw [hinner]
    have hpoint : ∀ a c : Fin n,
        (if a < c then
          boolToReal (x a) * boolToReal (x c) *
            (enhance Q i j syms z a.castSucc c.castSucc - Q a c)
        else 0) =
        (if a < c ∧ ((a = i ∧ c = j) ∨ (a = j ∧ c = i)) then
          2 * z * boolToReal (x i) * boolToReal (x j) else 0) +
        (if a < c ∧ ((a = i ∧ c ∈ syms) ∨ (c = i ∧ a ∈ syms)) then
          -boolToReal (x i) * (Q i (if a = i then c else a) *
            boolToReal (x (if a = i then c else a))) else 0) +
        (if a < c ∧ ((a = j ∧ c ∈ syms) ∨ (c = j ∧ a ∈ syms)) then
          -boolToReal (x j) * (Q i (if a = j then c else a) *
            boolToReal (x (if a = j then c else a))) else 0) := fun a c ↦ by
      by_cases hlt : a < c
      · have hne : a ≠ c := ne_of_lt hlt
        rw [enhance_castSucc_castSucc]
        have ha1 : ¬(a = i ∧ c = i) := fun h ↦ hne (h.1.trans h.2.symm)
        have ha2 : ¬(a = j ∧ c = j) := fun h ↦ hne (h.1.trans h.2.symm)
        simp only [hlt, true_and, ha1, ha2, ↓reduceIte]
        by_cases hp : (a = i ∧ c = j) ∨ (a = j ∧ c = i)
        · have hni : ¬((a = i ∧ c ∈ syms) ∨ (c = i ∧ a ∈ syms)) := by
            rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hi, hj]
          have hnj : ¬((a = j ∧ c ∈ syms) ∨ (c = j ∧ a ∈ syms)) := by
            rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hi, hj]
          simp only [hp, ↓reduceIte, hni, hnj, add_zero]
          rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
        · simp only [hp, ↓reduceIte, zero_add]
          by_cases hsi : (a = i ∧ c ∈ syms) ∨ (c = i ∧ a ∈ syms)
          · have hnj : ¬((a = j ∧ c ∈ syms) ∨ (c = j ∧ a ∈ syms)) := by
              rcases hsi with ⟨hai, hc⟩ | ⟨hci, ha⟩
              · rintro (⟨haj, _⟩ | ⟨hcj, _⟩)
                · exact hij (hai.symm.trans haj)
                · exact hj (hcj ▸ hc)
              · rintro (⟨haj, _⟩ | ⟨hcj, _⟩)
                · exact hj (haj ▸ ha)
                · exact hij (hci.symm.trans hcj)
            have hor : (a = i ∧ c ∈ syms) ∨ (c = i ∧ a ∈ syms) ∨
                (a = j ∧ c ∈ syms) ∨ (c = j ∧ a ∈ syms) :=
              hsi.elim Or.inl (fun h ↦ Or.inr (Or.inl h))
            simp only [hor, ↓reduceIte]
            simp only [hsi, hnj, ↓reduceIte, add_zero]
            rcases hsi with ⟨hai, _⟩ | ⟨hci, _⟩
            · simp only [hai, ↓reduceIte]; ring
            · have hca : Q a i = Q i a := hQ.apply i a
              have hne_ai : a ≠ i := hci ▸ hne
              simp only [hci, hne_ai, ↓reduceIte, hca]; ring
          · by_cases hsj : (a = j ∧ c ∈ syms) ∨ (c = j ∧ a ∈ syms)
            · have hor : (a = i ∧ c ∈ syms) ∨ (c = i ∧ a ∈ syms) ∨
                  (a = j ∧ c ∈ syms) ∨ (c = j ∧ a ∈ syms) :=
                Or.inr (Or.inr hsj)
              simp only [hor, ↓reduceIte]
              simp only [hsi, hsj, ↓reduceIte, zero_add]
              rcases hsj with ⟨haj, hc⟩ | ⟨hcj, ha⟩
              · have hq : Q j c = Q i c := (hsym c hc).symm
                simp only [haj, ↓reduceIte, hq]; ring
              · have hq : Q a j = Q i a := (hQ.apply j a).trans (hsym a ha).symm
                have hne_aj : a ≠ j := hcj ▸ hne
                simp only [hcj, hne_aj, ↓reduceIte, hq]; ring
            · simp [hsi, hsj]
      · simp [hlt]
    simp_rw [hpoint, Finset.sum_add_distrib]
    have hpair_sum :
        (∑ a : Fin n, ∑ c : Fin n,
          if a < c ∧ ((a = i ∧ c = j) ∨ (a = j ∧ c = i)) then
            2 * z * boolToReal (x i) * boolToReal (x j) else 0) =
        2 * z * boolToReal (x i) * boolToReal (x j) := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hsimp : ∀ a c : Fin n,
            (a < c ∧ ((a = i ∧ c = j) ∨ (a = j ∧ c = i))) ↔ (a = i ∧ c = j) := fun a c ↦ by
          constructor
          · rintro ⟨h1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact ⟨rfl, rfl⟩
            · exact absurd hlt (lt_asymm h1)
          · rintro ⟨rfl, rfl⟩; exact ⟨hlt, Or.inl ⟨rfl, rfl⟩⟩
        simp_rw [hsimp]
        have hrow : ∀ a : Fin n,
            (∑ c : Fin n, if a = i ∧ c = j then
              2 * z * boolToReal (x i) * boolToReal (x j) else 0) =
            if a = i then 2 * z * boolToReal (x i) * boolToReal (x j) else 0 := fun a ↦ by
          by_cases ha : a = i <;> simp [ha]
        simp_rw [hrow]
        simp
      · have hsimp : ∀ a c : Fin n,
            (a < c ∧ ((a = i ∧ c = j) ∨ (a = j ∧ c = i))) ↔ (a = j ∧ c = i) := fun a c ↦ by
          constructor
          · rintro ⟨h1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact absurd hgt (lt_asymm h1)
            · exact ⟨rfl, rfl⟩
          · rintro ⟨rfl, rfl⟩; exact ⟨hgt, Or.inr ⟨rfl, rfl⟩⟩
        simp_rw [hsimp]
        have hrow : ∀ a : Fin n,
            (∑ c : Fin n, if a = j ∧ c = i then
              2 * z * boolToReal (x i) * boolToReal (x j) else 0) =
            if a = j then 2 * z * boolToReal (x i) * boolToReal (x j) else 0 := fun a ↦ by
          by_cases ha : a = j <;> simp [ha]
        simp_rw [hrow]
        simp
    have hsym_sum : ∀ (u : Fin n) (hu : u ∉ syms),
        (∑ a : Fin n, ∑ c : Fin n,
          if a < c ∧ ((a = u ∧ c ∈ syms) ∨ (c = u ∧ a ∈ syms)) then
            -boolToReal (x u) * (Q i (if a = u then c else a) *
              boolToReal (x (if a = u then c else a))) else 0) =
        -boolToReal (x u) * ∑ k ∈ syms, Q i k * boolToReal (x k) := fun u hu ↦ by
      have hsplit : ∀ a c : Fin n,
          (if a < c ∧ ((a = u ∧ c ∈ syms) ∨ (c = u ∧ a ∈ syms)) then
            -boolToReal (x u) * (Q i (if a = u then c else a) *
              boolToReal (x (if a = u then c else a))) else 0) =
          (if a = u ∧ u < c ∧ c ∈ syms then
            -boolToReal (x u) * (Q i c * boolToReal (x c)) else 0) +
          (if c = u ∧ a < u ∧ a ∈ syms then
            -boolToReal (x u) * (Q i a * boolToReal (x a)) else 0) := fun a c ↦ by
        by_cases h1 : a = u ∧ u < c ∧ c ∈ syms
        · simp [h1]
        · by_cases h2 : c = u ∧ a < u ∧ a ∈ syms
          · have hne : a ≠ u := ne_of_lt h2.2.1
            simp [h2, hne]
          · have hcond : ¬(a < c ∧ ((a = u ∧ c ∈ syms) ∨ (c = u ∧ a ∈ syms))) := by
              rintro ⟨hlt, ⟨rfl, hc⟩ | ⟨rfl, ha⟩⟩
              · exact h1 ⟨rfl, hlt, hc⟩
              · exact h2 ⟨rfl, hlt, ha⟩
            simp [h1, h2, hcond]
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hgt_sum :
          (∑ a : Fin n, ∑ c : Fin n,
            if a = u ∧ u < c ∧ c ∈ syms then
              -boolToReal (x u) * (Q i c * boolToReal (x c)) else 0) =
          ∑ k : Fin n, if u < k ∧ k ∈ syms then
            -boolToReal (x u) * (Q i k * boolToReal (x k)) else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        have hzero :
            (∑ a ∈ Finset.univ.erase u, ∑ c : Fin n,
              if a = u ∧ u < c ∧ c ∈ syms then
                -boolToReal (x u) * (Q i c * boolToReal (x c)) else 0) = 0 := by
          refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun c _ ↦ ?_
          simp [Finset.ne_of_mem_erase ha]
        rw [hzero, add_zero]
        simp
      have hlt_sum :
          (∑ a : Fin n, ∑ c : Fin n,
            if c = u ∧ a < u ∧ a ∈ syms then
              -boolToReal (x u) * (Q i a * boolToReal (x a)) else 0) =
          ∑ k : Fin n, if k < u ∧ k ∈ syms then
            -boolToReal (x u) * (Q i k * boolToReal (x k)) else 0 := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        have hzero :
            (∑ c ∈ Finset.univ.erase u,
              if c = u ∧ a < u ∧ a ∈ syms then
                -boolToReal (x u) * (Q i a * boolToReal (x a)) else 0) = 0 := by
          refine Finset.sum_eq_zero fun c hc ↦ ?_
          simp [Finset.ne_of_mem_erase hc]
        rw [hzero, add_zero]
        simp
      rw [hgt_sum, hlt_sum, ← Finset.sum_add_distrib]
      have hcombine :
          (∑ k : Fin n,
            ((if u < k ∧ k ∈ syms then -boolToReal (x u) * (Q i k * boolToReal (x k)) else 0) +
             (if k < u ∧ k ∈ syms then -boolToReal (x u) * (Q i k * boolToReal (x k)) else 0))) =
          ∑ k : Fin n, if k ∈ syms then -boolToReal (x u) * (Q i k * boolToReal (x k)) else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k ∈ syms
        · have hne : k ≠ u := fun h ↦ hu (h ▸ hk)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · simp [hk, hlt, not_lt.mpr (le_of_lt hlt)]
          · simp [hk, hgt, not_lt.mpr (le_of_lt hgt)]
        · simp [hk]
      rw [hcombine, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        ← Finset.mul_sum]
    rw [hpair_sum, hsym_sum i hi, hsym_sum j hj]
    ring
  -- Step 4: Combine all contributions on Fin (n + 1)
  have hoff_total :
      (∑ u : Fin (n + 1), ∑ v : Fin (n + 1),
        if u < v then boolToReal (xm u) * boolToReal (xm v) * enhance Q i j syms z u v else 0) =
      (∑ a : Fin n, ∑ c : Fin n,
        if a.castSucc < c.castSucc then
          boolToReal (xm a.castSucc) * boolToReal (xm c.castSucc) *
            enhance Q i j syms z a.castSucc c.castSucc
        else 0) +
      (∑ a : Fin n,
        if a.castSucc < Fin.last n then
          boolToReal (xm a.castSucc) * boolToReal (xm (Fin.last n)) *
            enhance Q i j syms z a.castSucc (Fin.last n)
        else 0) := by
    rw [Fin.sum_univ_castSucc]
    have hlast_row :
        (∑ v : Fin (n + 1),
          if Fin.last n < v then
            boolToReal (xm (Fin.last n)) * boolToReal (xm v) *
              enhance Q i j syms z (Fin.last n) v
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hnot : ¬(Fin.last n < v) := not_lt.mpr (Fin.le_last v)
      simp [hnot]
    rw [hlast_row, add_zero]
    have hsplit_col :
        (∑ a : Fin n, ∑ v : Fin (n + 1),
          if a.castSucc < v then
            boolToReal (xm a.castSucc) * boolToReal (xm v) *
              enhance Q i j syms z a.castSucc v
          else 0) =
        ∑ a : Fin n,
          ((∑ c : Fin n,
            if a.castSucc < c.castSucc then
              boolToReal (xm a.castSucc) * boolToReal (xm c.castSucc) *
                enhance Q i j syms z a.castSucc c.castSucc
            else 0) +
          (if a.castSucc < Fin.last n then
            boolToReal (xm a.castSucc) * boolToReal (xm (Fin.last n)) *
              enhance Q i j syms z a.castSucc (Fin.last n)
          else 0)) := by
      refine Finset.sum_congr rfl fun a _ ↦ Fin.sum_univ_castSucc _
    rw [hsplit_col, Finset.sum_add_distrib]
  have hsq :
      (boolToReal (x i) + boolToReal (x j) - boolToReal b) ^ 2 =
      boolToReal (x i) + boolToReal (x j) + boolToReal b +
        2 * boolToReal (x i) * boolToReal (x j) -
        2 * boolToReal b * (boolToReal (x i) + boolToReal (x j)) := by
    have h1 := boolToReal_mul_self (x i)
    have h2 := boolToReal_mul_self (x j)
    have h3 := boolToReal_mul_self b
    nlinarith
  rw [hoff_total, hanc, hsq]
  linarith

/-- Exact coupling-count relation for a single `enhance` step:
factoring out `syms` removes `2 * syms.card` couplings and adds `2 + syms.card` couplings to the
new ancilla, yielding `couplingCount (enhance Q i j syms z) + syms.card = couplingCount Q + 2`. -/
theorem couplingCount_enhance {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {i j : Fin n} (hij : i ≠ j) {syms : Finset (Fin n)} (hi : i ∉ syms) (hj : j ∉ syms)
    (hsym : ∀ k ∈ syms, Q i k = Q j k ∧ Q i k ≠ 0) {z : ℝ} (hz : z ≠ 0)
    (hQij : Q i j ≠ 0) (hQij_new : Q i j + 2 * z ≠ 0) :
    couplingCount (enhance Q i j syms z) + syms.card = couplingCount Q + 2 := by
  classical
  let P_mod : Finset (Fin (n + 1) × Fin (n + 1)) :=
    Finset.univ.filter (fun p ↦ p.1 < p.2 ∧ enhance Q i j syms z p.1 p.2 ≠ 0)
  let P_orig : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p ↦ p.1 < p.2 ∧ Q p.1 p.2 ≠ 0)
  rw [couplingCount_eq_card, couplingCount_eq_card]
  change P_mod.card + syms.card = P_orig.card + 2
  -- Split P_mod into pairs with second coord < last n and second coord = last n
  let P_mod_old : Finset (Fin (n + 1) × Fin (n + 1)) := P_mod.filter (fun p ↦ p.2 ≠ Fin.last n)
  let P_mod_new : Finset (Fin (n + 1) × Fin (n + 1)) := P_mod.filter (fun p ↦ p.2 = Fin.last n)
  have hsplit : P_mod.card = P_mod_old.card + P_mod_new.card := by
    have hunion : P_mod_old ∪ P_mod_new = P_mod := by
      ext p
      simp only [P_mod_old, P_mod_new, Finset.mem_union, Finset.mem_filter]
      by_cases h : p.2 = Fin.last n <;> simp [h]
    have hdisj : Disjoint P_mod_old P_mod_new := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2
      exact h1 h2
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  -- Card of P_mod_new equals 2 + syms.card (couplings to i, j, and syms)
  have hcard_new : P_mod_new.card = 2 + syms.card := by
    let S_anc : Finset (Fin n) := insert i (insert j syms)
    have hcard_S : S_anc.card = 2 + syms.card := by
      have hi_not : i ∉ insert j syms := by
        simp [Finset.mem_insert, hij, hi]
      rw [Finset.card_insert_of_notMem hi_not, Finset.card_insert_of_notMem hj]
      omega
    rw [← hcard_S]
    refine Finset.card_bij (fun p hp ↦ p.1.castPred (by
        intro hlast
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
        rw [hlast] at hlt
        exact not_lt.mpr (Fin.le_last p.2) hlt)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, hlt, hne⟩ := Finset.mem_filter.mp hp1
      have hnotlast : p.1 ≠ Fin.last n := fun h ↦ not_lt.mpr (Fin.le_last p.2) (h ▸ hlt)
      set a := p.1.castPred hnotlast
      have ha_eq : a.castSucc = p.1 := Fin.castSucc_castPred p.1 hnotlast
      rw [← ha_eq, hp2, enhance_castSucc_last] at hne
      simp only [S_anc, Finset.mem_insert]
      by_cases hai : a = i
      · exact Or.inl hai
      · by_cases haj : a = j
        · exact Or.inr (Or.inl haj)
        · simp only [hai, haj, or_self, ↓reduceIte] at hne
          by_cases has : a ∈ syms
          · exact Or.inr (Or.inr has)
          · simp [has] at hne
    · intro p₁ hp₁ p₂ hp₂ heq
      have hp1_last : p₁.2 = Fin.last n := (Finset.mem_filter.mp hp₁).2
      have hp2_last : p₂.2 = Fin.last n := (Finset.mem_filter.mp hp₂).2
      have h1_nl : p₁.1 ≠ Fin.last n := fun h ↦
        not_lt.mpr (Fin.le_last p₁.2) (h ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2.1)
      have h2_nl : p₂.1 ≠ Fin.last n := fun h ↦
        not_lt.mpr (Fin.le_last p₂.2) (h ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2.1)
      have hfst : p₁.1 = p₂.1 := by
        rw [← Fin.castSucc_castPred p₁.1 h1_nl, ← Fin.castSucc_castPred p₂.1 h2_nl, heq]
      exact Prod.ext hfst (hp1_last.trans hp2_last.symm)
    · intro a ha
      refine ⟨(a.castSucc, Fin.last n), ?_, by simp⟩
      simp only [P_mod_new, P_mod, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.castSucc_lt_last, enhance_castSucc_last, and_true]
      simp only [S_anc, Finset.mem_insert] at ha
      rcases ha with rfl | rfl | has
      · simp [hz]
      · simp [hz]
      · have hai : a ≠ i := fun h ↦ hi (h ▸ has)
        have haj : a ≠ j := fun h ↦ hj (h ▸ has)
        simp [hai, haj, has, (hsym a has).2]
  -- Card of P_mod_old + 2 * syms.card = P_orig.card
  let P_rem_i : Finset (Fin n × Fin n) := syms.image (fun k ↦ if i < k then (i, k) else (k, i))
  let P_rem_j : Finset (Fin n × Fin n) := syms.image (fun k ↦ if j < k then (j, k) else (k, j))
  have hcard_ri : P_rem_i.card = syms.card := by
    refine Finset.card_image_of_injOn fun k₁ hk₁ k₂ hk₂ h ↦ ?_
    have h1 : k₁ ≠ i := fun heq ↦ hi (heq ▸ hk₁)
    have h2 : k₂ ≠ i := fun heq ↦ hi (heq ▸ hk₂)
    split_ifs at h with hlt1 hlt2
    · exact (Prod.mk.inj h).2
    · exact absurd (Prod.mk.inj h).1.symm h2
    · exact absurd (Prod.mk.inj h).1 h1
    · exact (Prod.mk.inj h).1
  have hcard_rj : P_rem_j.card = syms.card := by
    refine Finset.card_image_of_injOn fun k₁ hk₁ k₂ hk₂ h ↦ ?_
    have h1 : k₁ ≠ j := fun heq ↦ hj (heq ▸ hk₁)
    have h2 : k₂ ≠ j := fun heq ↦ hj (heq ▸ hk₂)
    split_ifs at h with hlt1 hlt2
    · exact (Prod.mk.inj h).2
    · exact absurd (Prod.mk.inj h).1.symm h2
    · exact absurd (Prod.mk.inj h).1 h1
    · exact (Prod.mk.inj h).1
  have hdisj_rem : Disjoint P_rem_i P_rem_j := by
    rw [Finset.disjoint_left]
    intro p hpi hpj
    obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hpi
    obtain ⟨k₂, hk₂, h⟩ := Finset.mem_image.mp hpj
    split_ifs at h with h1 h2
    · exact hij (Prod.mk.inj h).1.symm
    · have hk1j : k₁ = j := (Prod.mk.inj h).1.symm
      exact hj (hk1j ▸ hk₁)
    · have hk2i : k₂ = i := (Prod.mk.inj h).1
      exact hi (hk2i ▸ hk₂)
    · exact hij (Prod.mk.inj h).2.symm
  have hsub_rem : P_rem_i ∪ P_rem_j ⊆ P_orig := by
    intro p hp
    rw [Finset.mem_union] at hp
    rcases hp with hpi | hpj
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hpi
      have hki : k ≠ i := fun h ↦ hi (h ▸ hk)
      simp only [P_orig, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hlt
      · exact ⟨hlt, (hsym k hk).2⟩
      · refine ⟨lt_of_le_of_ne (le_of_not_gt hlt) hki, ?_⟩
        rw [hQ.apply i k]
        exact (hsym k hk).2
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hpj
      have hkj : k ≠ j := fun h ↦ hj (h ▸ hk)
      simp only [P_orig, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hlt
      · exact ⟨hlt, (hsym k hk).1 ▸ (hsym k hk).2⟩
      · refine ⟨lt_of_le_of_ne (le_of_not_gt hlt) hkj, ?_⟩
        rw [hQ.apply j k]
        exact (hsym k hk).1 ▸ (hsym k hk).2
  have hcard_old : P_mod_old.card = (P_orig \ (P_rem_i ∪ P_rem_j)).card := by
    refine Finset.card_bij
      (fun p hp ↦
        (p.1.castPred (by
          intro hlast
          have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
          exact not_lt.mpr (Fin.le_last p.2) (hlast ▸ hlt)),
         p.2.castPred (Finset.mem_filter.mp hp).2)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp1, hp2_nl⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, hlt, hne⟩ := Finset.mem_filter.mp hp1
      have hp1_nl : p.1 ≠ Fin.last n := fun h ↦ not_lt.mpr (Fin.le_last p.2) (h ▸ hlt)
      set a := p.1.castPred hp1_nl
      set b := p.2.castPred hp2_nl
      have ha_eq : a.castSucc = p.1 := Fin.castSucc_castPred p.1 hp1_nl
      have hb_eq : b.castSucc = p.2 := Fin.castSucc_castPred p.2 hp2_nl
      have hab : a < b := by
        rw [← Fin.castSucc_lt_castSucc_iff, ha_eq, hb_eq]
        exact hlt
      have hab_ne : a ≠ b := ne_of_lt hab
      rw [← ha_eq, ← hb_eq, enhance_castSucc_castSucc] at hne
      have h1 : ¬(a = i ∧ b = i) := fun h ↦ hab_ne (h.1.trans h.2.symm)
      have h2 : ¬(a = j ∧ b = j) := fun h ↦ hab_ne (h.1.trans h.2.symm)
      simp only [h1, h2, ↓reduceIte] at hne
      rw [Finset.mem_sdiff]
      constructor
      · simp only [P_orig, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hab, ?_⟩
        by_cases hp_ij : (a = i ∧ b = j) ∨ (a = j ∧ b = i)
        · rcases hp_ij with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
          · rw [ha', hb']; exact hQij
          · rw [ha', hb', hQ.apply i j]; exact hQij
        · simp only [hp_ij, ↓reduceIte] at hne
          by_cases hrem : (a = i ∧ b ∈ syms) ∨ (b = i ∧ a ∈ syms) ∨
              (a = j ∧ b ∈ syms) ∨ (b = j ∧ a ∈ syms)
          · simp [hrem] at hne
          · simp only [hrem, ↓reduceIte] at hne
            exact hne
      · intro hmem
        have hrem : (a = i ∧ b ∈ syms) ∨ (b = i ∧ a ∈ syms) ∨
            (a = j ∧ b ∈ syms) ∨ (b = j ∧ a ∈ syms) := by
          rw [Finset.mem_union] at hmem
          rcases hmem with hmi | hmj
          · obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hmi
            split_ifs at heq
            · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, hk⟩
            · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact Or.inr (Or.inl ⟨rfl, hk⟩)
          · obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hmj
            split_ifs at heq
            · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact Or.inr (Or.inr (Or.inl ⟨rfl, hk⟩))
            · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact Or.inr (Or.inr (Or.inr ⟨rfl, hk⟩))
        have hp_ij : ¬((a = i ∧ b = j) ∨ (a = j ∧ b = i)) := by
          rintro (⟨ha', hb'⟩ | ⟨ha', hb'⟩)
          · subst ha'; subst hb'
            rcases hrem with ⟨_, hb⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, ha⟩
            · exact hj hb
            · exact hij.symm h
            · exact hij h
            · exact hi ha
          · subst ha'; subst hb'
            rcases hrem with ⟨h, _⟩ | ⟨_, ha⟩ | ⟨_, hb⟩ | ⟨h, _⟩
            · exact hij.symm h
            · exact hj ha
            · exact hi hb
            · exact hij h
        simp [hp_ij, hrem] at hne
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1_nl : p₁.1 ≠ Fin.last n := fun h ↦
        not_lt.mpr (Fin.le_last p₁.2) (h ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2.1)
      have h2_nl : p₂.1 ≠ Fin.last n := fun h ↦
        not_lt.mpr (Fin.le_last p₂.2) (h ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2.1)
      have h1_2 : p₁.2 ≠ Fin.last n := (Finset.mem_filter.mp hp₁).2
      have h2_2 : p₂.2 ≠ Fin.last n := (Finset.mem_filter.mp hp₂).2
      rcases Prod.mk.inj heq with ⟨h_fst, h_snd⟩
      have hfst : p₁.1 = p₂.1 := by
        rw [← Fin.castSucc_castPred p₁.1 h1_nl, ← Fin.castSucc_castPred p₂.1 h2_nl, h_fst]
      have hsnd : p₁.2 = p₂.2 := by
        rw [← Fin.castSucc_castPred p₁.2 h1_2, ← Fin.castSucc_castPred p₂.2 h2_2, h_snd]
      exact Prod.ext hfst hsnd
    · rintro ⟨a, b⟩ hab
      obtain ⟨h_orig, h_notrem⟩ := Finset.mem_sdiff.mp hab
      obtain ⟨_, hlt, hne⟩ := Finset.mem_filter.mp h_orig
      refine ⟨(a.castSucc, b.castSucc), ?_, by simp⟩
      simp only [P_mod_old, P_mod, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.castSucc_lt_castSucc_iff, enhance_castSucc_castSucc]
      refine ⟨⟨hlt, ?_⟩, Fin.castSucc_ne_last _⟩
      have hab_ne : a ≠ b := ne_of_lt hlt
      have h1 : ¬(a = i ∧ b = i) := fun h ↦ hab_ne (h.1.trans h.2.symm)
      have h2 : ¬(a = j ∧ b = j) := fun h ↦ hab_ne (h.1.trans h.2.symm)
      simp only [h1, h2, ↓reduceIte]
      by_cases hp_ij : (a = i ∧ b = j) ∨ (a = j ∧ b = i)
      · simp only [hp_ij, ↓reduceIte]
        rcases hp_ij with ⟨hai, hbj⟩ | ⟨haj, hbi⟩
        · rw [hai, hbj]; exact hQij_new
        · rw [haj, hbi, hQ.apply i j]; exact hQij_new
      · simp only [hp_ij, ↓reduceIte]
        have hrem : ¬((a = i ∧ b ∈ syms) ∨ (b = i ∧ a ∈ syms) ∨
            (a = j ∧ b ∈ syms) ∨ (b = j ∧ a ∈ syms)) := by
          intro h
          apply h_notrem
          rw [Finset.mem_union]
          rcases h with ⟨hai, hb⟩ | ⟨hbi, ha⟩ | ⟨haj, hb⟩ | ⟨hbj, ha⟩
          · refine Or.inl (Finset.mem_image.mpr ⟨b, hb, ?_⟩)
            have hlt' : i < b := hai ▸ hlt
            simp [hlt', hai]
          · refine Or.inl (Finset.mem_image.mpr ⟨a, ha, ?_⟩)
            have hlt' : ¬(i < a) := not_lt.mpr (le_of_lt (hbi ▸ hlt))
            simp [hlt', hbi]
          · refine Or.inr (Finset.mem_image.mpr ⟨b, hb, ?_⟩)
            have hlt' : j < b := haj ▸ hlt
            simp [hlt', haj]
          · refine Or.inr (Finset.mem_image.mpr ⟨a, ha, ?_⟩)
            have hlt' : ¬(j < a) := not_lt.mpr (le_of_lt (hbj ▸ hlt))
            simp [hlt', hbj]
        simp [hrem, hne]
  have hsdiff := Finset.card_sdiff_add_card_eq_card hsub_rem
  have hunion := Finset.card_union_of_disjoint hdisj_rem
  omega

/-- When `3 ≤ syms.card`, a single `enhance` step strictly decreases `couplingCount` (and hence
strictly reduces the QAOA CNOT count `2 * C * p` for every `p > 0`). -/
theorem couplingCount_enhance_lt {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {i j : Fin n} (hij : i ≠ j) {syms : Finset (Fin n)} (hi : i ∉ syms) (hj : j ∉ syms)
    (hsym : ∀ k ∈ syms, Q i k = Q j k ∧ Q i k ≠ 0) (hcard : 3 ≤ syms.card)
    {z : ℝ} (hz : z ≠ 0) (hQij : Q i j ≠ 0) (hQij_new : Q i j + 2 * z ≠ 0) :
    couplingCount (enhance Q i j syms z) < couplingCount Q := by
  have h := couplingCount_enhance hQ hij hi hj hsym hz hQij hQij_new
  omega

/-- `getMostSymPair` implements `getMostSymQubits` + the termination guard `len(syms) < 3`
(Algorithm 1, `main.tex:226-230, 250-261`, using Definition 2's `k ∉ {i, j}`):
returns `some (i, j, commonCouplings Q i j)` for a pair `(i, j) ∈ conflictPairs Q` maximizing
`|(commonCouplings Q i j)|` whenever that maximum is at least `3`, and `none` otherwise. -/
noncomputable def getMostSymPair {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Option (Fin n × Fin n × Finset (Fin n)) := by
  classical
  by_cases hne : (conflictPairs Q).Nonempty
  · let p := Classical.choose (Finset.exists_max_image (conflictPairs Q)
      (fun q ↦ (commonCouplings Q q.1 q.2).card) hne)
    exact if 3 ≤ (commonCouplings Q p.1 p.2).card then
      some (p.1, p.2, commonCouplings Q p.1 p.2)
    else none
  · exact none

/-- Specification of `getMostSymPair` when it selects a pair `(i, j, syms)`. -/
theorem getMostSymPair_some_spec {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {i j : Fin n} {syms : Finset (Fin n)}
    (h : getMostSymPair Q = some (i, j, syms)) :
    (i, j) ∈ conflictPairs Q ∧
      syms = commonCouplings Q i j ∧
      3 ≤ syms.card ∧
      ∀ p ∈ conflictPairs Q, (commonCouplings Q p.1 p.2).card ≤ syms.card := by
  classical
  unfold getMostSymPair at h
  by_cases hne : (conflictPairs Q).Nonempty
  · simp only [hne, ↓reduceDIte] at h
    have hspec := Classical.choose_spec (Finset.exists_max_image (conflictPairs Q)
      (fun q ↦ (commonCouplings Q q.1 q.2).card) hne)
    set p := Classical.choose (Finset.exists_max_image (conflictPairs Q)
      (fun q ↦ (commonCouplings Q q.1 q.2).card) hne) with hp_def
    by_cases hcard : 3 ≤ (commonCouplings Q p.1 p.2).card
    · simp only [hcard, ↓reduceIte] at h
      cases h
      exact ⟨hspec.1, rfl, hcard, hspec.2⟩
    · simp only [hcard, ↓reduceIte] at h
      cases h
  · simp only [hne, ↓reduceDIte] at h
    cases h

/-- Specification of `getMostSymPair` when it terminates (`none`). -/
theorem getMostSymPair_none_spec {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (h : getMostSymPair Q = none) :
    ∀ p ∈ conflictPairs Q, (commonCouplings Q p.1 p.2).card < 3 := by
  classical
  unfold getMostSymPair at h
  by_cases hne : (conflictPairs Q).Nonempty
  · simp only [hne, ↓reduceDIte] at h
    have hspec := Classical.choose_spec (Finset.exists_max_image (conflictPairs Q)
      (fun q ↦ (commonCouplings Q q.1 q.2).card) hne)
    set p := Classical.choose (Finset.exists_max_image (conflictPairs Q)
      (fun q ↦ (commonCouplings Q q.1 q.2).card) hne) with hp_def
    by_cases hcard : 3 ≤ (commonCouplings Q p.1 p.2).card
    · simp only [hcard, ↓reduceIte] at h
      cases h
    · intro q hq
      have hle : (commonCouplings Q q.1 q.2).card ≤ (commonCouplings Q p.1 p.2).card := by
        simpa [← hp_def] using hspec.2 q hq
      omega
  · intro q hq
    exact absurd ⟨q, hq⟩ hne

/-- Bounded while-loop helper for Algorithm 1 (`main.tex:224-235`), tracking the number `m` of
ancillas added so far alongside the current `(n + m) × (n + m)` matrix. -/
noncomputable def factorLoop {n : ℕ} (z : ℝ) :
    (remaining m : ℕ) → Matrix (Fin (n + m)) (Fin (n + m)) ℝ →
      Σ k : ℕ, Matrix (Fin (n + k)) (Fin (n + k)) ℝ
  | 0, m, Q => ⟨m, Q⟩
  | remaining + 1, m, Q =>
    match getMostSymPair Q with
    | none => ⟨m, Q⟩
    | some (i, j, syms) => factorLoop z remaining (m + 1) (enhance Q i j syms z)

/-- Algorithm 1 (`Factoring out Semi-Symmetries`, `main.tex:217-235`):
given an `n × n` QUBO matrix `Q`, an ancilla budget `numAncillas`, and penalty `z`, iteratively
factors out the largest semi-symmetry among conflicting pairs until no semi-symmetry remains or
`numAncillas` ancillas have been added. -/
noncomputable def factorSemiSymmetries {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (numAncillas : ℕ) (z : ℝ) : Σ m : ℕ, Matrix (Fin (n + m)) (Fin (n + m)) ℝ :=
  factorLoop z numAncillas 0 Q

/-- `factorLoop` with `0` remaining steps returns its input unchanged. -/
@[simp]
theorem factorLoop_zero {n : ℕ} (z : ℝ) (m : ℕ) (Q : Matrix (Fin (n + m)) (Fin (n + m)) ℝ) :
    factorLoop z 0 m Q = ⟨m, Q⟩ := by rfl

/-- Unfolding lemma for one iteration of `factorLoop`. -/
theorem factorLoop_succ {n : ℕ} (z : ℝ) (remaining m : ℕ)
    (Q : Matrix (Fin (n + m)) (Fin (n + m)) ℝ) :
    factorLoop z (remaining + 1) m Q =
      match getMostSymPair Q with
      | none => ⟨m, Q⟩
      | some (i, j, syms) => factorLoop z remaining (m + 1) (enhance Q i j syms z) := by rfl

/-- Characterization of `factorSemiSymmetries` via `factorLoop`. -/
theorem factorSemiSymmetries_eq_factorLoop {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (numAncillas : ℕ) (z : ℝ) :
    factorSemiSymmetries Q numAncillas z = factorLoop z numAncillas 0 Q := by rfl

/-- `factorSemiSymmetries` never adds more than `numAncillas` ancilla qubits. -/
theorem factorSemiSymmetries_ancillas_le {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (numAncillas : ℕ) (z : ℝ) :
    (factorSemiSymmetries Q numAncillas z).1 ≤ numAncillas := by
  have haux : ∀ (rem m : ℕ) (M : Matrix (Fin (n + m)) (Fin (n + m)) ℝ),
      (factorLoop z rem m M).1 ≤ m + rem := by
    intro rem
    induction rem with
    | zero => intro m M; simp
    | succ rem ih =>
      intro m M
      rw [factorLoop_succ]
      cases getMostSymPair M with
      | none => dsimp only; omega
      | some triple =>
        rcases triple with ⟨i, j, syms⟩
        dsimp only
        have := ih (m + 1) (enhance M i j syms z)
        omega
  simpa [factorSemiSymmetries_eq_factorLoop] using haux numAncillas 0 Q

/-- `factorSemiSymmetries` preserves symmetry of `Q`. -/
theorem factorSemiSymmetries_isSymm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (numAncillas : ℕ) (z : ℝ) :
    (factorSemiSymmetries Q numAncillas z).2.IsSymm := by
  have haux : ∀ (rem m : ℕ) (M : Matrix (Fin (n + m)) (Fin (n + m)) ℝ),
      M.IsSymm → (factorLoop z rem m M).2.IsSymm := by
    intro rem
    induction rem with
    | zero => intro m M hM; exact hM
    | succ rem ih =>
      intro m M hM
      rw [factorLoop_succ]
      cases getMostSymPair M with
      | none => exact hM
      | some triple =>
        rcases triple with ⟨i, j, syms⟩
        exact ih (m + 1) (enhance M i j syms z) (enhance_isSymm hM i j syms z)
  exact haux numAncillas 0 Q hQ

end Papers.arxiv_2411_08824
