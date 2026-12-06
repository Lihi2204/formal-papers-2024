module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungyeop Han, Takumi Noro, and Koki Ho,
   "Analysis and Design of Satellite Constellation Spare Strategy Using Markov Chain",
   arXiv:2408.09250 (v1), https://arxiv.org/abs/2408.09250 (AAS 24-165, 2024).
   Original paper copyright (c) 2024 Seungyeop Han, Takumi Noro, and Koki Ho, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2408_09250.MarkovCore
public import Papers.arxiv_2408_09250.Preliminaries

/-!
# Direct Resupply Transition Matrices (`arxiv-2408.09250`)

This module formalizes the Section 3 event-to-event transition matrices for the direct resupply
$(r, q)$ spare strategy on the descending stock-level space $\mathrm{Fin}(q + r + 1)$:

1. **Replenishment transition matrix $P_q$**: `replenishMatrix`, its nonnegativity, column sums,
   column stochasticity, vector action (`replenishMatrix_mulVec_apply` and
   `replenishMatrix_mulVec_basis_of_le`), and block-matrix forms for $q \le r + 1$ and
   $r + 1 < q$.
2. **Non-reordering contraction and $P_{r/q}$**: the weighted $\ell^1$ contraction bound for
   $P_f C_r^+$ (`failure_mul_stateDivPos_weighted_bound`), invertibility and nonnegative Neumann
   series of $(I - P_f C_r^+)^{-1}$, the transition matrix `directQToRTransition` ($P_{r/q}$),
   column stochasticity, the series expansion `directQToR_hasSum`, identity action on reorder
   states (`directQToRTransition_eq_of_le`), bottom-row positivity on non-reordering columns when
   $r < N_{\mathrm{sat}}$ (`directQToRTransition_pos_of_gt`), and unconditional threshold-row
   positivity (`directQToRTransition_row_r_pos_of_gt`).
3. **Waiting-period replenishment $P_{q/r}$**: the $k$-step terms `directRToQStep`, the analytic
   matrix `directRToQTransition` ($P_{q/r}$) under $T_{\mathrm{LV}} = m T_{\mathrm{mc}}$, column
   stochasticity, the series expansion `directRToQ_hasSum`, and strict positivity of the $q$-stock
   row across all columns (`directRToQTransition_row_q_pos`).

## Main declarations

* `Papers.«arxiv-2408.09250».replenishMatrix`,
  `Papers.«arxiv-2408.09250».replenishMatrix_mem_colStochastic`,
  `Papers.«arxiv-2408.09250».replenishMatrix_mulVec_apply`,
  `Papers.«arxiv-2408.09250».replenishMatrix_mulVec_basis_of_le`,
  `Papers.«arxiv-2408.09250».replenishMatrix_row_q_last`,
  `Papers.«arxiv-2408.09250».replenishMatrix_reindex_of_le`,
  `Papers.«arxiv-2408.09250».replenishMatrix_reindex_of_gt`.
* `Papers.«arxiv-2408.09250».directQToRWeight`,
  `Papers.«arxiv-2408.09250».failure_mul_stateDivPos_weighted_bound`,
  `Papers.«arxiv-2408.09250».isUnit_one_sub_failure_mul_stateDivPos`,
  `Papers.«arxiv-2408.09250».hasSum_pow_inv_one_sub_failure_mul_stateDivPos`,
  `Papers.«arxiv-2408.09250».inv_one_sub_failure_mul_stateDivPos_nonneg`,
  `Papers.«arxiv-2408.09250».mulVec_inv_one_sub_failure_mul_stateDivPos_hasSum`,
  `Papers.«arxiv-2408.09250».directQToRTransition`,
  `Papers.«arxiv-2408.09250».directQToRTransition_mem_colStochastic`,
  `Papers.«arxiv-2408.09250».directQToRStep`, `Papers.«arxiv-2408.09250».directQToR_hasSum`,
  `Papers.«arxiv-2408.09250».directQToRTransition_eq_of_le`,
  `Papers.«arxiv-2408.09250».directQToRTransition_pos_of_gt`,
  `Papers.«arxiv-2408.09250».directQToRTransition_row_r_pos_of_gt`.
* `Papers.«arxiv-2408.09250».directRToQStep`,
  `Papers.«arxiv-2408.09250».directRToQTransition`,
  `Papers.«arxiv-2408.09250».directRToQTransition_mem_colStochastic`,
  `Papers.«arxiv-2408.09250».directRToQ_hasSum`,
  `Papers.«arxiv-2408.09250».directRToQTransition_row_q_pos`.

## Source correspondence

* `AAStemplatev2_0_6.tex` (`arXiv:2408.09250v1`), Section 3
  (lines 255–331): Eq. (17) (lines 266–288), Eq. (18)
  (lines 290–303), and Eq. (20) (lines 304–330).

-/

public section

open Filter Finset Matrix
open scoped BigOperators Matrix

namespace Papers.arxiv_2408_09250

/-! ### 1. Replenishment transition matrix `P_q` -/

section ReplenishMatrix

/-- Replenishment transition matrix $P_q$ for the $(r, q)$ policy on `Fin (q + r + 1)`: entries
with `(j : ℕ) < q` (stock level strictly above `r`) are fixed on the diagonal, while entries with
`q ≤ (j : ℕ)` (stock level at most `r`) shift stock upward by `q` (so `(i : ℕ) + q = (j : ℕ)`). -/
def replenishMatrix (q r : ℕ) : Matrix (Fin (q + r + 1)) (Fin (q + r + 1)) ℝ :=
  Matrix.of fun (i j : Fin (q + r + 1)) ↦
    if ((j : ℕ) < q ∧ i = j) ∨ (q ≤ (j : ℕ) ∧ (i : ℕ) + q = (j : ℕ)) then 1 else 0

/-- Definitional formula for `replenishMatrix`. -/
theorem replenishMatrix_def (q r : ℕ) :
    replenishMatrix q r =
      Matrix.of fun (i j : Fin (q + r + 1)) ↦
        if ((j : ℕ) < q ∧ i = j) ∨ (q ≤ (j : ℕ) ∧ (i : ℕ) + q = (j : ℕ)) then 1 else 0 := by rfl

/-- Entrywise evaluation formula for `replenishMatrix`. -/
@[simp, grind =]
theorem replenishMatrix_apply (q r : ℕ) (i j : Fin (q + r + 1)) :
    replenishMatrix q r i j =
      if ((j : ℕ) < q ∧ i = j) ∨ (q ≤ (j : ℕ) ∧ (i : ℕ) + q = (j : ℕ)) then 1 else 0 := by rfl

/-- Entry of `replenishMatrix` in a non-reordering column `(j : ℕ) < q`. -/
theorem replenishMatrix_apply_of_lt {q r : ℕ} {i j : Fin (q + r + 1)} (hj : (j : ℕ) < q) :
    replenishMatrix q r i j = if i = j then 1 else 0 := by
  have hnot : ¬ (q ≤ (j : ℕ) ∧ (i : ℕ) + q = (j : ℕ)) := fun h ↦ not_le.mpr hj h.1
  simp [replenishMatrix_apply, hj, hnot]

/-- Entry of `replenishMatrix` in a reordering column `q ≤ (j : ℕ)`. -/
theorem replenishMatrix_apply_of_le {q r : ℕ} {i j : Fin (q + r + 1)} (hj : q ≤ (j : ℕ)) :
    replenishMatrix q r i j = if (i : ℕ) + q = (j : ℕ) then 1 else 0 := by
  have hnot : ¬ ((j : ℕ) < q ∧ i = j) := fun h ↦ not_lt.mpr hj h.1
  simp [replenishMatrix_apply, hj, hnot]

/-- Every entry of `replenishMatrix q r` is nonnegative. -/
theorem replenishMatrix_nonneg (q r : ℕ) (i j : Fin (q + r + 1)) :
    0 ≤ replenishMatrix q r i j := by
  rw [replenishMatrix_apply]; split_ifs <;> norm_num

/-- Every column of `replenishMatrix q r` sums to `1`. -/
theorem replenishMatrix_col_sum (q r : ℕ) (j : Fin (q + r + 1)) :
    ∑ i : Fin (q + r + 1), replenishMatrix q r i j = 1 := by
  rcases lt_or_ge (j : ℕ) q with hj | hj
  · rw [Finset.sum_congr rfl fun i _ ↦ replenishMatrix_apply_of_lt hj, Finset.sum_ite_eq']
    simp
  · let i₀ : Fin (q + r + 1) := ⟨(j : ℕ) - q, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    have hsum :
        ∑ i : Fin (q + r + 1), replenishMatrix q r i j =
          ∑ i : Fin (q + r + 1), (if i = i₀ then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [replenishMatrix_apply_of_le hj]
      have hiff : (i : ℕ) + q = (j : ℕ) ↔ i = i₀ := by rw [Fin.ext_iff]; dsimp [i₀]; omega
      simp only [hiff]
    rw [hsum, Finset.sum_ite_eq']; simp

/-- `replenishMatrix q r` is column-stochastic for all `q, r : ℕ`. -/
theorem replenishMatrix_mem_colStochastic (q r : ℕ) :
    replenishMatrix q r ∈ Matrix.colStochastic ℝ (Fin (q + r + 1)) :=
  Matrix.mem_colStochastic_iff_sum.mpr ⟨replenishMatrix_nonneg q r, replenishMatrix_col_sum q r⟩

/-- Coordinate action of `replenishMatrix q r` on a vector `v`. -/
theorem replenishMatrix_mulVec_apply (q r : ℕ) (v : Fin (q + r + 1) → ℝ)
    (i : Fin (q + r + 1)) :
    (replenishMatrix q r *ᵥ v) i =
      (if (i : ℕ) < q then v i else 0) +
        (if h : (i : ℕ) ≤ r then v ⟨(i : ℕ) + q, by omega⟩ else 0) := by
  rw [Matrix.mulVec, dotProduct]
  have hterm :
      ∑ j : Fin (q + r + 1), replenishMatrix q r i j * v j =
        (∑ j : Fin (q + r + 1), if (j : ℕ) < q ∧ i = j then v j else 0) +
          ∑ j : Fin (q + r + 1), if q ≤ (j : ℕ) ∧ (i : ℕ) + q = (j : ℕ) then v j else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [replenishMatrix_apply]
    by_cases hj : (j : ℕ) < q
    · have hnot : ¬ (q ≤ (j : ℕ) ∧ (i : ℕ) + q = (j : ℕ)) := fun h ↦ not_le.mpr hj h.1
      by_cases hij : i = j <;> simp [hj, hnot, hij]
    · have hjle : q ≤ (j : ℕ) := not_lt.mp hj
      by_cases hij : (i : ℕ) + q = (j : ℕ) <;> simp [hj, hjle, hij]
  rw [hterm]
  congr 1
  · rw [Finset.sum_eq_single i]
    · by_cases hi : (i : ℕ) < q <;> simp [hi]
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · by_cases hi : (i : ℕ) ≤ r
    · let j₀ : Fin (q + r + 1) := ⟨(i : ℕ) + q, by omega⟩
      rw [dite_eq_left hi, Finset.sum_eq_single j₀]
      · exact ite_eq_left ⟨by dsimp [j₀]; omega, rfl⟩
      · intro j _ hjj₀
        exact ite_eq_right (fun h ↦ hjj₀ (Fin.ext h.2.symm))
      · intro hj₀; exact (hj₀ (Finset.mem_univ j₀)).elim
    · rw [dite_eq_right hi]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj_lt : (j : ℕ) < q + r + 1 := j.isLt
      exact ite_eq_right (fun h ↦ by omega)

/-- Action of `replenishMatrix q r` on a standard basis vector whose stock level is at most `r`:
replenishment adds `q` units of stock, lowering the descending index by `q`. -/
theorem replenishMatrix_mulVec_basis_of_le {q r : ℕ} {j : Fin (q + r + 1)}
    (hj : stockLevel (q + r) j ≤ r) :
    replenishMatrix q r *ᵥ Pi.single j (1 : ℝ) =
      Pi.single ⟨(j : ℕ) - q, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ (1 : ℝ) := by
  have hj_ge : q ≤ (j : ℕ) := by rw [stockLevel_eq_sub] at hj; omega
  set i₀ : Fin (q + r + 1) := ⟨(j : ℕ) - q, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
  ext i
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
    replenishMatrix_apply_of_le hj_ge, Pi.single_apply]
  have hiff : (i : ℕ) + q = (j : ℕ) ↔ i = i₀ := by rw [Fin.ext_iff]; dsimp [i₀]; omega
  simp only [hiff]

/-- The bottom-state column `Fin.last (q + r)` (stock level `0`) maps with probability `1` to
index `⟨r, by omega⟩` (stock level `q`) under `replenishMatrix q r`. -/
theorem replenishMatrix_row_q_last (q r : ℕ) :
    replenishMatrix q r ⟨r, by omega⟩ (Fin.last (q + r)) = 1 := by
  rw [replenishMatrix_apply_of_le (by simp)]; simp [add_comm]

private lemma splitFin_inl_val {a b n : ℕ} (h : a + b = n) (i : Fin a) :
    ((finSumFinEquiv.trans (finCongr h)) (Sum.inl i) : ℕ) = (i : ℕ) := by
  simp [finSumFinEquiv_apply_left]

private lemma splitFin_inr_val {a b n : ℕ} (h : a + b = n) (j : Fin b) :
    ((finSumFinEquiv.trans (finCongr h)) (Sum.inr j) : ℕ) = a + (j : ℕ) := by
  simp [finSumFinEquiv_apply_right]

/-- Block-matrix correspondence for $P_q$ when `q ≤ r + 1`: splitting rows as `(r + 1) + q` and
columns as `q + (r + 1)` recovers $\begin{bmatrix} [I_q; 0_{l \times q}] & I_{r+1} \\
0_{q \times q} & 0_{q \times (r+1)} \end{bmatrix}$. -/
theorem replenishMatrix_reindex_of_le {q r : ℕ} (hq : q ≤ r + 1) :
    (replenishMatrix q r).reindex
        (finSumFinEquiv.trans (finCongr (by omega : (r + 1) + q = q + r + 1))).symm
        (finSumFinEquiv.trans (finCongr (by omega : q + (r + 1) = q + r + 1))).symm =
      Matrix.fromBlocks
        (Matrix.of fun (i : Fin (r + 1)) (j : Fin q) ↦
          if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0)
        1 0 0 := by
  ext a b
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  rcases a with i | i <;> rcases b with j | j
  · rw [replenishMatrix_apply_of_lt (by rw [splitFin_inl_val]; exact j.isLt),
      Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
    simp only [Fin.ext_iff, splitFin_inl_val]
  · rw [replenishMatrix_apply_of_le (by rw [splitFin_inr_val]; omega),
      Matrix.fromBlocks_apply₁₂, Matrix.one_apply]
    simp only [show ((finSumFinEquiv.trans (finCongr (by omega : (r + 1) + q = q + r + 1)))
        (Sum.inl i) : ℕ) + q =
          ((finSumFinEquiv.trans (finCongr (by omega : q + (r + 1) = q + r + 1)))
            (Sum.inr j) : ℕ) ↔ i = j by
      rw [splitFin_inl_val, splitFin_inr_val, Fin.ext_iff]; omega]
  · rw [replenishMatrix_apply_of_lt (by rw [splitFin_inl_val]; exact j.isLt),
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    refine ite_eq_right fun h ↦ ?_
    have hv := congr_arg Fin.val h
    rw [splitFin_inr_val, splitFin_inl_val] at hv
    have := j.isLt; omega
  · rw [replenishMatrix_apply_of_le (by rw [splitFin_inr_val]; omega),
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
    refine ite_eq_right ?_
    rw [splitFin_inr_val, splitFin_inr_val]
    have := j.isLt; omega

/-- Block-matrix correspondence for $P_q$ when `r + 1 < q`: splitting both rows and columns as
`q + (r + 1)` recovers $\begin{bmatrix} I_q & [I_{r+1}; 0_{l \times (r+1)}] \\
0_{(r+1) \times q} & 0_{(r+1) \times (r+1)} \end{bmatrix}$. -/
theorem replenishMatrix_reindex_of_gt {q r : ℕ} (hq : r + 1 < q) :
    (replenishMatrix q r).reindex
        (finSumFinEquiv.trans (finCongr (by omega : q + (r + 1) = q + r + 1))).symm
        (finSumFinEquiv.trans (finCongr (by omega : q + (r + 1) = q + r + 1))).symm =
      Matrix.fromBlocks 1
        (Matrix.of fun (i : Fin q) (j : Fin (r + 1)) ↦
          if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0)
        0 0 := by
  ext a b
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  rcases a with i | i <;> rcases b with j | j
  · rw [replenishMatrix_apply_of_lt (by rw [splitFin_inl_val]; exact j.isLt),
      Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
    simp only [Fin.ext_iff, splitFin_inl_val]
  · rw [replenishMatrix_apply_of_le (by rw [splitFin_inr_val]; omega),
      Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
    simp only [show ((finSumFinEquiv.trans (finCongr (by omega : q + (r + 1) = q + r + 1)))
        (Sum.inl i) : ℕ) + q =
          ((finSumFinEquiv.trans (finCongr (by omega : q + (r + 1) = q + r + 1)))
            (Sum.inr j) : ℕ) ↔ (i : ℕ) = (j : ℕ) by
      rw [splitFin_inl_val, splitFin_inr_val]; omega]
  · rw [replenishMatrix_apply_of_lt (by rw [splitFin_inl_val]; exact j.isLt),
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    refine ite_eq_right fun h ↦ ?_
    have hv := congr_arg Fin.val h
    rw [splitFin_inr_val, splitFin_inl_val] at hv
    have := j.isLt; omega
  · rw [replenishMatrix_apply_of_le (by rw [splitFin_inr_val]; omega),
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
    refine ite_eq_right ?_
    rw [splitFin_inr_val, splitFin_inr_val]
    have := j.isLt; omega

end ReplenishMatrix

/-! ### 2. Non-reordering contraction and `P_{r/q}` -/

section DirectQToR

/-- Descending geometric weight `w_i = (1 / 2) ^ i` on `Fin (N + 1)` certifying strict weighted
$\ell^1$ contraction of $P_f C_r^+$. -/
noncomputable def directQToRWeight (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  (1 / 2 : ℝ) ^ (i : ℕ)

/-- Definitional formula for `directQToRWeight`. -/
theorem directQToRWeight_def (N : ℕ) :
    directQToRWeight N = fun i : Fin (N + 1) ↦ (1 / 2 : ℝ) ^ (i : ℕ) := by rfl

/-- Coordinate evaluation formula for `directQToRWeight`. -/
@[simp, grind =]
theorem directQToRWeight_apply (N : ℕ) (i : Fin (N + 1)) :
    directQToRWeight N i = (1 / 2 : ℝ) ^ (i : ℕ) := by rfl

/-- Every coordinate of `directQToRWeight N` is strictly positive. -/
theorem directQToRWeight_pos (N : ℕ) (i : Fin (N + 1)) : 0 < directQToRWeight N i := by
  rw [directQToRWeight_apply]; positivity

private lemma failure_mul_stateDivPos_apply (q r N_sat : ℕ) (lam : ℝ) (i j : Fin (q + r + 1)) :
    (failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r) i j =
      if r < stockLevel (q + r) j then failureMatrix (q + r) N_sat lam i j else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · by_cases hj : r < stockLevel (q + r) j <;> simp [hj]
  · intro k _ hkj; simp [hkj]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Weighted $\ell^1$ contraction bound for `A := failureMatrix (q + r) N_sat lam * stateDivPos
(q + r) r` with `w := directQToRWeight (q + r)` and `θ := (1 + Real.exp (-lam)) / 2` whenever
`0 < lam` and `1 ≤ N_sat`. -/
theorem failure_mul_stateDivPos_weighted_bound (q r N_sat : ℕ) {lam : ℝ}
    (hlam : 0 < lam) (hN : 1 ≤ N_sat) :
    (∀ i j, 0 ≤ (failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r) i j) ∧
      (∀ i, 0 < directQToRWeight (q + r) i) ∧
      0 ≤ (1 + Real.exp (-lam)) / 2 ∧
      (1 + Real.exp (-lam)) / 2 < 1 ∧
      (∀ j,
        ∑ i,
          directQToRWeight (q + r) i *
            (failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r) i j ≤
          ((1 + Real.exp (-lam)) / 2) * directQToRWeight (q + r) j) := by
  have hexp_pos : 0 < Real.exp (-lam) := Real.exp_pos (-lam)
  have hexp_lt : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam)
  have hθ0 : 0 ≤ (1 + Real.exp (-lam)) / 2 := by linarith
  refine ⟨?_, directQToRWeight_pos (q + r), hθ0, by linarith, ?_⟩
  · intro i j
    rw [failure_mul_stateDivPos_apply]
    split_ifs
    · exact failureMatrix_nonneg (q + r) N_sat hlam.le i j
    · exact le_rfl
  · intro j
    by_cases hj : r < stockLevel (q + r) j
    · have hA_col : ∀ i, (failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r) i j =
          failureMatrix (q + r) N_sat lam i j :=
        fun i ↦ by rw [failure_mul_stateDivPos_apply, ite_eq_left hj]
      simp_rw [hA_col]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      have hterm_le : ∀ i ∈ Finset.univ.erase j,
          directQToRWeight (q + r) i * failureMatrix (q + r) N_sat lam i j ≤
            ((1 / 2 : ℝ) * directQToRWeight (q + r) j) *
              failureMatrix (q + r) N_sat lam i j := by
        intro i hi
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (Finset.mem_erase.mp hi).1) with hlt | hgt
        · rw [failureMatrix_lower_triangular hlt, mul_zero, mul_zero]
        · have hw_le : directQToRWeight (q + r) i ≤ (1 / 2 : ℝ) * directQToRWeight (q + r) j := by
            rw [directQToRWeight_apply, directQToRWeight_apply, ← pow_succ']
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hgt
          exact mul_le_mul_of_nonneg_right hw_le (failureMatrix_nonneg (q + r) N_sat hlam.le i j)
      have hsum_erase_eq :
          ∑ i ∈ Finset.univ.erase j, failureMatrix (q + r) N_sat lam i j =
            1 - failureMatrix (q + r) N_sat lam j j := by
        have htot := failureMatrix_col_sum (q + r) N_sat lam j
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at htot
        linarith
      have hsum_erase :
          ∑ i ∈ Finset.univ.erase j,
              directQToRWeight (q + r) i * failureMatrix (q + r) N_sat lam i j ≤
            ((1 / 2 : ℝ) * directQToRWeight (q + r) j) *
              (1 - failureMatrix (q + r) N_sat lam j j) :=
        (Finset.sum_le_sum hterm_le).trans_eq (by rw [← Finset.mul_sum, hsum_erase_eq])
      have hrev : 1 ≤ (Fin.rev j : ℕ) := by rw [← stockLevel_def]; omega
      have hdiag := failureMatrix_diag_le_exp hlam.le hN hrev
      have hle_diag :
          ((1 + failureMatrix (q + r) N_sat lam j j) / 2) * directQToRWeight (q + r) j ≤
            ((1 + Real.exp (-lam)) / 2) * directQToRWeight (q + r) j :=
        mul_le_mul_of_nonneg_right (by linarith) (directQToRWeight_pos (q + r) j).le
      linarith
    · have hzero : ∑ i : Fin (q + r + 1), directQToRWeight (q + r) i *
          (failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r) i j = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [failure_mul_stateDivPos_apply, ite_eq_right hj, mul_zero]
      rw [hzero]
      exact mul_nonneg hθ0 (directQToRWeight_pos (q + r) j).le

/-- Invertibility of `1 - failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r` when
`0 < lam` and `1 ≤ N_sat`. -/
theorem isUnit_one_sub_failure_mul_stateDivPos (q r N_sat : ℕ) {lam : ℝ}
    (hlam : 0 < lam) (hN : 1 ≤ N_sat) :
    IsUnit (1 - failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r) := by
  obtain ⟨hA, hw, hθ0, hθ1, hbound⟩ := failure_mul_stateDivPos_weighted_bound q r N_sat hlam hN
  exact isUnit_one_sub_of_weighted_lt_one hA hw hθ0 hθ1 hbound

/-- Entrywise Neumann series expansion for
`(1 - failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r)⁻¹`. -/
theorem hasSum_pow_inv_one_sub_failure_mul_stateDivPos (q r N_sat : ℕ) {lam : ℝ}
    (hlam : 0 < lam) (hN : 1 ≤ N_sat) (i j : Fin (q + r + 1)) :
    HasSum
      (fun k : ℕ ↦ ((failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r) ^ k) i j)
      ((1 - failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r)⁻¹ i j) := by
  obtain ⟨hA, hw, hθ0, hθ1, hbound⟩ := failure_mul_stateDivPos_weighted_bound q r N_sat hlam hN
  exact hasSum_pow_inv_one_sub_of_weighted_lt_one hA hw hθ0 hθ1 hbound i j

/-- Entrywise nonnegativity of
`(1 - failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r)⁻¹`. -/
theorem inv_one_sub_failure_mul_stateDivPos_nonneg (q r N_sat : ℕ) {lam : ℝ}
    (hlam : 0 < lam) (hN : 1 ≤ N_sat) (i j : Fin (q + r + 1)) :
    0 ≤ (1 - failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r)⁻¹ i j := by
  obtain ⟨hA, hw, hθ0, hθ1, hbound⟩ := failure_mul_stateDivPos_weighted_bound q r N_sat hlam hN
  exact inv_one_sub_nonneg_of_weighted_lt_one hA hw hθ0 hθ1 hbound i j

/-- Vector-level Neumann series expansion for
`(1 - failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r)⁻¹ *ᵥ v`. -/
theorem mulVec_inv_one_sub_failure_mul_stateDivPos_hasSum (q r N_sat : ℕ) {lam : ℝ}
    (hlam : 0 < lam) (hN : 1 ≤ N_sat) (v : Fin (q + r + 1) → ℝ) (i : Fin (q + r + 1)) :
    HasSum
      (fun k : ℕ ↦ ((failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r) ^ k *ᵥ v) i)
      (((1 - failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r)⁻¹ *ᵥ v) i) := by
  obtain ⟨hA, hw, hθ0, hθ1, hbound⟩ := failure_mul_stateDivPos_weighted_bound q r N_sat hlam hN
  exact mulVec_inv_one_sub_hasSum_of_weighted_lt_one hA hw hθ0 hθ1 hbound v i

/-- Non-reordering event-to-event transition matrix
$P_{r/q} = C_r^- (I - P_f C_r^+)^{-1}$ mapping $\pi^q$ to $\pi^r$. -/
noncomputable def directQToRTransition (q r N_sat : ℕ) (lam : ℝ) :
    Matrix (Fin (q + r + 1)) (Fin (q + r + 1)) ℝ :=
  stateDivNeg (q + r) r * (1 - failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r)⁻¹

/-- Definitional formula for `directQToRTransition`. -/
theorem directQToRTransition_def (q r N_sat : ℕ) (lam : ℝ) :
    directQToRTransition q r N_sat lam =
      stateDivNeg (q + r) r *
        (1 - failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r)⁻¹ := by rfl

/-- Entrywise evaluation formula for `directQToRTransition`. -/
@[simp, grind =]
theorem directQToRTransition_apply (q r N_sat : ℕ) (lam : ℝ) (i j : Fin (q + r + 1)) :
    directQToRTransition q r N_sat lam i j =
      (stateDivNeg (q + r) r *
        (1 - failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r)⁻¹) i j := by rfl

/-- `directQToRTransition q r N_sat lam` is column-stochastic when `0 < lam` and `1 ≤ N_sat`. -/
theorem directQToRTransition_mem_colStochastic (q r N_sat : ℕ) {lam : ℝ}
    (hlam : 0 < lam) (hN : 1 ≤ N_sat) :
    directQToRTransition q r N_sat lam ∈ Matrix.colStochastic ℝ (Fin (q + r + 1)) := by
  let P_f := failureMatrix (q + r) N_sat lam
  let C_pos := stateDivPos (q + r) r
  let C_neg := stateDivNeg (q + r) r
  let B := 1 - P_f * C_pos
  have hdet : IsUnit B.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_failure_mul_stateDivPos q r N_sat hlam hN)
  refine Matrix.mem_colStochastic.mpr ⟨?_, ?_⟩
  · intro i j
    rw [directQToRTransition_apply, Matrix.mul_apply]
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (stateDivNeg_nonneg (q + r) r i m)
      (inv_one_sub_failure_mul_stateDivPos_nonneg q r N_sat hlam hN m j)
  · have hPf_vec : (1 : Fin (q + r + 1) → ℝ) ᵥ* P_f = 1 :=
      Matrix.one_vecMul_of_mem_colStochastic
        (failureMatrix_mem_colStochastic (q + r) N_sat hlam.le)
    have hB_vec : (1 : Fin (q + r + 1) → ℝ) ᵥ* B = 1 - (1 : Fin (q + r + 1) → ℝ) ᵥ* C_pos := by
      dsimp [B]; rw [Matrix.vecMul_sub, Matrix.vecMul_one, ← Matrix.vecMul_vecMul, hPf_vec]
    have hC_sum :
        (1 : Fin (q + r + 1) → ℝ) ᵥ* C_pos + (1 : Fin (q + r + 1) → ℝ) ᵥ* C_neg = 1 := by
      rw [← Matrix.vecMul_add, stateDivPos_add_stateDivNeg, Matrix.vecMul_one]
    have hC_neg_vec : (1 : Fin (q + r + 1) → ℝ) ᵥ* C_neg = (1 : Fin (q + r + 1) → ℝ) ᵥ* B := by
      rw [hB_vec]; ext j; have h := congr_fun hC_sum j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply] at h ⊢; linarith
    rw [directQToRTransition_def, ← Matrix.vecMul_vecMul, hC_neg_vec, Matrix.vecMul_vecMul,
      Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one]

/-- Relative state distribution $\pi^{r,k} = C_r^- (P_f C_r^+)^k \pi^q$ triggered at step `k`. -/
noncomputable def directQToRStep (q r N_sat : ℕ) (lam : ℝ) (pi_q : Fin (q + r + 1) → ℝ) (k : ℕ) :
    Fin (q + r + 1) → ℝ :=
  stateDivNeg (q + r) r *ᵥ ((failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r) ^ k *ᵥ pi_q)

/-- Definitional formula for `directQToRStep`. -/
theorem directQToRStep_def (q r N_sat : ℕ) (lam : ℝ) (pi_q : Fin (q + r + 1) → ℝ) (k : ℕ) :
    directQToRStep q r N_sat lam pi_q k =
      stateDivNeg (q + r) r *ᵥ
        ((failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r) ^ k *ᵥ pi_q) := by rfl

/-- Coordinate evaluation formula for `directQToRStep`. -/
@[simp, grind =]
theorem directQToRStep_apply (q r N_sat : ℕ) (lam : ℝ) (pi_q : Fin (q + r + 1) → ℝ) (k : ℕ)
    (i : Fin (q + r + 1)) :
    directQToRStep q r N_sat lam pi_q k i =
      (stateDivNeg (q + r) r *ᵥ
        ((failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r) ^ k *ᵥ pi_q)) i := by rfl

/-- Infinite series representation $\sum_{k=0}^\infty \pi^{r,k} = P_{r/q} \pi^q$ whenever
`0 < lam` and `1 ≤ N_sat`. -/
theorem directQToR_hasSum (q r N_sat : ℕ) {lam : ℝ} (hlam : 0 < lam) (hN : 1 ≤ N_sat)
    (pi_q : Fin (q + r + 1) → ℝ) (i : Fin (q + r + 1)) :
    HasSum (fun k : ℕ ↦ directQToRStep q r N_sat lam pi_q k i)
      ((directQToRTransition q r N_sat lam *ᵥ pi_q) i) := by
  have hsum := hasSum_sum fun m (_ : m ∈ Finset.univ) ↦
    (mulVec_inv_one_sub_failure_mul_stateDivPos_hasSum q r N_sat hlam hN pi_q m).mul_left
      (stateDivNeg (q + r) r i m)
  have hterm : (fun k : ℕ ↦ ∑ m : Fin (q + r + 1), stateDivNeg (q + r) r i m *
      ((failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r) ^ k *ᵥ pi_q) m) =
      fun k : ℕ ↦ directQToRStep q r N_sat lam pi_q k i := by
    funext k; rw [directQToRStep_apply, Matrix.mulVec, dotProduct]
  have hlim : (∑ m : Fin (q + r + 1), stateDivNeg (q + r) r i m *
      ((1 - failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r)⁻¹ *ᵥ pi_q) m) =
      (directQToRTransition q r N_sat lam *ᵥ pi_q) i := by
    rw [directQToRTransition_def, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
  rwa [hterm, hlim] at hsum

/-- Columns of `directQToRTransition` with stock level at most `r` act as the identity column
(reorder triggers immediately at step `0`). -/
theorem directQToRTransition_eq_of_le (q r N_sat : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hN : 1 ≤ N_sat) (i : Fin (q + r + 1)) {j : Fin (q + r + 1)}
    (hj : stockLevel (q + r) j ≤ r) :
    directQToRTransition q r N_sat lam i j = if i = j then 1 else 0 := by
  let A := failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r
  have hdet : IsUnit (1 - A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_failure_mul_stateDivPos q r N_sat hlam hN)
  have hA_col : A *ᵥ Pi.single j (1 : ℝ) = 0 := by
    ext m
    simp only [A, Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
      Pi.zero_apply, failure_mul_stateDivPos_apply, ite_eq_right (not_lt.mpr hj)]
  have hinv_col : (1 - A)⁻¹ *ᵥ Pi.single j (1 : ℝ) = Pi.single j (1 : ℝ) := by
    calc
      (1 - A)⁻¹ *ᵥ Pi.single j (1 : ℝ)
          = (1 - A)⁻¹ *ᵥ ((1 - A) *ᵥ Pi.single j (1 : ℝ)) := by
            rw [Matrix.sub_mulVec, Matrix.one_mulVec, hA_col, sub_zero]
      _ = ((1 - A)⁻¹ * (1 - A)) *ᵥ Pi.single j (1 : ℝ) := Matrix.mulVec_mulVec _ _ _
      _ = Pi.single j (1 : ℝ) := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hcol : directQToRTransition q r N_sat lam i j =
      (directQToRTransition q r N_sat lam *ᵥ Pi.single j (1 : ℝ)) i := by
    simp [Matrix.mulVec_single]
  rw [hcol, directQToRTransition_def, ← Matrix.mulVec_mulVec]
  change (stateDivNeg (q + r) r *ᵥ ((1 - A)⁻¹ *ᵥ Pi.single j (1 : ℝ))) i = _
  rw [hinv_col]
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
    stateDivNeg_apply]
  by_cases hij : i = j
  · subst hij; simp [hj]
  · simp [hij]

private lemma pow_failure_mul_stateDivPos_pos_of_le (q r N_sat : ℕ) {lam : ℝ}
    (hlam : 0 < lam) (hN : 1 ≤ N_sat) :
    ∀ (d : ℕ) (l j : Fin (q + r + 1)),
      r < stockLevel (q + r) l →
      stockLevel (q + r) l ≤ stockLevel (q + r) j →
      stockLevel (q + r) j - stockLevel (q + r) l = d →
      0 < ((failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r) ^ d) l j := by
  intro d
  induction d with
  | zero =>
    intro l j _ hle hdiff
    have heq : l = j := by
      have hl := stockLevel_eq_sub (q + r) l
      have hj := stockLevel_eq_sub (q + r) j
      exact Fin.ext (by omega)
    subst heq
    simp
  | succ m ih =>
    intro l j hl_gt hle hdiff
    have hj_gt : r < stockLevel (q + r) j := by omega
    have hj_pos : 1 ≤ (Fin.rev j : ℕ) := by rw [← stockLevel_def]; omega
    have hmid_le : (Fin.rev j : ℕ) - 1 ≤ q + r := by
      have := Nat.lt_succ_iff.mp (Fin.isLt (Fin.rev j))
      omega
    let mid : Fin (q + r + 1) := stockIdx (q + r) ⟨(Fin.rev j : ℕ) - 1, Nat.lt_succ_of_le hmid_le⟩
    have hmid_rev : (Fin.rev mid : ℕ) = (Fin.rev j : ℕ) - 1 := by
      simp [mid, stockIdx_apply]
    have hmid_stock : stockLevel (q + r) mid = stockLevel (q + r) j - 1 := by
      rw [stockLevel_def, hmid_rev, stockLevel_def]
    have hstep1 :
        0 < (failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r) mid j := by
      rw [failure_mul_stateDivPos_apply, ite_eq_left hj_gt]
      exact failureMatrix_step_down_pos hlam hN hj_pos hmid_rev
    have hstepm :
        0 < ((failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r) ^ m) l mid :=
      ih l mid hl_gt (by omega) (by omega)
    obtain ⟨hA, _, _, _, _⟩ := failure_mul_stateDivPos_weighted_bound q r N_sat hlam hN
    have hA_pow : ∀ (t : ℕ) (a b : Fin (q + r + 1)),
        0 ≤ ((failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r) ^ t) a b := by
      intro t
      induction t with
      | zero => intro a b; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
      | succ s ihs =>
        intro a b
        rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg fun c _ ↦ mul_nonneg (ihs a c) (hA c b)
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_pos' (fun a _ ↦ mul_nonneg (hA_pow m l a) (hA a j))
      ⟨mid, Finset.mem_univ mid, mul_pos hstepm hstep1⟩

/-- Every non-reordering column (`r < stockLevel (q + r) j`) of `directQToRTransition` has
strictly positive entry in the bottom empty-stock row `Fin.last (q + r)` when `r < N_sat`. -/
theorem directQToRTransition_pos_of_gt (q r N_sat : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hN : 1 ≤ N_sat) (hr : r < N_sat) {j : Fin (q + r + 1)} (hj : r < stockLevel (q + r) j) :
    0 < directQToRTransition q r N_sat lam (Fin.last (q + r)) j := by
  set A := failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r
  have hlast_le : stockLevel (q + r) (Fin.last (q + r)) ≤ r := by
    rw [stockLevel_last]; exact Nat.zero_le r
  have hentry : directQToRTransition q r N_sat lam (Fin.last (q + r)) j =
      (1 - A)⁻¹ (Fin.last (q + r)) j := by
    rw [directQToRTransition_apply, Matrix.mul_apply, Finset.sum_eq_single (Fin.last (q + r))]
    · simp [stateDivNeg_apply, hlast_le, A]
    · intro m _ hm; simp [stateDivNeg_apply, hm.symm]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [hentry]
  have hs := hasSum_pow_inv_one_sub_failure_mul_stateDivPos q r N_sat hlam hN (Fin.last (q + r)) j
  obtain ⟨hA, hw, hθ0, _, hbound⟩ := failure_mul_stateDivPos_weighted_bound q r N_sat hlam hN
  let d : ℕ := stockLevel (q + r) j - (r + 1)
  have hl_le : r + 1 ≤ q + r := by
    have := Nat.lt_succ_iff.mp (stockLevel_lt_succ (q + r) j)
    omega
  let l : Fin (q + r + 1) := stockIdx (q + r) ⟨r + 1, Nat.lt_succ_of_le hl_le⟩
  have hl_stock : stockLevel (q + r) l = r + 1 := by simp [l]
  have hstep_d : 0 < (A ^ d) l j :=
    pow_failure_mul_stateDivPos_pos_of_le q r N_sat hlam hN d l j
      (by omega) (by omega) (by rw [hl_stock])
  have hstep_last : 0 < A (Fin.last (q + r)) l := by
    dsimp [A]
    rw [failure_mul_stateDivPos_apply, ite_eq_left (by omega)]
    exact failureMatrix_bottom_pos (q + r) hlam hN (by rw [← stockLevel_def, hl_stock]; omega)
  have hpos_succ : 0 < (A ^ (d + 1)) (Fin.last (q + r)) j := by
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_pos' (fun a _ ↦ mul_nonneg (hA (Fin.last (q + r)) a)
      ((pow_weighted_sum_le hA hw hθ0 hbound d j).1 a))
      ⟨l, Finset.mem_univ l, mul_pos hstep_last hstep_d⟩
  exact hpos_succ.trans_le ((hs.summable.le_tsum (d + 1) fun k _ ↦
    (pow_weighted_sum_le hA hw hθ0 hbound k j).1 _).trans_eq hs.tsum_eq)

/-- Unconditionally (without requiring `r < N_sat`), every non-reordering column
(`r < stockLevel (q + r) j`) of `directQToRTransition` has strictly positive entry in the
threshold row `⟨q, by omega⟩` (stock level `r`). -/
theorem directQToRTransition_row_r_pos_of_gt (q r N_sat : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hN : 1 ≤ N_sat) {j : Fin (q + r + 1)} (hj : r < stockLevel (q + r) j) :
    0 < directQToRTransition q r N_sat lam ⟨q, by omega⟩ j := by
  set A := failureMatrix (q + r) N_sat lam * stateDivPos (q + r) r
  let i₀ : Fin (q + r + 1) := ⟨q, by omega⟩
  have hi₀_stock : stockLevel (q + r) i₀ = r := by
    rw [stockLevel_def, Fin.val_rev]; dsimp [i₀]; omega
  have hentry : directQToRTransition q r N_sat lam i₀ j = (1 - A)⁻¹ i₀ j := by
    rw [directQToRTransition_apply, Matrix.mul_apply, Finset.sum_eq_single i₀]
    · simp [stateDivNeg_apply, hi₀_stock, A]
    · intro m _ hm; simp [stateDivNeg_apply, hm.symm]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [hentry]
  have hs := hasSum_pow_inv_one_sub_failure_mul_stateDivPos q r N_sat hlam hN i₀ j
  obtain ⟨hA, hw, hθ0, _, hbound⟩ := failure_mul_stateDivPos_weighted_bound q r N_sat hlam hN
  let d : ℕ := stockLevel (q + r) j - (r + 1)
  have hl_le : r + 1 ≤ q + r := by
    have := Nat.lt_succ_iff.mp (stockLevel_lt_succ (q + r) j)
    omega
  let l : Fin (q + r + 1) := stockIdx (q + r) ⟨r + 1, Nat.lt_succ_of_le hl_le⟩
  have hl_stock : stockLevel (q + r) l = r + 1 := by simp [l]
  have hstep_d : 0 < (A ^ d) l j :=
    pow_failure_mul_stateDivPos_pos_of_le q r N_sat hlam hN d l j
      (by omega) (by omega) (by rw [hl_stock])
  have hstep_i₀ : 0 < A i₀ l := by
    dsimp [A]
    rw [failure_mul_stateDivPos_apply, ite_eq_left (by omega)]
    exact failureMatrix_step_down_pos hlam hN
      (by rw [← stockLevel_def, hl_stock]; omega)
      (by rw [← stockLevel_def, ← stockLevel_def, hi₀_stock, hl_stock]; omega)
  have hpos_succ : 0 < (A ^ (d + 1)) i₀ j := by
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_pos' (fun a _ ↦ mul_nonneg (hA i₀ a)
      ((pow_weighted_sum_le hA hw hθ0 hbound d j).1 a))
      ⟨l, Finset.mem_univ l, mul_pos hstep_i₀ hstep_d⟩
  exact hpos_succ.trans_le ((hs.summable.le_tsum (d + 1) fun k _ ↦
    (pow_weighted_sum_le hA hw hθ0 hbound k j).1 _).trans_eq hs.tsum_eq)

end DirectQToR

/-! ### 3. Waiting-period replenishment `P_{q/r}` -/

section DirectRToQ

/-- Relative state distribution $\pi^{q,k} = \rho_k P_q P_f^{k+1} \pi^r$ receiving replenishment
between steps `k` and `k + 1`. -/
noncomputable def directRToQStep (q r N_sat : ℕ) (lam mu_LV T_LV T_mc : ℝ)
    (pi_r : Fin (q + r + 1) → ℝ) (k : ℕ) : Fin (q + r + 1) → ℝ :=
  leadTimeProb mu_LV T_LV T_mc k •
    (replenishMatrix q r *ᵥ (failureMatrix (q + r) N_sat lam ^ (k + 1) *ᵥ pi_r))

/-- Definitional formula for `directRToQStep`. -/
theorem directRToQStep_def (q r N_sat : ℕ) (lam mu_LV T_LV T_mc : ℝ)
    (pi_r : Fin (q + r + 1) → ℝ) (k : ℕ) :
    directRToQStep q r N_sat lam mu_LV T_LV T_mc pi_r k =
      leadTimeProb mu_LV T_LV T_mc k •
        (replenishMatrix q r *ᵥ (failureMatrix (q + r) N_sat lam ^ (k + 1) *ᵥ pi_r)) := by rfl

/-- Coordinate evaluation formula for `directRToQStep`. -/
@[simp, grind =]
theorem directRToQStep_apply (q r N_sat : ℕ) (lam mu_LV T_LV T_mc : ℝ)
    (pi_r : Fin (q + r + 1) → ℝ) (k : ℕ) (i : Fin (q + r + 1)) :
    directRToQStep q r N_sat lam mu_LV T_LV T_mc pi_r k i =
      leadTimeProb mu_LV T_LV T_mc k *
        (replenishMatrix q r *ᵥ (failureMatrix (q + r) N_sat lam ^ (k + 1) *ᵥ pi_r)) i := by rfl

/-- Waiting-period replenishment transition matrix $P_{q/r}$ for
$T_{\mathrm{LV}} = m T_{\mathrm{mc}}$ mapping $\pi^r$ to $\pi^q$:
$(1 - e^{-\mu_{\mathrm{LV}} T_{\mathrm{mc}}}) P_q P_f^{m+1}
(I - e^{-\mu_{\mathrm{LV}} T_{\mathrm{mc}}} P_f)^{-1}$. -/
noncomputable def directRToQTransition (q r N_sat m : ℕ) (lam mu_LV T_mc : ℝ) :
    Matrix (Fin (q + r + 1)) (Fin (q + r + 1)) ℝ :=
  (1 - Real.exp (-(mu_LV * T_mc))) •
    (replenishMatrix q r * failureMatrix (q + r) N_sat lam ^ (m + 1) *
      (1 - Real.exp (-(mu_LV * T_mc)) • failureMatrix (q + r) N_sat lam)⁻¹)

/-- Definitional formula for `directRToQTransition`. -/
theorem directRToQTransition_def (q r N_sat m : ℕ) (lam mu_LV T_mc : ℝ) :
    directRToQTransition q r N_sat m lam mu_LV T_mc =
      (1 - Real.exp (-(mu_LV * T_mc))) •
        (replenishMatrix q r * failureMatrix (q + r) N_sat lam ^ (m + 1) *
          (1 - Real.exp (-(mu_LV * T_mc)) • failureMatrix (q + r) N_sat lam)⁻¹) := by rfl

/-- Entrywise evaluation formula for `directRToQTransition`. -/
@[simp, grind =]
theorem directRToQTransition_apply (q r N_sat m : ℕ) (lam mu_LV T_mc : ℝ)
    (i j : Fin (q + r + 1)) :
    directRToQTransition q r N_sat m lam mu_LV T_mc i j =
      (1 - Real.exp (-(mu_LV * T_mc))) *
        (replenishMatrix q r * failureMatrix (q + r) N_sat lam ^ (m + 1) *
          (1 - Real.exp (-(mu_LV * T_mc)) • failureMatrix (q + r) N_sat lam)⁻¹) i j := by rfl

/-- `directRToQTransition` is column-stochastic whenever `0 ≤ lam`, `0 < mu_LV`, and
`0 < T_mc`. -/
theorem directRToQTransition_mem_colStochastic (q r N_sat m : ℕ) {lam mu_LV T_mc : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) :
    directRToQTransition q r N_sat m lam mu_LV T_mc ∈
      Matrix.colStochastic ℝ (Fin (q + r + 1)) := by
  let c : ℝ := Real.exp (-(mu_LV * T_mc))
  have hc0 : 0 ≤ c := (Real.exp_pos _).le
  have hc1 : c < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hmu hT))
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have hPf := failureMatrix_mem_colStochastic (q + r) N_sat hlam
  have hPf_pow := failureMatrix_pow_mem_colStochastic (q + r) N_sat hlam (m + 1)
  have hPq := replenishMatrix_mem_colStochastic q r
  refine Matrix.mem_colStochastic_iff_sum.mpr ⟨?_, ?_⟩
  · intro i j
    rw [directRToQTransition_apply, Matrix.mul_assoc]
    refine mul_nonneg h1c.le (by
      rw [Matrix.mul_apply]
      refine Finset.sum_nonneg fun a _ ↦ mul_nonneg (replenishMatrix_nonneg q r i a) (by
        rw [Matrix.mul_apply]
        exact Finset.sum_nonneg fun b _ ↦ mul_nonneg (Matrix.nonneg_of_mem_colStochastic hPf_pow)
          (inv_one_sub_smul_nonneg_of_colStochastic hPf hc0 hc1 b j)))
  · intro j
    have hcol : ∑ i : Fin (q + r + 1), directRToQTransition q r N_sat m lam mu_LV T_mc i j =
        ∑ i : Fin (q + r + 1),
          (directRToQTransition q r N_sat m lam mu_LV T_mc *ᵥ Pi.single j (1 : ℝ)) i := by
      simp [Matrix.mulVec_single]
    rw [hcol, directRToQTransition_def, Matrix.smul_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.sum_mulVec_of_mem_colStochastic hPq,
      Matrix.sum_mulVec_of_mem_colStochastic hPf_pow, sum_inv_one_sub_smul_mulVec hPf hc0 hc1,
      Finset.sum_pi_single', ite_eq_left (Finset.mem_univ j), mul_one]
    exact mul_inv_cancel₀ h1c.ne'

/-- Infinite series expansion $\sum_{k=0}^\infty \pi^{q,k} = P_{q/r} \pi^r$ when
$T_{\mathrm{LV}} = m T_{\mathrm{mc}}$, `0 ≤ lam`, `0 < mu_LV`, and `0 < T_mc`. -/
theorem directRToQ_hasSum (q r N_sat m : ℕ) {lam mu_LV T_LV T_mc : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu_LV) (hT_mc : 0 < T_mc) (hT : T_LV = (m : ℝ) * T_mc)
    (pi_r : Fin (q + r + 1) → ℝ) (i : Fin (q + r + 1)) :
    HasSum (fun k : ℕ ↦ directRToQStep q r N_sat lam mu_LV T_LV T_mc pi_r k i)
      ((directRToQTransition q r N_sat m lam mu_LV T_mc *ᵥ pi_r) i) := by
  subst hT
  set c : ℝ := Real.exp (-(mu_LV * T_mc))
  set P_f := failureMatrix (q + r) N_sat lam
  set P_q := replenishMatrix q r
  have hc0 : 0 ≤ c := (Real.exp_pos _).le
  have hc1 : c < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hmu hT_mc))
  have hPf := failureMatrix_mem_colStochastic (q + r) N_sat hlam
  have hzero : ∀ k ∈ Finset.range m,
      directRToQStep q r N_sat lam mu_LV ((m : ℝ) * T_mc) T_mc pi_r k i = 0 := fun k hk ↦ by
    rw [directRToQStep_apply, leadTimeProb_of_lt mu_LV hT_mc (Finset.mem_range.mp hk), zero_mul]
  rw [← hasSum_nat_add_iff' m, Finset.sum_eq_zero hzero, sub_zero]
  have hvec : ∀ l : Fin (q + r + 1),
      HasSum (fun j : ℕ ↦ ((c • P_f) ^ j *ᵥ pi_r) l) (((1 - c • P_f)⁻¹ *ᵥ pi_r) l) := fun l ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact hasSum_sum fun r₀ _ ↦
      (hasSum_smul_pow_inv_one_sub_of_colStochastic hPf hc0 hc1 l r₀).mul_right (pi_r r₀)
  have hsum_scaled : HasSum
      (fun j : ℕ ↦
        (1 - c) * ∑ l : Fin (q + r + 1), (P_q * P_f ^ (m + 1)) i l * ((c • P_f) ^ j *ᵥ pi_r) l)
      ((1 - c) * ∑ l : Fin (q + r + 1),
        (P_q * P_f ^ (m + 1)) i l * ((1 - c • P_f)⁻¹ *ᵥ pi_r) l) :=
    (hasSum_sum fun l _ ↦ (hvec l).mul_left ((P_q * P_f ^ (m + 1)) i l)).mul_left (1 - c)
  have hterm : (fun j : ℕ ↦ (1 - c) * ∑ l : Fin (q + r + 1),
      (P_q * P_f ^ (m + 1)) i l * ((c • P_f) ^ j *ᵥ pi_r) l) =
      fun j : ℕ ↦ directRToQStep q r N_sat lam mu_LV ((m : ℝ) * T_mc) T_mc pi_r (j + m) i := by
    funext j
    have hprob : leadTimeProb mu_LV ((m : ℝ) * T_mc) T_mc (j + m) = c ^ j * (1 - c) := by
      rw [leadTimeProb_of_ge mu_LV hT_mc (Nat.le_add_left m j)]
      have hexp : Real.exp (-(mu_LV * (((j + m : ℕ) : ℝ) * T_mc - (m : ℝ) * T_mc))) = c ^ j := by
        dsimp [c]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [hexp]
    have hpow : P_f ^ (j + m + 1) = P_f ^ (m + 1) * P_f ^ j := by
      rw [show j + m + 1 = (m + 1) + j by omega, pow_add]
    have hmul1 : ∑ l : Fin (q + r + 1), (P_q * P_f ^ (m + 1)) i l * ((c • P_f) ^ j *ᵥ pi_r) l =
        ((P_q * P_f ^ (m + 1)) *ᵥ ((c • P_f) ^ j *ᵥ pi_r)) i := rfl
    rw [directRToQStep_apply, hprob, hpow, hmul1, smul_pow, Matrix.smul_mulVec,
      Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    ring
  have hlim : (1 - c) * ∑ l : Fin (q + r + 1),
      (P_q * P_f ^ (m + 1)) i l * ((1 - c • P_f)⁻¹ *ᵥ pi_r) l =
      (directRToQTransition q r N_sat m lam mu_LV T_mc *ᵥ pi_r) i := by
    have hmul2 : ∑ l : Fin (q + r + 1), (P_q * P_f ^ (m + 1)) i l * ((1 - c • P_f)⁻¹ *ᵥ pi_r) l =
        ((P_q * P_f ^ (m + 1)) *ᵥ ((1 - c • P_f)⁻¹ *ᵥ pi_r)) i := rfl
    rw [hmul2, directRToQTransition_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_mulVec]
  rwa [hterm, hlim] at hsum_scaled

/-- Every column of `directRToQTransition` has strictly positive entry in row `⟨r, by omega⟩`
(stock level `q`) whenever `1 ≤ N_sat`, `0 < lam`, `0 < mu_LV`, and `0 < T_mc`. -/
theorem directRToQTransition_row_q_pos (q r N_sat m : ℕ) {lam mu_LV T_mc : ℝ}
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc)
    (j : Fin (q + r + 1)) :
    0 < directRToQTransition q r N_sat m lam mu_LV T_mc ⟨r, by omega⟩ j := by
  let c : ℝ := Real.exp (-(mu_LV * T_mc))
  let P_f := failureMatrix (q + r) N_sat lam
  let P_q := replenishMatrix q r
  let i₀ : Fin (q + r + 1) := ⟨r, by omega⟩
  have hc_pos : 0 < c := Real.exp_pos _
  have hc0 : 0 ≤ c := hc_pos.le
  have hc1 : c < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hmu hT))
  have hPf := failureMatrix_mem_colStochastic (q + r) N_sat hlam.le
  have hPf_pow := failureMatrix_pow_mem_colStochastic (q + r) N_sat hlam.le (m + 1)
  have hinv_bottom_pos : 0 < (1 - c • P_f)⁻¹ (Fin.last (q + r)) j := by
    have hs := hasSum_smul_pow_inv_one_sub_of_colStochastic hPf hc0 hc1 (Fin.last (q + r)) j
    have hnonneg : ∀ k : ℕ, 0 ≤ ((c • P_f) ^ k) (Fin.last (q + r)) j := fun k ↦ by
      rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (pow_nonneg hc0 k) (Matrix.nonneg_of_mem_colStochastic
        (failureMatrix_pow_mem_colStochastic (q + r) N_sat hlam.le k))
    have hpow_pos : 0 < ((c • P_f) ^ (q + r)) (Fin.last (q + r)) j := by
      rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
      refine mul_pos (pow_pos hc_pos (q + r)) ?_
      rcases Nat.eq_zero_or_pos (q + r) with h0 | hpos
      · have hj_last : j = Fin.last (q + r) := Fin.ext (by omega)
        rw [hj_last]
        exact failureMatrix_pow_diag_pos (q + r) N_sat hlam.le (q + r) (Fin.last (q + r))
      · exact failureMatrix_pow_bottom_pos (q + r) hpos (Nat.le_mul_of_pos_right _ hN) hlam hN j
    exact hpow_pos.trans_le
      ((hs.summable.le_tsum (q + r) fun k _ ↦ hnonneg k).trans_eq hs.tsum_eq)
  have hinner_pos : 0 < (P_f ^ (m + 1) * (1 - c • P_f)⁻¹) (Fin.last (q + r)) j := by
    rw [Matrix.mul_apply]
    refine Finset.sum_pos' (fun b _ ↦ mul_nonneg (Matrix.nonneg_of_mem_colStochastic hPf_pow)
      (inv_one_sub_smul_nonneg_of_colStochastic hPf hc0 hc1 b j))
      ⟨Fin.last (q + r), Finset.mem_univ _, ?_⟩
    exact mul_pos (failureMatrix_pow_diag_pos (q + r) N_sat hlam.le (m + 1) (Fin.last (q + r)))
      hinv_bottom_pos
  have houter_pos : 0 < (P_q * (P_f ^ (m + 1) * (1 - c • P_f)⁻¹)) i₀ j := by
    rw [Matrix.mul_apply]
    refine Finset.sum_pos' (fun a _ ↦ mul_nonneg (replenishMatrix_nonneg q r i₀ a) (by
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun b _ ↦ mul_nonneg (Matrix.nonneg_of_mem_colStochastic hPf_pow)
        (inv_one_sub_smul_nonneg_of_colStochastic hPf hc0 hc1 b j)))
      ⟨Fin.last (q + r), Finset.mem_univ _, ?_⟩
    rw [show P_q i₀ (Fin.last (q + r)) = 1 from replenishMatrix_row_q_last q r, one_mul]
    exact hinner_pos
  rw [directRToQTransition_apply, Matrix.mul_assoc]
  exact mul_pos (sub_pos.mpr hc1) houter_pos

end DirectRToQ

end Papers.arxiv_2408_09250
