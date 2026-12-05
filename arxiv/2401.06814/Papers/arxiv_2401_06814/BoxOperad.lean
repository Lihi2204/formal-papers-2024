module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnauld Mesinga Mwafise, Gi-Sang Cheon,
   Hong Joon Choi, Samuele Giraudo, "Operad Structure of Poset Matrices", arXiv:2401.06814,
   https://arxiv.org/abs/2401.06814. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06814.PosetMatrix
import Mathlib.Tactic.FinCases

/-!
# Block Partial Compositions, Constant Insertions, and the Modular Operad

General $3 \times 3$ block substitution, the seven constant-block partial insertions, and the
modular / box nonsymmetric set operad $\square_i$ on poset matrices from *Operad Structure of Poset
Matrices* (`arXiv:2401.06814`), proved under standard Lean axioms. Given $A \in \mathcal{PM}(n)$,
$B \in \mathcal{PM}(m)$, and an insertion index $i \in [n]$, substituting $B$ at $(i, i)$ inside
the $3 \times 3$ block decomposition of $A$ yields $(n + m - 1) \times (n + m - 1)$ matrices
governed by cross-block $(0, 1)$-matrices $(U, W, V)$. Seven constant $(0, 1)$-block patterns
produce poset-matrix insertions, while Kronecker row/column replication $\square_i$ defines a
nonsymmetric set operad on $\mathcal{PM}$ specializing to those seven patterns on constant slices.

## Main declarations

* `Papers.arxiv_2401_06814.partialBlockMatrix`, `Papers.arxiv_2401_06814.partialCompMatrix`,
  `Papers.arxiv_2401_06814.isPosetMatrix_partialBlockMatrix`,
  `Papers.arxiv_2401_06814.isPosetMatrix_partialCompMatrix`.
* `Papers.arxiv_2401_06814.constBlock`, `Papers.arxiv_2401_06814.posetIns`,
  `Papers.arxiv_2401_06814.posetIns111`, `Papers.arxiv_2401_06814.posetIns010`,
  `Papers.arxiv_2401_06814.posetIns110`, `Papers.arxiv_2401_06814.posetIns011`,
  `Papers.arxiv_2401_06814.posetIns000`, `Papers.arxiv_2401_06814.posetIns001`,
  `Papers.arxiv_2401_06814.posetIns100`,
  `Papers.arxiv_2401_06814.not_isPosetMatrix_partialBlockMatrix_ones_zero_ones`.
* `Papers.arxiv_2401_06814.boxProj`, `Papers.arxiv_2401_06814.posetBox`,
  `Papers.arxiv_2401_06814.posetBoxOperad`, `Papers.arxiv_2401_06814.posetBox_eq_posetIns111`–
  `Papers.arxiv_2401_06814.posetBox_eq_posetIns100`,
  `Papers.arxiv_2401_06814.counterexample_cor23e`.

## Source correspondence

* Section 2, Eq. (4) (lines 293–305): `partialBlockMatrix`, `partialCompMatrix`,
  `isPosetMatrix_partialBlockMatrix`, `isPosetMatrix_partialCompMatrix`.
* Section 2, Theorem 2.1 (lines 313–333): `constBlock`, `posetIns`,
  `posetIns111`–`posetIns100`, cases (a)–(g),
  `not_isPosetMatrix_partialBlockMatrix_ones_zero_ones`.
* Section 2, Theorem 2.2 & Eq. (6) (lines 337–430): `boxProj`,
  `posetBox`, `posetBox_assoc`, `posetBox_comm`, `idOne_posetBox`, `posetBox_idOne`,
  `posetBoxOperad`.
* Section 2, Corollary 2.3 (lines 433–456): `posetBox_eq_posetIns111`,
  `posetBox_eq_posetIns010`, `posetBox_eq_posetIns110`, `posetBox_eq_posetIns011`,
  `posetBox_eq_posetIns000`, `posetBox_eq_posetIns001`, `posetBox_eq_posetIns100`,
  `counterexample_cor23e`. See `README.md#formalization-notes` for details on Corollary 2.3(e).
-/

public section

namespace Papers.arxiv_2401_06814

open scoped Matrix

/-! ### 1. General `3 × 3` Block Partial Composition -/

/-- General `3 × 3` lower-triangular block substitution of `B : PosetMatrix m` at index `i : Fin n`
of `A : PosetMatrix n` with cross-block matrices `U` (`m × i`), `W` (`(n - 1 - i) × i`), and
`V` (`(n - 1 - i) × m`), producing an `(n + m - 1) × (n + m - 1)` matrix over `ℕ`. -/
@[expose] def partialBlockMatrix {n m : ℕ} (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m)
    (U : Matrix (Fin m) (Fin i.1) ℕ) (W : Matrix (Fin (n - 1 - i.1)) (Fin i.1) ℕ)
    (V : Matrix (Fin (n - 1 - i.1)) (Fin m) ℕ) :
    Matrix (Fin (n + m - 1)) (Fin (n + m - 1)) ℕ :=
  Matrix.of fun r c ↦
    if hr₁ : r.1 < i.1 then
      if hc₁ : c.1 < i.1 then blockTL A i ⟨r.1, hr₁⟩ ⟨c.1, hc₁⟩ else 0
    else if hr₂ : r.1 < i.1 + m then
      if hc₁ : c.1 < i.1 then U ⟨r.1 - i.1, by omega⟩ ⟨c.1, hc₁⟩
      else if hc₂ : c.1 < i.1 + m then B ⟨r.1 - i.1, by omega⟩ ⟨c.1 - i.1, by omega⟩
      else 0
    else
      if hc₁ : c.1 < i.1 then W ⟨r.1 - (i.1 + m), by omega⟩ ⟨c.1, hc₁⟩
      else if hc₂ : c.1 < i.1 + m then
        V ⟨r.1 - (i.1 + m), by omega⟩ ⟨c.1 - i.1, by omega⟩
      else blockBR A i ⟨r.1 - (i.1 + m), by omega⟩ ⟨c.1 - (i.1 + m), by omega⟩

/-- Partial composition matrix `A ∘_i B` retaining `W = blockBL A i = A_{21}` in the bottom-left
block and inserting cross-blocks `U` and `V`. -/
@[expose] def partialCompMatrix {n m : ℕ} (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m)
    (U : Matrix (Fin m) (Fin i.1) ℕ) (V : Matrix (Fin (n - 1 - i.1)) (Fin m) ℕ) :
    Matrix (Fin (n + m - 1)) (Fin (n + m - 1)) ℕ :=
  partialBlockMatrix A i B U (blockBL A i) V

theorem partialCompMatrix_def {n m : ℕ} (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m)
    (U : Matrix (Fin m) (Fin i.1) ℕ) (V : Matrix (Fin (n - 1 - i.1)) (Fin m) ℕ) :
    partialCompMatrix A i B U V = partialBlockMatrix A i B U (blockBL A i) V := rfl

section BlockApply
variable {n m : ℕ} (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m)
  (U : Matrix (Fin m) (Fin i.1) ℕ) (W : Matrix (Fin (n - 1 - i.1)) (Fin i.1) ℕ)
  (V : Matrix (Fin (n - 1 - i.1)) (Fin m) ℕ)

theorem partialBlockMatrix_apply_lt_lt {r c : Fin (n + m - 1)} (hr : r.1 < i.1) (hc : c.1 < i.1) :
    partialBlockMatrix A i B U W V r c = blockTL A i ⟨r.1, hr⟩ ⟨c.1, hc⟩ := by
  simp [partialBlockMatrix, hr, hc]
theorem partialBlockMatrix_apply_lt_ge {r c : Fin (n + m - 1)} (hr : r.1 < i.1) (hc : i.1 ≤ c.1) :
    partialBlockMatrix A i B U W V r c = 0 := by simp [partialBlockMatrix, hr, not_lt_of_ge hc]
theorem partialBlockMatrix_apply_mid_lt {r c : Fin (n + m - 1)} (hr₁ : i.1 ≤ r.1)
    (hr₂ : r.1 < i.1 + m) (hc : c.1 < i.1) :
    partialBlockMatrix A i B U W V r c = U ⟨r.1 - i.1, by omega⟩ ⟨c.1, hc⟩ := by
  simp [partialBlockMatrix, not_lt_of_ge hr₁, hr₂, hc]
theorem partialBlockMatrix_apply_mid_mid {r c : Fin (n + m - 1)} (hr₁ : i.1 ≤ r.1)
    (hr₂ : r.1 < i.1 + m) (hc₁ : i.1 ≤ c.1) (hc₂ : c.1 < i.1 + m) :
    partialBlockMatrix A i B U W V r c = B ⟨r.1 - i.1, by omega⟩ ⟨c.1 - i.1, by omega⟩ := by
  simp [partialBlockMatrix, not_lt_of_ge hr₁, hr₂, not_lt_of_ge hc₁, hc₂]
theorem partialBlockMatrix_apply_mid_gt {r c : Fin (n + m - 1)} (hr₁ : i.1 ≤ r.1)
    (hr₂ : r.1 < i.1 + m) (hc : i.1 + m ≤ c.1) :
    partialBlockMatrix A i B U W V r c = 0 := by
  have hc₁' : ¬ c.1 < i.1 := by omega
  simp [partialBlockMatrix, not_lt_of_ge hr₁, hr₂, hc₁', not_lt_of_ge hc]
theorem partialBlockMatrix_apply_gt_lt {r c : Fin (n + m - 1)} (hr : i.1 + m ≤ r.1)
    (hc : c.1 < i.1) :
    partialBlockMatrix A i B U W V r c = W ⟨r.1 - (i.1 + m), by omega⟩ ⟨c.1, hc⟩ := by
  have hr₁' : ¬ r.1 < i.1 := by omega
  simp [partialBlockMatrix, hr₁', not_lt_of_ge hr, hc]
theorem partialBlockMatrix_apply_gt_mid {r c : Fin (n + m - 1)} (hr : i.1 + m ≤ r.1)
    (hc₁ : i.1 ≤ c.1) (hc₂ : c.1 < i.1 + m) :
    partialBlockMatrix A i B U W V r c = V ⟨r.1 - (i.1 + m), by omega⟩ ⟨c.1 - i.1, by omega⟩ := by
  have hr₁' : ¬ r.1 < i.1 := by omega
  simp [partialBlockMatrix, hr₁', not_lt_of_ge hr, not_lt_of_ge hc₁, hc₂]
theorem partialBlockMatrix_apply_gt_gt {r c : Fin (n + m - 1)} (hr : i.1 + m ≤ r.1)
    (hc : i.1 + m ≤ c.1) :
    partialBlockMatrix A i B U W V r c =
      blockBR A i ⟨r.1 - (i.1 + m), by omega⟩ ⟨c.1 - (i.1 + m), by omega⟩ := by
  have hr₁' : ¬ r.1 < i.1 := by omega
  have hc₁' : ¬ c.1 < i.1 := by omega
  simp [partialBlockMatrix, hr₁', not_lt_of_ge hr, hc₁', not_lt_of_ge hc]

theorem partialBlockMatrix_apply_eq_zero_of_lt {r c : Fin (n + m - 1)} (hrc : r < c) :
    partialBlockMatrix A i B U W V r c = 0 := by
  have hlt : r.1 < c.1 := hrc
  by_cases hr₁ : r.1 < i.1
  · by_cases hc₁ : c.1 < i.1
    · rw [partialBlockMatrix_apply_lt_lt A i B U W V hr₁ hc₁]
      exact (blockTL A i).apply_eq_zero_of_lt (by rw [Fin.lt_def]; exact hlt)
    · exact partialBlockMatrix_apply_lt_ge A i B U W V hr₁ (le_of_not_gt hc₁)
  · by_cases hr₂ : r.1 < i.1 + m
    · by_cases hc₂ : c.1 < i.1 + m
      · rw [partialBlockMatrix_apply_mid_mid A i B U W V (le_of_not_gt hr₁) hr₂ (by omega) hc₂]
        exact B.apply_eq_zero_of_lt (by rw [Fin.lt_def]; dsimp; omega)
      · exact partialBlockMatrix_apply_mid_gt A i B U W V (le_of_not_gt hr₁) hr₂ (le_of_not_gt hc₂)
    · rw [partialBlockMatrix_apply_gt_gt A i B U W V (le_of_not_gt hr₂) (by omega)]
      exact (blockBR A i).apply_eq_zero_of_lt (by rw [Fin.lt_def]; dsimp; omega)

@[simp] theorem partialBlockMatrix_apply_diag (r : Fin (n + m - 1)) :
    partialBlockMatrix A i B U W V r r = 1 := by
  by_cases hr₁ : r.1 < i.1
  · rw [partialBlockMatrix_apply_lt_lt A i B U W V hr₁ hr₁]; exact (blockTL A i).apply_diag _
  · by_cases hr₂ : r.1 < i.1 + m
    · rw [partialBlockMatrix_apply_mid_mid A i B U W V (le_of_not_gt hr₁) hr₂
        (le_of_not_gt hr₁) hr₂]; exact B.apply_diag _
    · rw [partialBlockMatrix_apply_gt_gt A i B U W V (le_of_not_gt hr₂) (le_of_not_gt hr₂)]
      exact (blockBR A i).apply_diag _

/-- Master criterion for `partialBlockMatrix A i B U W V` to be a poset matrix: `(0, 1)`-bounds on
`U`, `W`, `V` together with the seven cross-block transitivity conditions. -/
theorem isPosetMatrix_partialBlockMatrix
    (hU01 : ∀ b c, U b c = 0 ∨ U b c = 1) (hW01 : ∀ r c, W r c = 0 ∨ W r c = 1)
    (hV01 : ∀ r b, V r b = 0 ∨ V r b = 1)
    (hU_TL : ∀ b c c', U b c = 1 → blockTL A i c c' = 1 → U b c' = 1)
    (hB_U : ∀ b b' c, B b b' = 1 → U b' c = 1 → U b c = 1)
    (hW_TL : ∀ r c c', W r c = 1 → blockTL A i c c' = 1 → W r c' = 1)
    (hV_U : ∀ r b c, V r b = 1 → U b c = 1 → W r c = 1)
    (hBR_W : ∀ r r' c, blockBR A i r r' = 1 → W r' c = 1 → W r c = 1)
    (hV_B : ∀ r b b', V r b = 1 → B b b' = 1 → V r b' = 1)
    (hBR_V : ∀ r r' b, blockBR A i r r' = 1 → V r' b = 1 → V r b = 1) :
    IsPosetMatrix (partialBlockMatrix A i B U W V) := by
  have htri : (partialBlockMatrix A i B U W V).IsLowerTriangular := fun r c hrc ↦
    partialBlockMatrix_apply_eq_zero_of_lt A i B U W V (OrderDual.toDual_lt_toDual.mp hrc)
  refine ⟨fun r c ↦ ?_, htri, partialBlockMatrix_apply_diag A i B U W V, fun x y z hxy hyz ↦ ?_⟩
  · dsimp [partialBlockMatrix]; split_ifs
    · exact A.apply_eq_zero_or_one _ _
    · exact Or.inl rfl
    · exact hU01 _ _
    · exact B.apply_eq_zero_or_one _ _
    · exact Or.inl rfl
    · exact hW01 _ _
    · exact hV01 _ _
    · exact A.apply_eq_zero_or_one _ _
  · have hyx' : y.1 ≤ x.1 := le_of_not_gt fun hlt ↦ by
      have := partialBlockMatrix_apply_eq_zero_of_lt A i B U W V hlt; omega
    have hzy' : z.1 ≤ y.1 := le_of_not_gt fun hlt ↦ by
      have := partialBlockMatrix_apply_eq_zero_of_lt A i B U W V hlt; omega
    by_cases hx₁ : x.1 < i.1
    · rw [partialBlockMatrix_apply_lt_lt A i B U W V hx₁ (by omega)] at hxy ⊢
      rw [partialBlockMatrix_apply_lt_lt A i B U W V (by omega) (by omega)] at hyz
      exact (blockTL A i).trans hxy hyz
    · by_cases hx₂ : x.1 < i.1 + m
      · by_cases hy₁ : y.1 < i.1
        · rw [partialBlockMatrix_apply_mid_lt A i B U W V (le_of_not_gt hx₁) hx₂ hy₁] at hxy
          rw [partialBlockMatrix_apply_lt_lt A i B U W V hy₁ (by omega)] at hyz
          rw [partialBlockMatrix_apply_mid_lt A i B U W V (le_of_not_gt hx₁) hx₂ (by omega)]
          exact hU_TL _ _ _ hxy hyz
        · rw [partialBlockMatrix_apply_mid_mid A i B U W V (le_of_not_gt hx₁) hx₂
            (le_of_not_gt hy₁) (by omega)] at hxy
          by_cases hz₁ : z.1 < i.1
          · rw [partialBlockMatrix_apply_mid_lt A i B U W V (le_of_not_gt hy₁) (by omega) hz₁]
              at hyz
            rw [partialBlockMatrix_apply_mid_lt A i B U W V (le_of_not_gt hx₁) hx₂ hz₁]
            exact hB_U _ _ _ hxy hyz
          · rw [partialBlockMatrix_apply_mid_mid A i B U W V (le_of_not_gt hy₁) (by omega)
              (le_of_not_gt hz₁) (by omega)] at hyz
            rw [partialBlockMatrix_apply_mid_mid A i B U W V (le_of_not_gt hx₁) hx₂
              (le_of_not_gt hz₁) (by omega)]; exact B.trans hxy hyz
      · by_cases hy₁ : y.1 < i.1
        · rw [partialBlockMatrix_apply_gt_lt A i B U W V (le_of_not_gt hx₂) hy₁] at hxy
          rw [partialBlockMatrix_apply_lt_lt A i B U W V hy₁ (by omega)] at hyz
          rw [partialBlockMatrix_apply_gt_lt A i B U W V (le_of_not_gt hx₂) (by omega)]
          exact hW_TL _ _ _ hxy hyz
        · by_cases hy₂ : y.1 < i.1 + m
          · rw [partialBlockMatrix_apply_gt_mid A i B U W V (le_of_not_gt hx₂)
              (le_of_not_gt hy₁) hy₂] at hxy
            by_cases hz₁ : z.1 < i.1
            · rw [partialBlockMatrix_apply_mid_lt A i B U W V (le_of_not_gt hy₁) hy₂ hz₁] at hyz
              rw [partialBlockMatrix_apply_gt_lt A i B U W V (le_of_not_gt hx₂) hz₁]
              exact hV_U _ _ _ hxy hyz
            · rw [partialBlockMatrix_apply_mid_mid A i B U W V (le_of_not_gt hy₁) hy₂
                (le_of_not_gt hz₁) (by omega)] at hyz
              rw [partialBlockMatrix_apply_gt_mid A i B U W V (le_of_not_gt hx₂)
                (le_of_not_gt hz₁) (by omega)]; exact hV_B _ _ _ hxy hyz
          · rw [partialBlockMatrix_apply_gt_gt A i B U W V (le_of_not_gt hx₂)
              (le_of_not_gt hy₂)] at hxy
            by_cases hz₁ : z.1 < i.1
            · rw [partialBlockMatrix_apply_gt_lt A i B U W V (le_of_not_gt hy₂) hz₁] at hyz
              rw [partialBlockMatrix_apply_gt_lt A i B U W V (le_of_not_gt hx₂) hz₁]
              exact hBR_W _ _ _ hxy hyz
            · by_cases hz₂ : z.1 < i.1 + m
              · rw [partialBlockMatrix_apply_gt_mid A i B U W V (le_of_not_gt hy₂)
                  (le_of_not_gt hz₁) hz₂] at hyz
                rw [partialBlockMatrix_apply_gt_mid A i B U W V (le_of_not_gt hx₂)
                  (le_of_not_gt hz₁) hz₂]; exact hBR_V _ _ _ hxy hyz
              · rw [partialBlockMatrix_apply_gt_gt A i B U W V (le_of_not_gt hy₂)
                  (le_of_not_gt hz₂)] at hyz
                rw [partialBlockMatrix_apply_gt_gt A i B U W V (le_of_not_gt hx₂)
                  (le_of_not_gt hz₂)]; exact (blockBR A i).trans hxy hyz

/-- Specialization of `isPosetMatrix_partialBlockMatrix` to `partialCompMatrix` (`W = blockBL A i`),
where `blockBL_trans_blockTL` and `blockBR_trans_blockBL` hold automatically from `A`. -/
theorem isPosetMatrix_partialCompMatrix
    (hU01 : ∀ b c, U b c = 0 ∨ U b c = 1) (hV01 : ∀ r b, V r b = 0 ∨ V r b = 1)
    (hU_TL : ∀ b c c', U b c = 1 → blockTL A i c c' = 1 → U b c' = 1)
    (hB_U : ∀ b b' c, B b b' = 1 → U b' c = 1 → U b c = 1)
    (hV_U : ∀ r b c, V r b = 1 → U b c = 1 → blockBL A i r c = 1)
    (hV_B : ∀ r b b', V r b = 1 → B b b' = 1 → V r b' = 1)
    (hBR_V : ∀ r r' b, blockBR A i r r' = 1 → V r' b = 1 → V r b = 1) :
    IsPosetMatrix (partialCompMatrix A i B U V) :=
  isPosetMatrix_partialBlockMatrix A i B U (blockBL A i) V hU01 (blockBL_apply_eq_zero_or_one A i)
    hV01 hU_TL hB_U (fun _ _ _ ↦ blockBL_trans_blockTL A i) hV_U
    (fun _ _ _ ↦ blockBR_trans_blockBL A i) hV_B hBR_V

end BlockApply

theorem partialBlockMatrix_eq_of_not_mid_col {n m : ℕ} (A : PosetMatrix n) (i : Fin n)
    (B : PosetMatrix m) (U : Matrix (Fin m) (Fin i.1) ℕ)
    (W : Matrix (Fin (n - 1 - i.1)) (Fin i.1) ℕ)
    (V₁ V₂ : Matrix (Fin (n - 1 - i.1)) (Fin m) ℕ) {r c : Fin (n + m - 1)}
    (hc : ¬ (i.1 ≤ c.1 ∧ c.1 < i.1 + m)) :
    partialBlockMatrix A i B U W V₁ r c = partialBlockMatrix A i B U W V₂ r c := by
  by_cases hr₁ : r.1 < i.1
  · simp [partialBlockMatrix, hr₁]
  · by_cases hr₂ : r.1 < i.1 + m
    · simp [partialBlockMatrix, hr₁, hr₂]
    · by_cases hc₁ : c.1 < i.1
      · simp [partialBlockMatrix, hr₁, hr₂, hc₁]
      · have hc₂ : ¬ c.1 < i.1 + m := by omega
        simp [partialBlockMatrix, hr₁, hr₂, hc₁, hc₂]

theorem partialBlockMatrix_eq_of_not_mid_row {n m : ℕ} (A : PosetMatrix n) (i : Fin n)
    (B : PosetMatrix m) (U₁ U₂ : Matrix (Fin m) (Fin i.1) ℕ)
    (W : Matrix (Fin (n - 1 - i.1)) (Fin i.1) ℕ)
    (V : Matrix (Fin (n - 1 - i.1)) (Fin m) ℕ) {r c : Fin (n + m - 1)}
    (hr : ¬ (i.1 ≤ r.1 ∧ r.1 < i.1 + m)) :
    partialBlockMatrix A i B U₁ W V r c = partialBlockMatrix A i B U₂ W V r c := by
  by_cases hr₁ : r.1 < i.1
  · simp [partialBlockMatrix, hr₁]
  · have hr₂ : ¬ r.1 < i.1 + m := by omega
    simp [partialBlockMatrix, hr₁, hr₂]

/-! ### 2. The Seven Constant-Block Insertion Operations -/

/-- Constant `(0, 1)`-block matrix: `onesMat s t` when `b = true`, and `0` when `b = false`. -/
@[expose] def constBlock (b : Bool) (s t : ℕ) : Matrix (Fin s) (Fin t) ℕ :=
  if b then onesMat s t else 0

@[simp] theorem constBlock_true (s t : ℕ) : constBlock true s t = onesMat s t := rfl
@[simp] theorem constBlock_false (s t : ℕ) : constBlock false s t = 0 := rfl
theorem constBlock_apply (b : Bool) (s t : ℕ) (r : Fin s) (c : Fin t) :
    constBlock b s t r c = if b then 1 else 0 := by cases b <;> rfl
theorem constBlock_apply_eq_zero_or_one (b : Bool) (s t : ℕ) (r : Fin s) (c : Fin t) :
    constBlock b s t r c = 0 ∨ constBlock b s t r c = 1 := by
  cases b <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Every triple `(u, w, v)` of constant `(0, 1)`-blocks avoiding `(true, false, true)` produces a
poset matrix upon substituting `B` at index `i` of `A`. -/
theorem isPosetMatrix_partialBlockMatrix_constBlock {n m : ℕ} (u w v : Bool)
    (h : ¬ (u = true ∧ w = false ∧ v = true)) (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m) :
    IsPosetMatrix (partialBlockMatrix A i B (constBlock u m i.1)
      (constBlock w (n - 1 - i.1) i.1) (constBlock v (n - 1 - i.1) m)) := by
  refine isPosetMatrix_partialBlockMatrix A i B _ _ _
    (constBlock_apply_eq_zero_or_one u _ _) (constBlock_apply_eq_zero_or_one w _ _)
    (constBlock_apply_eq_zero_or_one v _ _)
    (fun _ _ _ h1 _ ↦ by cases u <;> simp at h1 ⊢) (fun _ _ _ _ h2 ↦ by cases u <;> simp at h2 ⊢)
    (fun _ _ _ h1 _ ↦ by cases w <;> simp at h1 ⊢)
    (fun _ _ _ hV hU ↦ by cases u <;> cases w <;> cases v <;> simp at h hV hU ⊢)
    (fun _ _ _ _ h2 ↦ by cases w <;> simp at h2 ⊢) (fun _ _ _ h1 _ ↦ by cases v <;> simp at h1 ⊢)
    (fun _ _ _ _ h2 ↦ by cases v <;> simp at h2 ⊢)

/-- Constant-block partial insertion `A ∘^{uwv}_i B : PosetMatrix (n + m - 1)` for any Boolean
triple `(u, w, v) ≠ (true, false, true)`. -/
@[expose] def posetIns (u w v : Bool) (h : ¬ (u = true ∧ w = false ∧ v = true)) {n m : ℕ}
    (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m) : PosetMatrix (n + m - 1) where
  toMatrix := partialBlockMatrix A i B (constBlock u m i.1)
    (constBlock w (n - 1 - i.1) i.1) (constBlock v (n - 1 - i.1) m)
  isPosetMatrix := by exact isPosetMatrix_partialBlockMatrix_constBlock u w v h A i B

@[simp] theorem posetIns_toMatrix (u w v : Bool) (h : ¬ (u = true ∧ w = false ∧ v = true))
    {n m : ℕ} (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m) :
    (posetIns u w v h A i B).toMatrix = partialBlockMatrix A i B (constBlock u m i.1)
      (constBlock w (n - 1 - i.1) i.1) (constBlock v (n - 1 - i.1) m) := rfl

/-- Insertion `A ∘^{111}_i B` (`(U, W, V) = (\mathbb{J}, \mathbb{J}, \mathbb{J})`). -/
@[expose] def posetIns111 {n m : ℕ} (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m) :
    PosetMatrix (n + m - 1) := posetIns true true true (by decide) A i B
/-- Insertion `A ∘^{010}_i B` (`(U, W, V) = (\mathbb{O}, \mathbb{J}, \mathbb{O})`). -/
@[expose] def posetIns010 {n m : ℕ} (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m) :
    PosetMatrix (n + m - 1) := posetIns false true false (by decide) A i B
/-- Insertion `A ∘^{110}_i B` (`(U, W, V) = (\mathbb{J}, \mathbb{J}, \mathbb{O})`). -/
@[expose] def posetIns110 {n m : ℕ} (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m) :
    PosetMatrix (n + m - 1) := posetIns true true false (by decide) A i B
/-- Insertion `A ∘^{011}_i B` (`(U, W, V) = (\mathbb{O}, \mathbb{J}, \mathbb{J})`). -/
@[expose] def posetIns011 {n m : ℕ} (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m) :
    PosetMatrix (n + m - 1) := posetIns false true true (by decide) A i B
/-- Insertion `A ∘^{000}_i B` (`(U, W, V) = (\mathbb{O}, \mathbb{O}, \mathbb{O})`). -/
@[expose] def posetIns000 {n m : ℕ} (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m) :
    PosetMatrix (n + m - 1) := posetIns false false false (by decide) A i B
/-- Insertion `A ∘^{001}_i B` (`(U, W, V) = (\mathbb{O}, \mathbb{O}, \mathbb{J})`). -/
@[expose] def posetIns001 {n m : ℕ} (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m) :
    PosetMatrix (n + m - 1) := posetIns false false true (by decide) A i B
/-- Insertion `A ∘^{100}_i B` (`(U, W, V) = (\mathbb{J}, \mathbb{O}, \mathbb{O})`). -/
@[expose] def posetIns100 {n m : ℕ} (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m) :
    PosetMatrix (n + m - 1) := posetIns true false false (by decide) A i B

section PosetInsAPI
variable {n m : ℕ} (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m)

theorem posetIns111_toMatrix : (posetIns111 A i B).toMatrix = partialBlockMatrix A i B
    (onesMat m i.1) (onesMat (n - 1 - i.1) i.1) (onesMat (n - 1 - i.1) m) := rfl
theorem posetIns010_toMatrix : (posetIns010 A i B).toMatrix =
    partialBlockMatrix A i B 0 (onesMat (n - 1 - i.1) i.1) 0 := rfl
theorem posetIns110_toMatrix : (posetIns110 A i B).toMatrix =
    partialBlockMatrix A i B (onesMat m i.1) (onesMat (n - 1 - i.1) i.1) 0 := rfl
theorem posetIns011_toMatrix : (posetIns011 A i B).toMatrix =
    partialBlockMatrix A i B 0 (onesMat (n - 1 - i.1) i.1) (onesMat (n - 1 - i.1) m) := rfl
theorem posetIns000_toMatrix : (posetIns000 A i B).toMatrix = partialBlockMatrix A i B 0 0 0 := rfl
theorem posetIns001_toMatrix : (posetIns001 A i B).toMatrix =
    partialBlockMatrix A i B 0 0 (onesMat (n - 1 - i.1) m) := rfl
theorem posetIns100_toMatrix : (posetIns100 A i B).toMatrix =
    partialBlockMatrix A i B (onesMat m i.1) 0 0 := rfl

theorem partialCompMatrix_eq_posetIns111 (hW : blockBL A i = onesMat (n - 1 - i.1) i.1) :
    partialCompMatrix A i B (onesMat m i.1) (onesMat (n - 1 - i.1) m) =
      (posetIns111 A i B).toMatrix := by simp [partialCompMatrix, posetIns111_toMatrix, hW]
theorem isPosetMatrix_partialCompMatrix_ones_ones_of_blockBL_eq_ones
    (hW : blockBL A i = onesMat (n - 1 - i.1) i.1) :
    IsPosetMatrix (partialCompMatrix A i B (onesMat m i.1) (onesMat (n - 1 - i.1) m)) :=
  partialCompMatrix_eq_posetIns111 A i B hW ▸ (posetIns111 A i B).isPosetMatrix
theorem partialCompMatrix_eq_posetIns010 (hW : blockBL A i = onesMat (n - 1 - i.1) i.1) :
    partialCompMatrix A i B 0 0 = (posetIns010 A i B).toMatrix := by
  simp [partialCompMatrix, posetIns010_toMatrix, hW]
theorem isPosetMatrix_partialCompMatrix_zero_zero_of_blockBL_eq_ones
    (hW : blockBL A i = onesMat (n - 1 - i.1) i.1) : IsPosetMatrix (partialCompMatrix A i B 0 0) :=
  partialCompMatrix_eq_posetIns010 A i B hW ▸ (posetIns010 A i B).isPosetMatrix
theorem partialCompMatrix_eq_posetIns110 (hW : blockBL A i = onesMat (n - 1 - i.1) i.1) :
    partialCompMatrix A i B (onesMat m i.1) 0 = (posetIns110 A i B).toMatrix := by
  simp [partialCompMatrix, posetIns110_toMatrix, hW]
theorem isPosetMatrix_partialCompMatrix_ones_zero_of_blockBL_eq_ones
    (hW : blockBL A i = onesMat (n - 1 - i.1) i.1) :
    IsPosetMatrix (partialCompMatrix A i B (onesMat m i.1) 0) :=
  partialCompMatrix_eq_posetIns110 A i B hW ▸ (posetIns110 A i B).isPosetMatrix
theorem partialCompMatrix_eq_posetIns011 (hW : blockBL A i = onesMat (n - 1 - i.1) i.1) :
    partialCompMatrix A i B 0 (onesMat (n - 1 - i.1) m) = (posetIns011 A i B).toMatrix := by
  simp [partialCompMatrix, posetIns011_toMatrix, hW]
theorem isPosetMatrix_partialCompMatrix_zero_ones_of_blockBL_eq_ones
    (hW : blockBL A i = onesMat (n - 1 - i.1) i.1) :
    IsPosetMatrix (partialCompMatrix A i B 0 (onesMat (n - 1 - i.1) m)) :=
  partialCompMatrix_eq_posetIns011 A i B hW ▸ (posetIns011 A i B).isPosetMatrix
theorem partialCompMatrix_eq_posetIns000 (hW : blockBL A i = 0) :
    partialCompMatrix A i B 0 0 = (posetIns000 A i B).toMatrix := by
  simp [partialCompMatrix, posetIns000_toMatrix, hW]
theorem isPosetMatrix_partialCompMatrix_zero_zero_of_blockBL_eq_zero (hW : blockBL A i = 0) :
    IsPosetMatrix (partialCompMatrix A i B 0 0) :=
  partialCompMatrix_eq_posetIns000 A i B hW ▸ (posetIns000 A i B).isPosetMatrix
theorem partialCompMatrix_eq_posetIns001 (hW : blockBL A i = 0) :
    partialCompMatrix A i B 0 (onesMat (n - 1 - i.1) m) = (posetIns001 A i B).toMatrix := by
  simp [partialCompMatrix, posetIns001_toMatrix, hW]
theorem isPosetMatrix_partialCompMatrix_zero_ones_of_blockBL_eq_zero (hW : blockBL A i = 0) :
    IsPosetMatrix (partialCompMatrix A i B 0 (onesMat (n - 1 - i.1) m)) :=
  partialCompMatrix_eq_posetIns001 A i B hW ▸ (posetIns001 A i B).isPosetMatrix
theorem partialCompMatrix_eq_posetIns100 (hW : blockBL A i = 0) :
    partialCompMatrix A i B (onesMat m i.1) 0 = (posetIns100 A i B).toMatrix := by
  simp [partialCompMatrix, posetIns100_toMatrix, hW]
theorem isPosetMatrix_partialCompMatrix_ones_zero_of_blockBL_eq_zero (hW : blockBL A i = 0) :
    IsPosetMatrix (partialCompMatrix A i B (onesMat m i.1) 0) :=
  partialCompMatrix_eq_posetIns100 A i B hW ▸ (posetIns100 A i B).isPosetMatrix

/-- Sharpness of the seven constant-block cases: when all three off-diagonal blocks `U`, `W`, `V`
are nonempty (`0 < i.1`, `i.1 + 1 < n`, `1 ≤ m`), the eighth constant assignment
`(U, W, V) = (\mathbb{J}, \mathbb{O}, \mathbb{J})` violates entrywise transitivity. -/
theorem not_isPosetMatrix_partialBlockMatrix_ones_zero_ones
    (hi₀ : 0 < i.1) (hi₁ : i.1 + 1 < n) (hm : 1 ≤ m) :
    ¬ IsPosetMatrix (partialBlockMatrix A i B (onesMat m i.1) 0 (onesMat (n - 1 - i.1) m)) := by
  intro hM
  let x : Fin (n + m - 1) := ⟨i.1 + m, by omega⟩
  let y : Fin (n + m - 1) := ⟨i.1, by omega⟩
  let z : Fin (n + m - 1) := ⟨0, by omega⟩
  have hxy : partialBlockMatrix A i B (onesMat m i.1) 0 (onesMat (n - 1 - i.1) m) x y = 1 := by
    rw [partialBlockMatrix_apply_gt_mid A i B _ _ _ (by dsimp [x]; omega)
      (by dsimp [y]; omega) (by dsimp [y]; omega)]; rfl
  have hyz : partialBlockMatrix A i B (onesMat m i.1) 0 (onesMat (n - 1 - i.1) m) y z = 1 := by
    rw [partialBlockMatrix_apply_mid_lt A i B _ _ _ (by dsimp [y]; omega)
      (by dsimp [y]; omega) (by dsimp [z]; omega)]; rfl
  have hxz : partialBlockMatrix A i B (onesMat m i.1) 0 (onesMat (n - 1 - i.1) m) x z = 0 := by
    rw [partialBlockMatrix_apply_gt_lt A i B _ _ _ (by dsimp [x]; omega) (by dsimp [z]; omega)]; rfl
  have := hM.trans hxy hyz; omega

end PosetInsAPI

/-! ### 3. First Set Operad: Modular / Box Partial Composition (`\square_i`) -/

/-- Order-preserving projection `Fin (n + m - 1) → Fin n` sending `< i` to itself, the substituted
interval `[i, i + m)` to `i`, and `≥ i + m` to the shifted suffix `i + 1 + (x - (i + m))`. -/
@[expose] def boxProj {n : ℕ} (i : Fin n) (m : ℕ) (x : Fin (n + m - 1)) : Fin n :=
  if hx₁ : x.1 < i.1 then ⟨x.1, Nat.lt_trans hx₁ i.2⟩
  else if hx₂ : x.1 < i.1 + m then i
  else ⟨i.1 + 1 + (x.1 - (i.1 + m)), by omega⟩

theorem boxProj_val_lt {n : ℕ} (i : Fin n) (m : ℕ) {x : Fin (n + m - 1)} (hx : x.1 < i.1) :
    (boxProj i m x).1 = x.1 := by simp [boxProj, hx]

theorem boxProj_eq_self_of_mid {n : ℕ} (i : Fin n) (m : ℕ) {x : Fin (n + m - 1)}
    (hx₁ : i.1 ≤ x.1) (hx₂ : x.1 < i.1 + m) : boxProj i m x = i := by
  simp [boxProj, not_lt_of_ge hx₁, hx₂]

theorem boxProj_val_gt {n : ℕ} (i : Fin n) (m : ℕ) {x : Fin (n + m - 1)} (hx : i.1 + m ≤ x.1) :
    (boxProj i m x).1 = i.1 + 1 + (x.1 - (i.1 + m)) := by
  have hx₁' : ¬ x.1 < i.1 := by omega
  simp [boxProj, hx₁', not_lt_of_ge hx]

theorem boxProj_val_eq_if {n : ℕ} (i : Fin n) (m : ℕ) (x : Fin (n + m - 1)) :
    (boxProj i m x).1 = if x.1 < i.1 then x.1
      else if x.1 < i.1 + m then i.1 else i.1 + 1 + (x.1 - (i.1 + m)) := by
  split_ifs with h1 h2
  · exact boxProj_val_lt i m h1
  · rw [boxProj_eq_self_of_mid i m (le_of_not_gt h1) h2]
  · exact boxProj_val_gt i m (le_of_not_gt h2)

/-- Entry congruence helper for `PosetMatrix n` via `Fin.val` equalities. -/
theorem PosetMatrix.apply_congr {n : ℕ} (M : PosetMatrix n) {r₁ r₂ c₁ c₂ : Fin n}
    (hr : r₁.1 = r₂.1) (hc : c₁.1 = c₂.1) : M r₁ c₁ = M r₂ c₂ := by
  cases Fin.ext hr; cases Fin.ext hc; rfl

/-- Heterogeneous equality helper for parallel associativity of partial compositions. -/
theorem PosetMatrix.heq_comm_of_forall_apply {n m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {M : PosetMatrix ((n + m - 1) + k - 1)} {N : PosetMatrix ((n + k - 1) + m - 1)}
    (h : ∀ (r c : ℕ) (hr : r < (n + m - 1) + k - 1) (hc : c < (n + m - 1) + k - 1)
      (hr' : r < (n + k - 1) + m - 1) (hc' : c < (n + k - 1) + m - 1),
      M ⟨r, hr⟩ ⟨c, hc⟩ = N ⟨r, hr'⟩ ⟨c, hc'⟩) : M ≍ N :=
  PosetMatrix.heq_of_forall_apply (by omega : (n + m - 1) + k - 1 = (n + k - 1) + m - 1)
    fun r c hr hc ↦ h r c hr hc (by omega) (by omega)

theorem isPosetMatrix_posetBox {n m : ℕ} (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m) :
    IsPosetMatrix (partialCompMatrix A i B (repRowLeft m A i) (repColBelow m A i)) :=
  isPosetMatrix_partialCompMatrix A i B (repRowLeft m A i) (repColBelow m A i)
    (fun _ _ ↦ A.apply_eq_zero_or_one _ _) (fun _ _ ↦ A.apply_eq_zero_or_one _ _)
    (fun _ _ _ h1 h2 ↦ rowLeft_trans_blockTL A i h1 h2) (fun _ _ _ _ h2 ↦ h2)
    (fun _ _ _ h1 h2 ↦ blockBL_eq_one_of_colBelow_of_rowLeft A i h1 h2) (fun _ _ _ h1 _ ↦ h1)
    (fun _ _ _ h1 h2 ↦ blockBR_trans_colBelow A i h1 h2)

/-- Modular / box partial composition `A □_i B : PosetMatrix (n + m - 1)` with `U_i = repRowLeft`
and `V_i = repColBelow`. -/
@[expose] def posetBox {n m : ℕ} (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m) :
    PosetMatrix (n + m - 1) where
  toMatrix := partialCompMatrix A i B (repRowLeft m A i) (repColBelow m A i)
  isPosetMatrix := by exact isPosetMatrix_posetBox A i B

@[simp] theorem posetBox_toMatrix {n m : ℕ} (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m) :
    (posetBox A i B).toMatrix = partialCompMatrix A i B (repRowLeft m A i) (repColBelow m A i) :=
  rfl

/-- Inside `[i, i + m) × [i, i + m)`, `posetBox A i B` evaluates `B`. -/
theorem posetBox_apply_mid {n m : ℕ} (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m)
    {r c : Fin (n + m - 1)} (hr₁ : i.1 ≤ r.1) (hr₂ : r.1 < i.1 + m)
    (hc₁ : i.1 ≤ c.1) (hc₂ : c.1 < i.1 + m) :
    posetBox A i B r c = B ⟨r.1 - i.1, by omega⟩ ⟨c.1 - i.1, by omega⟩ :=
  partialBlockMatrix_apply_mid_mid A i B (repRowLeft m A i) (blockBL A i) (repColBelow m A i)
    hr₁ hr₂ hc₁ hc₂

/-- Outside `[i, i + m) × [i, i + m)`, `posetBox A i B` pulls `A` back along `boxProj i m`. -/
theorem posetBox_apply_of_not_mid {n m : ℕ} (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m)
    {r c : Fin (n + m - 1)} (h : ¬ (i.1 ≤ r.1 ∧ r.1 < i.1 + m ∧ i.1 ≤ c.1 ∧ c.1 < i.1 + m)) :
    posetBox A i B r c = A (boxProj i m r) (boxProj i m c) := by
  change partialBlockMatrix A i B (repRowLeft m A i) (blockBL A i) (repColBelow m A i) r c = _
  by_cases hr₁ : r.1 < i.1
  · by_cases hc₁ : c.1 < i.1
    · rw [partialBlockMatrix_apply_lt_lt A i B _ _ _ hr₁ hc₁]; simp [boxProj, hr₁, hc₁]
    · rw [partialBlockMatrix_apply_lt_ge A i B _ _ _ hr₁ (le_of_not_gt hc₁)]
      symm; exact A.apply_eq_zero_of_lt
        (by rw [Fin.lt_def]; simp only [boxProj_val_eq_if]; split_ifs <;> omega)
  · by_cases hr₂ : r.1 < i.1 + m
    · by_cases hc₁ : c.1 < i.1
      · rw [partialBlockMatrix_apply_mid_lt A i B _ _ _ (le_of_not_gt hr₁) hr₂ hc₁,
          boxProj_eq_self_of_mid i m (le_of_not_gt hr₁) hr₂]; simp [boxProj, hc₁]
      · rw [partialBlockMatrix_apply_mid_gt A i B _ _ _ (le_of_not_gt hr₁) hr₂ (by omega)]
        symm; exact A.apply_eq_zero_of_lt
          (by rw [Fin.lt_def]; simp only [boxProj_val_eq_if]; split_ifs <;> omega)
    · by_cases hc₁ : c.1 < i.1
      · rw [partialBlockMatrix_apply_gt_lt A i B _ _ _ (le_of_not_gt hr₂) hc₁]
        simp [boxProj, hr₁, hr₂, hc₁]
      · by_cases hc₂ : c.1 < i.1 + m
        · rw [partialBlockMatrix_apply_gt_mid A i B _ _ _ (le_of_not_gt hr₂)
            (le_of_not_gt hc₁) hc₂, boxProj_eq_self_of_mid i m (le_of_not_gt hc₁) hc₂]
          simp [boxProj, hr₁, hr₂]
        · rw [partialBlockMatrix_apply_gt_gt A i B _ _ _ (le_of_not_gt hr₂) (le_of_not_gt hc₂)]
          simp [boxProj, hr₁, hr₂, hc₁, hc₂]

/-- Uniform `dite` entry formula for `posetBox A i B` via `boxProj`. -/
theorem posetBox_apply_dite {n m : ℕ} (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m)
    (r c : Fin (n + m - 1)) :
    posetBox A i B r c =
      if h : i.1 ≤ r.1 ∧ r.1 < i.1 + m ∧ i.1 ≤ c.1 ∧ c.1 < i.1 + m then
        B ⟨r.1 - i.1, by omega⟩ ⟨c.1 - i.1, by omega⟩
      else A (boxProj i m r) (boxProj i m c) := by
  by_cases h : i.1 ≤ r.1 ∧ r.1 < i.1 + m ∧ i.1 ≤ c.1 ∧ c.1 < i.1 + m
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    exact posetBox_apply_mid A i B h.1 h.2.1 h.2.2.1 h.2.2.2
  · rw [dite_eq_right_of_eq_false (eq_false h)]; exact posetBox_apply_of_not_mid A i B h

/-- Sequential associativity of `posetBox`: `(A □_i B) □_{i+j-1} C = A □_i (B □_j C)`. -/
theorem posetBox_assoc {n m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (i : Fin n) (j : Fin m)
    (A : PosetMatrix n) (B : PosetMatrix m) (C : PosetMatrix k) :
    posetBox (posetBox A i B) ⟨i.1 + j.1, by omega⟩ C ≍ posetBox A i (posetBox B j C) := by
  have hn : (n + m - 1) + k - 1 = n + (m + k - 1) - 1 := by omega
  refine PosetMatrix.heq_of_forall_apply hn fun r c hr hc ↦ ?_
  have hr' : r < n + (m + k - 1) - 1 := hn ▸ hr
  have hc' : c < n + (m + k - 1) - 1 := hn ▸ hc
  change posetBox (posetBox A i B) ⟨i.1 + j.1, by omega⟩ C ⟨r, hr⟩ ⟨c, hc⟩ =
    posetBox A i (posetBox B j C) ⟨r, hr'⟩ ⟨c, hc'⟩
  by_cases hC : i.1 + j.1 ≤ r ∧ r < i.1 + j.1 + k ∧ i.1 + j.1 ≤ c ∧ c < i.1 + j.1 + k
  · rw [posetBox_apply_mid _ _ C hC.1 hC.2.1 hC.2.2.1 hC.2.2.2,
      posetBox_apply_mid A i _ (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega) (by dsimp; omega),
      posetBox_apply_mid B j C (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega) (by dsimp; omega)]
    exact C.apply_congr (by dsimp; omega) (by dsimp; omega)
  · rw [posetBox_apply_of_not_mid _ _ C hC]
    by_cases hR : i.1 ≤ r ∧ r < i.1 + (m + k - 1) ∧ i.1 ≤ c ∧ c < i.1 + (m + k - 1)
    · rw [posetBox_apply_mid A i B
          (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)
          (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)
          (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)
          (by simp only [boxProj_val_eq_if]; split_ifs <;> omega),
        posetBox_apply_mid A i _ hR.1 hR.2.1 hR.2.2.1 hR.2.2.2,
        posetBox_apply_of_not_mid B j C (by dsimp; omega)]
      exact B.apply_congr
        (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)
        (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)
    · rw [posetBox_apply_of_not_mid A i B
          (by simp only [boxProj_val_eq_if]; split_ifs <;> omega),
        posetBox_apply_of_not_mid A i _ hR]
      exact A.apply_congr
        (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)
        (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)

/-- Parallel associativity of `posetBox`: `(A □_i B) □_{j+m-1} C = (A □_j C) □_i B` for `i < j`. -/
theorem posetBox_comm {n m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {i j : Fin n} (hij : i < j)
    (A : PosetMatrix n) (B : PosetMatrix m) (C : PosetMatrix k) :
    posetBox (posetBox A i B) ⟨j.1 + m - 1, by omega⟩ C ≍
      posetBox (posetBox A j C) ⟨i.1, by omega⟩ B := by
  have hij' : i.1 < j.1 := hij
  refine PosetMatrix.heq_comm_of_forall_apply hm hk fun r c hr hc hr' hc' ↦ ?_
  by_cases hC : j.1 + m - 1 ≤ r ∧ r < j.1 + m - 1 + k ∧ j.1 + m - 1 ≤ c ∧ c < j.1 + m - 1 + k
  · rw [posetBox_apply_mid _ _ C hC.1 hC.2.1 hC.2.2.1 hC.2.2.2,
      posetBox_apply_of_not_mid _ _ B (by dsimp; omega),
      posetBox_apply_mid A j C
        (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)
        (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)
        (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)
        (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)]
    exact C.apply_congr
      (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)
      (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)
  · rw [posetBox_apply_of_not_mid _ _ C hC]
    by_cases hB : i.1 ≤ r ∧ r < i.1 + m ∧ i.1 ≤ c ∧ c < i.1 + m
    · rw [posetBox_apply_mid A i B
          (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)
          (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)
          (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)
          (by simp only [boxProj_val_eq_if]; split_ifs <;> omega),
        posetBox_apply_mid _ _ B hB.1 hB.2.1 hB.2.2.1 hB.2.2.2]
      exact B.apply_congr
        (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)
        (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)
    · rw [posetBox_apply_of_not_mid A i B
          (by simp only [boxProj_val_eq_if]; split_ifs <;> omega),
        posetBox_apply_of_not_mid _ _ B hB,
        posetBox_apply_of_not_mid A j C
          (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)]
      exact A.apply_congr
        (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)
        (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)

/-- Left unitality of `posetBox`: `[1] □_1 A ≍ A` for `1 ≤ n`. -/
theorem idOne_posetBox {n : ℕ} (hn : 1 ≤ n) (A : PosetMatrix n) :
    posetBox PosetMatrix.idOne ⟨0, Nat.one_pos⟩ A ≍ A := by
  have h1 : 1 + n - 1 = n := by omega
  refine PosetMatrix.heq_of_forall_apply h1 fun r c hr hc ↦ ?_
  have hr' : r < n := h1 ▸ hr
  have hc' : c < n := h1 ▸ hc
  change posetBox PosetMatrix.idOne ⟨0, Nat.one_pos⟩ A ⟨r, hr⟩ ⟨c, hc⟩ = A ⟨r, hr'⟩ ⟨c, hc'⟩
  rw [posetBox_apply_mid PosetMatrix.idOne _ A (by dsimp; omega) (by dsimp; omega)
    (by dsimp; omega) (by dsimp; omega)]
  exact A.apply_congr rfl rfl

/-- Right unitality of `posetBox`: `A □_i [1] = A`. -/
@[simp] theorem posetBox_idOne {n : ℕ} (i : Fin n) (A : PosetMatrix n) :
    posetBox A i PosetMatrix.idOne = A := by
  ext r c
  by_cases h : i.1 ≤ r.1 ∧ r.1 < i.1 + 1 ∧ i.1 ≤ c.1 ∧ c.1 < i.1 + 1
  · rw [posetBox_apply_mid A i PosetMatrix.idOne h.1 h.2.1 h.2.2.1 h.2.2.2, PosetMatrix.idOne_apply]
    rw [Fin.ext (by omega : r.1 = i.1), Fin.ext (by omega : c.1 = i.1), A.apply_diag]
  · rw [posetBox_apply_of_not_mid A i PosetMatrix.idOne h]
    exact A.apply_congr
      (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)
      (by simp only [boxProj_val_eq_if]; split_ifs <;> omega)

/-- The modular / box nonsymmetric set operad on poset matrices (`\square_i`). -/
@[expose] def posetBoxOperad : SetOperad where
  Op := PosetMatrix
  unit := PosetMatrix.idOne
  partialComp _hm i A B := posetBox A i B
  partialComp_assoc hm hk i j A B C := posetBox_assoc hm hk i j A B C
  partialComp_comm hm hk _ _ hij A B C := posetBox_comm hm hk hij A B C
  unit_partialComp hn A := idOne_posetBox hn A
  partialComp_unit i A := posetBox_idOne i A

/-! ### 4. Constant-Slice Specializations of `posetBox` and Boundary Discrepancy -/

section Cor23
variable {n m : ℕ} (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m)

theorem repRowLeft_eq_onesMat_of_rowLeft_eq_onesMat (m : ℕ) (hu : rowLeft A i = onesMat 1 i.1) :
    repRowLeft m A i = onesMat m i.1 := by
  ext r c; rw [repRowLeft_apply_eq_rowLeft, hu, onesMat_apply, onesMat_apply]
theorem repRowLeft_eq_zero_of_rowLeft_eq_zero (m : ℕ) (hu : rowLeft A i = 0) :
    repRowLeft m A i = 0 := by
  ext r c; rw [repRowLeft_apply_eq_rowLeft, hu, Matrix.zero_apply, Matrix.zero_apply]
theorem repColBelow_eq_onesMat_of_colBelow_eq_onesMat (m : ℕ)
    (hv : colBelow A i = onesMat (n - 1 - i.1) 1) :
    repColBelow m A i = onesMat (n - 1 - i.1) m := by
  ext r c; rw [repColBelow_apply_eq_colBelow, hv, onesMat_apply, onesMat_apply]
theorem repColBelow_eq_zero_of_colBelow_eq_zero (m : ℕ) (hv : colBelow A i = 0) :
    repColBelow m A i = 0 := by
  ext r c; rw [repColBelow_apply_eq_colBelow, hv, Matrix.zero_apply, Matrix.zero_apply]

/-- When `(A_{21}, A_{(i)}, A^{(i)}) = (\mathbb{J}, \mathbb{J}, \mathbb{J})`,
`A □_i B = A ∘^{111}_i B`. -/
theorem posetBox_eq_posetIns111 (hW : blockBL A i = onesMat (n - 1 - i.1) i.1)
    (hu : rowLeft A i = onesMat 1 i.1) (hv : colBelow A i = onesMat (n - 1 - i.1) 1) :
    posetBox A i B = posetIns111 A i B := by
  apply PosetMatrix.toMatrix_injective; rw [posetBox_toMatrix,
    repRowLeft_eq_onesMat_of_rowLeft_eq_onesMat A i m hu,
    repColBelow_eq_onesMat_of_colBelow_eq_onesMat A i m hv]
  exact partialCompMatrix_eq_posetIns111 A i B hW

/-- When `(A_{21}, A_{(i)}, A^{(i)}) = (\mathbb{J}, \mathbb{O}, \mathbb{O})`,
`A □_i B = A ∘^{010}_i B`. -/
theorem posetBox_eq_posetIns010 (hW : blockBL A i = onesMat (n - 1 - i.1) i.1)
    (hu : rowLeft A i = 0) (hv : colBelow A i = 0) :
    posetBox A i B = posetIns010 A i B := by
  apply PosetMatrix.toMatrix_injective
  rw [posetBox_toMatrix, repRowLeft_eq_zero_of_rowLeft_eq_zero A i m hu,
    repColBelow_eq_zero_of_colBelow_eq_zero A i m hv]
  exact partialCompMatrix_eq_posetIns010 A i B hW

/-- When `(A_{21}, A_{(i)}, A^{(i)}) = (\mathbb{J}, \mathbb{J}, \mathbb{O})`,
`A □_i B = A ∘^{110}_i B`. -/
theorem posetBox_eq_posetIns110 (hW : blockBL A i = onesMat (n - 1 - i.1) i.1)
    (hu : rowLeft A i = onesMat 1 i.1) (hv : colBelow A i = 0) :
    posetBox A i B = posetIns110 A i B := by
  apply PosetMatrix.toMatrix_injective; rw [posetBox_toMatrix,
    repRowLeft_eq_onesMat_of_rowLeft_eq_onesMat A i m hu,
    repColBelow_eq_zero_of_colBelow_eq_zero A i m hv]
  exact partialCompMatrix_eq_posetIns110 A i B hW

/-- When `(A_{21}, A_{(i)}, A^{(i)}) = (\mathbb{J}, \mathbb{O}, \mathbb{J})`,
`A □_i B = A ∘^{011}_i B`. -/
theorem posetBox_eq_posetIns011 (hW : blockBL A i = onesMat (n - 1 - i.1) i.1)
    (hu : rowLeft A i = 0) (hv : colBelow A i = onesMat (n - 1 - i.1) 1) :
    posetBox A i B = posetIns011 A i B := by
  apply PosetMatrix.toMatrix_injective; rw [posetBox_toMatrix,
    repRowLeft_eq_zero_of_rowLeft_eq_zero A i m hu,
    repColBelow_eq_onesMat_of_colBelow_eq_onesMat A i m hv]
  exact partialCompMatrix_eq_posetIns011 A i B hW

/-- Repaired zero-slice specialization: when `(A_{21}, A_{(i)}, A^{(i)}) = (\mathbb{O}, \mathbb{O},
\mathbb{O})`, `A □_i B = A ∘^{000}_i B`. -/
theorem posetBox_eq_posetIns000 (hW : blockBL A i = 0)
    (hu : rowLeft A i = 0) (hv : colBelow A i = 0) :
    posetBox A i B = posetIns000 A i B := by
  apply PosetMatrix.toMatrix_injective
  rw [posetBox_toMatrix, repRowLeft_eq_zero_of_rowLeft_eq_zero A i m hu,
    repColBelow_eq_zero_of_colBelow_eq_zero A i m hv]
  exact partialCompMatrix_eq_posetIns000 A i B hW

/-- When `(A_{21}, A_{(i)}, A^{(i)}) = (\mathbb{O}, \mathbb{O}, \mathbb{J})`,
`A □_i B = A ∘^{001}_i B`. -/
theorem posetBox_eq_posetIns001 (hW : blockBL A i = 0)
    (hu : rowLeft A i = 0) (hv : colBelow A i = onesMat (n - 1 - i.1) 1) :
    posetBox A i B = posetIns001 A i B := by
  apply PosetMatrix.toMatrix_injective; rw [posetBox_toMatrix,
    repRowLeft_eq_zero_of_rowLeft_eq_zero A i m hu,
    repColBelow_eq_onesMat_of_colBelow_eq_onesMat A i m hv]
  exact partialCompMatrix_eq_posetIns001 A i B hW

/-- When `(A_{21}, A_{(i)}, A^{(i)}) = (\mathbb{O}, \mathbb{J}, \mathbb{O})`,
`A □_i B = A ∘^{100}_i B`. -/
theorem posetBox_eq_posetIns100 (hW : blockBL A i = 0)
    (hu : rowLeft A i = onesMat 1 i.1) (hv : colBelow A i = 0) :
    posetBox A i B = posetIns100 A i B := by
  apply PosetMatrix.toMatrix_injective; rw [posetBox_toMatrix,
    repRowLeft_eq_onesMat_of_rowLeft_eq_onesMat A i m hu,
    repColBelow_eq_zero_of_colBelow_eq_zero A i m hv]
  exact partialCompMatrix_eq_posetIns100 A i B hW

end Cor23

/-- Explicit counterexample to the unedited all-ones slice condition for `A ∘^{000}_i B`: for
`A = B = PosetMatrix.chain 2` and `i = 0` (1-indexed `i = 1`), `blockBL A i = 0`,
`rowLeft A i = onesMat 1 i.1`, and `colBelow A i = onesMat (2 - 1 - i.1) 1`, yet
`posetBox A i B ≠ posetIns000 A i B`. -/
theorem counterexample_cor23e :
    let A := PosetMatrix.chain 2
    let B := PosetMatrix.chain 2
    let i : Fin 2 := 0
    blockBL A i = 0 ∧ rowLeft A i = onesMat 1 i.1 ∧
      colBelow A i = onesMat (2 - 1 - i.1) 1 ∧ posetBox A i B ≠ posetIns000 A i B := by
  refine ⟨Matrix.ext fun _ c ↦ Fin.elim0 c, Matrix.ext fun _ c ↦ Fin.elim0 c,
    Matrix.ext fun r c ↦ ?_, fun h ↦ ?_⟩
  · fin_cases r; fin_cases c; rfl
  · have h20 := congr_arg (fun M : PosetMatrix 3 ↦ M 2 0) h
    revert h20; decide

end Papers.arxiv_2401_06814
end
