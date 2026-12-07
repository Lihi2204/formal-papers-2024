module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Noschese, Lothar Reichel,
   "Communication in Multiplex Transportation Networks", arXiv:2409.05575,
   https://arxiv.org/abs/2409.05575. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronSensitivity
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces
public import Mathlib.Basic.ENNReal.Basic
public import Papers.arxiv_2409_05575.Efficiency
public import Papers.arxiv_2409_05575.Multiplex
public import Papers.arxiv_2409_05575.Popularity
public import Papers.arxiv_2409_05575.Sensitivity

import PaperLib.NumericalAnalysis.LinearAlgebra.ExpTail
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Multiplex Erratum Counterexample, Efficiency Irreducibility, and Sensitivity Bridges

This module gathers the literal Section 3.2 scalar-recurrence counterexample, general
irreducibility theorems for multiplex efficiency matrices, structured Wilkinson optimality and
single-edge sensitivity bridges for both the efficiency and popularity approaches, and joint
non-vacuity witnesses for Silvia Noschese and Lothar Reichel, *Communication in Multiplex
Transportation Networks* (`arXiv:2409.05575`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_05575.paperDeltaCond`, `Papers.arxiv_2409_05575.paperRecStep`,
  `Papers.arxiv_2409_05575.paperScalarRecurrence`, `Papers.arxiv_2409_05575.erratumTensor`,
  `Papers.arxiv_2409_05575.erratumTensor_discrepancy`,
  `Papers.arxiv_2409_05575.paperScalarRecurrence_finOne_eq_pathLength`: formalization of the
  literal Section 3.2 scalar shortest-path recurrence, `L = 1` agreement with `pathLength`, and
  an explicit `N = 3`, `L = 2`, `γ = 1 / 10` symmetric irreducible counterexample showing
  `pathLength = 3 ≠ 12 = paperScalarRecurrence`.
* `Papers.arxiv_2409_05575.isIrreducible_efficiencyMatrix`,
  `Papers.arxiv_2409_05575.isIrreducible_fullEfficiencyMatrix`: irreducibility of `P^K_{-1}(γ)`
  (`1 ≤ K`) and `P_{-1}(γ)` when `2 ≤ N`, `0 ≤ A`, and `aggMatrix A` is irreducible.
* `Papers.arxiv_2409_05575.efficiency_structWilkinson_optimal`,
  `Papers.arxiv_2409_05575.fullEfficiency_structWilkinson_optimal`,
  `Papers.arxiv_2409_05575.efficiency_single_sensitivity_le_iff`: structured Wilkinson optimality
  and single-edge sensitivity equivalence for efficiency matrices on `(aggMatrix A).supportPattern`.
* `Papers.arxiv_2409_05575.popularity_structWilkinson_optimal`,
  `Papers.arxiv_2409_05575.popularity_relative_edge_hasDerivWithinAt`: structured Wilkinson
  optimality and relative intra-layer edge-weight sensitivity derivative on
  `(blockDiagMatrix A).supportPattern`.
* `Papers.arxiv_2409_05575.erratumTensor_efficiency_nondegenerate`,
  `Papers.arxiv_2409_05575.erratumTensor_popularity_nondegenerate`: joint intended-domain sanity
  witnesses across both approaches on `erratumTensor`.

## Source correspondence

* Section 2 (lines 327–340 of `main.tex`) & Section 3.4 (lines
  554–573): `isIrreducible_efficiencyMatrix`, `isIrreducible_fullEfficiencyMatrix`,
  `efficiency_structWilkinson_optimal`, `fullEfficiency_structWilkinson_optimal`,
  `efficiency_single_sensitivity_le_iff`.
* Section 2 (lines 336–340) & Section 4.2 (lines 702–722): `popularity_structWilkinson_optimal`,
  `popularity_relative_edge_hasDerivWithinAt`.
* Section 3.2 (lines 393–436): `paperDeltaCond`, `paperRecStep`, `paperScalarRecurrence`,
  `erratumTensor`, `erratumTensor_discrepancy`, `paperScalarRecurrence_finOne_eq_pathLength`.

## Formalization Notes

* Section 3.2 (lines 415–436 of `main.tex`): the scalar recurrence
  `p_{ij}^K = min_{h,ℓ} (p_{ih}^{K-1} + p_{hj}^{(ℓ)} + γ⁻¹ δ_h^{(ℓ)})` tracks only the terminal
  layers of shortest `(K - 1)`-paths from `v_i` to `v_h`. On `erratumTensor` (`N = 3`, `L = 2`,
  `γ = 1 / 10`, symmetric layers, irreducible `aggMatrix`), `erratumTensor_discrepancy` proves the
  true `2`-path length `0 → 1 → 2` is `3`, whereas the literal scalar recurrence produces `12`.
-/

public section

namespace Papers.arxiv_2409_05575

open scoped Matrix ENNReal

/-! ### 1. Section 3.2 literal scalar recurrence and verified counterexample -/

section ScalarRecurrenceErratum

/-- The switching indicator condition `δ_h^{(ℓ)} = 0` from the literal scalar shortest-path
recurrence. -/
def paperDeltaCond {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (prevP : Matrix (Fin N) (Fin N) ℝ≥0∞)
    (prevLastLayers : Fin N → Fin N → Fin L → Bool)
    (i h j : Fin N) (ℓ : Fin L) : Prop :=
  prevP i h = 0 ∨ prevP i h = ⊤ ∨ (∀ ℓ' : Fin L, edgeLength A ℓ' h j = 0) ∨
  (∀ ℓ' : Fin L, edgeLength A ℓ' h j = ⊤) ∨ prevLastLayers i h ℓ = true

/-- State step of the literal scalar shortest-path recurrence `(P^K, lastLayers^K)`. -/
noncomputable def paperRecStep {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) : ℕ → Matrix (Fin N) (Fin N) ℝ≥0∞ × (Fin N → Fin N → Fin L → Bool)
  | 0 => (Matrix.of fun i j ↦ if i = j then 0 else ⊤, fun _ _ _ ↦ false)
  | 1 =>
      let _ := Classical.propDecidable
      (Matrix.of fun i j ↦ pathLengthOne A i j,
        fun i j ℓ ↦ decide (i ≠ j ∧ edgeLength A ℓ i j = pathLengthOne A i j ∧
          pathLengthOne A i j < ⊤))
  | k + 2 =>
      let _ := Classical.propDecidable
      let prev := paperRecStep A γ (k + 1)
      let P := prev.1
      let lastL := prev.2
      let newP : Matrix (Fin N) (Fin N) ℝ≥0∞ := Matrix.of fun i j ↦
        if i = j then 0
        else if hL : 0 < L then
          Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ fun h : Fin N ↦
            Finset.univ.inf' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ fun ℓ : Fin L ↦
              P i h + edgeLength A ℓ h j +
                (if paperDeltaCond A P lastL i h j ℓ then 0 else switchCost γ)
        else ⊤
      let newLast : Fin N → Fin N → Fin L → Bool := fun i j ℓ ↦
        decide (i ≠ j ∧ newP i j < ⊤ ∧
          ((∃ h : Fin N, h ≠ j ∧
            P i h + edgeLength A ℓ h j +
              (if paperDeltaCond A P lastL i h j ℓ then 0 else switchCost γ) = newP i j) ∨
           (newP i j = P i j ∧ lastL i j ℓ = true)))
      (newP, newLast)

/-- The literal scalar recurrence `P^K` tracking only the last edge layers of shortest
`(K - 1)`-paths. -/
noncomputable def paperScalarRecurrence {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (γ : ℝ) (K : ℕ) (i j : Fin N) : ℝ≥0∞ := (paperRecStep A γ K).1 i j

/-- Symmetric `3`-vertex, `2`-layer adjacency tensor witnessing the non-optimality of the literal
scalar shortest-path recurrence. -/
noncomputable def erratumTensor : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ
  | ⟨0, _⟩ => Matrix.of ![![(0 : ℝ), 1, 0], ![1, 0, 0], ![0, 0, 0]]
  | ⟨1, _⟩ => Matrix.of ![![(0 : ℝ), 1 / 2, 0], ![1 / 2, 0, 1], ![0, 1, 0]]

private lemma erratumTensor_apply_0 (i j : Fin 3) :
    erratumTensor 0 i j = ![![(0 : ℝ), 1, 0], ![1, 0, 0], ![0, 0, 0]] i j := rfl

private lemma erratumTensor_apply_1 (i j : Fin 3) :
    erratumTensor 1 i j = ![![(0 : ℝ), 1 / 2, 0], ![1 / 2, 0, 1], ![0, 1, 0]] i j := rfl

/-- All entries of `erratumTensor` are nonnegative. -/
theorem erratumTensor_nonneg (ℓ : Fin 2) (i j : Fin 3) : 0 ≤ erratumTensor ℓ i j := by
  fin_cases ℓ <;> fin_cases i <;> fin_cases j <;>
    norm_num [erratumTensor_apply_0, erratumTensor_apply_1]

/-- Both layer matrices of `erratumTensor` are symmetric. -/
theorem erratumTensor_isSymm (ℓ : Fin 2) : (erratumTensor ℓ).IsSymm := by
  ext i j; fin_cases ℓ <;> fin_cases i <;> fin_cases j <;>
    norm_num [erratumTensor_apply_0, erratumTensor_apply_1]

/-- The aggregated adjacency matrix `aggMatrix erratumTensor` is irreducible. -/
theorem aggMatrix_erratumTensor_isIrreducible : (aggMatrix erratumTensor).IsIrreducible := by
  refine ⟨aggMatrix_nonneg erratumTensor_nonneg, ?_⟩
  let _ : Quiver (Fin 3) := (aggMatrix erratumTensor).toQuiver
  have e01 : (0 : Fin 3) ⟶ (1 : Fin 3) := PLift.up (by
    rw [aggMatrix_apply, Fin.sum_univ_two]; norm_num [erratumTensor_apply_0, erratumTensor_apply_1])
  have e10 : (1 : Fin 3) ⟶ (0 : Fin 3) := PLift.up (by
    rw [aggMatrix_apply, Fin.sum_univ_two]; norm_num [erratumTensor_apply_0, erratumTensor_apply_1])
  have e12 : (1 : Fin 3) ⟶ (2 : Fin 3) := PLift.up (by
    rw [aggMatrix_apply, Fin.sum_univ_two]; norm_num [erratumTensor_apply_0, erratumTensor_apply_1])
  have e21 : (2 : Fin 3) ⟶ (1 : Fin 3) := PLift.up (by
    rw [aggMatrix_apply, Fin.sum_univ_two]; norm_num [erratumTensor_apply_0, erratumTensor_apply_1])
  intro i j; fin_cases i <;> fin_cases j
  · exact ⟨(e01.toPath).cons e10, by simp⟩
  · exact ⟨e01.toPath, by simp⟩
  · exact ⟨(e01.toPath).cons e12, by simp⟩
  · exact ⟨e10.toPath, by simp⟩
  · exact ⟨(e10.toPath).cons e01, by simp⟩
  · exact ⟨e12.toPath, by simp⟩
  · exact ⟨(e21.toPath).cons e10, by simp⟩
  · exact ⟨e21.toPath, by simp⟩
  · exact ⟨(e21.toPath).cons e12, by simp⟩

/-- The true `2`-path length from vertex `0` to vertex `2` in `erratumTensor` at `γ = 1 / 10`
equals `3` (realized by `0 → 1 → 2` in layer `1`). -/
theorem pathLength_erratumTensor_two_zero_two :
    pathLength erratumTensor (1 / 10) 2 0 2 = 3 := by
  rw [pathLength_eq_iInf_walkLength]
  have h01 : 0 < erratumTensor 1 0 1 := by norm_num [erratumTensor_apply_1]
  have h12 : 0 < erratumTensor 1 1 2 := by norm_num [erratumTensor_apply_1]
  let w0 : MultiplexWalk erratumTensor 0 2 := .cons 1 h01 (.cons 1 h12 (.nil 2))
  have hw0_len : walkLength (1 / 10) w0 = 3 := by
    simp only [w0, walkLength_cons, walkLength_nil, MultiplexWalk.firstLayer?_cons,
      MultiplexWalk.firstLayer?_nil, junctionCost_some_some, junctionCost_none_right,
      ↓reduceIte, add_zero, erratumTensor_apply_1, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine le_antisymm ((iInf_le_of_le w0 (iInf_le _ (by
    simp [w0, MultiplexWalk.edgeCount_cons, MultiplexWalk.edgeCount_nil]))).trans
    hw0_len.le) (le_iInf fun w ↦ le_iInf fun hw ↦ ?_)
  cases w with
  | cons ℓ₁ h₁ w₁ =>
      rename_i u
      have hu : u = 1 := by
        fin_cases u <;> fin_cases ℓ₁ <;>
          (try rfl) <;> norm_num [erratumTensor_apply_0, erratumTensor_apply_1] at h₁
      subst hu
      cases w₁ with
      | cons ℓ₂ h₂ w₂ =>
          rename_i v
          have hv : v = 2 := w₂.eq_of_edgeCount_eq_zero (by
            simp only [MultiplexWalk.edgeCount_cons] at hw; omega)
          subst hv
          have hw₂_nil : w₂ = .nil 2 := by
            cases w₂ with
            | nil => rfl
            | cons => simp [MultiplexWalk.edgeCount_cons] at hw
          subst hw₂_nil
          have hℓ₂ : ℓ₂ = 1 := by
            fin_cases ℓ₂; · norm_num [erratumTensor_apply_0] at h₂
            rfl
          subst hℓ₂
          have h001 : erratumTensor 0 0 1 = 1 := by norm_num [erratumTensor_apply_0]
          have h101 : erratumTensor 1 0 1 = 1 / 2 := by norm_num [erratumTensor_apply_1]
          have h112 : erratumTensor 1 1 2 = 1 := by norm_num [erratumTensor_apply_1]
          fin_cases ℓ₁
          · simp only [Fin.isValue, Fin.zero_eta, walkLength_cons, MultiplexWalk.firstLayer?_cons,
              MultiplexWalk.firstLayer?_nil, junctionCost_some_some, zero_ne_one, ↓reduceIte,
              junctionCost_none_right, add_zero, walkLength_nil]
            rw [h001, h112, switchCost_of_pos (by norm_num)]; norm_num
          · simp [h101, h112, MultiplexWalk.firstLayer?_cons, MultiplexWalk.firstLayer?_nil]
            norm_num

/-- The literal scalar shortest-path recurrence yields `12` at `(0, 2)` for `K = 2` on
`erratumTensor` at `γ = 1 / 10`. -/
theorem paperScalarRecurrence_erratumTensor_two_zero_two :
    paperScalarRecurrence erratumTensor (1 / 10) 2 0 2 = 12 := by
  classical
  have he001 : edgeLength erratumTensor 0 0 1 = 1 := by
    rw [edgeLength_of_pos (by decide) (by norm_num [erratumTensor_apply_0])]
    norm_num [erratumTensor_apply_0]
  have he101 : edgeLength erratumTensor 1 0 1 = 2 := by
    rw [edgeLength_of_pos (by decide) (by norm_num [erratumTensor_apply_1])]
    norm_num [erratumTensor_apply_1]
  have he002 : edgeLength erratumTensor 0 0 2 = ⊤ :=
    edgeLength_of_nonpos (by decide) (by norm_num [erratumTensor_apply_0])
  have he102 : edgeLength erratumTensor 1 0 2 = ⊤ :=
    edgeLength_of_nonpos (by decide) (by norm_num [erratumTensor_apply_1])
  have he012 : edgeLength erratumTensor 0 1 2 = ⊤ :=
    edgeLength_of_nonpos (by decide) (by norm_num [erratumTensor_apply_0])
  have he112 : edgeLength erratumTensor 1 1 2 = 1 := by
    rw [edgeLength_of_pos (by decide) (by norm_num [erratumTensor_apply_1])]
    norm_num [erratumTensor_apply_1]
  have hp01 : pathLengthOne erratumTensor 0 1 = 1 := by
    rw [pathLengthOne_eq_inf'_of_pos erratumTensor zero_lt_two]
    refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 0)).trans_eq he001)
      (Finset.le_inf' _ _ fun ℓ _ ↦ ?_)
    fin_cases ℓ <;> dsimp
    · rw [he001]
    · rw [he101]; norm_num
  have hp02 : pathLengthOne erratumTensor 0 2 = ⊤ := by
    rw [pathLengthOne_eq_inf'_of_pos erratumTensor zero_lt_two]
    refine le_antisymm le_top (Finset.le_inf' _ _ fun ℓ _ ↦ ?_)
    fin_cases ℓ <;> dsimp <;> simp [he002, he102]
  have hrec2 : paperScalarRecurrence erratumTensor (1 / 10) 2 0 2 =
      Finset.univ.inf' Finset.univ_nonempty fun h : Fin 3 ↦
        Finset.univ.inf' Finset.univ_nonempty fun ℓ : Fin 2 ↦
          pathLengthOne erratumTensor 0 h + edgeLength erratumTensor ℓ h 2 +
            (if paperDeltaCond erratumTensor (paperRecStep erratumTensor (1 / 10) 1).1
              (paperRecStep erratumTensor (1 / 10) 1).2 0 h 2 ℓ then 0
            else switchCost (1 / 10)) := by
    simp only [paperScalarRecurrence, paperRecStep, Matrix.of_apply,
      show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte, show (0 : ℕ) < 2 by decide, ↓reduceDIte]
  have hndelta : ¬ paperDeltaCond erratumTensor (paperRecStep erratumTensor (1 / 10) 1).1
      (paperRecStep erratumTensor (1 / 10) 1).2 0 1 2 1 := by
    simp only [paperDeltaCond, paperRecStep, Matrix.of_apply, hp01, not_or]
    refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
    · intro hall; exact one_ne_zero (he112 ▸ hall 1)
    · intro hall; exact ENNReal.one_ne_top (he112 ▸ hall 1)
    · simp [he101]
  have hsw : switchCost (1 / 10 : ℝ) = 10 := by rw [switchCost_of_pos (by norm_num)]; norm_num
  have hterm11 :
      pathLengthOne erratumTensor 0 1 + edgeLength erratumTensor 1 1 2 +
        (if paperDeltaCond erratumTensor (paperRecStep erratumTensor (1 / 10) 1).1
          (paperRecStep erratumTensor (1 / 10) 1).2 0 1 2 1 then 0
        else switchCost (1 / 10)) = 12 := by
    rw [hp01, he112]; simp only [hndelta, ↓reduceIte, hsw]; norm_num
  rw [hrec2]
  refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 1)).trans
    ((Finset.inf'_le _ (Finset.mem_univ 1)).trans_eq hterm11))
    (Finset.le_inf' _ _ fun h _ ↦ Finset.le_inf' _ _ fun ℓ _ ↦ ?_)
  fin_cases h <;> dsimp
  · fin_cases ℓ <;> dsimp <;> simp [he002, he102]
  · fin_cases ℓ <;> dsimp
    · simp [he012]
    · exact hterm11.symm.le
  · rw [hp02]; simp

/-- Discrepancy theorem for the literal scalar shortest-path recurrence: on `erratumTensor`
(`N = 3`, `L = 2`, `γ = 1 / 10`, symmetric layers, irreducible `aggMatrix`), `pathLength` equals
`3` while `paperScalarRecurrence` yields `12`. -/
theorem erratumTensor_discrepancy :
    pathLength erratumTensor (1 / 10) 2 0 2 = 3 ∧
    paperScalarRecurrence erratumTensor (1 / 10) 2 0 2 = 12 ∧
    pathLength erratumTensor (1 / 10) 2 0 2 ≠
      paperScalarRecurrence erratumTensor (1 / 10) 2 0 2 := by
  rw [pathLength_erratumTensor_two_zero_two, paperScalarRecurrence_erratumTensor_two_zero_two]
  exact ⟨rfl, rfl, by norm_num⟩

private lemma edgeLength_finOne_eq_pathLengthOne {N : ℕ}
    (A : Fin 1 → Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    edgeLength A 0 i j = pathLengthOne A i j := by
  by_cases hij : i = j
  · simp [hij]
  · rw [pathLengthOne_eq_inf'_of_pos A Nat.one_pos]
    simp [Finset.univ_unique]

private lemma paperRecStep_finOne {N : ℕ} (A : Fin 1 → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) :
    ∀ K : ℕ, (∀ i j : Fin N, (paperRecStep A γ K).1 i j = pathLength A γ K i j) ∧
      (1 ≤ K → ∀ i j : Fin N, i ≠ j → (paperRecStep A γ K).1 i j < ⊤ →
        (paperRecStep A γ K).2 i j 0 = true)
  | 0 => by
      refine ⟨fun i j ↦ ?_, fun h ↦ by omega⟩
      by_cases hij : i = j
      · simp [paperRecStep, hij]
      · simp [paperRecStep, hij, pathLength_zero_of_ne]
  | 1 => by
      refine ⟨fun i j ↦ ?_, fun _ i j hij hlt ↦ ?_⟩
      · simp [paperRecStep, pathLength_one]
      · simp only [paperRecStep, Matrix.of_apply] at hlt
        simp [paperRecStep, hij, hlt, edgeLength_finOne_eq_pathLengthOne A i j]
  | k + 2 => by
      classical
      have ih := paperRecStep_finOne A γ (k + 1)
      have hP := ih.1
      have hL := ih.2 (by omega)
      let prev := paperRecStep A γ (k + 1)
      have hdelta : ∀ i h j : Fin N, paperDeltaCond A prev.1 prev.2 i h j 0 := by
        intro i h j
        by_cases hi : i = h
        · exact Or.inl (by simp [prev, hP, hi])
        · by_cases htop : prev.1 i h = ⊤
          · exact Or.inr (Or.inl htop)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (hL i h hi (lt_top_iff_ne_top.mpr htop)))))
      have hval : ∀ i j : Fin N, (paperRecStep A γ (k + 2)).1 i j =
          pathLength A γ (k + 2) i j := by
        intro i j
        by_cases hij : i = j
        · simp [paperRecStep, hij]
        · have hstep : (paperRecStep A γ (k + 2)).1 i j =
              Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ fun h : Fin N ↦
                pathLength A γ (k + 1) i h + pathLength A γ 1 h j := by
            simp only [paperRecStep, hij, ↓reduceIte, Nat.zero_lt_one, ↓reduceDIte,
              Matrix.of_apply]
            congr 1; ext h
            have hℓ : (Finset.univ.inf' ⟨(0 : Fin 1), Finset.mem_univ 0⟩ fun ℓ : Fin 1 ↦
                prev.1 i h + edgeLength A ℓ h j +
                  (if paperDeltaCond A prev.1 prev.2 i h j ℓ then 0 else switchCost γ)) =
                prev.1 i h + edgeLength A 0 h j := by
              refine le_antisymm ?_ (Finset.le_inf' _ _ fun ℓ _ ↦ ?_)
              · refine (Finset.inf'_le _ (Finset.mem_univ 0)).trans_eq ?_
                simp [prev, hdelta i h j]
              · rw [Fin.eq_zero ℓ]; simp [prev, hdelta i h j]
            rw [hℓ, hP i h, edgeLength_finOne_eq_pathLengthOne, pathLength_one]
          rw [hstep, pathLength_finOne_succ, minPlusMul_apply]
          simp_rw [pathLengthMatrix_apply]
      refine ⟨hval, fun _ i j hij hlt ↦ ?_⟩
      let f : Fin N → ℝ≥0∞ := fun h ↦ prev.1 i h + edgeLength A 0 h j
      have hinf_eq : ∀ h : Fin N,
          (Finset.univ.inf' ⟨(0 : Fin 1), Finset.mem_univ 0⟩ fun ℓ : Fin 1 ↦
            prev.1 i h + edgeLength A ℓ h j +
              (if paperDeltaCond A prev.1 prev.2 i h j ℓ then 0 else switchCost γ)) = f h := by
        intro h
        refine le_antisymm ?_ (Finset.le_inf' _ _ fun ℓ _ ↦ ?_)
        · refine (Finset.inf'_le _ (Finset.mem_univ 0)).trans_eq ?_
          simp [prev, f, hdelta i h j]
        · rw [Fin.eq_zero ℓ]; simp [prev, f, hdelta i h j]
      have hlhs :
          (Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ fun h : Fin N ↦
            Finset.univ.inf' ⟨⟨0, Nat.zero_lt_one⟩, Finset.mem_univ _⟩ fun ℓ : Fin 1 ↦
              prev.1 i h + edgeLength A ℓ h j +
                (if paperDeltaCond A prev.1 prev.2 i h j ℓ then 0 else switchCost γ)) =
            Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ f :=
        Finset.inf'_congr ⟨i, Finset.mem_univ i⟩ rfl fun h _ ↦ hinf_eq h
      simp only [paperRecStep, hij, ↓reduceIte, Nat.zero_lt_one, ↓reduceDIte,
        decide_eq_true_eq, Matrix.of_apply] at hlt ⊢
      rw [hlhs] at hlt ⊢
      obtain ⟨h₀, _, hh₀⟩ := Finset.exists_mem_eq_inf' ⟨i, Finset.mem_univ i⟩ f
      refine ⟨hij, hlt, ?_⟩
      by_cases hj : h₀ = j
      · right
        have hlt_prev : prev.1 i j < ⊤ := by
          simpa [prev, f, hj, hh₀] using hlt
        refine ⟨?_, hL i j hij hlt_prev⟩
        simpa [prev, f, hj] using hh₀
      · exact Or.inl ⟨h₀, hj, by rw [hh₀]; simp [prev, f, hdelta i h₀ j]⟩

/-- For single-layer networks (`L = 1`), the literal scalar recurrence coincides exactly with
`pathLength` for all `K`, `i`, and `j`. -/
theorem paperScalarRecurrence_finOne_eq_pathLength {N : ℕ}
    (A : Fin 1 → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) (K : ℕ) (i j : Fin N) :
    paperScalarRecurrence A γ K i j = pathLength A γ K i j :=
  (paperRecStep_finOne A γ K).1 i j

end ScalarRecurrenceErratum

/-! ### 2. Irreducibility of multiplex efficiency matrices -/

section EfficiencyIrreducibility

private lemma efficiencyMatrix_pos_of_agg_pos {N L : ℕ} {K : ℕ} (hK : 1 ≤ K)
    {A : Fin L → Matrix (Fin N) (Fin N) ℝ} (hA : ∀ ℓ i j, 0 ≤ A ℓ i j) (γ : ℝ)
    {u v : Fin N} (huv : u ≠ v) (hagg : 0 < aggMatrix A u v) :
    0 < efficiencyMatrix A γ K u v := by
  rw [aggMatrix_apply] at hagg
  obtain ⟨ℓ, _, hℓ⟩ := (Finset.sum_pos_iff_of_nonneg fun ℓ _ ↦ hA ℓ u v).mp hagg
  let w : MultiplexWalk A u v := .cons ℓ hℓ (.nil v)
  have hp_le : pathLength A γ K u v ≤ walkLength γ w := by
    rw [pathLength_eq_iInf_walkLength]
    exact iInf_le_of_le w (iInf_le _ (by
      simpa [w, MultiplexWalk.edgeCount_cons, MultiplexWalk.edgeCount_nil] using hK))
  have hlt : pathLength A γ K u v < ⊤ :=
    lt_of_le_of_lt hp_le (by simp [w, MultiplexWalk.firstLayer?_nil, ENNReal.ofReal_lt_top])
  exact (efficiencyMatrix_eq_inv_toReal_of_lt_top A γ K huv hlt).2

private lemma exists_efficiency_path_of_ne {N L : ℕ} {K : ℕ} (hK : 1 ≤ K)
    {A : Fin L → Matrix (Fin N) (Fin N) ℝ} (hA : ∀ ℓ i j, 0 ≤ A ℓ i j) (γ : ℝ)
    {a b : Fin N} (hab : a ≠ b) (p : @Quiver.Path (Fin N) (aggMatrix A).toQuiver a b) :
    ∃ q : @Quiver.Path (Fin N) (efficiencyMatrix A γ K).toQuiver a b,
      0 < @Quiver.Path.length (Fin N) (efficiencyMatrix A γ K).toQuiver _ _ q := by
  let _ : Quiver (Fin N) := (aggMatrix A).toQuiver
  induction p with
  | nil => exact absurd rfl hab
  | @cons c b p e ih =>
      by_cases hcb : c = b
      · subst hcb
        exact ih hab
      · have he : @Quiver.Hom (Fin N) (efficiencyMatrix A γ K).toQuiver c b :=
          PLift.up (efficiencyMatrix_pos_of_agg_pos hK hA γ hcb e.down)
        by_cases hac : a = c
        · subst hac
          let _ : Quiver (Fin N) := (efficiencyMatrix A γ K).toQuiver
          exact ⟨he.toPath, by simp⟩
        · obtain ⟨q, hq⟩ := ih hac
          let _ : Quiver (Fin N) := (efficiencyMatrix A γ K).toQuiver
          exact ⟨q.cons he, by simp⟩

/-- If a nonnegative multiplex has `2 ≤ N`, step budget `1 ≤ K`, and an irreducible aggregated
adjacency matrix `aggMatrix A`, then its `K`-efficiency matrix `efficiencyMatrix A γ K` is
irreducible for every `γ : ℝ`. -/
theorem isIrreducible_efficiencyMatrix {N L : ℕ} (hN : 2 ≤ N) {K : ℕ} (hK : 1 ≤ K)
    {A : Fin L → Matrix (Fin N) (Fin N) ℝ} (hA : ∀ ℓ i j, 0 ≤ A ℓ i j) (γ : ℝ)
    (hirr : (aggMatrix A).IsIrreducible) :
    (efficiencyMatrix A γ K).IsIrreducible := by
  refine ⟨efficiencyMatrix_nonneg A γ K, ?_⟩
  intro i j
  by_cases hij : i = j
  · subst hij
    let k : Fin N := if i.val = 0 then ⟨1, hN⟩ else ⟨0, by omega⟩
    have hik : i ≠ k := by
      intro heq
      have hv := congrArg Fin.val heq
      by_cases h0 : i.val = 0 <;> simp [k, h0] at hv
    obtain ⟨p₁, _⟩ := hirr.connected i k
    obtain ⟨p₂, _⟩ := hirr.connected k i
    obtain ⟨q₁, hq₁⟩ := exists_efficiency_path_of_ne hK hA γ hik p₁
    obtain ⟨q₂, hq₂⟩ := exists_efficiency_path_of_ne hK hA γ hik.symm p₂
    let _ : Quiver (Fin N) := (efficiencyMatrix A γ K).toQuiver
    refine ⟨q₁.comp q₂, ?_⟩
    simp only [Quiver.Path.length_comp]
    omega
  · obtain ⟨p, _⟩ := hirr.connected i j
    exact exists_efficiency_path_of_ne hK hA γ hij p

/-- If a nonnegative multiplex has `2 ≤ N` and an irreducible aggregated adjacency matrix
`aggMatrix A`, then the full efficiency matrix `fullEfficiencyMatrix A γ` is irreducible for every
`γ : ℝ`. -/
theorem isIrreducible_fullEfficiencyMatrix {N L : ℕ} (hN : 2 ≤ N)
    {A : Fin L → Matrix (Fin N) (Fin N) ℝ} (hA : ∀ ℓ i j, 0 ≤ A ℓ i j) (γ : ℝ)
    (hirr : (aggMatrix A).IsIrreducible) :
    (fullEfficiencyMatrix A γ).IsIrreducible := by
  rw [fullEfficiencyMatrix_def]
  exact isIrreducible_efficiencyMatrix hN (by omega) hA γ hirr

end EfficiencyIrreducibility

/-! ### 3. Structured Wilkinson sensitivity bridges for efficiency and popularity -/

section SensitivityBridges

private lemma exists_offDiag_edge_of_agg_path {N L : ℕ} {A : Fin L → Matrix (Fin N) (Fin N) ℝ}
    {a b : Fin N} (hab : a ≠ b) (p : @Quiver.Path (Fin N) (aggMatrix A).toQuiver a b) :
    ∃ u v : Fin N, u ≠ v ∧ (u, v) ∈ (aggMatrix A).supportPattern := by
  let _ : Quiver (Fin N) := (aggMatrix A).toQuiver
  induction p with
  | nil => exact absurd rfl hab
  | @cons c b p e ih =>
      by_cases hcb : c = b
      · subst hcb; exact ih hab
      · exact ⟨c, b, hcb, e.down.ne'⟩

/-- If `2 ≤ N` and `aggMatrix A` is irreducible, then `(aggMatrix A).supportPattern` contains at
least one off-diagonal pair `(u, v)` (`u ≠ v`). -/
theorem exists_offDiag_mem_supportPattern_aggMatrix {N L : ℕ} (hN : 2 ≤ N)
    {A : Fin L → Matrix (Fin N) (Fin N) ℝ} (hirr : (aggMatrix A).IsIrreducible) :
    ∃ u v : Fin N, u ≠ v ∧ (u, v) ∈ (aggMatrix A).supportPattern := by
  let v₀ : Fin N := ⟨0, by omega⟩
  let v₁ : Fin N := ⟨1, hN⟩
  have hne : v₀ ≠ v₁ := fun h ↦ by have hv := congrArg Fin.val h; simp [v₀, v₁] at hv
  obtain ⟨p, _⟩ := hirr.connected v₀ v₁
  exact exists_offDiag_edge_of_agg_path hne p

private lemma sparsityProj_efficiencyMatrix_ne_zero {N L : ℕ} (hN : 2 ≤ N) {K : ℕ}
    (hK : 1 ≤ K) {A : Fin L → Matrix (Fin N) (Fin N) ℝ} (hA : ∀ ℓ i j, 0 ≤ A ℓ i j)
    (γ : ℝ) (hirr : (aggMatrix A).IsIrreducible)
    [DecidablePred (· ∈ (aggMatrix A).supportPattern)] :
    Matrix.sparsityProj (aggMatrix A).supportPattern
        (Matrix.wilkinsonMatrix (efficiencyMatrix A γ K)) ≠ 0 := by
  obtain ⟨u, v, _, huv⟩ := exists_offDiag_mem_supportPattern_aggMatrix hN hirr
  have hPirr := isIrreducible_efficiencyMatrix hN hK hA γ hirr
  intro hzero
  have hval := congrFun (congrFun hzero u) v
  simp only [Matrix.sparsityProj_apply, huv, ↓reduceIte, Matrix.zero_apply] at hval
  exact (Matrix.wilkinsonMatrix_pos hPirr u v).ne' hval

/-- **Structured Wilkinson optimality for the efficiency approach**: for a nonnegative multiplex
with `2 ≤ N`, `1 ≤ K`, and irreducible `aggMatrix A`, the normalized projection of
`wilkinsonMatrix (efficiencyMatrix A γ K)` onto `(aggMatrix A).supportPattern` is nonzero,
entrywise nonnegative, unit Frobenius norm, and attains the exact right-sided Perron-root
derivative `structPerronCond (efficiencyMatrix A γ K) (aggMatrix A).supportPattern`. -/
theorem efficiency_structWilkinson_optimal {N L : ℕ} (hN : 2 ≤ N) {K : ℕ} (hK : 1 ≤ K)
    {A : Fin L → Matrix (Fin N) (Fin N) ℝ} (hA : ∀ ℓ i j, 0 ≤ A ℓ i j) (γ : ℝ)
    (hirr : (aggMatrix A).IsIrreducible)
    [DecidablePred (· ∈ (aggMatrix A).supportPattern)] :
    let P := efficiencyMatrix A γ K
    let S := (aggMatrix A).supportPattern
    let W_S := Matrix.sparsityProj S (Matrix.wilkinsonMatrix P)
    let E := (open scoped Matrix.Norms.Frobenius in ‖W_S‖)⁻¹ • W_S
    (∀ i j, 0 ≤ E i j) ∧
    E ∈ Matrix.sparsitySubmodule ℝ S ∧
    (open scoped Matrix.Norms.Frobenius in ‖E‖ = 1) ∧
    (Matrix.perronVec Pᵀ ⬝ᵥ (E *ᵥ Matrix.perronVec P)) /
        (Matrix.perronVec Pᵀ ⬝ᵥ Matrix.perronVec P) = structPerronCond P S ∧
    HasDerivWithinAt (fun t : ℝ ↦ Matrix.perronRoot (P + t • E))
      (structPerronCond P S) (Set.Ici 0) 0 := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  exact structWilkinsonPerturb_optimal (isIrreducible_efficiencyMatrix hN hK hA γ hirr)
    (aggMatrix A).supportPattern (sparsityProj_efficiencyMatrix_ne_zero hN hK hA γ hirr)

/-- **Structured Wilkinson optimality for the full efficiency matrix `fullEfficiencyMatrix A γ`**.
-/
theorem fullEfficiency_structWilkinson_optimal {N L : ℕ} (hN : 2 ≤ N)
    {A : Fin L → Matrix (Fin N) (Fin N) ℝ} (hA : ∀ ℓ i j, 0 ≤ A ℓ i j) (γ : ℝ)
    (hirr : (aggMatrix A).IsIrreducible)
    [DecidablePred (· ∈ (aggMatrix A).supportPattern)] :
    let P := fullEfficiencyMatrix A γ
    let S := (aggMatrix A).supportPattern
    let W_S := Matrix.sparsityProj S (Matrix.wilkinsonMatrix P)
    let E := (open scoped Matrix.Norms.Frobenius in ‖W_S‖)⁻¹ • W_S
    (∀ i j, 0 ≤ E i j) ∧
    E ∈ Matrix.sparsitySubmodule ℝ S ∧
    (open scoped Matrix.Norms.Frobenius in ‖E‖ = 1) ∧
    (Matrix.perronVec Pᵀ ⬝ᵥ (E *ᵥ Matrix.perronVec P)) /
        (Matrix.perronVec Pᵀ ⬝ᵥ Matrix.perronVec P) = structPerronCond P S ∧
    HasDerivWithinAt (fun t : ℝ ↦ Matrix.perronRoot (P + t • E))
      (structPerronCond P S) (Set.Ici 0) 0 := by
  dsimp only
  rw [fullEfficiencyMatrix_def]
  exact efficiency_structWilkinson_optimal hN (by omega) hA γ hirr

/-- **Single-entry efficiency sensitivity ranking**: for `(i₁, j₁), (i₂, j₂) ∈ S_{A^+}`, the
right-sided Perron-root sensitivity rates of `efficiencyMatrix A γ K` compare identically to the
corresponding entries of `W_S = sparsityProj S_{A^+} (wilkinsonMatrix (efficiencyMatrix A γ K))`.
-/
theorem efficiency_single_sensitivity_le_iff {N L : ℕ} (hN : 2 ≤ N) {K : ℕ} (hK : 1 ≤ K)
    {A : Fin L → Matrix (Fin N) (Fin N) ℝ} (hA : ∀ ℓ i j, 0 ≤ A ℓ i j) (γ : ℝ)
    (hirr : (aggMatrix A).IsIrreducible)
    [DecidablePred (· ∈ (aggMatrix A).supportPattern)]
    {i₁ j₁ i₂ j₂ : Fin N}
    (hp₁ : (i₁, j₁) ∈ (aggMatrix A).supportPattern)
    (hp₂ : (i₂, j₂) ∈ (aggMatrix A).supportPattern) :
    let P := efficiencyMatrix A γ K
    let W_S := Matrix.sparsityProj (aggMatrix A).supportPattern (Matrix.wilkinsonMatrix P)
    HasDerivWithinAt (fun t : ℝ ↦ Matrix.perronRoot (P + t • Matrix.single i₁ j₁ (1 : ℝ)))
      (W_S i₁ j₁ / (Matrix.perronVec Pᵀ ⬝ᵥ Matrix.perronVec P)) (Set.Ici 0) 0 ∧
    HasDerivWithinAt (fun t : ℝ ↦ Matrix.perronRoot (P + t • Matrix.single i₂ j₂ (1 : ℝ)))
      (W_S i₂ j₂ / (Matrix.perronVec Pᵀ ⬝ᵥ Matrix.perronVec P)) (Set.Ici 0) 0 ∧
    (W_S i₁ j₁ / (Matrix.perronVec Pᵀ ⬝ᵥ Matrix.perronVec P) ≤
      W_S i₂ j₂ / (Matrix.perronVec Pᵀ ⬝ᵥ Matrix.perronVec P) ↔
        W_S i₁ j₁ ≤ W_S i₂ j₂) := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hPirr := isIrreducible_efficiencyMatrix hN hK hA γ hirr
  intro P W_S
  have h1 : W_S i₁ j₁ = Matrix.wilkinsonMatrix P i₁ j₁ := by
    simp [W_S, Matrix.sparsityProj_apply, hp₁]
  have h2 : W_S i₂ j₂ = Matrix.wilkinsonMatrix P i₂ j₂ := by
    simp [W_S, Matrix.sparsityProj_apply, hp₂]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [h1] using hPirr.hasDerivWithinAt_perronRoot_single i₁ j₁
  · simpa only [h2] using hPirr.hasDerivWithinAt_perronRoot_single i₂ j₂
  · simpa only [h1, h2] using hPirr.perronSensitivityRate_le_iff_wilkinsonMatrix_le i₁ j₁ i₂ j₂

private lemma sparsityProj_supraAdj_ne_zero {N L : ℕ} (hN : 0 < N)
    {A : Fin L → Matrix (Fin N) (Fin N) ℝ} {γ : ℝ} (hA : ∀ ℓ i j, 0 ≤ A ℓ i j) (hγ : 0 < γ)
    (hirr : (aggMatrix A).IsIrreducible)
    [DecidablePred (· ∈ (blockDiagMatrix A).supportPattern)] :
    Matrix.sparsityProj (blockDiagMatrix A).supportPattern
        (Matrix.wilkinsonMatrix (supraAdj A γ)) ≠ 0 := by
  let v₀ : Fin N := ⟨0, hN⟩
  obtain ⟨p, hp⟩ := hirr.connected v₀ v₀
  cases p with
  | nil => simp at hp
  | @cons u _ _ e =>
      have hpos : 0 < ∑ ℓ : Fin L, A ℓ u v₀ := by simpa [aggMatrix_apply] using e.down
      obtain ⟨ℓ, _, hℓ⟩ := (Finset.sum_pos_iff_of_nonneg fun m _ ↦ hA m u v₀).mp hpos
      have hmem : ((ℓ, u), (ℓ, v₀)) ∈ (blockDiagMatrix A).supportPattern := by
        rw [mem_supportPattern_blockDiagMatrix_iff, Matrix.mem_supportPattern_iff]
        exact ⟨rfl, hℓ.ne'⟩
      have hBirr := isIrreducible_supraAdj hA hγ hirr
      intro hzero
      have hval := congrFun (congrFun hzero (ℓ, u)) (ℓ, v₀)
      simp only [Matrix.sparsityProj_apply, hmem, ↓reduceIte, Matrix.zero_apply] at hval
      exact (Matrix.wilkinsonMatrix_pos hBirr (ℓ, u) (ℓ, v₀)).ne' hval

/-- **Structured Wilkinson optimality for the popularity approach**: for a nonnegative multiplex
with `0 < N`, `0 < L`, `0 < γ`, and irreducible `aggMatrix A`, the normalized projection of
`wilkinsonMatrix (supraAdj A γ)` onto `(blockDiagMatrix A).supportPattern` is nonzero, entrywise
nonnegative, unit Frobenius norm, and attains the exact right-sided Perron-root derivative
`structPerronCond (supraAdj A γ) (blockDiagMatrix A).supportPattern`. -/
theorem popularity_structWilkinson_optimal {N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    {A : Fin L → Matrix (Fin N) (Fin N) ℝ} {γ : ℝ} (hA : ∀ ℓ i j, 0 ≤ A ℓ i j) (hγ : 0 < γ)
    (hirr : (aggMatrix A).IsIrreducible)
    [DecidablePred (· ∈ (blockDiagMatrix A).supportPattern)] :
    let B := supraAdj A γ
    let S := (blockDiagMatrix A).supportPattern
    let W_S := Matrix.sparsityProj S (Matrix.wilkinsonMatrix B)
    let E := (open scoped Matrix.Norms.Frobenius in ‖W_S‖)⁻¹ • W_S
    (∀ p q, 0 ≤ E p q) ∧
    E ∈ Matrix.sparsitySubmodule ℝ S ∧
    (open scoped Matrix.Norms.Frobenius in ‖E‖ = 1) ∧
    (Matrix.perronVec Bᵀ ⬝ᵥ (E *ᵥ Matrix.perronVec B)) /
        (Matrix.perronVec Bᵀ ⬝ᵥ Matrix.perronVec B) = structPerronCond B S ∧
    HasDerivWithinAt (fun t : ℝ ↦ Matrix.perronRoot (B + t • E))
      (structPerronCond B S) (Set.Ici 0) 0 := by
  have : Nonempty (Fin L × Fin N) := ⟨(⟨0, hL⟩, ⟨0, hN⟩)⟩
  exact structWilkinsonPerturb_optimal (isIrreducible_supraAdj hA hγ hirr)
    (blockDiagMatrix A).supportPattern (sparsityProj_supraAdj_ne_zero hN hA hγ hirr)

/-- Rewriting a relative single-edge perturbation of layer matrix `A ℓ` at `(i, j)` in terms of
`supraAdj A γ`. -/
theorem supraAdj_add_single_eq {N L : ℕ} (A : Fin L → Matrix (Fin N) (Fin N) ℝ) (γ : ℝ)
    (ℓ : Fin L) (i j : Fin N) (t : ℝ) :
    supraAdj (fun m ↦ if m = ℓ then A m + (t * A ℓ i j) • Matrix.single i j (1 : ℝ) else A m) γ =
      supraAdj A γ + t • (A ℓ i j • Matrix.single (ℓ, i) (ℓ, j) (1 : ℝ)) := by
  ext ⟨m₁, u⟩ ⟨m₂, v⟩
  by_cases hm12 : m₁ = m₂
  · subst hm12
    by_cases hm1 : m₁ = ℓ
    · subst hm1
      simp only [supraAdj_apply, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.single_apply, Prod.ext_iff, true_and]
      by_cases hiu : i = u
      · subst hiu
        by_cases hjv : j = v
        · subst hjv; simp
        · simp [hjv]
      · simp [hiu]
    · simp [supraAdj_apply, hm1, Ne.symm hm1]
  · simp only [supraAdj_apply, hm12, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.single_apply, Prod.ext_iff]
    by_cases hm1 : m₁ = ℓ
    · subst hm1; simp [hm12]
    · simp [Ne.symm hm1]

/-- **Relative intra-layer edge sensitivity for popularity**: multiplying intra-layer weight
`A ℓ i j` by `1 + t` (`t ≥ 0`) gives right-sided Perron-root derivative
`(A ℓ i j * W_S (ℓ, i) (ℓ, j)) / (y ⬝ᵥ x)` at `t = 0`, matching the Section 4.2 importance vector.
-/
theorem popularity_relative_edge_hasDerivWithinAt {N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    {A : Fin L → Matrix (Fin N) (Fin N) ℝ} {γ : ℝ} (hA : ∀ ℓ i j, 0 ≤ A ℓ i j) (hγ : 0 < γ)
    (hirr : (aggMatrix A).IsIrreducible)
    [DecidablePred (· ∈ (blockDiagMatrix A).supportPattern)] (ℓ : Fin L) (i j : Fin N) :
    let B := supraAdj A γ
    let W_S := Matrix.sparsityProj (blockDiagMatrix A).supportPattern (Matrix.wilkinsonMatrix B)
    HasDerivWithinAt
      (fun t : ℝ ↦
        Matrix.perronRoot (B + t • (A ℓ i j • Matrix.single (ℓ, i) (ℓ, j) (1 : ℝ))))
      ((A ℓ i j * W_S (ℓ, i) (ℓ, j)) / (Matrix.perronVec Bᵀ ⬝ᵥ Matrix.perronVec B))
      (Set.Ici 0) 0 := by
  have : Nonempty (Fin L × Fin N) := ⟨(⟨0, hL⟩, ⟨0, hN⟩)⟩
  intro B W_S
  let E : Matrix (Fin L × Fin N) (Fin L × Fin N) ℝ :=
    A ℓ i j • Matrix.single (ℓ, i) (ℓ, j) (1 : ℝ)
  have hBirr := isIrreducible_supraAdj hA hγ hirr
  have hnn : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ici 0), ∀ p q, 0 ≤ (B + t • E) p q := by
    filter_upwards [self_mem_nhdsWithin] with t ht p q
    have hE_nn : 0 ≤ E p q := by
      simp only [E, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
      split_ifs
      · simpa using hA ℓ i j
      · simp
    exact add_nonneg (hBirr.nonneg p q) (mul_nonneg ht hE_nn)
  have hdot : Matrix.perronVec Bᵀ ⬝ᵥ (E *ᵥ Matrix.perronVec B) =
      A ℓ i j * W_S (ℓ, i) (ℓ, j) := by
    have hsingle : Matrix.perronVec Bᵀ ⬝ᵥ
        (Matrix.single (ℓ, i) (ℓ, j) (1 : ℝ) *ᵥ Matrix.perronVec B) =
        Matrix.wilkinsonMatrix B (ℓ, i) (ℓ, j) := by
      rw [Matrix.wilkinsonMatrix_apply, dotProduct, Finset.sum_eq_single (ℓ, i)]
      · simp [Matrix.mulVec, dotProduct, Matrix.single]
      · intro p _ hp
        have hmul : (Matrix.single (ℓ, i) (ℓ, j) (1 : ℝ) *ᵥ Matrix.perronVec B) p = 0 := by
          simp [Matrix.mulVec, dotProduct, Matrix.single, hp.symm]
        simp [hmul]
      · intro hmem; exact (hmem (Finset.mem_univ (ℓ, i))).elim
    rw [show E *ᵥ Matrix.perronVec B = A ℓ i j •
        (Matrix.single (ℓ, i) (ℓ, j) (1 : ℝ) *ᵥ Matrix.perronVec B) by
      rw [Matrix.smul_mulVec], dotProduct_smul, smul_eq_mul, hsingle]
    by_cases ha0 : A ℓ i j = 0
    · simp [ha0]
    · have hmem : ((ℓ, i), (ℓ, j)) ∈ (blockDiagMatrix A).supportPattern := by
        rw [mem_supportPattern_blockDiagMatrix_iff, Matrix.mem_supportPattern_iff]
        exact ⟨rfl, ha0⟩
      simp [W_S, Matrix.sparsityProj_apply, hmem]
  have hderiv :
      HasDerivWithinAt (fun t : ℝ ↦ Matrix.perronRoot (B + t • E))
        ((A ℓ i j * W_S (ℓ, i) (ℓ, j)) / (Matrix.perronVec Bᵀ ⬝ᵥ Matrix.perronVec B))
        (Set.Ici 0) 0 := by
    rw [← hdot]
    exact hBirr.hasDerivWithinAt_perronRoot hnn
  exact hderiv

end SensitivityBridges

/-! ### 4. Joint intended-domain non-vacuity witnesses on `erratumTensor` -/

section ConcreteWitnesses

/-- Non-degenerate efficiency witness on `erratumTensor` (`N = 3`, `L = 2`, `γ = 1 / 10`):
irreducible `fullEfficiencyMatrix`, positive off-diagonal efficiency `1 / 3`, strictly positive
global efficiency `e_A(1 / 10) > 0`, and strictly positive Perron root of `P_{-1}`. -/
theorem erratumTensor_efficiency_nondegenerate :
    (fullEfficiencyMatrix erratumTensor (1 / 10)).IsIrreducible ∧
    fullEfficiencyMatrix erratumTensor (1 / 10) 0 2 = 1 / 3 ∧
    0 < globalEfficiency erratumTensor (1 / 10) ∧
    0 < Matrix.perronRoot (fullEfficiencyMatrix erratumTensor (1 / 10)) := by
  have hirr : (fullEfficiencyMatrix erratumTensor (1 / 10)).IsIrreducible :=
    isIrreducible_fullEfficiencyMatrix (by omega) erratumTensor_nonneg (1 / 10)
      aggMatrix_erratumTensor_isIrreducible
  have hfull02 : fullEfficiencyMatrix erratumTensor (1 / 10) 0 2 = 1 / 3 := by
    rw [fullEfficiencyMatrix_def, show (3 - 1 : ℕ) = 2 from rfl]
    have hlt : pathLength erratumTensor (1 / 10) 2 0 2 < ⊤ := by
      rw [pathLength_erratumTensor_two_zero_two]; norm_num
    rw [(efficiencyMatrix_eq_inv_toReal_of_lt_top erratumTensor (1 / 10) 2 (by decide) hlt).1,
      pathLength_erratumTensor_two_zero_two]
    norm_num
  have hsum_pos : 0 < ∑ i : Fin 3, ∑ j : Fin 3, fullEfficiencyMatrix erratumTensor (1 / 10) i j :=
    Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      fullEfficiencyMatrix_nonneg erratumTensor (1 / 10) i j) ⟨0, Finset.mem_univ 0,
      Finset.sum_pos' (fun j _ ↦ fullEfficiencyMatrix_nonneg erratumTensor (1 / 10) 0 j)
        ⟨2, Finset.mem_univ 2, by rw [hfull02]; norm_num⟩⟩
  have hge_pos : 0 < globalEfficiency erratumTensor (1 / 10) := by
    rw [globalEfficiency_def, globalKEfficiency_def]
    rw [fullEfficiencyMatrix_def] at hsum_pos
    exact mul_pos (by norm_num) hsum_pos
  have hroot_pos : 0 < Matrix.perronRoot (fullEfficiencyMatrix erratumTensor (1 / 10)) :=
    Matrix.perronRoot_pos_of_isIrreducible hirr
  exact ⟨hirr, hfull02, hge_pos, hroot_pos⟩

/-- Non-degenerate popularity witness on `erratumTensor` (`N = 3`, `L = 2`, `γ = 1 / 10`):
symmetric irreducible supra-adjacency matrix with `perronCond = 1` and strictly positive
structured, Perron, and total communicabilities. -/
theorem erratumTensor_popularity_nondegenerate :
    (supraAdj erratumTensor (1 / 10)).IsSymm ∧
    (supraAdj erratumTensor (1 / 10)).IsIrreducible ∧
    perronCond (supraAdj erratumTensor (1 / 10)) = 1 ∧
    0 < perronComm erratumTensor (1 / 10) ∧
    structPerronComm erratumTensor (1 / 10) ≤ perronComm erratumTensor (1 / 10) ∧
    0 < totalComm erratumTensor (1 / 10) := by
  have hirr := aggMatrix_erratumTensor_isIrreducible
  have hγ : (0 : ℝ) < 1 / 10 := by norm_num
  have hBirr := isIrreducible_supraAdj erratumTensor_nonneg hγ hirr
  have hPc_pos : 0 < perronComm erratumTensor (1 / 10) :=
    lt_of_lt_of_le (expTail_one_real_pos (Matrix.perronRoot_pos_of_isIrreducible hBirr))
      (expTail_perronRoot_le_perronComm erratumTensor_nonneg hγ hirr)
  exact ⟨supraAdj_isSymm erratumTensor_isSymm, hBirr,
    perronCond_supraAdj_eq_one_of_isSymm (by omega) (by omega)
      erratumTensor_isSymm erratumTensor_nonneg hγ hirr,
    hPc_pos, structPerronComm_le_perronComm erratumTensor (1 / 10),
    totalComm_pos (by omega) (by omega) erratumTensor_nonneg hγ hirr⟩

end ConcreteWitnesses

end Papers.arxiv_2409_05575
