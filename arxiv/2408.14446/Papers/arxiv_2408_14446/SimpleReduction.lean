module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadim Gorin, Richard Kenyon, "Six-vertex
   model with rare corners and random restricted permutations", arXiv:2408.14446,
   https://arxiv.org/abs/2408.14446. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14446.SinkhornLimit

/-!
# Section 4.5 (Part 1): Simple Convex Arrays and Inductive Reduction Steps

This module formalizes in Lean with standard axioms Definition 4.13 and the core inductive
reduction lemmas of Section 4.5 (`6v_perm4.tex:1051-1115`) of Gorin–Kenyon (`arXiv:2408.14446`):

1. **Definition 4.13 (`IsSimpleConvexArray`, `6v_perm4.tex:1051-1060`)**: simple convex `0/1`
   arrays defined by forward reduction via Operations 1 (removing a boundary row or column with a
   unique `1`) and 2 (removing one of two adjacent all-ones rows or columns) down to the `1 × 1`
   array `((true))`, preserving `IsConvexArray` at every step and forcing `HasAdjacentRowOverlap`.
2. **Algebraic cross-ratio system (`IsAlgebraicCrossRatioSolution`, `6v_perm4.tex:870-873,
   1066-1077`)**: Möbius covariance, transpose symmetry, simultaneous row-and-column reversal,
   single-cross-ratio solver (`eq_x31`, `eq_x32`, `eq_x33`), and the two core inductive steps
   `step_removeLastCol` (`eq_x32`) and `step_mergeFullCols` (`eq_x33`–`eq_x36`).

## Main declarations

* `Papers.arxiv_2408_14446.deleteCol`, `Papers.arxiv_2408_14446.deleteRow`,
  `Papers.arxiv_2408_14446.IsSimpleConvexArray`: Definition 4.13 (`6v_perm4.tex:1051-1060`).
* `Papers.arxiv_2408_14446.IsAlgebraicCrossRatioSolution`: projective cross-ratio system
  `eq_poly_1`, `eq_poly_2`.
* `Papers.arxiv_2408_14446.step_removeLastCol`,
  `Papers.arxiv_2408_14446.step_mergeFullCols`: inductive reduction steps for Theorem 4.14.

## Source correspondence

Corresponds to `6v_perm4.tex` (`arXiv:2408.14446v2`):
* `6v_perm4.tex:1051-1060` (Definition 4.13): `IsSimpleConvexArray`.
* `\label{eq_x31}`–`\label{eq_x36}` (`6v_perm4.tex:1068-1115`):
  `unique_single_crossRatio`, `step_removeLastCol`, `step_mergeFullCols`.
-/

@[expose] public section

noncomputable section

open Filter Function Matrix Set Topology
open scoped OnePoint

namespace Papers.arxiv_2408_14446

/-! ### 1. Definition 4.13: Simple Convex Arrays (`6v_perm4.tex:1051-1060`) -/

/-- Delete column `u₀ : Fin (k + 1)` from a `(k + 1) × l` Boolean array. -/
def deleteCol {k l : ℕ} (I : Matrix (Fin (k + 1)) (Fin l) Bool) (u₀ : Fin (k + 1)) :
    Matrix (Fin k) (Fin l) Bool :=
  Matrix.of fun u v ↦ I (u₀.succAbove u) v

/-- Delete row `v₀ : Fin (l + 1)` from a `k × (l + 1)` Boolean array. -/
def deleteRow {k l : ℕ} (I : Matrix (Fin k) (Fin (l + 1)) Bool) (v₀ : Fin (l + 1)) :
    Matrix (Fin k) (Fin l) Bool :=
  Matrix.of fun u v ↦ I u (v₀.succAbove v)

@[simp]
theorem deleteCol_apply {k l : ℕ} (I : Matrix (Fin (k + 1)) (Fin l) Bool)
    (u₀ : Fin (k + 1)) (u : Fin k) (v : Fin l) :
    deleteCol I u₀ u v = I (u₀.succAbove u) v := rfl

@[simp]
theorem deleteRow_apply {k l : ℕ} (I : Matrix (Fin k) (Fin (l + 1)) Bool)
    (v₀ : Fin (l + 1)) (u : Fin k) (v : Fin l) :
    deleteRow I v₀ u v = I u (v₀.succAbove v) := rfl

/-- **Definition 4.13 (`IsSimpleConvexArray`, `6v_perm4.tex:1051-1060`)**: a convex `k × l` `0/1`
array `I` is *simple* if it reduces to the `1 × 1` array `((true))` by a sequence of convexity-
preserving Operations 1 (removing the first or last column/row when it contains a unique `1`) and 2
(removing column `u + 1` or row `v` when two adjacent columns `u, u + 1` or rows `v, v + 1` are
completely filled with `1`s). -/
inductive IsSimpleConvexArray : ∀ {k l : ℕ}, Matrix (Fin k) (Fin l) Bool → Prop
  | base {I : Matrix (Fin 1) (Fin 1) Bool} (h00 : I 0 0 = true) :
      IsSimpleConvexArray I
  | removeFirstCol {k l : ℕ} {I : Matrix (Fin (k + 1)) (Fin l) Bool}
      (hconv : IsConvexArray I) (v₀ : Fin l)
      (huniq : ∀ v : Fin l, I 0 v = true ↔ v = v₀)
      (hrem : IsSimpleConvexArray (deleteCol I 0)) :
      IsSimpleConvexArray I
  | removeLastCol {k l : ℕ} {I : Matrix (Fin (k + 1)) (Fin l) Bool}
      (hconv : IsConvexArray I) (v₀ : Fin l)
      (huniq : ∀ v : Fin l, I (Fin.last k) v = true ↔ v = v₀)
      (hrem : IsSimpleConvexArray (deleteCol I (Fin.last k))) :
      IsSimpleConvexArray I
  | removeFirstRow {k l : ℕ} {I : Matrix (Fin k) (Fin (l + 1)) Bool}
      (hconv : IsConvexArray I) (u₀ : Fin k)
      (huniq : ∀ u : Fin k, I u 0 = true ↔ u = u₀)
      (hrem : IsSimpleConvexArray (deleteRow I 0)) :
      IsSimpleConvexArray I
  | removeLastRow {k l : ℕ} {I : Matrix (Fin k) (Fin (l + 1)) Bool}
      (hconv : IsConvexArray I) (u₀ : Fin k)
      (huniq : ∀ u : Fin k, I u (Fin.last l) = true ↔ u = u₀)
      (hrem : IsSimpleConvexArray (deleteRow I (Fin.last l))) :
      IsSimpleConvexArray I
  | mergeFullCols {k l : ℕ} {I : Matrix (Fin (k + 1)) (Fin l) Bool}
      (hconv : IsConvexArray I) (u₀ : Fin k)
      (hfull₁ : ∀ v : Fin l, I u₀.castSucc v = true)
      (hfull₂ : ∀ v : Fin l, I u₀.succ v = true)
      (hrem : IsSimpleConvexArray (deleteCol I u₀.succ)) :
      IsSimpleConvexArray I
  | mergeFullRows {k l : ℕ} {I : Matrix (Fin k) (Fin (l + 1)) Bool}
      (hconv : IsConvexArray I) (v₀ : Fin l)
      (hfull₁ : ∀ u : Fin k, I u v₀.castSucc = true)
      (hfull₂ : ∀ u : Fin k, I u v₀.succ = true)
      (hrem : IsSimpleConvexArray (deleteRow I v₀.castSucc)) :
      IsSimpleConvexArray I

/-- Every simple convex array satisfies `IsConvexArray` and has positive dimensions `0 < k`,
`0 < l`. -/
theorem IsSimpleConvexArray.isConvexArray_and_pos {k l : ℕ} {I : Matrix (Fin k) (Fin l) Bool}
    (hs : IsSimpleConvexArray I) : IsConvexArray I ∧ 0 < k ∧ 0 < l := by
  induction hs with
  | base h00 =>
    refine ⟨⟨fun u ↦ ⟨⟨0, by fin_cases u; exact h00⟩,
        fun _ v _ _ _ _ _ ↦ by fin_cases u; fin_cases v; exact h00⟩,
      fun v ↦ ⟨⟨0, by fin_cases v; exact h00⟩,
        fun _ u _ _ _ _ _ ↦ by fin_cases u; fin_cases v; exact h00⟩⟩,
      Nat.zero_lt_one, Nat.zero_lt_one⟩
  | removeFirstCol hconv _ _ _ ih => exact ⟨hconv, Nat.succ_pos _, ih.2.2⟩
  | removeLastCol hconv _ _ _ ih => exact ⟨hconv, Nat.succ_pos _, ih.2.2⟩
  | removeFirstRow hconv _ _ _ ih => exact ⟨hconv, ih.2.1, Nat.succ_pos _⟩
  | removeLastRow hconv _ _ _ ih => exact ⟨hconv, ih.2.1, Nat.succ_pos _⟩
  | mergeFullCols hconv _ _ _ _ ih => exact ⟨hconv, Nat.succ_pos _, ih.2.2⟩
  | mergeFullRows hconv _ _ _ _ ih => exact ⟨hconv, ih.2.1, Nat.succ_pos _⟩

theorem IsSimpleConvexArray.isConvexArray {k l : ℕ} {I : Matrix (Fin k) (Fin l) Bool}
    (hs : IsSimpleConvexArray I) : IsConvexArray I :=
  hs.isConvexArray_and_pos.1

/-- Every simple convex array is automatically connected (`HasAdjacentRowOverlap I`). -/
theorem IsSimpleConvexArray.hasAdjacentRowOverlap {k l : ℕ} {I : Matrix (Fin k) (Fin l) Bool}
    (hs : IsSimpleConvexArray I) : HasAdjacentRowOverlap I := by
  induction hs with
  | base _ =>
    intro v₁ v₂ hv12
    exfalso; fin_cases v₁; fin_cases v₂; omega
  | removeFirstCol _ _ _ _ ih =>
    intro v₁ v₂ hv12
    obtain ⟨u, h1, h2⟩ := ih hv12
    exact ⟨u.succ, h1, h2⟩
  | removeLastCol _ _ _ _ ih =>
    intro v₁ v₂ hv12
    obtain ⟨u, h1, h2⟩ := ih hv12
    exact ⟨u.castSucc, by simpa [Fin.succAbove_last] using h1,
      by simpa [Fin.succAbove_last] using h2⟩
  | @removeFirstRow k' l' I hconv u₀ huniq hrem ih =>
    intro v₁ v₂ hv12
    by_cases hv1_0 : v₁ = 0
    · subst hv1_0
      have hl'_pos : 0 < l' := hrem.isConvexArray_and_pos.2.2
      let z₀ : Fin l' := ⟨0, hl'_pos⟩
      have hv₂_eq : v₂ = z₀.succ := Fin.ext (by simp [z₀, ← hv12])
      subst hv₂_eq
      obtain ⟨w, hw⟩ := hrem.isConvexArray.exists_col u₀
      have h0 : I u₀ 0 = true := (huniq u₀).mpr rfl
      have h1 : I u₀ z₀.succ = true :=
        hconv.col_mem_of_le (Fin.zero_le _)
          (Fin.succ_le_succ_iff.mpr (Fin.le_def.mpr (Nat.zero_le _))) h0 hw
      exact ⟨u₀, h0, h1⟩
    · have hv2_0 : v₂ ≠ 0 := fun h0 ↦ by rw [h0] at hv12; simp at hv12
      obtain ⟨w₁, rfl⟩ := Fin.eq_succ_of_ne_zero hv1_0
      obtain ⟨w₂, rfl⟩ := Fin.eq_succ_of_ne_zero hv2_0
      obtain ⟨u, h1, h2⟩ := ih (by simpa using hv12)
      exact ⟨u, h1, h2⟩
  | @removeLastRow k' l' I hconv u₀ huniq hrem ih =>
    intro v₁ v₂ hv12
    by_cases hv2_last : v₂ = Fin.last l'
    · subst hv2_last
      have hl'_pos : 0 < l' := hrem.isConvexArray_and_pos.2.2
      let w_last : Fin l' := ⟨l' - 1, by omega⟩
      have hv₁_eq : v₁ = w_last.castSucc := Fin.ext (by simp [w_last] at hv12 ⊢; omega)
      rw [hv₁_eq]
      obtain ⟨w, hw⟩ := hrem.isConvexArray.exists_col u₀
      have hlast : I u₀ (Fin.last l') = true := (huniq u₀).mpr rfl
      have hc_w : (Fin.last l').succAbove w = w.castSucc := congrFun Fin.succAbove_last w
      have hw' : I u₀ w.castSucc = true := by simpa only [deleteRow_apply, hc_w] using hw
      have hw_le : w.castSucc ≤ w_last.castSucc :=
        Fin.castSucc_le_castSucc_iff.mpr
          (Fin.le_def.mpr (by dsimp [w_last]; have := w.isLt; omega))
      have h1 : I u₀ w_last.castSucc = true :=
        hconv.col_mem_of_le hw_le (Fin.le_last _) hw' hlast
      exact ⟨u₀, h1, hlast⟩
    · have hv2_lt : v₂.val < l' := by
        have := v₂.isLt
        have hne : v₂.val ≠ l' := fun h ↦ hv2_last (Fin.ext h)
        omega
      let w₁ : Fin l' := ⟨v₁.val, by omega⟩
      let w₂ : Fin l' := ⟨v₂.val, hv2_lt⟩
      obtain ⟨u, h1, h2⟩ := ih (v₁ := w₁) (v₂ := w₂) hv12
      have hc1 : (Fin.last l').succAbove w₁ = v₁ :=
        (congrFun Fin.succAbove_last w₁).trans (Fin.ext rfl)
      have hc2 : (Fin.last l').succAbove w₂ = v₂ :=
        (congrFun Fin.succAbove_last w₂).trans (Fin.ext rfl)
      dsimp only [deleteRow, Matrix.of_apply] at h1 h2
      rw [hc1] at h1; rw [hc2] at h2
      exact ⟨u, h1, h2⟩
  | mergeFullCols _ u₀ hfull₁ _ _ _ =>
    intro v₁ v₂ _
    exact ⟨u₀.castSucc, hfull₁ v₁, hfull₁ v₂⟩
  | @mergeFullRows k' l' I hconv v₀ hfull₁ hfull₂ _ ih =>
    intro v₁ v₂ hv12
    by_cases hmid : v₁ = v₀.castSucc ∨ v₁ = v₀.succ ∨ v₂ = v₀.castSucc ∨ v₂ = v₀.succ
    · rcases hmid with rfl | rfl | rfl | rfl
      · obtain ⟨u', hu'⟩ := hconv.exists_row v₂
        exact ⟨u', hfull₁ u', hu'⟩
      · obtain ⟨u', hu'⟩ := hconv.exists_row v₂
        exact ⟨u', hfull₂ u', hu'⟩
      · obtain ⟨u', hu'⟩ := hconv.exists_row v₁
        exact ⟨u', hu', hfull₁ u'⟩
      · obtain ⟨u', hu'⟩ := hconv.exists_row v₁
        exact ⟨u', hu', hfull₂ u'⟩
    · push Not at hmid
      rcases lt_or_gt_of_ne hmid.1 with hlt | hgt
      · have hv2_lt : v₂ < v₀.castSucc := lt_of_le_of_ne (Fin.le_def.mpr (by
          have := Fin.lt_def.mp hlt; omega)) hmid.2.2.1
        let w₁ : Fin l' := ⟨v₁.val, lt_trans hlt v₀.isLt⟩
        let w₂ : Fin l' := ⟨v₂.val, lt_trans hv2_lt v₀.isLt⟩
        obtain ⟨u, h1, h2⟩ := ih (v₁ := w₁) (v₂ := w₂) hv12
        have hc1 : v₀.castSucc.succAbove w₁ = v₁ := Fin.succAbove_of_castSucc_lt _ _ hlt
        have hc2 : v₀.castSucc.succAbove w₂ = v₂ := Fin.succAbove_of_castSucc_lt _ _ hv2_lt
        dsimp only [deleteRow, Matrix.of_apply] at h1 h2
        rw [hc1] at h1; rw [hc2] at h2
        exact ⟨u, h1, h2⟩
      · have hgt_val : v₀.val < v₁.val := Fin.lt_def.mp hgt
        have hv1_gt : v₀.succ < v₁ := lt_of_le_of_ne (Fin.le_def.mpr (by
          simp only [Fin.val_succ]; omega)) hmid.2.1.symm
        have hv1_val : v₀.val + 1 < v₁.val := Fin.lt_def.mp hv1_gt
        let w₁ : Fin l' := ⟨v₁.val - 1, by have := v₁.isLt; omega⟩
        let w₂ : Fin l' := ⟨v₂.val - 1, by have := v₂.isLt; omega⟩
        obtain ⟨u, h1, h2⟩ := ih (v₁ := w₁) (v₂ := w₂) (by dsimp [w₁, w₂]; omega)
        have hc1 : v₀.castSucc.succAbove w₁ = v₁ := by
          rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by
            simp only [Fin.val_castSucc]; dsimp [w₁]; omega))]
          exact Fin.ext (by simp only [Fin.val_succ]; dsimp [w₁]; omega)
        have hc2 : v₀.castSucc.succAbove w₂ = v₂ := by
          rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by
            simp only [Fin.val_castSucc]; dsimp [w₂]; omega))]
          exact Fin.ext (by simp only [Fin.val_succ]; dsimp [w₂]; omega)
        dsimp only [deleteRow, Matrix.of_apply] at h1 h2
        rw [hc1] at h1; rw [hc2] at h2
        exact ⟨u, h1, h2⟩

/-! ### 2. Algebraic Cross-Ratio Solutions and Symmetries (`6v_perm4.tex:1065-1115`) -/

/-- Well-defined projective solution `(φ, ψ)` of the `(k + l)`-equation cross-ratio system
`eq_poly_1`, `eq_poly_2` (`6v_perm4.tex:870-873, 1066, 1073`): on every active cell `I u v = true`,
the corner values `φ u.castSucc, φ u.succ` are distinct from `ψ v.castSucc, ψ v.succ` (ruling out
`0 / 0` indeterminate cross-ratios), and the column/row products equal `e^{r Δx_u}` and
`e^{r Δy_v}`. -/
def IsAlgebraicCrossRatioSolution {k l : ℕ} (r : ℝ) (x : RealGrid k) (y : RealGrid l)
    (I : Matrix (Fin k) (Fin l) Bool)
    (φ : Fin (k + 1) → OnePoint ℝ) (ψ : Fin (l + 1) → OnePoint ℝ) : Prop :=
  (∀ u v, I u v = true →
    φ u.castSucc ≠ ψ v.castSucc ∧ φ u.castSucc ≠ ψ v.succ ∧
    φ u.succ ≠ ψ v.castSucc ∧ φ u.succ ≠ ψ v.succ) ∧
  (∀ u : Fin k,
    Real.exp (r * x.step u) =
      ∏ v : Fin l, if I u v = true then
        projCrossRatio (φ u.castSucc) (φ u.succ) (ψ v.castSucc) (ψ v.succ)
      else 1) ∧
  (∀ v : Fin l,
    Real.exp (r * y.step v) =
      ∏ u : Fin k, if I u v = true then
        projCrossRatio (φ u.castSucc) (φ u.succ) (ψ v.castSucc) (ψ v.succ)
      else 1)

/-- Möbius covariance (`Remark_Moebius`, `6v_perm4.tex:882, 1066`): `MoebiusCoeff.act` preserves
`IsAlgebraicCrossRatioSolution`. -/
theorem IsAlgebraicCrossRatioSolution.act {k l : ℕ} {r : ℝ} {x : RealGrid k} {y : RealGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} {φ : Fin (k + 1) → OnePoint ℝ}
    {ψ : Fin (l + 1) → OnePoint ℝ}
    (hsol : IsAlgebraicCrossRatioSolution r x y I φ ψ) (M : MoebiusCoeff) :
    IsAlgebraicCrossRatioSolution r x y I (fun i ↦ M.act (φ i)) (fun j ↦ M.act (ψ j)) := by
  refine ⟨fun u v hIuv ↦ ?_, fun u ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hsol.1 u v hIuv
    exact ⟨fun e ↦ h1 (M.act_injective e), fun e ↦ h2 (M.act_injective e),
      fun e ↦ h3 (M.act_injective e), fun e ↦ h4 (M.act_injective e)⟩
  · simp_rw [M.projCrossRatio_act]; exact hsol.2.1 u
  · simp_rw [M.projCrossRatio_act]; exact hsol.2.2 v

/-- Transpose symmetry of `IsAlgebraicCrossRatioSolution`. -/
theorem isAlgebraicCrossRatioSolution_transpose_iff {k l : ℕ} (r : ℝ)
    (x : RealGrid k) (y : RealGrid l) (I : Matrix (Fin k) (Fin l) Bool)
    (φ : Fin (k + 1) → OnePoint ℝ) (ψ : Fin (l + 1) → OnePoint ℝ) :
    IsAlgebraicCrossRatioSolution r y x I.transpose ψ φ ↔
      IsAlgebraicCrossRatioSolution r x y I φ ψ := by
  have hsymm : ∀ (u : Fin k) (v : Fin l),
      projCrossRatio (ψ v.castSucc) (ψ v.succ) (φ u.castSucc) (φ u.succ) =
        projCrossRatio (φ u.castSucc) (φ u.succ) (ψ v.castSucc) (ψ v.succ) :=
    fun u v ↦ projCrossRatio_swap_pairs _ _ _ _
  refine ⟨fun ⟨hne, hp1, hp2⟩ ↦ ⟨fun u v hI ↦ ?_, fun u ↦ ?_, fun v ↦ ?_⟩,
    fun ⟨hne, hp1, hp2⟩ ↦ ⟨fun v u hI ↦ ?_, fun v ↦ ?_, fun u ↦ ?_⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hne v u hI
    exact ⟨h1.symm, h3.symm, h2.symm, h4.symm⟩
  · rw [hp2 u]; refine Finset.prod_congr rfl fun v _ ↦ by rw [Matrix.transpose_apply, hsymm]
  · rw [hp1 v]; refine Finset.prod_congr rfl fun u _ ↦ by rw [Matrix.transpose_apply, hsymm]
  · obtain ⟨h1, h2, h3, h4⟩ := hne u v hI
    exact ⟨h1.symm, h3.symm, h2.symm, h4.symm⟩
  · rw [hp2 v]; refine Finset.prod_congr rfl fun u _ ↦ by rw [Matrix.transpose_apply, hsymm]
  · rw [hp1 u]; refine Finset.prod_congr rfl fun v _ ↦ by rw [Matrix.transpose_apply, hsymm]

/-- Double-reversal invariance of `projCrossRatio`: reversing both `(p₀, p₁)` and `(q₀, q₁)`
leaves `projCrossRatio` unchanged. -/
theorem projCrossRatio_rev_both (p₀ p₁ q₀ q₁ : OnePoint ℝ) :
    projCrossRatio p₁ p₀ q₁ q₀ = projCrossRatio p₀ p₁ q₀ q₁ := by
  rw [projCrossRatio_def, projCrossRatio_def]
  ring

/-- Order-reversed real grid `x.rev i := - x i.rev` with step `x.rev.step u = x.step u.rev`. -/
def RealGrid.rev {k : ℕ} (x : RealGrid k) : RealGrid k where
  pts i := -x i.rev
  strictMono _ _ hij := neg_lt_neg (x.strictMono (Fin.rev_lt_rev.mpr hij))

@[simp]
theorem RealGrid.rev_step {k : ℕ} (x : RealGrid k) (u : Fin k) :
    x.rev.step u = x.step u.rev := by
  rw [RealGrid.step_def, RealGrid.step_def]
  change -x u.succ.rev - -x u.castSucc.rev = x u.rev.succ - x u.rev.castSucc
  rw [Fin.rev_succ, Fin.rev_castSucc]
  ring

@[simp]
theorem RealGrid.rev_rev {k : ℕ} (x : RealGrid k) : x.rev.rev = x := by
  ext i; change -(-x i.rev.rev) = x i; simp

/-- Simultaneous row-and-column reversal `revBothMatrix I u v = I u.rev v.rev`. -/
def revBothMatrix {k l : ℕ} (I : Matrix (Fin k) (Fin l) Bool) : Matrix (Fin k) (Fin l) Bool :=
  Matrix.of fun u v ↦ I u.rev v.rev

@[simp]
theorem revBothMatrix_apply {k l : ℕ} (I : Matrix (Fin k) (Fin l) Bool) (u : Fin k) (v : Fin l) :
    revBothMatrix I u v = I u.rev v.rev := rfl

@[simp]
theorem revBothMatrix_revBothMatrix {k l : ℕ} (I : Matrix (Fin k) (Fin l) Bool) :
    revBothMatrix (revBothMatrix I) = I := by
  ext u v; simp

theorem IsConvexArray.revBoth {k l : ℕ} {I : Matrix (Fin k) (Fin l) Bool}
    (hconv : IsConvexArray I) : IsConvexArray (revBothMatrix I) :=
  ⟨fun u ↦ ⟨⟨(colMin I hconv u.rev).rev, by simp [apply_colMin]⟩,
      fun v₁ v v₂ h1 h2 hv1 hv2 ↦ hconv.col_mem_of_le (Fin.rev_le_rev.mpr h2)
        (Fin.rev_le_rev.mpr h1) hv2 hv1⟩,
   fun v ↦ ⟨⟨(rowMin I hconv v.rev).rev, by simp [apply_rowMin]⟩,
      fun u₁ u u₂ h1 h2 hu1 hu2 ↦ hconv.row_mem_of_le (Fin.rev_le_rev.mpr h2)
        (Fin.rev_le_rev.mpr h1) hu2 hu1⟩⟩

theorem isNonDegenerate_revBoth {k l : ℕ} {x : RealGrid k} {y : RealGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} (hnd : IsNonDegenerate x y I) :
    IsNonDegenerate x.rev y.rev (revBothMatrix I) := by
  obtain ⟨B, hB0, hBpos, hrow, hcol⟩ := hnd
  refine ⟨Matrix.of fun u v ↦ B u.rev v.rev, fun u v ↦ hB0 u.rev v.rev,
    fun u v ↦ hBpos u.rev v.rev, fun u ↦ ?_, fun v ↦ ?_⟩
  · rw [x.rev_step, ← hrow u.rev]
    exact Equiv.sum_comp Fin.revPerm fun v ↦ B u.rev v
  · rw [y.rev_step, ← hcol v.rev]
    exact Equiv.sum_comp Fin.revPerm fun u ↦ B u v.rev

theorem isAlgebraicCrossRatioSolution_revBoth_iff {k l : ℕ} (r : ℝ)
    (x : RealGrid k) (y : RealGrid l) (I : Matrix (Fin k) (Fin l) Bool)
    (φ : Fin (k + 1) → OnePoint ℝ) (ψ : Fin (l + 1) → OnePoint ℝ) :
    IsAlgebraicCrossRatioSolution r x.rev y.rev (revBothMatrix I)
        (fun i ↦ φ i.rev) (fun j ↦ ψ j.rev) ↔
      IsAlgebraicCrossRatioSolution r x y I φ ψ := by
  have hcr_rev : ∀ (u : Fin k) (v : Fin l),
      projCrossRatio (φ u.castSucc.rev) (φ u.succ.rev) (ψ v.castSucc.rev) (ψ v.succ.rev) =
        projCrossRatio (φ u.rev.castSucc) (φ u.rev.succ) (ψ v.rev.castSucc) (ψ v.rev.succ) := by
    intro u v
    rw [Fin.rev_castSucc, Fin.rev_succ, Fin.rev_castSucc, Fin.rev_succ, projCrossRatio_rev_both]
  refine ⟨fun ⟨hne, hp1, hp2⟩ ↦ ⟨fun u v hI ↦ ?_, fun u ↦ ?_, fun v ↦ ?_⟩,
    fun ⟨hne, hp1, hp2⟩ ↦ ⟨fun u v hI ↦ ?_, fun u ↦ ?_, fun v ↦ ?_⟩⟩
  · have hI' : revBothMatrix I u.rev v.rev = true := by simpa using hI
    obtain ⟨h1, h2, h3, h4⟩ := hne u.rev v.rev hI'
    dsimp only at h1 h2 h3 h4
    simp only [Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev] at h1 h2 h3 h4
    exact ⟨h4, h3, h2, h1⟩
  · have h := hp1 u.rev
    rw [x.rev_step, Fin.rev_rev] at h
    rw [h]
    simp_rw [hcr_rev]
    simp only [revBothMatrix_apply, Fin.rev_rev]
    exact Equiv.prod_comp Fin.revPerm fun w ↦
      if I u w = true then
        projCrossRatio (φ u.castSucc) (φ u.succ) (ψ w.castSucc) (ψ w.succ) else 1
  · have h := hp2 v.rev
    rw [y.rev_step, Fin.rev_rev] at h
    rw [h]
    simp_rw [hcr_rev]
    simp only [revBothMatrix_apply, Fin.rev_rev]
    exact Equiv.prod_comp Fin.revPerm fun w ↦
      if I w v = true then
        projCrossRatio (φ w.castSucc) (φ w.succ) (ψ v.castSucc) (ψ v.succ) else 1
  · obtain ⟨h1, h2, h3, h4⟩ := hne u.rev v.rev hI
    dsimp only
    rw [Fin.rev_castSucc, Fin.rev_succ, Fin.rev_castSucc, Fin.rev_succ]
    exact ⟨h4, h3, h2, h1⟩
  · rw [x.rev_step, hp1 u.rev]
    simp_rw [hcr_rev]
    exact (Equiv.prod_comp Fin.revPerm fun w ↦
      if I u.rev w = true then
        projCrossRatio (φ u.rev.castSucc) (φ u.rev.succ) (ψ w.castSucc) (ψ w.succ)
      else 1).symm
  · rw [y.rev_step, hp2 v.rev]
    simp_rw [hcr_rev]
    exact (Equiv.prod_comp Fin.revPerm fun w ↦
      if I w v.rev = true then
        projCrossRatio (φ w.castSucc) (φ w.succ) (ψ v.rev.castSucc) (ψ v.rev.succ)
      else 1).symm

/-- Core single-cross-ratio solver (`eq_x31`, `eq_x32`, `eq_x33`, `6v_perm4.tex:1074-1077`):
for pairwise distinct `p₀, q₀, q₁ : OnePoint ℝ` and `c > 0` with `c ≠ 1`, there is a unique
`z : OnePoint ℝ` satisfying `projCrossRatio p₀ z q₀ q₁ = c`, and moreover `z ≠ p₀`, `z ≠ q₀`,
`z ≠ q₁`. -/
theorem unique_single_crossRatio {p₀ q₀ q₁ : OnePoint ℝ}
    (hpq₀ : p₀ ≠ q₀) (hq₀q₁ : q₀ ≠ q₁) (hpq₁ : p₀ ≠ q₁)
    {c : ℝ} (hc_pos : 0 < c) (hc_ne1 : c ≠ 1) :
    (∃ z : OnePoint ℝ, z ≠ p₀ ∧ z ≠ q₀ ∧ z ≠ q₁ ∧ projCrossRatio p₀ z q₀ q₁ = c) ∧
    (∀ z₁ z₂ : OnePoint ℝ,
      projCrossRatio p₀ z₁ q₀ q₁ = c → projCrossRatio p₀ z₂ q₀ q₁ = c → z₁ = z₂) := by
  obtain ⟨M, hM0, hMinf, hM1⟩ := MoebiusCoeff.exists_moebius_triple hpq₀ hq₀q₁ hpq₁
  have hcinv_pos : 0 < c⁻¹ := inv_pos.mpr hc_pos
  have hcinv_ne1 : c⁻¹ ≠ 1 := inv_ne_one.mpr hc_ne1
  let w₀ : ℝ := 1 - c⁻¹
  have hw₀_ne0 : w₀ ≠ 0 := sub_ne_zero.mpr hcinv_ne1.symm
  have hw₀_ne1 : w₀ ≠ 1 := by dsimp [w₀]; linarith
  have hcr_w₀ : projCrossRatio (0 : ℝ) (w₀ : OnePoint ℝ) ∞ (1 : ℝ) = c := by
    rw [projCrossRatio_zero_coe_infty_one]
    dsimp only [w₀]; field_simp [hc_pos.ne']; ring
  refine ⟨⟨M.inv.act (w₀ : ℝ), ?_, ?_, ?_, ?_⟩, fun z₁ z₂ hz₁ hz₂ ↦ ?_⟩
  · intro heq
    have h := congrArg M.act heq
    rw [MoebiusCoeff.act_inv_right, hM0] at h
    exact hw₀_ne0 (OnePoint.coe_eq_coe.mp h)
  · intro heq
    have h := congrArg M.act heq
    rw [MoebiusCoeff.act_inv_right, hMinf] at h
    exact OnePoint.coe_ne_infty w₀ h
  · intro heq
    have h := congrArg M.act heq
    rw [MoebiusCoeff.act_inv_right, hM1] at h
    exact hw₀_ne1 (OnePoint.coe_eq_coe.mp h)
  · rw [← M.projCrossRatio_act, hM0, hMinf, hM1, MoebiusCoeff.act_inv_right]
    exact hcr_w₀
  · have hsolve : ∀ z : OnePoint ℝ, projCrossRatio p₀ z q₀ q₁ = c → M.act z = (w₀ : ℝ) := by
      intro z hz
      rw [← M.projCrossRatio_act, hM0, hMinf, hM1] at hz
      induction hMz : M.act z using OnePoint.rec with
      | infty =>
        rw [hMz, projCrossRatio_infty_mid] at hz
        exact absurd hz.symm hc_pos.ne'
      | coe w =>
        rw [hMz, projCrossRatio_zero_coe_infty_one] at hz
        have h1mw : 1 - w ≠ 0 := fun h0 ↦ hc_pos.ne' (by rw [← hz, h0, div_zero])
        congr 1
        dsimp only [w₀]
        have h1 : 1 - w = c⁻¹ := by
          rw [inv_eq_one_div]; field_simp [h1mw, hc_pos.ne'] at hz ⊢; linarith
        linarith
    exact M.act_injective ((hsolve z₁ hz₁).trans (hsolve z₂ hz₂).symm)

/-- Telescoping product of `projCrossRatio p₀ p₁ (ψ v.castSucc) (ψ v.succ)` over all `v : Fin l`
when `p₀ ≠ ψ j`, `p₁ ≠ ψ j` for every `j : Fin (l + 1)` (`6v_perm4.tex:1099-1100`). -/
theorem prod_all_projCrossRatio_eq {l : ℕ}
    (p₀ p₁ : OnePoint ℝ) (ψ : Fin (l + 1) → OnePoint ℝ)
    (hne₀ : ∀ j : Fin (l + 1), p₀ ≠ ψ j) (hne₁ : ∀ j : Fin (l + 1), p₁ ≠ ψ j) :
    (∏ v : Fin l, projCrossRatio p₀ p₁ (ψ v.castSucc) (ψ v.succ)) =
      projCrossRatio p₀ p₁ (ψ 0) (ψ (Fin.last l)) := by
  let f : Fin (l + 1) → ℝ := fun j ↦ projDet (ψ j) p₀ / projDet (ψ j) p₁
  have hf_ne : ∀ j : Fin (l + 1), f j ≠ 0 := fun j ↦
    div_ne_zero (projDet_ne_zero_iff.mpr (hne₀ j).symm)
      (projDet_ne_zero_iff.mpr (hne₁ j).symm)
  have hterm : ∀ v : Fin l,
      projCrossRatio p₀ p₁ (ψ v.castSucc) (ψ v.succ) = f v.succ / f v.castSucc := fun v ↦ by
    have hd00 := projDet_ne_zero_iff.mpr (hne₀ v.castSucc).symm
    have hd10 := projDet_ne_zero_iff.mpr (hne₁ v.castSucc).symm
    have hd11 := projDet_ne_zero_iff.mpr (hne₁ v.succ).symm
    rw [projCrossRatio_def]
    dsimp only [f]
    field_simp [hd00, hd10, hd11]
  simp_rw [hterm]
  have htel : ∀ (m : ℕ) (hm : m ≤ l),
      (∏ j : Fin m, f ⟨j.val + 1, by omega⟩ / f ⟨j.val, by omega⟩) =
        f ⟨m, by omega⟩ / f 0 := by
    intro m
    induction m with
    | zero => intro _; exact (div_self (hf_ne 0)).symm
    | succ m ih =>
      intro hm
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      have hfm := hf_ne ⟨m, by omega⟩
      have hf0 := hf_ne 0
      change (f ⟨m, by omega⟩ / f 0) *
          (f ⟨m + 1, Nat.succ_lt_succ hm⟩ / f ⟨m, by omega⟩) =
        f ⟨m + 1, Nat.succ_lt_succ hm⟩ / f 0
      field_simp [hfm, hf0]
  have h := htel l le_rfl
  have hl_eq : (⟨l, Nat.lt_succ_self l⟩ : Fin (l + 1)) = Fin.last l := rfl
  rw [hl_eq] at h
  have hprod_eq : (∏ v : Fin l, f v.succ / f v.castSucc) = f (Fin.last l) / f 0 := h
  rw [hprod_eq, projCrossRatio_def]
  have hd00 := projDet_ne_zero_iff.mpr (hne₀ 0).symm
  have hd10 := projDet_ne_zero_iff.mpr (hne₁ 0).symm
  have hd1l := projDet_ne_zero_iff.mpr (hne₁ (Fin.last l)).symm
  dsimp only [f]
  field_simp [hd00, hd10, hd1l]

/-! ### 3. Core Inductive Reduction Steps (`6v_perm4.tex:1079-1115`) -/

/-- Core inductive step for `removeLastCol` (`6v_perm4.tex:1079-1095`, `eq_x32`). -/
theorem step_removeLastCol {k l : ℕ} (hk : 0 < k) {r : ℝ} (hr : r ≠ 0)
    {I : Matrix (Fin (k + 1)) (Fin l) Bool} (hconv : IsConvexArray I)
    (v₀ : Fin l) (huniq : ∀ v : Fin l, I (Fin.last k) v = true ↔ v = v₀)
    (hrem_conv : IsConvexArray (deleteCol I (Fin.last k)))
    (ih : ∀ (x' : RealGrid k) (y' : RealGrid l),
      IsNonDegenerate x' y' (deleteCol I (Fin.last k)) →
      (∃ φ' ψ', IsAlgebraicCrossRatioSolution r x' y' (deleteCol I (Fin.last k)) φ' ψ' ∧
        ∀ u v, deleteCol I (Fin.last k) u v = true →
          0 < projCrossRatio (φ' u.castSucc) (φ' u.succ) (ψ' v.castSucc) (ψ' v.succ)) ∧
      (∀ φ₁' ψ₁' φ₂' ψ₂',
        IsAlgebraicCrossRatioSolution r x' y' (deleteCol I (Fin.last k)) φ₁' ψ₁' →
        IsAlgebraicCrossRatioSolution r x' y' (deleteCol I (Fin.last k)) φ₂' ψ₂' →
        ∃ M : MoebiusCoeff,
          (∀ i, φ₂' i = M.act (φ₁' i)) ∧ (∀ j, ψ₂' j = M.act (ψ₁' j))))
    (x : RealGrid (k + 1)) (y : RealGrid l) (hnd : IsNonDegenerate x y I) :
    (∃ φ ψ, IsAlgebraicCrossRatioSolution r x y I φ ψ ∧
      ∀ u v, I u v = true →
        0 < projCrossRatio (φ u.castSucc) (φ u.succ) (ψ v.castSucc) (ψ v.succ)) ∧
    (∀ φ₁ ψ₁ φ₂ ψ₂,
      IsAlgebraicCrossRatioSolution r x y I φ₁ ψ₁ →
      IsAlgebraicCrossRatioSolution r x y I φ₂ ψ₂ →
      ∃ M : MoebiusCoeff,
        (∀ i, φ₂ i = M.act (φ₁ i)) ∧ (∀ j, ψ₂ j = M.act (ψ₁ j))) := by
  obtain ⟨B, hB0, hBpos, hrow, hcol⟩ := hnd
  have hB_last_zero : ∀ v ≠ v₀, B (Fin.last k) v = 0 := fun v hne ↦
    le_antisymm (le_of_not_gt fun hp ↦ hne ((huniq v).mp ((hBpos _ v).mp hp))) (hB0 _ v)
  have hB_last_v₀ : B (Fin.last k) v₀ = x.step (Fin.last k) := by
    rw [← hrow (Fin.last k), Finset.sum_eq_single v₀]
    · intro v _ hne; exact hB_last_zero v hne
    · intro hno; exact absurd (Finset.mem_univ v₀) hno
  let I' := deleteCol I (Fin.last k)
  obtain ⟨u₁, hu₁_act⟩ := hrem_conv.exists_row v₀
  have hBu₁_pos : 0 < B u₁.castSucc v₀ :=
    (hBpos u₁.castSucc v₀).mpr (by simpa [I', Fin.succAbove_last] using hu₁_act)
  have hstep_gt : x.step (Fin.last k) < y.step v₀ := by
    rw [← hcol v₀, Fin.sum_univ_castSucc, hB_last_v₀]
    have hsum_pos : 0 < ∑ u : Fin k, B u.castSucc v₀ :=
      lt_of_lt_of_le hBu₁_pos
        (Finset.single_le_sum (fun u _ ↦ hB0 u.castSucc v₀) (Finset.mem_univ u₁))
    linarith
  let x' : RealGrid k :=
    { pts := fun i ↦ x i.castSucc
      strictMono := fun _ _ hij ↦ x.strictMono (Fin.castSucc_lt_castSucc_iff.mpr hij) }
  let δ := x.step (Fin.last k)
  let y' : RealGrid l :=
    { pts := fun j ↦ if j ≤ v₀.castSucc then y j else y j - δ
      strictMono := by
        intro j₁ j₂ hj12
        dsimp only
        split_ifs with h1 h2 h2
        · exact y.strictMono hj12
        · push Not at h2
          by_cases hj1_eq : j₁ = v₀.castSucc
          · subst hj1_eq
            have hv₀_succ_le : v₀.succ ≤ j₂ := Fin.le_def.mpr (by
              have := Fin.lt_def.mp h2; simp only [Fin.val_succ, Fin.val_castSucc] at *; omega)
            have hle_y : y v₀.succ ≤ y j₂ := y.monotone hv₀_succ_le
            have hstep_v₀ : y v₀.succ - y v₀.castSucc = y.step v₀ :=
              (RealGrid.step_def y v₀).symm
            linarith [hstep_gt]
          · have hj1_lt : j₁ < v₀.castSucc := lt_of_le_of_ne h1 hj1_eq
            have hv₀_succ_le : v₀.succ ≤ j₂ := Fin.le_def.mpr (by
              have := Fin.lt_def.mp h2; simp only [Fin.val_succ, Fin.val_castSucc] at *; omega)
            have h1' : y j₁ < y v₀.castSucc := y.strictMono hj1_lt
            have h2' : y v₀.succ ≤ y j₂ := y.monotone hv₀_succ_le
            have hstep_v₀ : y v₀.succ - y v₀.castSucc = y.step v₀ :=
              (RealGrid.step_def y v₀).symm
            linarith [hstep_gt]
        · exfalso; exact h1 (hj12.le.trans h2)
        · linarith [y.strictMono hj12] }
  have hx'_step : ∀ u : Fin k, x'.step u = x.step u.castSucc := fun _ ↦ rfl
  have hy'_step : ∀ v : Fin l, y'.step v = if v = v₀ then y.step v₀ - δ else y.step v := by
    intro v
    rw [RealGrid.step_def]
    change (if v.succ ≤ v₀.castSucc then y v.succ else y v.succ - δ) -
        (if v.castSucc ≤ v₀.castSucc then y v.castSucc else y v.castSucc - δ) =
      if v = v₀ then y.step v₀ - δ else y.step v
    by_cases hv : v = v₀
    · subst hv
      have h1 : ¬ v.succ ≤ v.castSucc := not_le.mpr v.castSucc_lt_succ
      simp only [le_rfl, h1, ↓reduceIte, RealGrid.step_def]; ring
    · rcases lt_or_gt_of_ne hv with hlt | hgt
      · have h1 : v.succ ≤ v₀.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
        have h2 : v.castSucc ≤ v₀.castSucc := v.castSucc_lt_succ.le.trans h1
        simp only [h1, h2, hv, ↓reduceIte, RealGrid.step_def]
      · have h1 : ¬ v.castSucc ≤ v₀.castSucc :=
          not_le.mpr (Fin.castSucc_lt_castSucc_iff.mpr hgt)
        have h2 : ¬ v.succ ≤ v₀.castSucc :=
          fun hle ↦ h1 (v.castSucc_lt_succ.le.trans hle)
        simp only [h1, h2, hv, ↓reduceIte, RealGrid.step_def]; ring
  have hnd' : IsNonDegenerate x' y' I' := by
    refine ⟨Matrix.of fun u v ↦ B u.castSucc v, fun u v ↦ hB0 u.castSucc v,
      fun u v ↦ by simpa [I', Fin.succAbove_last] using hBpos u.castSucc v,
      fun u ↦ hrow u.castSucc, fun v ↦ ?_⟩
    rw [hy'_step v]
    have hc := hcol v
    rw [Fin.sum_univ_castSucc] at hc
    by_cases hv : v = v₀
    · subst hv; simp only [↓reduceIte]; dsimp only [Matrix.of_apply, δ]; linarith [hB_last_v₀]
    · simp only [hv, ↓reduceIte]
      have hz := hB_last_zero v hv
      dsimp only [Matrix.of_apply]; linarith
  let u_prev : Fin k := ⟨k - 1, by omega⟩
  have hu_prev_succ : u_prev.succ = Fin.last k := Fin.ext (by dsimp [u_prev]; omega)
  have hI'_prev_v₀ : I' u_prev v₀ = true := by
    have h1 : I u₁.castSucc v₀ = true := by simpa [I', Fin.succAbove_last] using hu₁_act
    have h2 : I (Fin.last k) v₀ = true := (huniq v₀).mpr rfl
    have hle1 : u₁.castSucc ≤ u_prev.castSucc := Fin.castSucc_le_castSucc_iff.mpr
      (Fin.le_def.mpr (by dsimp [u_prev]; have := u₁.isLt; omega))
    have hle2 : u_prev.castSucc ≤ Fin.last k := Fin.le_last _
    simpa [I', Fin.succAbove_last] using hconv.row_mem_of_le hle1 hle2 h1 h2
  obtain ⟨⟨φ', ψ', hsol', hpos'⟩, huniq'⟩ := ih x' y' hnd'
  have hψ_v₀_ne : ∀ {φ_a : Fin (k + 1) → OnePoint ℝ} {ψ_a : Fin (l + 1) → OnePoint ℝ},
      IsAlgebraicCrossRatioSolution r x' y' I' φ_a ψ_a →
      ψ_a v₀.castSucc ≠ ψ_a v₀.succ := by
    intro φ_a ψ_a hsa heq
    have hprod1 : (∏ u : Fin k, if I' u v₀ = true then
        projCrossRatio (φ_a u.castSucc) (φ_a u.succ) (ψ_a v₀.castSucc) (ψ_a v₀.succ) else 1) =
        1 := by
      refine Finset.prod_eq_one fun u _ ↦ ?_
      by_cases hIu : I' u v₀ = true
      · simp only [hIu, ↓reduceIte, heq, projCrossRatio_def]
        obtain ⟨_, h2, _, h4⟩ := hsa.1 u v₀ hIu
        exact div_self (mul_ne_zero (projDet_ne_zero_iff.mpr h2.symm)
          (projDet_ne_zero_iff.mpr h4.symm))
      · simp [hIu]
    have hexp_ne1 : Real.exp (r * y'.step v₀) ≠ 1 :=
      exp_ne_one_of_ne_zero (mul_ne_zero hr (y'.step_pos v₀).ne')
    exact hexp_ne1 ((hsa.2.2 v₀).trans hprod1)
  have hrestrict : ∀ {φ_a : Fin (k + 2) → OnePoint ℝ} {ψ_a : Fin (l + 1) → OnePoint ℝ},
      IsAlgebraicCrossRatioSolution r x y I φ_a ψ_a →
      IsAlgebraicCrossRatioSolution r x' y' I' (fun i ↦ φ_a i.castSucc) ψ_a ∧
        projCrossRatio (φ_a (Fin.last k).castSucc) (φ_a (Fin.last (k + 1)))
          (ψ_a v₀.castSucc) (ψ_a v₀.succ) = Real.exp (r * δ) := by
    intro φ_a ψ_a hsa
    have hlast_eq : Real.exp (r * δ) =
        projCrossRatio (φ_a (Fin.last k).castSucc) (φ_a (Fin.last (k + 1)))
          (ψ_a v₀.castSucc) (ψ_a v₀.succ) := by
      have hp := hsa.2.1 (Fin.last k)
      rw [Finset.prod_eq_single v₀] at hp
      · have hIv₀ : I (Fin.last k) v₀ = true := (huniq v₀).mpr rfl
        simpa only [hIv₀, ↓reduceIte, Fin.succ_last] using hp
      · intro v _ hne
        have hIf : I (Fin.last k) v = false :=
          Bool.eq_false_iff.mpr fun ht ↦ hne ((huniq v).mp ht)
        simp [hIf]
      · intro hno; exact absurd (Finset.mem_univ v₀) hno
    refine ⟨⟨fun u v hIu ↦ ?_, fun u ↦ ?_, fun v ↦ ?_⟩, hlast_eq.symm⟩
    · have hIuv : I u.castSucc v = true := by simpa [I', Fin.succAbove_last] using hIu
      have hcs : u.succ.castSucc = u.castSucc.succ := rfl
      dsimp only; rw [hcs]
      exact hsa.1 u.castSucc v hIuv
    · have hp := hsa.2.1 u.castSucc
      rw [hx'_step]
      refine hp.trans (Finset.prod_congr rfl fun v _ ↦ ?_)
      have hiff : I u.castSucc v = I' u v := by simp [I', Fin.succAbove_last]
      rw [hiff]; rfl
    · have hp := hsa.2.2 v
      rw [Fin.prod_univ_castSucc] at hp
      rw [hy'_step v]
      by_cases hv : v = v₀
      · subst hv
        simp only [↓reduceIte]
        have hIv₀ : I (Fin.last k) v = true := (huniq v).mpr rfl
        simp only [hIv₀, ↓reduceIte, Fin.succ_last, ← hlast_eq] at hp
        have hexp_sub : Real.exp (r * (y.step v - δ)) =
            Real.exp (r * y.step v) / Real.exp (r * δ) := by
          rw [mul_sub, Real.exp_sub]
        rw [hexp_sub, hp, mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
        refine Finset.prod_congr rfl fun u _ ↦ ?_
        have hiff : I u.castSucc v = I' u v := by simp [I', Fin.succAbove_last]
        rw [hiff]; rfl
      · simp only [hv, ↓reduceIte]
        have hIf : I (Fin.last k) v = false :=
          Bool.eq_false_iff.mpr fun ht ↦ hv ((huniq v).mp ht)
        simp only [hIf, Bool.false_eq_true, ↓reduceIte, mul_one] at hp
        refine hp.trans (Finset.prod_congr rfl fun u _ ↦ ?_)
        have hiff : I u.castSucc v = I' u v := by simp [I', Fin.succAbove_last]
        rw [hiff]; rfl
  refine ⟨?_, ?_⟩
  · obtain ⟨_, _, hp_ne_q0, hp_ne_q1⟩ := hsol'.1 u_prev v₀ hI'_prev_v₀
    rw [hu_prev_succ] at hp_ne_q0 hp_ne_q1
    have hq0_ne_q1 := hψ_v₀_ne hsol'
    have hexp_pos : 0 < Real.exp (r * δ) := Real.exp_pos _
    have hexp_ne1 : Real.exp (r * δ) ≠ 1 :=
      exp_ne_one_of_ne_zero (mul_ne_zero hr (x.step_pos (Fin.last k)).ne')
    obtain ⟨⟨z_last, _, hz_ne0, hz_ne1, hz_cr⟩, _⟩ :=
      unique_single_crossRatio hp_ne_q0 hq0_ne_q1 hp_ne_q1 hexp_pos hexp_ne1
    let φ : Fin (k + 2) → OnePoint ℝ := Fin.snoc φ' z_last
    refine ⟨φ, ψ', ⟨fun u v hIuv ↦ ?_, fun u ↦ ?_, fun v ↦ ?_⟩, fun u v hIuv ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun u' hu' ↦ ?_) u hIuv
      · intro hlast_v
        have hv : v = v₀ := (huniq v).mp hlast_v
        subst hv
        dsimp only [φ]
        rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
        exact ⟨hp_ne_q0, hp_ne_q1, hz_ne0, hz_ne1⟩
      · dsimp only [φ]
        have hcs : u'.castSucc.succ = u'.succ.castSucc := rfl
        rw [Fin.snoc_castSucc, hcs, Fin.snoc_castSucc]
        exact hsol'.1 u' v (by simpa [I', Fin.succAbove_last] using hu')
    · refine Fin.lastCases ?_ (fun u' ↦ ?_) u
      · rw [Finset.prod_eq_single v₀]
        · have hIv₀ : I (Fin.last k) v₀ = true := (huniq v₀).mpr rfl
          dsimp only [φ, δ] at hz_cr ⊢
          rw [hIv₀, ite_eq_left rfl, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hz_cr]
        · intro v _ hne
          have hIf : I (Fin.last k) v = false :=
            Bool.eq_false_iff.mpr fun ht ↦ hne ((huniq v).mp ht)
          simp [hIf]
        · intro hno; exact absurd (Finset.mem_univ v₀) hno
      · rw [← hx'_step u', hsol'.2.1 u']
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        dsimp only [φ]
        have hcs : u'.castSucc.succ = u'.succ.castSucc := rfl
        rw [Fin.snoc_castSucc, hcs, Fin.snoc_castSucc]
        simp only [deleteCol_apply, Fin.succAbove_last]
    · rw [Fin.prod_univ_castSucc]
      have hp' := hsol'.2.2 v
      rw [hy'_step v] at hp'
      have hprod_eq : (∏ u' : Fin k, if I u'.castSucc v = true then
          projCrossRatio (φ u'.castSucc.castSucc) (φ u'.castSucc.succ)
            (ψ' v.castSucc) (ψ' v.succ) else 1) =
          ∏ u' : Fin k, if deleteCol I (Fin.last k) u' v = true then
            projCrossRatio (φ' u'.castSucc) (φ' u'.succ) (ψ' v.castSucc) (ψ' v.succ) else 1 := by
        refine Finset.prod_congr rfl fun u' _ ↦ ?_
        dsimp only [φ]
        have hcs : u'.castSucc.succ = u'.succ.castSucc := rfl
        rw [Fin.snoc_castSucc, hcs, Fin.snoc_castSucc]
        simp only [deleteCol_apply, Fin.succAbove_last]
      rw [hprod_eq, ← hp']
      by_cases hv : v = v₀
      · subst hv
        have hIv₀ : I (Fin.last k) v = true := (huniq v).mpr rfl
        dsimp only [φ]
        rw [ite_eq_left rfl, hIv₀, ite_eq_left rfl, Fin.snoc_castSucc, Fin.succ_last,
          Fin.snoc_last, hz_cr, ← Real.exp_add]
        congr 1; ring
      · have hIf : I (Fin.last k) v = false :=
          Bool.eq_false_iff.mpr fun ht ↦ hv ((huniq v).mp ht)
        simp [hv, hIf]
    · refine Fin.lastCases ?_ (fun u' hu' ↦ ?_) u hIuv
      · intro hlast_v
        have hv : v = v₀ := (huniq v).mp hlast_v
        subst hv
        dsimp only [φ]
        rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hz_cr]
        exact hexp_pos
      · dsimp only [φ]
        have hcs : u'.castSucc.succ = u'.succ.castSucc := rfl
        rw [Fin.snoc_castSucc, hcs, Fin.snoc_castSucc]
        exact hpos' u' v (by simpa [I', Fin.succAbove_last] using hu')
  · intro φ₁ ψ₁ φ₂ ψ₂ hs₁ hs₂
    obtain ⟨hs₁', hcr₁⟩ := hrestrict hs₁
    obtain ⟨hs₂', hcr₂⟩ := hrestrict hs₂
    obtain ⟨M, hMφ, hMψ⟩ := huniq' _ _ _ _ hs₁' hs₂'
    refine ⟨M, fun i ↦ ?_, hMψ⟩
    refine Fin.lastCases ?_ (fun i' ↦ hMφ i') i
    obtain ⟨_, _, hp2_q0, hp2_q1⟩ := hs₂'.1 u_prev v₀ hI'_prev_v₀
    rw [hu_prev_succ] at hp2_q0 hp2_q1
    have hq2_ne := hψ_v₀_ne hs₂'
    have hexp_pos : 0 < Real.exp (r * δ) := Real.exp_pos _
    have hexp_ne1 : Real.exp (r * δ) ≠ 1 :=
      exp_ne_one_of_ne_zero (mul_ne_zero hr (x.step_pos (Fin.last k)).ne')
    have huniq_z := (unique_single_crossRatio hp2_q0 hq2_ne hp2_q1 hexp_pos hexp_ne1).2
    have hcr₁_M : projCrossRatio (φ₂ (Fin.last k).castSucc) (M.act (φ₁ (Fin.last (k + 1))))
        (ψ₂ v₀.castSucc) (ψ₂ v₀.succ) = Real.exp (r * δ) := by
      rw [hMφ (Fin.last k), hMψ v₀.castSucc, hMψ v₀.succ, M.projCrossRatio_act]
      exact hcr₁
    exact huniq_z _ _ hcr₂ hcr₁_M

/-- Core inductive step for `mergeFullCols` (`6v_perm4.tex:1097-1115`, `eq_x33`–`eq_x36`). -/
theorem step_mergeFullCols {k l : ℕ} (hl : 0 < l) {r : ℝ} (hr : r ≠ 0)
    {I : Matrix (Fin (k + 1)) (Fin l) Bool}
    (u₀ : Fin k) (hfull₁ : ∀ v : Fin l, I u₀.castSucc v = true)
    (hfull₂ : ∀ v : Fin l, I u₀.succ v = true)
    (ih : ∀ (x' : RealGrid k) (y : RealGrid l),
      IsNonDegenerate x' y (deleteCol I u₀.succ) →
      (∃ φ' ψ', IsAlgebraicCrossRatioSolution r x' y (deleteCol I u₀.succ) φ' ψ' ∧
        ∀ u v, deleteCol I u₀.succ u v = true →
          0 < projCrossRatio (φ' u.castSucc) (φ' u.succ) (ψ' v.castSucc) (ψ' v.succ)) ∧
      (∀ φ₁' ψ₁' φ₂' ψ₂',
        IsAlgebraicCrossRatioSolution r x' y (deleteCol I u₀.succ) φ₁' ψ₁' →
        IsAlgebraicCrossRatioSolution r x' y (deleteCol I u₀.succ) φ₂' ψ₂' →
        ∃ M : MoebiusCoeff,
          (∀ i, φ₂' i = M.act (φ₁' i)) ∧ (∀ j, ψ₂' j = M.act (ψ₁' j))))
    (x : RealGrid (k + 1)) (y : RealGrid l) (hnd : IsNonDegenerate x y I) :
    (∃ φ ψ, IsAlgebraicCrossRatioSolution r x y I φ ψ ∧
      ∀ u v, I u v = true →
        0 < projCrossRatio (φ u.castSucc) (φ u.succ) (ψ v.castSucc) (ψ v.succ)) ∧
    (∀ φ₁ ψ₁ φ₂ ψ₂,
      IsAlgebraicCrossRatioSolution r x y I φ₁ ψ₁ →
      IsAlgebraicCrossRatioSolution r x y I φ₂ ψ₂ →
      ∃ M : MoebiusCoeff,
        (∀ i, φ₂ i = M.act (φ₁ i)) ∧ (∀ j, ψ₂ j = M.act (ψ₁ j))) := by
  let I' := deleteCol I u₀.succ
  have hI'_u₀ : ∀ v : Fin l, I' u₀ v = true := fun v ↦ by
    have hlt : u₀.castSucc < u₀.succ := u₀.castSucc_lt_succ
    simpa only [I', deleteCol_apply, Fin.succAbove_of_castSucc_lt _ _ hlt] using hfull₁ v
  let p_mid : Fin (k + 2) := u₀.succ.castSucc
  let x' : RealGrid k :=
    { pts := fun i ↦ x (p_mid.succAbove i)
      strictMono := x.strictMono.comp (Fin.strictMono_succAbove p_mid) }
  have hidx_lt : ∀ {u : Fin k}, u < u₀ →
      p_mid.succAbove u.castSucc = u.castSucc.castSucc ∧
      p_mid.succAbove u.succ = u.castSucc.succ := by
    intro u hlt
    have h1 : u.castSucc.castSucc < p_mid :=
      Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_succ_iff.mpr hlt.le)
    have h2 : u.succ.castSucc < p_mid :=
      Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mpr hlt)
    exact ⟨Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2⟩
  have hidx_eq :
      p_mid.succAbove u₀.castSucc = u₀.castSucc.castSucc ∧
      p_mid.succAbove u₀.succ = u₀.succ.succ := by
    have h1 : u₀.castSucc.castSucc < p_mid :=
      Fin.castSucc_lt_castSucc_iff.mpr u₀.castSucc_lt_succ
    have h2 : p_mid ≤ u₀.succ.castSucc := le_rfl
    exact ⟨Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2⟩
  have hidx_gt : ∀ {u : Fin k}, u₀ < u →
      p_mid.succAbove u.castSucc = u.succ.castSucc ∧
      p_mid.succAbove u.succ = u.succ.succ := by
    intro u hgt
    have h1 : p_mid ≤ u.castSucc.castSucc :=
      Fin.castSucc_le_castSucc_iff.mpr (Fin.succ_le_castSucc_iff.mpr hgt)
    have h2 : p_mid ≤ u.succ.castSucc :=
      Fin.castSucc_le_castSucc_iff.mpr (Fin.succ_le_succ_iff.mpr hgt.le)
    exact ⟨Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2⟩
  have hx'_step_u₀ : x'.step u₀ = x.step u₀.castSucc + x.step u₀.succ := by
    rw [RealGrid.step_def, RealGrid.step_def, RealGrid.step_def]
    change x (p_mid.succAbove u₀.succ) - x (p_mid.succAbove u₀.castSucc) =
      (x u₀.castSucc.succ - x u₀.castSucc.castSucc) + (x u₀.succ.succ - x u₀.succ.castSucc)
    rw [hidx_eq.1, hidx_eq.2]
    have hmid_eq : u₀.castSucc.succ = u₀.succ.castSucc := rfl
    rw [hmid_eq]; ring
  have hnd' : IsNonDegenerate x' y I' := by
    obtain ⟨B, hB0, hBpos, hrow, hcol⟩ := hnd
    let B' : Matrix (Fin k) (Fin l) ℝ := Matrix.of fun u v ↦
      if u = u₀ then B u₀.castSucc v + B u₀.succ v else B (u₀.succ.succAbove u) v
    refine ⟨B', fun u v ↦ ?_, fun u v ↦ ?_, fun u ↦ ?_, fun v ↦ ?_⟩
    · dsimp only [B', Matrix.of_apply]; split_ifs
      · exact add_nonneg (hB0 _ v) (hB0 _ v)
      · exact hB0 _ v
    · dsimp only [B', Matrix.of_apply]; split_ifs with hu
      · subst hu
        rw [hI'_u₀ v]
        exact ⟨fun _ ↦ rfl, fun _ ↦ add_pos ((hBpos _ v).mpr (hfull₁ v))
          ((hBpos _ v).mpr (hfull₂ v))⟩
      · exact hBpos (u₀.succ.succAbove u) v
    · dsimp only [B', Matrix.of_apply]
      by_cases hu : u = u₀
      · subst hu
        simp only [↓reduceIte, Finset.sum_add_distrib, hrow u.castSucc, hrow u.succ, hx'_step_u₀]
      · simp only [hu, ↓reduceIte, hrow (u₀.succ.succAbove u)]
        rcases lt_or_gt_of_ne hu with hlt | hgt
        · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr hlt.le),
            RealGrid.step_def, RealGrid.step_def]
          change _ = x (p_mid.succAbove u.succ) - x (p_mid.succAbove u.castSucc)
          rw [(hidx_lt hlt).1, (hidx_lt hlt).2]
        · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hgt),
            RealGrid.step_def, RealGrid.step_def]
          change _ = x (p_mid.succAbove u.succ) - x (p_mid.succAbove u.castSucc)
          rw [(hidx_gt hgt).1, (hidx_gt hgt).2]
    · rw [← hcol v, Fin.sum_univ_succAbove (fun u ↦ B u v) u₀.succ]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ u₀)]
      dsimp only [B', Matrix.of_apply]
      simp only [↓reduceIte]
      have hcast : u₀.succ.succAbove u₀ = u₀.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ u₀.castSucc_lt_succ
      rw [hcast]
      have hrest : (∑ x_1 ∈ Finset.univ.erase u₀,
          if x_1 = u₀ then B u₀.castSucc v + B u₀.succ v else B (u₀.succ.succAbove x_1) v) =
          ∑ x_1 ∈ Finset.univ.erase u₀, B (u₀.succ.succAbove x_1) v :=
        Finset.sum_congr rfl fun u hu_mem ↦ ite_eq_right (Finset.ne_of_mem_erase hu_mem)
      rw [hrest]; ring
  obtain ⟨⟨φ', ψ', hsol', hpos'⟩, huniq'⟩ := ih x' y hnd'
  have hmem_v : ∀ j : Fin (l + 1),
      (∃ v : Fin l, j = v.castSucc) ∨ j = Fin.last l := fun j ↦
    Fin.lastCases (Or.inr rfl) (fun v ↦ Or.inl ⟨v, rfl⟩) j
  have hrestrict : ∀ {φ_a : Fin (k + 2) → OnePoint ℝ} {ψ_a : Fin (l + 1) → OnePoint ℝ},
      IsAlgebraicCrossRatioSolution r x y I φ_a ψ_a →
      IsAlgebraicCrossRatioSolution r x' y I' (fun i ↦ φ_a (p_mid.succAbove i)) ψ_a ∧
        projCrossRatio (φ_a u₀.castSucc.castSucc) (φ_a p_mid)
          (ψ_a 0) (ψ_a (Fin.last l)) = Real.exp (r * x.step u₀.castSucc) := by
    intro φ_a ψ_a hsa
    have hne_0 : ∀ j : Fin (l + 1), φ_a u₀.castSucc.castSucc ≠ ψ_a j := fun j ↦ by
      rcases hmem_v j with ⟨v, rfl⟩ | rfl
      · exact (hsa.1 u₀.castSucc v (hfull₁ v)).1
      · let v_l : Fin l := ⟨l - 1, by omega⟩
        have hl_eq : v_l.succ = Fin.last l := Fin.ext (by dsimp [v_l]; omega)
        rw [← hl_eq]; exact (hsa.1 u₀.castSucc v_l (hfull₁ v_l)).2.1
    have hne_m : ∀ j : Fin (l + 1), φ_a p_mid ≠ ψ_a j := fun j ↦ by
      rcases hmem_v j with ⟨v, rfl⟩ | rfl
      · exact (hsa.1 u₀.succ v (hfull₂ v)).1
      · let v_l : Fin l := ⟨l - 1, by omega⟩
        have hl_eq : v_l.succ = Fin.last l := Fin.ext (by dsimp [v_l]; omega)
        rw [← hl_eq]; exact (hsa.1 u₀.succ v_l (hfull₂ v_l)).2.1
    have hne_2 : ∀ j : Fin (l + 1), φ_a u₀.succ.succ ≠ ψ_a j := fun j ↦ by
      rcases hmem_v j with ⟨v, rfl⟩ | rfl
      · exact (hsa.1 u₀.succ v (hfull₂ v)).2.2.1
      · let v_l : Fin l := ⟨l - 1, by omega⟩
        have hl_eq : v_l.succ = Fin.last l := Fin.ext (by dsimp [v_l]; omega)
        rw [← hl_eq]; exact (hsa.1 u₀.succ v_l (hfull₂ v_l)).2.2.2
    have heq_x33 : Real.exp (r * x.step u₀.castSucc) =
        projCrossRatio (φ_a u₀.castSucc.castSucc) (φ_a p_mid) (ψ_a 0) (ψ_a (Fin.last l)) := by
      have hp := hsa.2.1 u₀.castSucc
      simp only [hfull₁, ↓reduceIte] at hp
      have hm_eq : u₀.castSucc.succ = p_mid := rfl
      rw [hm_eq, prod_all_projCrossRatio_eq _ _ ψ_a hne_0 hne_m] at hp
      exact hp
    have heq_mid2 : Real.exp (r * x.step u₀.succ) =
        projCrossRatio (φ_a p_mid) (φ_a u₀.succ.succ) (ψ_a 0) (ψ_a (Fin.last l)) := by
      have hp := hsa.2.1 u₀.succ
      simp only [hfull₂, ↓reduceIte] at hp
      exact hp.trans (prod_all_projCrossRatio_eq _ _ ψ_a hne_m hne_2)
    have hcr_chain : ∀ (q₀ q₁ : OnePoint ℝ),
        φ_a p_mid ≠ q₀ → φ_a p_mid ≠ q₁ → φ_a u₀.castSucc.castSucc ≠ q₀ →
        φ_a u₀.succ.succ ≠ q₁ →
        projCrossRatio (φ_a u₀.castSucc.castSucc) (φ_a p_mid) q₀ q₁ *
          projCrossRatio (φ_a p_mid) (φ_a u₀.succ.succ) q₀ q₁ =
        projCrossRatio (φ_a u₀.castSucc.castSucc) (φ_a u₀.succ.succ) q₀ q₁ := by
      intro q₀ q₁ hm0 hm1 h00 h21
      have d1 := projDet_ne_zero_iff.mpr hm0.symm
      have d2 := projDet_ne_zero_iff.mpr hm1.symm
      have d3 := projDet_ne_zero_iff.mpr h00.symm
      have d4 := projDet_ne_zero_iff.mpr h21.symm
      rw [projCrossRatio_def, projCrossRatio_def, projCrossRatio_def]
      field_simp [d1, d2, d3, d4]
    refine ⟨⟨fun u v hIu ↦ ?_, fun u ↦ ?_, fun v ↦ ?_⟩, heq_x33.symm⟩
    · dsimp only
      rcases lt_trichotomy u u₀ with hlt | hu_eq | hgt
      · rw [(hidx_lt hlt).1, (hidx_lt hlt).2]
        have h1 : I u.castSucc v = true := by
          simpa [I', Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr hlt.le)]
            using hIu
        exact hsa.1 u.castSucc v h1
      · rw [hu_eq, hidx_eq.1, hidx_eq.2]
        exact ⟨(hsa.1 u₀.castSucc v (hfull₁ v)).1, (hsa.1 u₀.castSucc v (hfull₁ v)).2.1,
          (hsa.1 u₀.succ v (hfull₂ v)).2.2.1, (hsa.1 u₀.succ v (hfull₂ v)).2.2.2⟩
      · rw [(hidx_gt hgt).1, (hidx_gt hgt).2]
        have h1 : I u.succ v = true := by
          simpa [I', Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hgt)]
            using hIu
        exact hsa.1 u.succ v h1
    · dsimp only
      rcases lt_trichotomy u u₀ with hlt | hu_eq | hgt
      · have hst : x'.step u = x.step u.castSucc := by
          rw [RealGrid.step_def, RealGrid.step_def]
          change x (p_mid.succAbove u.succ) - x (p_mid.succAbove u.castSucc) = _
          rw [(hidx_lt hlt).1, (hidx_lt hlt).2]
        rw [hst, hsa.2.1 u.castSucc]
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        rw [(hidx_lt hlt).1, (hidx_lt hlt).2]
        have hIeq : I u.castSucc v = I' u v := by
          simp [I', Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr hlt.le)]
        rw [hIeq]
      · rw [hu_eq, hx'_step_u₀, mul_add, Real.exp_add, heq_x33, heq_mid2,
          hcr_chain (ψ_a 0) (ψ_a (Fin.last l)) (hne_m 0) (hne_m _) (hne_0 0) (hne_2 _)]
        simp only [hI'_u₀, ↓reduceIte]
        rw [hidx_eq.1, hidx_eq.2, prod_all_projCrossRatio_eq _ _ ψ_a hne_0 hne_2]
      · have hst : x'.step u = x.step u.succ := by
          rw [RealGrid.step_def, RealGrid.step_def]
          change x (p_mid.succAbove u.succ) - x (p_mid.succAbove u.castSucc) = _
          rw [(hidx_gt hgt).1, (hidx_gt hgt).2]
        rw [hst, hsa.2.1 u.succ]
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        rw [(hidx_gt hgt).1, (hidx_gt hgt).2]
        have hIeq : I u.succ v = I' u v := by
          simp [I', Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hgt)]
        rw [hIeq]
    · dsimp only
      rw [hsa.2.2 v, Fin.prod_univ_succAbove (fun u : Fin (k + 1) ↦
        if I u v = true then
          projCrossRatio (φ_a u.castSucc) (φ_a u.succ) (ψ_a v.castSucc) (ψ_a v.succ) else 1)
        u₀.succ]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u₀),
        ← Finset.mul_prod_erase Finset.univ
          (fun u : Fin k ↦ if I' u v = true then
            projCrossRatio (φ_a (p_mid.succAbove u.castSucc)) (φ_a (p_mid.succAbove u.succ))
              (ψ_a v.castSucc) (ψ_a v.succ) else 1) (Finset.mem_univ u₀)]
      have hcast : u₀.succ.succAbove u₀ = u₀.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ u₀.castSucc_lt_succ
      rw [hcast, ← mul_assoc]
      congr 1
      · simp only [hfull₂ v, hfull₁ v, hI'_u₀ v, ↓reduceIte]
        rw [hidx_eq.1, hidx_eq.2, mul_comm]
        exact hcr_chain (ψ_a v.castSucc) (ψ_a v.succ)
          (hne_m v.castSucc) (hne_m v.succ) (hne_0 v.castSucc) (hne_2 v.succ)
      · refine Finset.prod_congr rfl fun u hu_m ↦ ?_
        have hne_u : u ≠ u₀ := Finset.ne_of_mem_erase hu_m
        rcases lt_or_gt_of_ne hne_u with hlt | hgt
        · have hc : u₀.succ.succAbove u = u.castSucc :=
            Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr hlt.le)
          simp only [I', deleteCol_apply, hc, (hidx_lt hlt).1, (hidx_lt hlt).2]
        · have hc : u₀.succ.succAbove u = u.succ :=
            Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hgt)
          simp only [I', deleteCol_apply, hc, (hidx_gt hgt).1, (hidx_gt hgt).2]
  refine ⟨?_, ?_⟩
  · let v_last : Fin l := ⟨l - 1, by omega⟩
    have hv_last_s : v_last.succ = Fin.last l := Fin.ext (by dsimp [v_last]; omega)
    have hne0_all : ∀ j : Fin (l + 1), φ' u₀.castSucc ≠ ψ' j := fun j ↦ by
      rcases hmem_v j with ⟨v, rfl⟩ | rfl
      · exact (hsol'.1 u₀ v (hI'_u₀ v)).1
      · rw [← hv_last_s]; exact (hsol'.1 u₀ v_last (hI'_u₀ v_last)).2.1
    have hne1_all : ∀ j : Fin (l + 1), φ' u₀.succ ≠ ψ' j := fun j ↦ by
      rcases hmem_v j with ⟨v, rfl⟩ | rfl
      · exact (hsol'.1 u₀ v (hI'_u₀ v)).2.2.1
      · rw [← hv_last_s]; exact (hsol'.1 u₀ v_last (hI'_u₀ v_last)).2.2.2
    have hcr_u₀ : Real.exp (r * x'.step u₀) =
        projCrossRatio (φ' u₀.castSucc) (φ' u₀.succ) (ψ' 0) (ψ' (Fin.last l)) := by
      have hp := hsol'.2.1 u₀
      change Real.exp (r * x'.step u₀) =
        ∏ v : Fin l, if I' u₀ v = true then
          projCrossRatio (φ' u₀.castSucc) (φ' u₀.succ) (ψ' v.castSucc) (ψ' v.succ) else 1 at hp
      simp only [hI'_u₀, ↓reduceIte] at hp
      exact hp.trans (prod_all_projCrossRatio_eq _ _ ψ' hne0_all hne1_all)
    have hψ0_nel : ψ' 0 ≠ ψ' (Fin.last l) := by
      intro heq
      rw [heq, projCrossRatio_def] at hcr_u₀
      have hd1 := projDet_ne_zero_iff.mpr (hne0_all (Fin.last l)).symm
      have hd2 := projDet_ne_zero_iff.mpr (hne1_all (Fin.last l)).symm
      rw [div_self (mul_ne_zero hd1 hd2)] at hcr_u₀
      exact exp_ne_one_of_ne_zero (mul_ne_zero hr (x'.step_pos u₀).ne') hcr_u₀
    obtain ⟨N, hN0, hNinf, hN1⟩ :=
      MoebiusCoeff.exists_moebius_triple (hne0_all 0) hψ0_nel (hne0_all (Fin.last l))
    let Δ₁ := x.step u₀.castSucc
    let Δ₂ := x.step u₀.succ
    have hΔ₁_pos : 0 < Δ₁ := x.step_pos u₀.castSucc
    have hΔ₂_pos : 0 < Δ₂ := x.step_pos u₀.succ
    let P : ℝ := 1 - Real.exp (-r * (Δ₁ + Δ₂))
    let w_mid : ℝ := 1 - Real.exp (-r * Δ₁)
    have hNP : N.act (φ' u₀.succ) = (P : OnePoint ℝ) := by
      rw [← N.projCrossRatio_act, hN0, hNinf, hN1] at hcr_u₀
      induction hNφ : N.act (φ' u₀.succ) using OnePoint.rec with
      | infty =>
        rw [hNφ, projCrossRatio_infty_mid] at hcr_u₀
        exact absurd hcr_u₀ (Real.exp_pos _).ne'
      | coe w =>
        rw [hNφ, projCrossRatio_zero_coe_infty_one] at hcr_u₀
        have h1mw : 1 - w ≠ 0 := fun h0 ↦ (Real.exp_pos _).ne' (by rw [hcr_u₀, h0, div_zero])
        congr 1
        have hstep_sum : x'.step u₀ = Δ₁ + Δ₂ := hx'_step_u₀
        rw [hstep_sum] at hcr_u₀
        have h1 : 1 - w = Real.exp (-r * (Δ₁ + Δ₂)) := by
          have hexp_inv : 1 / Real.exp (r * (Δ₁ + Δ₂)) = Real.exp (-r * (Δ₁ + Δ₂)) := by
            rw [one_div, ← Real.exp_neg]; ring_nf
          rw [← hexp_inv]
          field_simp [(Real.exp_pos _).ne', h1mw] at hcr_u₀ ⊢
          linarith
        dsimp only [P]; linarith
    have hψ_outside : ∀ j : Fin (l + 1),
        N.act (ψ' j) = ∞ ∨ ∃ q : ℝ, N.act (ψ' j) = (q : OnePoint ℝ) ∧ 0 < q * (q - P) := by
      intro j
      have hind : ∀ (d : ℕ) (jd : Fin (l + 1)), jd.val = d →
          N.act (ψ' jd) = ∞ ∨ ∃ q : ℝ, N.act (ψ' jd) = (q : OnePoint ℝ) ∧ 0 < q * (q - P) := by
        intro d
        induction d with
        | zero =>
          intro jd hjd
          have heq : jd = 0 := Fin.ext hjd
          rw [heq, hNinf]; exact Or.inl rfl
        | succ d ih_d =>
          intro jd hjd
          let v : Fin l := ⟨d, by have := jd.isLt; omega⟩
          have hjd_eq : jd = v.succ := Fin.ext (by dsimp [v]; omega)
          rw [hjd_eq]
          have hcr_pos := hpos' u₀ v (hI'_u₀ v)
          rw [← N.projCrossRatio_act, hN0, hNP] at hcr_pos
          by_cases hinf_succ : N.act (ψ' v.succ) = ∞
          · exact Or.inl hinf_succ
          · induction hq_s : N.act (ψ' v.succ) using OnePoint.rec with
            | infty => exact absurd hq_s hinf_succ
            | coe qs =>
              refine Or.inr ⟨qs, rfl, ?_⟩
              rw [hq_s] at hcr_pos
              rcases ih_d v.castSucc (by dsimp [v]) with hinf_c | ⟨qc, hqc, hqc_pos⟩
              · rw [hinf_c, projCrossRatio_def] at hcr_pos
                simp only [projDet_coe_coe, projDet_infty_coe, sub_zero, one_mul] at hcr_pos
                have hdiv_pos : 0 < qs / (qs - P) := by simpa using hcr_pos
                exact (div_pos_iff.mp hdiv_pos).elim
                  (fun ⟨h1, h2⟩ ↦ mul_pos h1 h2)
                  (fun ⟨h1, h2⟩ ↦ mul_pos_of_neg_of_neg h1 h2)
              · rw [hqc, projCrossRatio_coe] at hcr_pos
                have hqc_ne0 : qc ≠ 0 :=
                  fun h0 ↦ by rw [h0, zero_mul] at hqc_pos; exact lt_irrefl 0 hqc_pos
                have hqs_neP : qs - P ≠ 0 := fun h0 ↦ by
                  have hsub0 : qs = P := sub_eq_zero.mp h0
                  rw [hsub0, sub_self, mul_zero, div_zero] at hcr_pos
                  exact lt_irrefl 0 hcr_pos
                have hprod_pos : 0 < (qs * (qs - P)) * (qc * (qc - P)) := by
                  have hden_pos : 0 < (qc * (qs - P)) ^ 2 :=
                    sq_pos_of_ne_zero (mul_ne_zero hqc_ne0 hqs_neP)
                  have hm := mul_pos hcr_pos hden_pos
                  have heq : ((qs - 0) * (qc - P) / ((qc - 0) * (qs - P))) *
                      (qc * (qs - P)) ^ 2 =
                      (qs * (qs - P)) * (qc * (qc - P)) := by
                    field_simp [hqc_ne0, hqs_neP]; ring
                  rwa [heq] at hm
                exact (mul_pos_iff_of_pos_right hqc_pos).mp hprod_pos
      exact hind j.val j rfl
    have hw_inside : w_mid * (w_mid - P) < 0 := by
      dsimp only [w_mid, P]
      rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
      · have h1 : 1 < Real.exp (-r * Δ₁) :=
          Real.one_lt_exp_iff.mpr (by nlinarith [hΔ₁_pos])
        have h2 : Real.exp (-r * Δ₁) < Real.exp (-r * (Δ₁ + Δ₂)) :=
          Real.exp_lt_exp.mpr (by nlinarith [hΔ₂_pos])
        nlinarith
      · have h1 : Real.exp (-r * Δ₁) < 1 :=
          Real.exp_lt_one_iff.mpr (by nlinarith [hΔ₁_pos])
        have h2 : Real.exp (-r * (Δ₁ + Δ₂)) < Real.exp (-r * Δ₁) :=
          Real.exp_lt_exp.mpr (by nlinarith [hΔ₂_pos])
        have hpos_e : 0 < Real.exp (-r * (Δ₁ + Δ₂)) := Real.exp_pos _
        nlinarith
    let z_mid := N.inv.act (w_mid : OnePoint ℝ)
    have hNz_mid : N.act z_mid = (w_mid : OnePoint ℝ) := N.act_inv_right _
    have hz_ne_ψ : ∀ j : Fin (l + 1), z_mid ≠ ψ' j := fun j heq ↦ by
      have h := congrArg N.act heq
      rw [hNz_mid] at h
      rcases hψ_outside j with hinf | ⟨q, hq, hq_pos⟩
      · rw [hinf] at h; exact OnePoint.coe_ne_infty w_mid h
      · rw [hq] at h
        have hwq : w_mid = q := OnePoint.coe_eq_coe.mp h
        rw [← hwq] at hq_pos
        linarith [hw_inside]
    have hsplit_cr_pos : ∀ v : Fin l,
        0 < projCrossRatio (φ' u₀.castSucc) z_mid (ψ' v.castSucc) (ψ' v.succ) ∧
        0 < projCrossRatio z_mid (φ' u₀.succ) (ψ' v.castSucc) (ψ' v.succ) := by
      intro v
      rw [← N.projCrossRatio_act, ← N.projCrossRatio_act z_mid, hN0, hNz_mid, hNP]
      have hw_same_sign : ∀ q : ℝ, 0 < q * (q - P) →
          0 < q * (q - w_mid) ∧ 0 < (q - w_mid) * (q - P) := by
        intro q hq
        have hP_ne0 : P ≠ 0 := fun hP0 ↦ by
          rw [hP0, sub_zero] at hw_inside; nlinarith [sq_nonneg w_mid]
        have hq_ne0 : q ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hq; linarith
        rcases lt_or_gt_of_ne hP_ne0 with hP_neg | hP_pos
        · have hw_b1 : P < w_mid := by by_contra hle; nlinarith [hw_inside]
          have hw_b2 : w_mid < 0 := by by_contra hge; nlinarith [hw_inside]
          rcases lt_or_gt_of_ne hq_ne0 with hq_neg | hq_pos
          · have hq_lt_P : q < P := by nlinarith
            exact ⟨by nlinarith [hq_lt_P, hw_b1], by nlinarith [hq_lt_P, hw_b1]⟩
          · exact ⟨by nlinarith [hw_b2], by nlinarith [hw_b1, hw_b2]⟩
        · have hw_b1 : 0 < w_mid := by by_contra hle; nlinarith [hw_inside]
          have hw_b2 : w_mid < P := by by_contra hle; nlinarith [hw_inside]
          rcases lt_or_gt_of_ne hq_ne0 with hq_neg | hq_pos
          · exact ⟨by nlinarith [hw_b1], by nlinarith [hw_b1, hw_b2]⟩
          · have hP_lt_q : P < q := by nlinarith
            exact ⟨by nlinarith [hP_lt_q, hw_b2], by nlinarith [hP_lt_q, hw_b2]⟩
      rcases hψ_outside v.castSucc with hc_inf | ⟨qc, hqc, hqc_pos⟩ <;>
        rcases hψ_outside v.succ with hs_inf | ⟨qs, hqs, hqs_pos⟩
      · rw [hc_inf, hs_inf, projCrossRatio_def, projCrossRatio_def]
        simp
      · rw [hc_inf, hqs, projCrossRatio_def, projCrossRatio_def]
        simp only [projDet_coe_coe, projDet_infty_coe]
        obtain ⟨h1, h2⟩ := hw_same_sign qs hqs_pos
        constructor
        · have hne : qs - w_mid ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at h1; linarith
          have hden := sq_pos_of_ne_zero hne
          have hm : ((qs - 0) * 1) / (1 * (qs - w_mid)) * (qs - w_mid) ^ 2 =
              qs * (qs - w_mid) := by field_simp [hne]; ring
          exact (mul_pos_iff_of_pos_right hden).mp (hm.symm ▸ h1)
        · have hne : qs - P ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at h2; linarith
          have hden := sq_pos_of_ne_zero hne
          have hm : ((qs - w_mid) * 1) / (1 * (qs - P)) * (qs - P) ^ 2 =
              (qs - w_mid) * (qs - P) := by field_simp [hne]
          exact (mul_pos_iff_of_pos_right hden).mp (hm.symm ▸ h2)
      · rw [hqc, hs_inf, projCrossRatio_def, projCrossRatio_def]
        simp only [projDet_coe_coe, projDet_infty_coe]
        obtain ⟨h1, h2⟩ := hw_same_sign qc hqc_pos
        constructor
        · have hne : qc - 0 ≠ 0 := fun h0 ↦ by
            rw [sub_zero] at h0; rw [h0, zero_mul] at h1; linarith
          have hqc_ne0 : qc ≠ 0 := by rwa [sub_zero] at hne
          have hden : 0 < qc ^ 2 := sq_pos_of_ne_zero hqc_ne0
          have hm : (1 * (qc - w_mid)) / ((qc - 0) * 1) * qc ^ 2 =
              qc * (qc - w_mid) := by field_simp [hne, hqc_ne0]; ring
          exact (mul_pos_iff_of_pos_right hden).mp (hm.symm ▸ h1)
        · have hne : qc - w_mid ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at h2; linarith
          have hden := sq_pos_of_ne_zero hne
          have hm : (1 * (qc - P)) / ((qc - w_mid) * 1) * (qc - w_mid) ^ 2 =
              (qc - w_mid) * (qc - P) := by field_simp [hne]
          exact (mul_pos_iff_of_pos_right hden).mp (hm.symm ▸ h2)
      · rw [hqc, hqs, projCrossRatio_coe, projCrossRatio_coe]
        obtain ⟨hc1, hc2⟩ := hw_same_sign qc hqc_pos
        obtain ⟨hs1, hs2⟩ := hw_same_sign qs hqs_pos
        constructor
        · have hne1 : qc - 0 ≠ 0 := fun h0 ↦ by
            rw [sub_zero] at h0; rw [h0, zero_mul] at hc1; linarith
          have hne2 : qs - w_mid ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hs1; linarith
          have hden := sq_pos_of_ne_zero (mul_ne_zero hne1 hne2)
          have hm : ((qs - 0) * (qc - w_mid)) / ((qc - 0) * (qs - w_mid)) *
              ((qc - 0) * (qs - w_mid)) ^ 2 = (qs * (qs - w_mid)) * (qc * (qc - w_mid)) := by
            field_simp [hne1, hne2]; ring
          exact (mul_pos_iff_of_pos_right hden).mp (hm.symm ▸ mul_pos hs1 hc1)
        · have hne1 : qc - w_mid ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hc2; linarith
          have hne2 : qs - P ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hs2; linarith
          have hden := sq_pos_of_ne_zero (mul_ne_zero hne1 hne2)
          have hm : ((qs - w_mid) * (qc - P)) / ((qc - w_mid) * (qs - P)) *
              ((qc - w_mid) * (qs - P)) ^ 2 =
              ((qs - w_mid) * (qs - P)) * ((qc - w_mid) * (qc - P)) := by
            field_simp [hne1, hne2]
          exact (mul_pos_iff_of_pos_right hden).mp (hm.symm ▸ mul_pos hs2 hc2)
    let φ : Fin (k + 2) → OnePoint ℝ := p_mid.insertNth z_mid φ'
    have hφ_mid : φ p_mid = z_mid := by simp [φ]
    have hφ_above : ∀ i : Fin (k + 1), φ (p_mid.succAbove i) = φ' i := fun i ↦ by simp [φ]
    have hφ_u₀_0 : φ u₀.castSucc.castSucc = φ' u₀.castSucc := by
      rw [← hidx_eq.1, hφ_above]
    have hφ_u₀_2 : φ u₀.succ.succ = φ' u₀.succ := by
      rw [← hidx_eq.2, hφ_above]
    have hcr_1 : projCrossRatio (φ' u₀.castSucc) z_mid (ψ' 0) (ψ' (Fin.last l)) =
        Real.exp (r * Δ₁) := by
      rw [← N.projCrossRatio_act, hN0, hNz_mid, hNinf, hN1, projCrossRatio_zero_coe_infty_one]
      dsimp only [w_mid]
      have h1 : 1 - (1 - Real.exp (-r * Δ₁)) = Real.exp (-r * Δ₁) := by ring
      rw [h1, one_div, ← Real.exp_neg]; congr 1; ring
    have hcr_chain_v : ∀ (q₀ q₁ : OnePoint ℝ),
        z_mid ≠ q₀ → z_mid ≠ q₁ → φ' u₀.castSucc ≠ q₀ → φ' u₀.succ ≠ q₁ →
        projCrossRatio (φ' u₀.castSucc) z_mid q₀ q₁ *
          projCrossRatio z_mid (φ' u₀.succ) q₀ q₁ =
        projCrossRatio (φ' u₀.castSucc) (φ' u₀.succ) q₀ q₁ := by
      intro q₀ q₁ hm0 hm1 h00 h21
      have d1 := projDet_ne_zero_iff.mpr hm0.symm
      have d2 := projDet_ne_zero_iff.mpr hm1.symm
      have d3 := projDet_ne_zero_iff.mpr h00.symm
      have d4 := projDet_ne_zero_iff.mpr h21.symm
      rw [projCrossRatio_def, projCrossRatio_def, projCrossRatio_def]
      field_simp [d1, d2, d3, d4]
    have hcr_2 : projCrossRatio z_mid (φ' u₀.succ) (ψ' 0) (ψ' (Fin.last l)) =
        Real.exp (r * Δ₂) := by
      have hprod := hcr_chain_v (ψ' 0) (ψ' (Fin.last l))
        (hz_ne_ψ 0) (hz_ne_ψ _) (hne0_all 0) (hne1_all _)
      rw [hcr_1, ← hcr_u₀, hx'_step_u₀,
        show x.step u₀.castSucc + x.step u₀.succ = Δ₁ + Δ₂ from rfl,
        mul_add, Real.exp_add] at hprod
      exact mul_left_cancel₀ (Real.exp_pos _).ne' hprod
    refine ⟨φ, ψ', ⟨fun u v hIuv ↦ ?_, fun u ↦ ?_, fun v ↦ ?_⟩, fun u v hIuv ↦ ?_⟩
    · by_cases hu_s : u = u₀.succ
      · subst hu_s
        have hm_eq : u₀.succ.castSucc = p_mid := rfl
        rw [hm_eq, hφ_mid, hφ_u₀_2]
        exact ⟨hz_ne_ψ v.castSucc, hz_ne_ψ v.succ, hne1_all v.castSucc, hne1_all v.succ⟩
      · obtain ⟨w, rfl⟩ := Fin.exists_succAbove_eq hu_s
        rcases lt_trichotomy w u₀ with hlt | hw_eq | hgt
        · have hc : u₀.succ.succAbove w = w.castSucc :=
            Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr hlt.le)
          rw [hc, ← (hidx_lt hlt).1, ← (hidx_lt hlt).2, hφ_above, hφ_above]
          exact hsol'.1 w v (by simpa [I', hc] using hIuv)
        · rw [hw_eq]
          have hc : u₀.succ.succAbove u₀ = u₀.castSucc :=
            Fin.succAbove_of_castSucc_lt _ _ u₀.castSucc_lt_succ
          have hs_eq : u₀.castSucc.succ = p_mid := rfl
          rw [hc, hφ_u₀_0, hs_eq, hφ_mid]
          exact ⟨hne0_all v.castSucc, hne0_all v.succ, hz_ne_ψ v.castSucc, hz_ne_ψ v.succ⟩
        · have hc : u₀.succ.succAbove w = w.succ :=
            Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hgt)
          rw [hc, ← (hidx_gt hgt).1, ← (hidx_gt hgt).2, hφ_above, hφ_above]
          exact hsol'.1 w v (by simpa [I', hc] using hIuv)
    · by_cases hu_s : u = u₀.succ
      · subst hu_s
        simp only [hfull₂, ↓reduceIte]
        have hm_eq : u₀.succ.castSucc = p_mid := rfl
        rw [hm_eq, hφ_mid, hφ_u₀_2,
          prod_all_projCrossRatio_eq _ _ ψ' hz_ne_ψ hne1_all, hcr_2]
      · obtain ⟨w, rfl⟩ := Fin.exists_succAbove_eq hu_s
        rcases lt_trichotomy w u₀ with hlt | hw_eq | hgt
        · have hc : u₀.succ.succAbove w = w.castSucc :=
            Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr hlt.le)
          have hst : x.step w.castSucc = x'.step w := by
            rw [RealGrid.step_def, RealGrid.step_def]
            change _ = x (p_mid.succAbove w.succ) - x (p_mid.succAbove w.castSucc)
            rw [(hidx_lt hlt).1, (hidx_lt hlt).2]
          rw [hc, hst, hsol'.2.1 w]
          refine Finset.prod_congr rfl fun v _ ↦ ?_
          rw [← (hidx_lt hlt).1, ← (hidx_lt hlt).2, hφ_above, hφ_above]
          simp only [deleteCol_apply, hc]
        · rw [hw_eq]
          have hc : u₀.succ.succAbove u₀ = u₀.castSucc :=
            Fin.succAbove_of_castSucc_lt _ _ u₀.castSucc_lt_succ
          have hs_eq : u₀.castSucc.succ = p_mid := rfl
          rw [hc]
          simp only [hfull₁, ↓reduceIte]
          rw [hφ_u₀_0, hs_eq, hφ_mid,
            prod_all_projCrossRatio_eq _ _ ψ' hne0_all hz_ne_ψ, hcr_1]
        · have hc : u₀.succ.succAbove w = w.succ :=
            Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hgt)
          have hst : x.step w.succ = x'.step w := by
            rw [RealGrid.step_def, RealGrid.step_def]
            change _ = x (p_mid.succAbove w.succ) - x (p_mid.succAbove w.castSucc)
            rw [(hidx_gt hgt).1, (hidx_gt hgt).2]
          rw [hc, hst, hsol'.2.1 w]
          refine Finset.prod_congr rfl fun v _ ↦ ?_
          rw [← (hidx_gt hgt).1, ← (hidx_gt hgt).2, hφ_above, hφ_above]
          simp only [deleteCol_apply, hc]
    · rw [hsol'.2.2 v, Fin.prod_univ_succAbove (fun u : Fin (k + 1) ↦
        if I u v = true then
          projCrossRatio (φ u.castSucc) (φ u.succ) (ψ' v.castSucc) (ψ' v.succ) else 1)
        u₀.succ]
      rw [← Finset.mul_prod_erase Finset.univ
          (fun u : Fin k ↦ if deleteCol I u₀.succ u v = true then
            projCrossRatio (φ' u.castSucc) (φ' u.succ) (ψ' v.castSucc) (ψ' v.succ) else 1)
          (Finset.mem_univ u₀),
        ← Finset.mul_prod_erase Finset.univ
          (fun i : Fin k ↦ if I (u₀.succ.succAbove i) v = true then
            projCrossRatio (φ (u₀.succ.succAbove i).castSucc)
              (φ (u₀.succ.succAbove i).succ) (ψ' v.castSucc) (ψ' v.succ) else 1)
          (Finset.mem_univ u₀)]
      have hc0 : u₀.succ.succAbove u₀ = u₀.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ u₀.castSucc_lt_succ
      rw [hc0, ← mul_assoc]
      congr 1
      · have hdel_u₀ : deleteCol I u₀.succ u₀ v = true := hI'_u₀ v
        simp only [hdel_u₀, hfull₂ v, hfull₁ v, ↓reduceIte]
        have hm1 : u₀.succ.castSucc = p_mid := rfl
        have hm2 : u₀.castSucc.succ = p_mid := rfl
        rw [hm1, hm2, hφ_mid, hφ_u₀_0, hφ_u₀_2, mul_comm]
        exact (hcr_chain_v (ψ' v.castSucc) (ψ' v.succ)
          (hz_ne_ψ v.castSucc) (hz_ne_ψ v.succ)
          (hne0_all v.castSucc) (hne1_all v.succ)).symm
      · refine Finset.prod_congr rfl fun w hw_m ↦ ?_
        have hne_w : w ≠ u₀ := Finset.ne_of_mem_erase hw_m
        rcases lt_or_gt_of_ne hne_w with hlt | hgt
        · have hc : u₀.succ.succAbove w = w.castSucc :=
            Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr hlt.le)
          simp only [deleteCol_apply, hc, ← (hidx_lt hlt).1, ← (hidx_lt hlt).2, hφ_above]
        · have hc : u₀.succ.succAbove w = w.succ :=
            Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hgt)
          simp only [deleteCol_apply, hc, ← (hidx_gt hgt).1, ← (hidx_gt hgt).2, hφ_above]
    · by_cases hu_s : u = u₀.succ
      · subst hu_s
        have hm_eq : u₀.succ.castSucc = p_mid := rfl
        rw [hm_eq, hφ_mid, hφ_u₀_2]
        exact (hsplit_cr_pos v).2
      · obtain ⟨w, rfl⟩ := Fin.exists_succAbove_eq hu_s
        rcases lt_trichotomy w u₀ with hlt | hw_eq | hgt
        · have hc : u₀.succ.succAbove w = w.castSucc :=
            Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr hlt.le)
          rw [hc, ← (hidx_lt hlt).1, ← (hidx_lt hlt).2, hφ_above, hφ_above]
          exact hpos' w v (by simpa [I', hc] using hIuv)
        · rw [hw_eq]
          have hc : u₀.succ.succAbove u₀ = u₀.castSucc :=
            Fin.succAbove_of_castSucc_lt _ _ u₀.castSucc_lt_succ
          have hs_eq : u₀.castSucc.succ = p_mid := rfl
          rw [hc, hφ_u₀_0, hs_eq, hφ_mid]
          exact (hsplit_cr_pos v).1
        · have hc : u₀.succ.succAbove w = w.succ :=
            Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hgt)
          rw [hc, ← (hidx_gt hgt).1, ← (hidx_gt hgt).2, hφ_above, hφ_above]
          exact hpos' w v (by simpa [I', hc] using hIuv)
  · intro φ₁ ψ₁ φ₂ ψ₂ hs₁ hs₂
    obtain ⟨hs₁', hcr₁⟩ := hrestrict hs₁
    obtain ⟨hs₂', hcr₂⟩ := hrestrict hs₂
    obtain ⟨M, hMφ, hMψ⟩ := huniq' _ _ _ _ hs₁' hs₂'
    refine ⟨M, fun i ↦ ?_, hMψ⟩
    by_cases hi_mid : i = p_mid
    · subst hi_mid
      let v_zero : Fin l := ⟨0, hl⟩
      let v_last : Fin l := ⟨l - 1, by omega⟩
      have hzl_eq : v_last.succ = Fin.last l := Fin.ext (by dsimp [v_last]; omega)
      have hp2_0 : φ₂ u₀.castSucc.castSucc ≠ ψ₂ 0 := (hs₂.1 u₀.castSucc v_zero (hfull₁ v_zero)).1
      have hp2_l : φ₂ u₀.castSucc.castSucc ≠ ψ₂ (Fin.last l) := by
        rw [← hzl_eq]; exact (hs₂.1 u₀.castSucc v_last (hfull₁ v_last)).2.1
      have hψ2_0l : ψ₂ 0 ≠ ψ₂ (Fin.last l) := by
        intro heq
        have hcr_one : projCrossRatio (φ₂ u₀.castSucc.castSucc) (φ₂ p_mid)
            (ψ₂ 0) (ψ₂ (Fin.last l)) = 1 := by
          rw [heq, projCrossRatio_def]
          have hd1 := projDet_ne_zero_iff.mpr hp2_l.symm
          have hd2 : projDet (ψ₂ (Fin.last l)) (φ₂ p_mid) ≠ 0 := by
            rw [← hzl_eq]
            exact projDet_ne_zero_iff.mpr (hs₂.1 u₀.succ v_last (hfull₂ v_last)).2.1.symm
          exact div_self (mul_ne_zero hd1 hd2)
        exact exp_ne_one_of_ne_zero (mul_ne_zero hr (x.step_pos u₀.castSucc).ne')
          (hcr₂.symm.trans hcr_one)
      have hexp_pos : 0 < Real.exp (r * x.step u₀.castSucc) := Real.exp_pos _
      have hexp_ne1 : Real.exp (r * x.step u₀.castSucc) ≠ 1 :=
        exp_ne_one_of_ne_zero (mul_ne_zero hr (x.step_pos u₀.castSucc).ne')
      have huniq_z := (unique_single_crossRatio hp2_0 hψ2_0l hp2_l hexp_pos hexp_ne1).2
      have hM_u₀ : φ₂ u₀.castSucc.castSucc = M.act (φ₁ u₀.castSucc.castSucc) := by
        have h := hMφ u₀.castSucc
        rwa [hidx_eq.1] at h
      have hcr₁_M : projCrossRatio (φ₂ u₀.castSucc.castSucc) (M.act (φ₁ p_mid))
          (ψ₂ 0) (ψ₂ (Fin.last l)) = Real.exp (r * x.step u₀.castSucc) := by
        rw [hM_u₀, hMψ 0, hMψ (Fin.last l), M.projCrossRatio_act]
        exact hcr₁
      exact huniq_z _ _ hcr₂ hcr₁_M
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi_mid
      exact hMφ j

end Papers.arxiv_2408_14446
