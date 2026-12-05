module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eddie Conti, "An alternative formulation of
   attention pooling function in translation", arXiv:2409.00068 (v1),
   https://arxiv.org/abs/2409.00068. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2409_00068.Compactness
public import «Papers».arxiv_2409_00068.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counterexamples for Source Paper Discrepancies (`arXiv:2409.00068v1`)

This module provides explicit, self-contained counterexamples for the mathematical discrepancies
identified in `main.tex` (see `README.md#formalization-notes`).

## Main declarations

- `Papers.«arxiv-2409.00068».entrywiseL1Norm_fails_parallelogram_fin2`: On
  `Matrix (Fin 2) (Fin 2) ℝ`, `entrywiseL1Norm` violates the parallelogram law and hence is not
  induced by any inner product (`main.tex:199-220`).
- `Papers.«arxiv-2409.00068».nonunique_l1_bestApprox_line_fin2`: In
  `Matrix (Fin 2) (Fin 2) ℝ` equipped with `entrywiseL1Norm`, best approximation onto a
  one-dimensional linear subspace fails to be unique (`main.tex:210-220`).
- `Papers.«arxiv-2409.00068».counterexample_paper_diameter_bound_fin1`: For `n = 1, w = 0, k = 1,
  ε = 1`, there exist `X₁, X₂ ∈ structuredApproxSet 1 0 1 1` with
  `entrywiseL1Norm (X₁ - X₂) = 3 > 1 = n₁ + ε * n₂`, refuting the bound `< n₁ + ε n₂` at
  `main.tex:236`.
- `Papers.«arxiv-2409.00068».counterexample_exact_nnz_not_closed_fin2`: Requiring an exact
  nonzero count (`E.nnz = 3`) rather than an upper-bounded sparsity budget `E.nnz ≤ k` produces a
  non-closed set in `Matrix (Fin 2) (Fin 2) ℝ` (`main.tex:226-229, 271-275`).

## Source correspondence

- `main.tex:199-220`: `entrywiseL1Norm_fails_parallelogram_fin2`,
  `nonunique_l1_bestApprox_line_fin2`.
- `main.tex:234-237`: `counterexample_paper_diameter_bound_fin1`.
- `main.tex:226-229, 271-275`: `counterexample_exact_nnz_not_closed_fin2`.
-/

@[expose] public section

namespace Papers.arxiv_2409_00068

open Finset Matrix
open scoped Matrix.Norms.Elementwise

/-- Discrepancy 1 (`main.tex:199-220`): On `Matrix (Fin 2) (Fin 2) ℝ`, `entrywiseL1Norm` fails
the parallelogram law (`|A + B|₁^2 + |A - B|₁^2 = 8 ≠ 4 = 2 * (|A|₁^2 + |B|₁^2)`), so
`Matrix (Fin 2) (Fin 2) ℝ` with `entrywiseL1Norm` is not an inner product / Hilbert space. -/
theorem entrywiseL1Norm_fails_parallelogram_fin2 :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      entrywiseL1Norm (A + B) ^ 2 + entrywiseL1Norm (A - B) ^ 2 ≠
        2 * (entrywiseL1Norm A ^ 2 + entrywiseL1Norm B ^ 2) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 1 1
  refine ⟨A, B, ?_⟩
  have hA : entrywiseL1Norm A = 1 := by
    simp [A, entrywiseL1Norm_def, Fin.sum_univ_two, Matrix.single_apply]
  have hB : entrywiseL1Norm B = 1 := by
    simp [B, entrywiseL1Norm_def, Fin.sum_univ_two, Matrix.single_apply]
  have hAB_add : entrywiseL1Norm (A + B) = 2 := by
    simp only [A, B, entrywiseL1Norm_def, Fin.sum_univ_two, Matrix.add_apply, Matrix.single_apply]
    norm_num
  have hAB_sub : entrywiseL1Norm (A - B) = 2 := by
    simp only [A, B, entrywiseL1Norm_def, Fin.sum_univ_two, Matrix.sub_apply, Matrix.single_apply]
    norm_num
  rw [hA, hB, hAB_add, hAB_sub]
  norm_num

/-- Discrepancy 1b (`main.tex:210-220`): Unlike Hilbert spaces, best approximation onto a general
linear subspace of `Matrix (Fin 2) (Fin 2) ℝ` in `entrywiseL1Norm` is not unique: for the
1-dimensional subspace `L = ℝ ∙ (E₀₀ + E₀₁)` and target `H = E₀₀`, both `0` and `E₀₀ + E₀₁`
achieve the minimal distance `1`. -/
theorem nonunique_l1_bestApprox_line_fin2 :
    ∃ (L : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) (H P₁ P₂ : Matrix (Fin 2) (Fin 2) ℝ),
      P₁ ∈ L ∧ P₂ ∈ L ∧ P₁ ≠ P₂ ∧
        (∀ P ∈ L, entrywiseL1Norm (H - P₁) ≤ entrywiseL1Norm (H - P)) ∧
        (∀ P ∈ L, entrywiseL1Norm (H - P₂) ≤ entrywiseL1Norm (H - P)) := by
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 1 + Matrix.single 0 1 1
  let L : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) := Submodule.span ℝ {V}
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 1
  have hV_mem : V ∈ L := Submodule.subset_span (Set.mem_singleton V)
  have hne : (0 : Matrix (Fin 2) (Fin 2) ℝ) ≠ V := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [V] at h00
  have hdist0 : entrywiseL1Norm (H - 0) = 1 := by
    simp [H, entrywiseL1Norm_def, Fin.sum_univ_two, Matrix.single_apply]
  have hdistV : entrywiseL1Norm (H - V) = 1 := by
    simp only [H, V, entrywiseL1Norm_def, Fin.sum_univ_two, Matrix.sub_apply, Matrix.add_apply,
      Matrix.single_apply]
    norm_num
  have hmin_all : ∀ P ∈ L, (1 : ℝ) ≤ entrywiseL1Norm (H - P) := by
    intro P hP
    rcases Submodule.mem_span_singleton.mp hP with ⟨t, rfl⟩
    simp only [V, H, entrywiseL1Norm_def, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.single_apply, smul_eq_mul]
    norm_num
    have habs : (1 : ℝ) ≤ |1 - t| + |t| := by
      have h1 : (1 : ℝ) ≤ |(1 - t) + t| := by norm_num
      exact h1.trans (abs_add_le (1 - t) t)
    linarith [abs_nonneg t]
  refine ⟨L, H, 0, V, L.zero_mem, hV_mem, hne, ?_, ?_⟩
  · intro P hP; rw [hdist0]; exact hmin_all P hP
  · intro P hP; rw [hdistV]; exact hmin_all P hP

/-- Discrepancy 2 (`main.tex:234-237`): For `n = 1, w = 0, k = 1, ε = 1`, the band size is
`n₁ = 1` and off-band count is `n₂ = 0`, yet `X₁ = [2]` and `X₂ = [-1]` both belong to
`structuredApproxSet 1 0 1 1` and satisfy `entrywiseL1Norm (X₁ - X₂) = 3 > 1 = n₁ + ε * n₂`. -/
theorem counterexample_paper_diameter_bound_fin1 :
    ∃ X₁ X₂ : Matrix (Fin 1) (Fin 1) ℝ,
      X₁ ∈ structuredApproxSet 1 0 1 1 ∧
      X₂ ∈ structuredApproxSet 1 0 1 1 ∧
      ((bandSparsityPattern 1 0).ncard : ℝ) + (1 : ℝ) * (1 * 1 - (bandSparsityPattern 1 0).ncard) <
        entrywiseL1Norm (X₁ - X₂) := by
  let B₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let E₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let E₂ : Matrix (Fin 1) (Fin 1) ℝ := -1
  have hB₁ : B₁ ∈ unitBandSet 1 0 :=
    ⟨Matrix.IsBanded.one 1 0 0, isPositionalHead_mem_unitInterval rfl⟩
  have hE₁ : E₁ ∈ sparseErrorSet 1 1 1 :=
    ⟨(Matrix.nnz_le_card_mul E₁).trans (by norm_num), fun i j ↦ by
      fin_cases i; fin_cases j; simp [E₁]⟩
  have hE₂ : E₂ ∈ sparseErrorSet 1 1 1 :=
    ⟨(Matrix.nnz_le_card_mul E₂).trans (by norm_num), fun i j ↦ by
      fin_cases i; fin_cases j; simp [E₂]⟩
  have hX₁ : B₁ + E₁ ∈ structuredApproxSet 1 0 1 1 :=
    ⟨B₁, hB₁, E₁, hE₁, rfl⟩
  have hX₂ : (0 : Matrix (Fin 1) (Fin 1) ℝ) + E₂ ∈ structuredApproxSet 1 0 1 1 :=
    ⟨0, zero_mem_unitBandSet 1 0, E₂, hE₂, rfl⟩
  have hncard : (bandSparsityPattern 1 0).ncard = 1 :=
    ncard_bandSparsityPattern_of_lt (by norm_num : 0 < 1)
  have hnorm : entrywiseL1Norm ((B₁ + E₁) - (0 + E₂)) = 3 := by
    simp only [B₁, E₁, E₂, entrywiseL1Norm_def, Fin.sum_univ_one, Matrix.sub_apply,
      Matrix.add_apply, Matrix.one_apply, Matrix.zero_apply, Matrix.neg_apply]
    norm_num
  refine ⟨B₁ + E₁, 0 + E₂, hX₁, hX₂, ?_⟩
  rw [hncard, hnorm]
  norm_num

/-- Discrepancy 3 (`main.tex:226-229, 271-275`): Whereas `sparseErrorSet n k ε` (which caps
`E.nnz ≤ k`) is closed, the set `{E : Matrix (Fin 2) (Fin 2) ℝ | E.nnz = 3}` is not closed:
the sequence `u m = Matrix.of ![![1, 1], ![1 / (m + 1), 0]]` satisfies `(u m).nnz = 3` for all
`m`, while its limit `L = Matrix.of ![![1, 1], ![0, 0]]` has `L.nnz = 2 ≠ 3`. -/
theorem counterexample_exact_nnz_not_closed_fin2 :
    ¬ IsClosed {E : Matrix (Fin 2) (Fin 2) ℝ | E.nnz = 3} := by
  intro hclosed
  let u : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun m ↦
    Matrix.of fun i j : Fin 2 ↦
      if i = 0 then 1 else if j = 0 then (1 : ℝ) / (m + 1 : ℝ) else 0
  let L : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 then 1 else 0
  have hu_mem : ∀ m : ℕ, u m ∈ {E : Matrix (Fin 2) (Fin 2) ℝ | E.nnz = 3} := by
    intro m
    simp only [Set.mem_ofPred_eq, Matrix.nnz_def]
    have hsupp : (u m).supportPattern =
        {((0 : Fin 2), (0 : Fin 2)), ((0 : Fin 2), (1 : Fin 2)), ((1 : Fin 2), (0 : Fin 2))} := by
      ext ⟨i, j⟩
      simp only [Matrix.mem_supportPattern_iff, u, Matrix.of_apply, Set.mem_insert_iff,
        Set.mem_singleton_iff, Prod.mk.injEq]
      fin_cases i <;> fin_cases j
      · simp
      · simp
      · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, Fin.zero_eta, one_div,
          ne_eq, inv_eq_zero, and_true, zero_ne_one, and_self, or_true, iff_true]
        positivity
      · simp
    rw [hsupp, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
    · simp
    · simp
  have hlim : Filter.Tendsto u Filter.atTop (nhds L) := by
    change Filter.Tendsto (fun m (i : Fin 2) (j : Fin 2) ↦ u m i j) Filter.atTop
      (nhds fun i j ↦ L i j)
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro j
    fin_cases i <;> fin_cases j
    · simp [u, L]
    · simp [u, L]
    · simpa [u, L] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · simp [u, L]
  have hL_mem : L ∈ {E : Matrix (Fin 2) (Fin 2) ℝ | E.nnz = 3} :=
    hclosed.mem_of_tendsto hlim (Filter.Eventually.of_forall hu_mem)
  have hL_supp : L.supportPattern =
      {((0 : Fin 2), (0 : Fin 2)), ((0 : Fin 2), (1 : Fin 2))} := by
    ext ⟨i, j⟩
    simp only [Matrix.mem_supportPattern_iff, L, Matrix.of_apply, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq]
    fin_cases i <;> fin_cases j <;> simp
  rw [Set.mem_ofPred_eq, Matrix.nnz_def, hL_supp, Set.ncard_insert_of_notMem (by simp),
    Set.ncard_singleton] at hL_mem
  norm_num at hL_mem

end Papers.arxiv_2409_00068
