module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoming Li, Jian Yang, Shangsong Liang,
   Dongsheng Luo, "Polynomial Selection in Spectral Graph Neural Networks: An Error-Sum of
   Function Slices Approach", arXiv:2404.15354 (v1), https://arxiv.org/abs/2404.15354, DOI:
   https://doi.org/10.1145/3696410.3714760. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2404_15354.LeastSquares

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Genuine-Carrier Counterexamples for Statement Discrepancies in Section 3

This module constructs explicit genuine-carrier counterexamples on the connected 3-vertex path
graph `pathGraph3` (`0 - 1 - 2`, normalized Laplacian spectrum `{0, 1, 2}`) and the complete graph
`⊤ : SimpleGraph (Fin 3)` (spectrum `{0, 3/2, 3/2}`), satisfying all standing graph, smoothness,
and matrix hypotheses of Li, Yang, Liang, and Luo (`arXiv:2404.15354v1`), under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2404.15354».pathGraph3`,
  `Papers.«arxiv-2404.15354».normLapEigenvaluesAsc_pathGraph3`, and
  `Papers.«arxiv-2404.15354».normLapEigenvaluesAsc_top_fin_three`: spectra of `P₃` and `K₃`.
* `Papers.«arxiv-2404.15354».closedFunctionSlice_sum_ne_counterexample` and
  `Papers.«arxiv-2404.15354».tail_slice_uncovered_top_fin_three_counterexample`: counterexamples
  to pointwise slice-sum recovery under literal closed intervals and unpadded breakpoints.
* `Papers.«arxiv-2404.15354».not_sum_polyApproxErrorCont_le_counterexample` and
  `Papers.«arxiv-2404.15354».not_sum_polyApproxErrorDisc_le_counterexample`: continuous and
  discrete counterexamples to `∑ s, ε_s ≤ ε` on `pathGraph3` (`D = 0`, `f = 1`).
* `Papers.«arxiv-2404.15354».not_gnnConstructionError_square_lower_bound_counterexample` and
  `Papers.«arxiv-2404.15354».not_gnnConstructionError_rect_step_one_counterexample`: square
  (`3 × 3`) and rectangular (`3 × 1`) counterexamples to the stated lower bound on `ξ`.

## Source correspondence

* Function slices (`TFGNN.tex:343-366`, `def:function-slices`, `eq:function-slices-1`,
  `eq:function-slices-2`): `closedFunctionSlice_sum_ne_counterexample`,
  `tail_slice_uncovered_top_fin_three_counterexample`.
* Polynomial slice-error lower bound (`TFGNN.tex:426-438`, `lemma:inequality-polynomial-error`,
  `eq:inequality-polynomial-error`, `appendix.tex:33-61`):
  `not_sum_polyApproxErrorCont_le_counterexample`,
  `not_sum_polyApproxErrorDisc_le_counterexample`.
* Layer construction-error lower bound (`TFGNN.tex:446-457`,
  `theorem:inequality-gnn-layer-error`, `eq:inequality-gnn-layer-error`, `appendix.tex:95-105`):
  `not_gnnConstructionError_square_lower_bound_counterexample`,
  `not_gnnConstructionError_rect_step_one_counterexample`.

## Formalization notes

Verifies concrete counterexamples for the three statement discrepancies in Section 3 of
`arXiv:2404.15354v1`: (1) closed-interval endpoint overlap and missing `(λ_n, 2]` tail in
`eq:function-slices-1`; (2) reversal of `∑_s ε_s ≤ ε` in `eq:inequality-polynomial-error` when
global polynomials fit across slices (`f = 1`, `D = 0`); and (3) failure of `δ_X δ_W ∑_s ε_s ≤ ξ`
in `eq:inequality-gnn-layer-error` both for nonsingular square `X, W` and for rectangular `n > m`
in `appendix.tex:100`.
-/

public section

namespace Papers.arxiv_2404_15354

open MeasureTheory Polynomial Matrix
open scoped Matrix.Norms.Frobenius

/-! ### 1. Normalized Laplacian Spectra of `pathGraph3` and `K₃` -/

/-- Connected 3-vertex path graph `0 - 1 - 2` on `Fin 3`. -/
def pathGraph3 : SimpleGraph (Fin 3) where
  Adj u v := (u : ℕ) + 1 = v ∨ (v : ℕ) + 1 = u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

@[simp] theorem pathGraph3_adj (u v : Fin 3) :
    pathGraph3.Adj u v ↔ (u : ℕ) + 1 = v ∨ (v : ℕ) + 1 = u := Iff.rfl

/-- Decidable adjacency relation on `pathGraph3`. -/
instance instDecidableRelPathGraph3Adj : DecidableRel pathGraph3.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u : ℕ) + 1 = v ∨ (v : ℕ) + 1 = u))

/-- `pathGraph3` is connected. -/
theorem connected_pathGraph3 : pathGraph3.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨1, fun w ↦ ?_⟩
  fin_cases w
  · exact (by decide : pathGraph3.Adj 1 0).reachable
  · exact SimpleGraph.Reachable.refl 1
  · exact (by decide : pathGraph3.Adj 1 2).reachable

/-- Vertex `0` of `pathGraph3` has degree `1`. -/
theorem degree_pathGraph3_zero : pathGraph3.degree 0 = 1 := by decide

/-- Vertex `1` of `pathGraph3` has degree `2`. -/
theorem degree_pathGraph3_one : pathGraph3.degree 1 = 2 := by decide

/-- Vertex `2` of `pathGraph3` has degree `1`. -/
theorem degree_pathGraph3_two : pathGraph3.degree 2 = 1 := by decide

/-- Every vertex of `pathGraph3` has strictly positive degree. -/
theorem degree_pathGraph3_pos (v : Fin 3) : 0 < pathGraph3.degree v := by
  fin_cases v <;> decide

/-- Explicit `3 × 3` normalized Laplacian matrix of `pathGraph3`. -/
theorem normLapMatrix_pathGraph3 :
    pathGraph3.normLapMatrix =
      Matrix.of ![![1, -(Real.sqrt 2)⁻¹, 0],
        ![-(Real.sqrt 2)⁻¹, 1, -(Real.sqrt 2)⁻¹],
        ![0, -(Real.sqrt 2)⁻¹, 1]] := by
  have hd : ∀ v : Fin 3, pathGraph3.degree v = ![1, 2, 1] v := fun v ↦ by fin_cases v <;> decide
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hd]

/-- `![1, √2, 1]` is an eigenvector of `pathGraph3.normLapMatrix` with eigenvalue `0`. -/
theorem normLapMatrix_pathGraph3_mulVec_zero :
    pathGraph3.normLapMatrix *ᵥ ![1, Real.sqrt 2, 1] = 0 := by
  rw [normLapMatrix_pathGraph3]
  have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  field_simp [h2]; linear_combination hsq

/-- `![1, 0, -1]` is an eigenvector of `pathGraph3.normLapMatrix` with eigenvalue `1`. -/
theorem normLapMatrix_pathGraph3_mulVec_one :
    pathGraph3.normLapMatrix *ᵥ ![1, 0, -1] = (1 : ℝ) • ![1, 0, -1] := by
  rw [normLapMatrix_pathGraph3]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- `![1, -√2, 1]` is an eigenvector of `pathGraph3.normLapMatrix` with eigenvalue `2`. -/
theorem normLapMatrix_pathGraph3_mulVec_two :
    pathGraph3.normLapMatrix *ᵥ ![1, -Real.sqrt 2, 1] = (2 : ℝ) • ![1, -Real.sqrt 2, 1] := by
  rw [normLapMatrix_pathGraph3]
  have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · field_simp [h2]; norm_num
  · field_simp [h2]; rw [hsq]; norm_num
  · field_simp [h2]; norm_num

private lemma exists_normLapEigenvaluesAsc_eq_of_mulVec {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {v : Fin n → ℝ} {c : ℝ} (hv : v ≠ 0)
    (heig : G.normLapMatrix *ᵥ v = c • v) :
    ∃ i : Fin n, normLapEigenvaluesAsc G i = c := by
  have hw_ne : (normLapEigenvectors G)ᵀ *ᵥ v ≠ 0 := fun hw ↦ hv <| by
    rw [← Matrix.one_mulVec v, ← normLapEigenvectors_mul_transpose G, ← Matrix.mulVec_mulVec,
      hw, Matrix.mulVec_zero]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw_ne
  have hdiag : Matrix.diagonal (normLapEigenvaluesAsc G) *ᵥ ((normLapEigenvectors G)ᵀ *ᵥ v) =
      c • ((normLapEigenvectors G)ᵀ *ᵥ v) := by
    calc Matrix.diagonal (normLapEigenvaluesAsc G) *ᵥ ((normLapEigenvectors G)ᵀ *ᵥ v)
        = ((normLapEigenvectors G)ᵀ * normLapEigenvectors G *
            Matrix.diagonal (normLapEigenvaluesAsc G) * (normLapEigenvectors G)ᵀ) *ᵥ v := by
            rw [transpose_mul_normLapEigenvectors G, Matrix.one_mul, Matrix.mulVec_mulVec]
      _ = (normLapEigenvectors G)ᵀ *ᵥ (G.normLapMatrix *ᵥ v) := by
            rw [normLapMatrix_eq_spectral G]
            simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = c • ((normLapEigenvectors G)ᵀ *ᵥ v) := by rw [heig, Matrix.mulVec_smul]
  have hi_eq := congr_fun hdiag i
  simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hi_eq
  exact ⟨i, mul_right_cancel₀ hi hi_eq⟩

/-- Ascending normalized Laplacian eigenvalues of `pathGraph3` are `![0, 1, 2]`. -/
theorem normLapEigenvaluesAsc_pathGraph3 :
    normLapEigenvaluesAsc pathGraph3 = ![0, 1, 2] := by
  have h0 : normLapEigenvaluesAsc pathGraph3 0 = 0 :=
    normLapEigenvaluesAsc_zero pathGraph3 (by decide)
  obtain ⟨i₁, hi₁⟩ := exists_normLapEigenvaluesAsc_eq_of_mulVec pathGraph3
    (fun h ↦ one_ne_zero (congr_fun h 0)) normLapMatrix_pathGraph3_mulVec_one
  obtain ⟨i₂, hi₂⟩ := exists_normLapEigenvaluesAsc_eq_of_mulVec pathGraph3
    (fun h ↦ one_ne_zero (congr_fun h 0)) normLapMatrix_pathGraph3_mulVec_two
  have h01 := monotone_normLapEigenvaluesAsc pathGraph3 (by decide : (0 : Fin 3) ≤ 1)
  have h12 := monotone_normLapEigenvaluesAsc pathGraph3 (by decide : (1 : Fin 3) ≤ 2)
  have hall :
      normLapEigenvaluesAsc pathGraph3 1 = 1 ∧ normLapEigenvaluesAsc pathGraph3 2 = 2 := by
    fin_cases i₁ <;> fin_cases i₂ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi₁ hi₂ <;>
      constructor <;> linarith
  ext i
  fin_cases i
  · exact h0
  · exact hall.1
  · exact hall.2

@[simp] theorem normLapEigenvaluesAsc_pathGraph3_zero :
    normLapEigenvaluesAsc pathGraph3 0 = 0 := by rw [normLapEigenvaluesAsc_pathGraph3]; rfl

@[simp] theorem normLapEigenvaluesAsc_pathGraph3_one :
    normLapEigenvaluesAsc pathGraph3 1 = 1 := by rw [normLapEigenvaluesAsc_pathGraph3]; rfl

@[simp] theorem normLapEigenvaluesAsc_pathGraph3_two :
    normLapEigenvaluesAsc pathGraph3 2 = 2 := by rw [normLapEigenvaluesAsc_pathGraph3]; rfl

private lemma connected_top_fin_three : (⊤ : SimpleGraph (Fin 3)).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun w ↦ ?_⟩
  fin_cases w
  · exact SimpleGraph.Reachable.refl 0
  · exact (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1).reachable
  · exact (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2).reachable

private lemma degree_top_fin_three (v : Fin 3) : (⊤ : SimpleGraph (Fin 3)).degree v = 2 := by
  fin_cases v <;> decide

private lemma normLapMatrix_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).normLapMatrix =
      Matrix.of ![![1, -(1 / 2 : ℝ), -(1 / 2 : ℝ)],
        ![-(1 / 2 : ℝ), 1, -(1 / 2 : ℝ)],
        ![-(1 / 2 : ℝ), -(1 / 2 : ℝ), 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Ascending normalized Laplacian eigenvalues of `⊤ : SimpleGraph (Fin 3)` are
`![0, 3 / 2, 3 / 2]`. -/
theorem normLapEigenvaluesAsc_top_fin_three :
    normLapEigenvaluesAsc (⊤ : SimpleGraph (Fin 3)) = ![0, 3 / 2, 3 / 2] := by
  let K3 : SimpleGraph (Fin 3) := ⊤
  let U := normLapEigenvectors K3
  let μ := normLapEigenvaluesAsc K3
  have hUtU : Uᵀ * U = 1 := transpose_mul_normLapEigenvectors K3
  have h0 : μ 0 = 0 := normLapEigenvaluesAsc_zero K3 (by decide)
  have hsum : μ 0 + μ 1 + μ 2 = 3 := by
    have htr := congr_arg Matrix.trace (normLapMatrix_eq_spectral K3)
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul,
      Matrix.trace_diagonal, Fin.sum_univ_three, normLapMatrix_top_fin_three] at htr
    simpa [Matrix.trace, Fin.sum_univ_three] using htr.symm.trans (by norm_num)
  let P : ℝ[X] := Polynomial.X * (Polynomial.X - Polynomial.C (3 / 2))
  have haeval : Polynomial.aeval K3.normLapMatrix P = 0 := by
    have hmap : Polynomial.aeval K3.normLapMatrix P =
        K3.normLapMatrix * (K3.normLapMatrix - (3 / 2 : ℝ) • 1) := by
      simp [P, Algebra.algebraMap_eq_smul_one]
    rw [hmap, normLapMatrix_top_fin_three]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hdiag0 : Matrix.diagonal (fun i ↦ P.eval (μ i)) = 0 := by
    rw [normLapMatrix_eq_spectral K3,
      aeval_orthog_conj_diagonal (normLapEigenvectors_mem_orthogonalGroup K3) μ P] at haeval
    calc Matrix.diagonal (fun i ↦ P.eval (μ i))
        = (Uᵀ * U) * Matrix.diagonal (fun i ↦ P.eval (μ i)) * (Uᵀ * U) := by
            rw [hUtU, Matrix.one_mul, Matrix.mul_one]
      _ = Uᵀ * (U * Matrix.diagonal (fun i ↦ P.eval (μ i)) * Uᵀ) * U := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [haeval]; simp
  have hroot : ∀ i : Fin 3, μ i = 0 ∨ μ i = 3 / 2 := fun i ↦ by
    simpa [P, sub_eq_zero] using congr_fun (congr_fun hdiag0 i) i
  rcases hroot 1 with h1 | h1 <;> rcases hroot 2 with h2 | h2 <;> try linarith
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ### 2. Counterexample 1: Closed-Interval Slice Overlap and Uncovered Spectral Tail -/

/-- Eigenvalue breakpoint tuple `t = (0, λ₀, …, λₙ₋₁)` prepending `0` to
`normLapEigenvaluesAsc G`. -/
noncomputable def eigenvalueBreakpoints {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : Fin (n + 1) → ℝ :=
  Fin.cons 0 (normLapEigenvaluesAsc G)

theorem eigenvalueBreakpoints_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    eigenvalueBreakpoints G = Fin.cons 0 (normLapEigenvaluesAsc G) := by rfl

@[simp] theorem eigenvalueBreakpoints_zero {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : eigenvalueBreakpoints G 0 = 0 := by rfl

@[simp] theorem eigenvalueBreakpoints_succ {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (i : Fin n) :
    eigenvalueBreakpoints G i.succ = normLapEigenvaluesAsc G i := by rfl

/-- Monotonicity of `eigenvalueBreakpoints` for any graph `G`. -/
theorem monotone_eigenvalueBreakpoints {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Monotone (eigenvalueBreakpoints G) := by
  rcases n with _ | m
  · intro a b _
    rw [Fin.eq_zero a, Fin.eq_zero b]
  · refine Fin.monotone_iff_le_succ.mpr fun i ↦ ?_
    cases i using Fin.cases with
    | zero =>
        change eigenvalueBreakpoints G 0 ≤ eigenvalueBreakpoints G (0 : Fin (m + 1)).succ
        rw [eigenvalueBreakpoints_zero, eigenvalueBreakpoints_succ]
        exact normLapEigenvaluesAsc_nonneg G 0
    | succ j =>
        change eigenvalueBreakpoints G j.castSucc.succ ≤ eigenvalueBreakpoints G j.succ.succ
        rw [eigenvalueBreakpoints_succ, eigenvalueBreakpoints_succ]
        exact monotone_normLapEigenvaluesAsc G j.castSucc_le_succ

/-- On `pathGraph3`, `eigenvalueBreakpoints pathGraph3 = ![0, 0, 1, 2]`. -/
theorem eigenvalueBreakpoints_pathGraph3 :
    eigenvalueBreakpoints pathGraph3 = ![0, 0, 1, 2] := by
  ext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
      rw [eigenvalueBreakpoints_succ]
      fin_cases j <;> simp

/-- On `⊤ : SimpleGraph (Fin 3)`, `eigenvalueBreakpoints = ![0, 0, 3 / 2, 3 / 2]`. -/
theorem eigenvalueBreakpoints_top_fin_three :
    eigenvalueBreakpoints (⊤ : SimpleGraph (Fin 3)) = ![0, 0, 3 / 2, 3 / 2] := by
  ext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
      rw [eigenvalueBreakpoints_succ, normLapEigenvaluesAsc_top_fin_three]
      fin_cases j <;> rfl

/-- At the interior eigenvalue `x = 1` of `pathGraph3`, the literal closed-interval slices of the
constant filter `f = 1` sum to `2` rather than `1`. -/
theorem sum_closedFunctionSlice_pathGraph3_one :
    (∑ s : Fin 3,
      closedFunctionSlice (eigenvalueBreakpoints pathGraph3) (fun _ ↦ 1) s 1) = 2 := by
  rw [eigenvalueBreakpoints_pathGraph3, Fin.sum_univ_three,
    closedFunctionSlice_of_notMem _ _ 0 (by simp),
    closedFunctionSlice_of_mem _ _ 1 (by simp),
    closedFunctionSlice_of_mem _ _ 2 (by simp)]
  norm_num

/-- Counterexample showing that for the smooth positive filter `f = 1` on `pathGraph3`, the sum of
literal closed-interval slices disagrees with `f` at `x = 1 ∈ [0, 2]`. -/
theorem closedFunctionSlice_sum_ne_counterexample :
    pathGraph3.Connected ∧
      (∀ v : Fin 3, 0 < pathGraph3.degree v) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ ↦ (1 : ℝ)) ∧
      (1 : ℝ) ∈ Set.Icc (0 : ℝ) 2 ∧
      (∑ s : Fin 3,
        closedFunctionSlice (eigenvalueBreakpoints pathGraph3) (fun _ ↦ 1) s 1) ≠ 1 := by
  refine ⟨connected_pathGraph3, degree_pathGraph3_pos, contDiff_const, by norm_num, ?_⟩
  rw [sum_closedFunctionSlice_pathGraph3_one]; norm_num

/-- On `⊤ : SimpleGraph (Fin 3)` (`λ₂ = 3 / 2 < 2`), both closed-interval and half-open
eigenvalue-only slice sums vanish at `x = 2 ∈ [0, 2]`. -/
theorem tail_slice_uncovered_top_fin_three_counterexample :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧
      (∀ v : Fin 3, 0 < (⊤ : SimpleGraph (Fin 3)).degree v) ∧
      (2 : ℝ) ∈ Set.Icc (0 : ℝ) 2 ∧
      (∑ s : Fin 3,
        closedFunctionSlice (eigenvalueBreakpoints (⊤ : SimpleGraph (Fin 3)))
          (fun _ ↦ 1) s 2) = 0 ∧
      (∑ s : Fin 3,
        functionSlice (eigenvalueBreakpoints (⊤ : SimpleGraph (Fin 3)))
          (fun _ ↦ 1) s 2) = 0 := by
  refine ⟨connected_top_fin_three, fun v ↦ by rw [degree_top_fin_three]; decide, by norm_num,
    ?_, ?_⟩
  · rw [eigenvalueBreakpoints_top_fin_three]
    refine Finset.sum_eq_zero fun s _ ↦ closedFunctionSlice_of_notMem _ _ s ?_
    fin_cases s <;> simp <;> norm_num
  · rw [eigenvalueBreakpoints_top_fin_three]
    refine Finset.sum_eq_zero fun s _ ↦ functionSlice_of_notMem _ _ s ?_
    fin_cases s
    · simp [sliceInterval_def]
    · simp [sliceInterval_def]; norm_num
    · simp [sliceInterval_def]

/-! ### 3. Counterexample 2: Slice Polynomial Approximation Error Sum Exceeding Global Error -/

private lemma C_mem_degreeLE_zero (c : ℝ) : Polynomial.C c ∈ Polynomial.degreeLE ℝ 0 :=
  Polynomial.mem_degreeLE.mpr Polynomial.degree_C_le

private lemma setIntegral_Icc_zero_two_of_eq_on_Ioc {g : ℝ → ℝ} {c₁ c₂ : ℝ}
    (h1 : ∀ x ∈ Set.Ioc (0 : ℝ) 1, g x = c₁) (h2 : ∀ x ∈ Set.Ioc (1 : ℝ) 2, g x = c₂) :
    (∫ x in Set.Icc (0 : ℝ) 2, g x) = c₁ + c₂ := by
  have hunion : Set.Ioc (0 : ℝ) 2 = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioc (1 : ℝ) 2 :=
    (Set.Ioc_union_Ioc_eq_Ioc zero_le_one one_le_two).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioc (1 : ℝ) 2) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2.1
  have hint1 : IntegrableOn g (Set.Ioc (0 : ℝ) 1) volume :=
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).congr_fun
      (fun x hx ↦ (h1 x hx).symm) measurableSet_Ioc
  have hint2 : IntegrableOn g (Set.Ioc (1 : ℝ) 2) volume :=
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).congr_fun
      (fun x hx ↦ (h2 x hx).symm) measurableSet_Ioc
  rw [integral_Icc_eq_integral_Ioc, hunion,
    setIntegral_union hdisj measurableSet_Ioc hint1 hint2,
    setIntegral_congr_fun measurableSet_Ioc h1, setIntegral_congr_fun measurableSet_Ioc h2,
    setIntegral_const, setIntegral_const]
  simp [Measure.real, Real.volume_Ioc]; ring

private lemma polyApproxErrorCont_zero_of_eq_on_Ioc {g : ℝ → ℝ}
    (hg : MemLp g 2 spectralMeasure) {a b : ℝ}
    (ha : ∀ x ∈ Set.Ioc (0 : ℝ) 1, g x = a) (hb : ∀ x ∈ Set.Ioc (1 : ℝ) 2, g x = b) :
    polyApproxErrorCont 0 g = (a - b) ^ 2 / 2 := by
  refine le_antisymm ?_ ?_
  · refine (polyApproxErrorCont_le_of_mem_degreeLE 0 hg
      (C_mem_degreeLE_zero ((a + b) / 2))).trans_eq ?_
    refine (setIntegral_Icc_zero_two_of_eq_on_Ioc
      (c₁ := ((a + b) / 2 - a) ^ 2) (c₂ := ((a + b) / 2 - b) ^ 2) ?_ ?_).trans (by ring)
    · intro x hx; rw [Polynomial.eval_C, ha x hx, sq_abs]
    · intro x hx; rw [Polynomial.eval_C, hb x hx, sq_abs]
  · rw [polyApproxErrorCont_def]
    let c := (lsePolyCont 0 g).coeff 0
    have hP : lsePolyCont 0 g = Polynomial.C c :=
      Polynomial.eq_C_of_degree_le_zero (degree_lsePolyCont_le 0 g)
    have hint : (∫ x in Set.Icc (0 : ℝ) 2, |(lsePolyCont 0 g).eval x - g x| ^ 2) =
        (c - a) ^ 2 + (c - b) ^ 2 := by
      refine setIntegral_Icc_zero_two_of_eq_on_Ioc ?_ ?_
      · intro x hx; rw [hP, Polynomial.eval_C, ha x hx, sq_abs]
      · intro x hx; rw [hP, Polynomial.eval_C, hb x hx, sq_abs]
    rw [hint]; nlinarith [sq_nonneg (c - (a + b) / 2)]

/-- Degree-`0` continuous `L²([0, 2])` approximation error of `f = 1` equals `0`. -/
theorem polyApproxErrorCont_const_one_zero : polyApproxErrorCont 0 (fun _ ↦ 1) = 0 := by
  simpa using polyApproxErrorCont_eval_of_mem_degreeLE (D := 0) (C_mem_degreeLE_zero 1)

/-- On `pathGraph3` at degree `D = 0`, the continuous `L²([0, 2])` approximation errors of the
disjoint slices of `f = 1` sum to `1` (`0 + 1 / 2 + 1 / 2`). -/
theorem sum_polyApproxErrorCont_functionSlice_pathGraph3 :
    (∑ s : Fin 3,
      polyApproxErrorCont 0
        (functionSlice (eigenvalueBreakpoints pathGraph3) (fun _ ↦ 1) s)) = 1 := by
  let t := eigenvalueBreakpoints pathGraph3
  have ht : t = ![0, 0, 1, 2] := eigenvalueBreakpoints_pathGraph3
  have hmem : ∀ s : Fin 3, MemLp (functionSlice t (fun _ ↦ 1) s) 2 spectralMeasure := fun s ↦ by
    rw [functionSlice_def]
    exact MemLp.indicator_spectralMeasure (measurableSet_sliceInterval t s)
      (ContinuousOn.memLp_spectralMeasure continuousOn_const)
  have hs0 : polyApproxErrorCont 0 (functionSlice t (fun _ ↦ 1) 0) = (0 - 0) ^ 2 / 2 := by
    refine polyApproxErrorCont_zero_of_eq_on_Ioc (hmem 0) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · refine functionSlice_of_notMem _ _ 0 fun h ↦ ?_
      rw [ht, sliceInterval_def] at h; dsimp at h; linarith [h.2, hx.1]
    · refine functionSlice_of_notMem _ _ 0 fun h ↦ ?_
      rw [ht, sliceInterval_def] at h; dsimp at h; linarith [h.2, hx.1]
  have hs1 : polyApproxErrorCont 0 (functionSlice t (fun _ ↦ 1) 1) = (1 - 0) ^ 2 / 2 := by
    refine polyApproxErrorCont_zero_of_eq_on_Ioc (hmem 1) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · exact functionSlice_of_mem _ _ 1 (by rw [ht, sliceInterval_def]; simpa using hx)
    · refine functionSlice_of_notMem _ _ 1 fun h ↦ ?_
      rw [ht, sliceInterval_def] at h; dsimp at h; linarith [h.2, hx.1]
  have hs2 : polyApproxErrorCont 0 (functionSlice t (fun _ ↦ 1) 2) = (0 - 1) ^ 2 / 2 := by
    refine polyApproxErrorCont_zero_of_eq_on_Ioc (hmem 2) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · refine functionSlice_of_notMem _ _ 2 fun h ↦ ?_
      rw [ht, sliceInterval_def] at h; dsimp at h; linarith [h.1, hx.2]
    · exact functionSlice_of_mem _ _ 2 (by rw [ht, sliceInterval_def]; simpa using hx)
  rw [Fin.sum_univ_three, hs0, hs1, hs2]; norm_num

/-- On `pathGraph3` at degree `D = 0`, the continuous `L²([0, 2])` approximation errors of the
literal closed-interval slices of `f = 1` also sum to `1`. -/
theorem sum_polyApproxErrorCont_closedFunctionSlice_pathGraph3 :
    (∑ s : Fin 3,
      polyApproxErrorCont 0
        (closedFunctionSlice (eigenvalueBreakpoints pathGraph3) (fun _ ↦ 1) s)) = 1 := by
  refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans
    sum_polyApproxErrorCont_functionSlice_pathGraph3
  have hae : closedFunctionSlice (eigenvalueBreakpoints pathGraph3) (fun _ ↦ 1) s =ᵐ[
      spectralMeasure] functionSlice (eigenvalueBreakpoints pathGraph3) (fun _ ↦ 1) s :=
    ae_restrict_of_ae (functionSlice_ae_eq_closedFunctionSlice _ _ s).symm
  rw [polyApproxErrorCont_def, polyApproxErrorCont_def, lsePolyCont_congr_ae 0 hae]
  refine integral_congr_ae ?_
  filter_upwards [hae] with x hx
  rw [hx]

/-- Continuous `L²([0, 2])` counterexample showing that for smooth nonnegative `f = 1` on
`pathGraph3` (`t = ![0, 0, 1, 2]`, `D = 0`), `∑ s, ε_s = 1 > 0 = ε` for both half-open and
closed-interval function slices. -/
theorem not_sum_polyApproxErrorCont_le_counterexample :
    let f : ℝ → ℝ := fun _ ↦ 1
    Monotone (eigenvalueBreakpoints pathGraph3) ∧
      eigenvalueBreakpoints pathGraph3 0 = 0 ∧
      eigenvalueBreakpoints pathGraph3 (Fin.last 3) = 2 ∧
      ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∀ x : ℝ, 0 ≤ f x) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 2,
        (∑ s : Fin 3, functionSlice (eigenvalueBreakpoints pathGraph3) f s x) = f x) ∧
      ¬ ((∑ s : Fin 3,
          polyApproxErrorCont 0 (functionSlice (eigenvalueBreakpoints pathGraph3) f s)) ≤
          polyApproxErrorCont 0 f) ∧
      ¬ ((∑ s : Fin 3,
          polyApproxErrorCont 0 (closedFunctionSlice (eigenvalueBreakpoints pathGraph3) f s)) ≤
          polyApproxErrorCont 0 f) := by
  dsimp only
  have ht3 : eigenvalueBreakpoints pathGraph3 (Fin.last 3) = 2 := by
    rw [eigenvalueBreakpoints_pathGraph3]; rfl
  refine ⟨monotone_eigenvalueBreakpoints pathGraph3, rfl, ht3, contDiff_const,
    fun _ ↦ zero_le_one, fun x hx ↦ ?_, ?_, ?_⟩
  · refine sum_functionSlice_eq_of_mem (monotone_eigenvalueBreakpoints pathGraph3) (by decide)
      (fun _ ↦ 1) ?_
    rwa [eigenvalueBreakpoints_zero, ht3]
  · rw [sum_polyApproxErrorCont_functionSlice_pathGraph3, polyApproxErrorCont_const_one_zero]
    norm_num
  · rw [sum_polyApproxErrorCont_closedFunctionSlice_pathGraph3,
      polyApproxErrorCont_const_one_zero]
    norm_num

/-- Degree-`0` discrete Frobenius approximation error of `f = 1` on `pathGraph3` is `0`. -/
theorem polyApproxErrorDisc_const_one_zero :
    polyApproxErrorDisc 0 (normLapEigenvaluesAsc pathGraph3) (fun _ ↦ 1) = 0 := by
  simpa using polyApproxErrorDisc_eval_of_mem_degreeLE 0 (normLapEigenvaluesAsc pathGraph3)
    (C_mem_degreeLE_zero 1)

/-- On `pathGraph3` at degree `D = 0`, the discrete Frobenius approximation errors of the disjoint
slices of `f = 1` have strictly positive sum. -/
theorem sum_polyApproxErrorDisc_functionSlice_pathGraph3_pos :
    0 < ∑ s : Fin 3,
      polyApproxErrorDisc 0 (normLapEigenvaluesAsc pathGraph3)
        (functionSlice (eigenvalueBreakpoints pathGraph3) (fun _ ↦ 1) s) := by
  let lam := normLapEigenvaluesAsc pathGraph3
  let g := functionSlice (eigenvalueBreakpoints pathGraph3) (fun _ ↦ 1) 0
  have hg_pos : 0 < polyApproxErrorDisc 0 lam g := by
    let c := (lsePolyDisc 0 lam g).coeff 0
    have hP : lsePolyDisc 0 lam g = Polynomial.C c :=
      Polynomial.eq_C_of_degree_le_zero (degree_lsePolyDisc_le 0 lam g)
    have hsq_pos : 0 < polyApproxErrorDisc 0 lam g ^ 2 := by
      rw [polyApproxErrorDisc_eq_euclidean_norm, hP, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_three]
      have hg0 : g (lam 0) = 1 := functionSlice_of_mem _ _ 0
        (by simp [lam, eigenvalueBreakpoints_pathGraph3, sliceInterval_def])
      have hg1 : g (lam 1) = 0 := functionSlice_of_notMem _ _ 0
        (by simp [lam, eigenvalueBreakpoints_pathGraph3, sliceInterval_def])
      have hg2 : g (lam 2) = 0 := functionSlice_of_notMem _ _ 0
        (by simp [lam, eigenvalueBreakpoints_pathGraph3, sliceInterval_def])
      simp only [Polynomial.eval_C, hg0, hg1, hg2, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (c - 1 / 3)]
    exact lt_of_le_of_ne (polyApproxErrorDisc_nonneg 0 lam g)
      (fun h0 ↦ by rw [← h0] at hsq_pos; norm_num at hsq_pos)
  rw [Fin.sum_univ_three]
  linarith [polyApproxErrorDisc_nonneg 0 lam
      (functionSlice (eigenvalueBreakpoints pathGraph3) (fun _ ↦ 1) 1),
    polyApproxErrorDisc_nonneg 0 lam
      (functionSlice (eigenvalueBreakpoints pathGraph3) (fun _ ↦ 1) 2)]

/-- Discrete Frobenius counterexample showing that on `pathGraph3` (`lam = ![0, 1, 2]`, `D = 0`,
`f = 1`), the disjoint slices sum to `f` at every eigenvalue while `∑ s, ε_s > 0 = ε`. -/
theorem not_sum_polyApproxErrorDisc_le_counterexample :
    (∀ i : Fin 3,
      (∑ s : Fin 3,
        functionSlice (eigenvalueBreakpoints pathGraph3) (fun _ ↦ 1) s
          (normLapEigenvaluesAsc pathGraph3 i)) = 1) ∧
      polyApproxErrorDisc 0 (normLapEigenvaluesAsc pathGraph3) (fun _ ↦ 1) = 0 ∧
      ¬ ((∑ s : Fin 3,
          polyApproxErrorDisc 0 (normLapEigenvaluesAsc pathGraph3)
            (functionSlice (eigenvalueBreakpoints pathGraph3) (fun _ ↦ 1) s)) ≤
          polyApproxErrorDisc 0 (normLapEigenvaluesAsc pathGraph3) (fun _ ↦ 1)) := by
  refine ⟨fun i ↦ ?_, polyApproxErrorDisc_const_one_zero, ?_⟩
  · refine sum_functionSlice_eq_of_mem (monotone_eigenvalueBreakpoints pathGraph3) (by decide)
      (fun _ ↦ 1) ?_
    have ht3 : eigenvalueBreakpoints pathGraph3 (Fin.last 3) = 2 := by
      rw [eigenvalueBreakpoints_pathGraph3]; rfl
    rw [eigenvalueBreakpoints_zero, ht3]
    exact ⟨normLapEigenvaluesAsc_nonneg pathGraph3 i, normLapEigenvaluesAsc_le_two pathGraph3 i⟩
  · rw [polyApproxErrorDisc_const_one_zero]
    exact not_le_of_gt sum_polyApproxErrorDisc_functionSlice_pathGraph3_pos

/-! ### 4. Counterexample 3: One-Layer GNN Construction Error Lower Bound -/

private lemma singularValue_eq_one_of_isOrthonormalCols {m : Type*} [Fintype m] {r : ℕ}
    {X : Matrix m (Fin r) ℝ} (hX : X.IsOrthonormalCols) {k : ℕ} (hk : k < r) :
    X.singularValue k = 1 := by
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin r))) :=
    ⟨k, by simpa [finrank_euclideanSpace] using hk⟩
  rw [Matrix.singularValue_def]
  change X.toEuclideanLin.singularValues idx = 1
  rw [← X.toEuclideanLin.norm_apply_rightSingularBasis idx, hX.norm_toEuclideanLin]
  exact X.toEuclideanLin.rightSingularBasis.orthonormal.1 idx

private lemma frobenius_norm_one_fin (n : ℕ) :
    ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ = Real.sqrt n := by
  rw [← Matrix.diagonal_one, frobenius_norm_diagonal_eq_euclidean_norm]
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg n)]
  simp

/-- For `D = 0`, `f = 1`, and `X = W = I₃` on `pathGraph3`, `gnnConstructionError` vanishes. -/
theorem gnnConstructionError_pathGraph3_const_one_zero :
    gnnConstructionError 0 (normLapEigenvectors pathGraph3)
      (normLapEigenvaluesAsc pathGraph3) (1 : Matrix (Fin 3) (Fin 3) ℝ)
      (1 : Matrix (Fin 3) (Fin 3) ℝ) (fun _ ↦ 1) = 0 := by
  rw [gnnConstructionError_def]
  have hdiag : (fun i : Fin 3 ↦
      (lsePolyDisc 0 (normLapEigenvaluesAsc pathGraph3) (fun _ ↦ 1)).eval
        (normLapEigenvaluesAsc pathGraph3 i) - 1) = 0 := by
    ext i
    simpa using sub_eq_zero.mpr (eval_lsePolyDisc_of_mem_degreeLE 0
      (normLapEigenvaluesAsc pathGraph3) (C_mem_degreeLE_zero 1) i)
  simp [hdiag]

/-- Square nonsingular (`n = m = c = 3`) counterexample on `pathGraph3` showing that for
`X = W = I₃`, `‖W‖_F ≤ √3`, `D = 0`, and `f = 1`, `δ_X δ_W ∑_s ε_s > 0 = ξ`. -/
theorem not_gnnConstructionError_square_lower_bound_counterexample :
    let U := normLapEigenvectors pathGraph3
    let lam := normLapEigenvaluesAsc pathGraph3
    let X : Matrix (Fin 3) (Fin 3) ℝ := 1
    let W : Matrix (Fin 3) (Fin 3) ℝ := 1
    ‖W‖ ≤ Real.sqrt 3 ∧
      X.singularValue 2 = 1 ∧
      W.singularValue 2 = 1 ∧
      gnnConstructionError 0 U lam X W (fun _ ↦ 1) = 0 ∧
      0 < X.singularValue 2 * W.singularValue 2 *
        (∑ s : Fin 3,
          polyApproxErrorDisc 0 lam
            (functionSlice (eigenvalueBreakpoints pathGraph3) (fun _ ↦ 1) s)) ∧
      ¬ (X.singularValue 2 * W.singularValue 2 *
          (∑ s : Fin 3,
            polyApproxErrorDisc 0 lam
              (functionSlice (eigenvalueBreakpoints pathGraph3) (fun _ ↦ 1) s)) ≤
          gnnConstructionError 0 U lam X W (fun _ ↦ 1)) := by
  dsimp only
  have hsv : (1 : Matrix (Fin 3) (Fin 3) ℝ).singularValue 2 = 1 :=
    singularValue_eq_one_of_isOrthonormalCols (Matrix.isOrthonormalCols_iff.mpr (by simp))
      (by decide)
  refine ⟨(frobenius_norm_one_fin 3).le, hsv, hsv,
    gnnConstructionError_pathGraph3_const_one_zero, ?_, ?_⟩
  · rw [hsv, one_mul, one_mul]
    exact sum_polyApproxErrorDisc_functionSlice_pathGraph3_pos
  · rw [hsv, one_mul, one_mul, gnnConstructionError_pathGraph3_const_one_zero]
    exact not_le_of_gt sum_polyApproxErrorDisc_functionSlice_pathGraph3_pos

/-- `3 × 1` feature matrix `X` whose single column is column `1` of
`normLapEigenvectors pathGraph3` (unit eigenvector for `λ₁ = 1`). -/
noncomputable def pathGraph3MidEigenvectorCol : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ normLapEigenvectors pathGraph3 i 1

theorem pathGraph3MidEigenvectorCol_def :
    pathGraph3MidEigenvectorCol = Matrix.of fun i _ ↦ normLapEigenvectors pathGraph3 i 1 := by rfl

@[simp] theorem pathGraph3MidEigenvectorCol_apply (i : Fin 3) (j : Fin 1) :
    pathGraph3MidEigenvectorCol i j = normLapEigenvectors pathGraph3 i 1 := by rfl

/-- Spectral coordinates `Uᵀ X` of `pathGraph3MidEigenvectorCol` equal `![![0], ![1], ![0]]`. -/
theorem transpose_normLapEigenvectors_mul_midEigenvectorCol :
    (normLapEigenvectors pathGraph3)ᵀ * pathGraph3MidEigenvectorCol =
      Matrix.of ![![(0 : ℝ)], ![1], ![0]] := by
  ext i j
  obtain rfl : j = 0 := Subsingleton.elim j 0
  have hUtU := congr_fun (congr_fun (transpose_mul_normLapEigenvectors pathGraph3) i) 1
  have hcol : ((normLapEigenvectors pathGraph3)ᵀ * pathGraph3MidEigenvectorCol) i 0 =
      ((normLapEigenvectors pathGraph3)ᵀ * normLapEigenvectors pathGraph3) i 1 := by
    simp [Matrix.mul_apply]
  rw [hcol, hUtU]
  fin_cases i <;> simp [Matrix.one_apply]

/-- `pathGraph3MidEigenvectorCol` has orthonormal columns (`Xᵀ X = I₁`). -/
theorem isOrthonormalCols_pathGraph3MidEigenvectorCol :
    pathGraph3MidEigenvectorCol.IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  have hUtU := congr_fun (congr_fun (transpose_mul_normLapEigenvectors pathGraph3) 1) 1
  ext i j
  obtain rfl : i = 0 := Subsingleton.elim i 0
  obtain rfl : j = 0 := Subsingleton.elim j 0
  simpa [Matrix.mul_apply] using hUtU

/-- Unique singular value `σ₀(X)` of `pathGraph3MidEigenvectorCol` equals `1`. -/
theorem singularValue_pathGraph3MidEigenvectorCol_zero :
    pathGraph3MidEigenvectorCol.singularValue 0 = 1 :=
  singularValue_eq_one_of_isOrthonormalCols isOrthonormalCols_pathGraph3MidEigenvectorCol
    (by decide)

/-- Degree-`0` discrete LSE polynomial approximant of `id` on `![0, 1, 2]` is `Polynomial.C 1`. -/
theorem lsePolyDisc_zero_pathGraph3_id :
    lsePolyDisc 0 (normLapEigenvaluesAsc pathGraph3) id = Polynomial.C 1 := by
  let lam := normLapEigenvaluesAsc pathGraph3
  let c := (lsePolyDisc 0 lam id).coeff 0
  have hP : lsePolyDisc 0 lam id = Polynomial.C c :=
    Polynomial.eq_C_of_degree_le_zero (degree_lsePolyDisc_le 0 lam id)
  have h1mem : (1 : ℝ[X]) ∈ Polynomial.degreeLE ℝ 0 := by
    rw [← Polynomial.C_1]; exact C_mem_degreeLE_zero 1
  have horth := sum_sub_lsePolyDisc_mul_eq_zero 0 lam id h1mem
  rw [hP, Fin.sum_univ_three] at horth
  simp only [lam, id_eq, Polynomial.eval_C, Polynomial.eval_one, mul_one,
    normLapEigenvaluesAsc_pathGraph3_zero, normLapEigenvaluesAsc_pathGraph3_one,
    normLapEigenvaluesAsc_pathGraph3_two] at horth
  have hc : c = 1 := by linarith
  rw [hP, hc]

/-- Degree-`0` discrete approximation error of `id` on `pathGraph3` equals `√2`. -/
theorem polyApproxErrorDisc_zero_pathGraph3_id :
    polyApproxErrorDisc 0 (normLapEigenvaluesAsc pathGraph3) id = Real.sqrt 2 := by
  rw [polyApproxErrorDisc_eq_euclidean_norm, lsePolyDisc_zero_pathGraph3_id]
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.sq_sqrt (by norm_num)]
  simp [Real.norm_eq_abs, sq_abs]; norm_num

/-- Rectangular `n = 3 > m = c = 1` construction error vanishes when `X` aligns with the
`λ₁ = 1` eigenvector and `f = id`, `D = 0`. -/
theorem gnnConstructionError_zero_pathGraph3_rect_id :
    gnnConstructionError 0 (normLapEigenvectors pathGraph3)
      (normLapEigenvaluesAsc pathGraph3) pathGraph3MidEigenvectorCol
      (1 : Matrix (Fin 1) (Fin 1) ℝ) id = 0 := by
  rw [gnnConstructionError_def, lsePolyDisc_zero_pathGraph3_id, Matrix.mul_one]
  have hmid : Matrix.diagonal (fun i : Fin 3 ↦
      (Polynomial.C (1 : ℝ)).eval (normLapEigenvaluesAsc pathGraph3 i) -
        id (normLapEigenvaluesAsc pathGraph3 i)) *
      ((normLapEigenvectors pathGraph3)ᵀ * pathGraph3MidEigenvectorCol) = 0 := by
    rw [transpose_normLapEigenvectors_mul_midEigenvectorCol]
    ext i j
    obtain rfl : j = 0 := Subsingleton.elim j 0
    fin_cases i <;> simp [Matrix.diagonal_mul]
  have hzero : normLapEigenvectors pathGraph3 *
      Matrix.diagonal (fun i ↦ (Polynomial.C (1 : ℝ)).eval
        (normLapEigenvaluesAsc pathGraph3 i) - id (normLapEigenvaluesAsc pathGraph3 i)) *
      (normLapEigenvectors pathGraph3)ᵀ * pathGraph3MidEigenvectorCol = 0 := by
    simp only [Matrix.mul_assoc, hmid, Matrix.mul_zero]
  rw [hzero, norm_zero]

/-- Rectangular (`n = 3 > m = c = 1`) counterexample to the intermediate perturbation lower bound
`σ₀(X) σ₀(W) ε ≤ ξ`: for `f = id`, `D = 0`, `X = pathGraph3MidEigenvectorCol`, and `W = I₁`,
`σ₀(X) = σ₀(W) = 1` and `ε = √2 > 0`, whereas `ξ = 0`. -/
theorem not_gnnConstructionError_rect_step_one_counterexample :
    let U := normLapEigenvectors pathGraph3
    let lam := normLapEigenvaluesAsc pathGraph3
    let X := pathGraph3MidEigenvectorCol
    let W : Matrix (Fin 1) (Fin 1) ℝ := 1
    ContDiff ℝ (⊤ : ℕ∞) (id : ℝ → ℝ) ∧
      ‖W‖ ≤ 1 ∧
      X.singularValue 0 = 1 ∧
      W.singularValue 0 = 1 ∧
      polyApproxErrorDisc 0 lam id = Real.sqrt 2 ∧
      gnnConstructionError 0 U lam X W id = 0 ∧
      ¬ (X.singularValue 0 * W.singularValue 0 * polyApproxErrorDisc 0 lam id ≤
          gnnConstructionError 0 U lam X W id) := by
  dsimp only
  have hsv1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).singularValue 0 = 1 :=
    singularValue_eq_one_of_isOrthonormalCols (Matrix.isOrthonormalCols_iff.mpr (by simp))
      (by decide)
  have hn1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 1 := by
    simpa using (frobenius_norm_one_fin 1).le
  refine ⟨contDiff_id, hn1, singularValue_pathGraph3MidEigenvectorCol_zero, hsv1,
    polyApproxErrorDisc_zero_pathGraph3_id, gnnConstructionError_zero_pathGraph3_rect_id, ?_⟩
  rw [singularValue_pathGraph3MidEigenvectorCol_zero, hsv1,
    polyApproxErrorDisc_zero_pathGraph3_id, gnnConstructionError_zero_pathGraph3_rect_id,
    one_mul, one_mul]
  exact not_le_of_gt (Real.sqrt_pos.mpr (by norm_num))

end Papers.arxiv_2404_15354
