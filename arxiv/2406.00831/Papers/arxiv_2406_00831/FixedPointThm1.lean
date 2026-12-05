module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayar Karmakar, Moumanti Podder, Souvik
   Roy, Soumyarup Sadhukhan, "Percolation games on rooted, edge-weighted random trees",
   arXiv:2406.00831, https://arxiv.org/abs/2406.00831v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00831.GameRecurrences
public import PaperLib.Probability.BranchingProcess.Extinction
public import Mathlib.Data.Matrix.Basic

/-!
# Matrix Fixed-Point Characterization (`Theorem~\ref{thm:1}`)

This module defines the $(\kappa-1)\times(\kappa-1)$ matrix space $\mathcal{S}$, entrywise
matrix order `matLE` ($\preceq$), transition matrix `matP`, matrix operators `matF`, `matG`,
and `matH` (`\eqref{fixed_point_eq}`, `\eqref{g_composition}`), proves monotonicity
`Lemma~\ref{lem:monotone_h}`, and proves `Theorem~\ref{thm:1}` (including
`\eqref{smallest_largest_fixed_point}`).

## Main declarations

- `Papers.arxiv_2406_00831.matS`, `Papers.arxiv_2406_00831.matLE`,
  `Papers.arxiv_2406_00831.matJ`, `Papers.arxiv_2406_00831.vecE1`,
  `Papers.arxiv_2406_00831.vecOne`, `Papers.arxiv_2406_00831.matP`,
  `Papers.arxiv_2406_00831.matF`, `Papers.arxiv_2406_00831.matG`,
  `Papers.arxiv_2406_00831.matH`, `Papers.arxiv_2406_00831.matL`,
  `Papers.arxiv_2406_00831.matW`, `Papers.arxiv_2406_00831.matLFin`,
  `Papers.arxiv_2406_00831.matWFin`
- `Papers.arxiv_2406_00831.matG_antitoneOn`, `Papers.arxiv_2406_00831.matH_monotoneOn`
  (`Lemma~\ref{lem:monotone_h}`)
- `Papers.arxiv_2406_00831.thm_1` (`Theorem~\ref{thm:1}`),
  `Papers.arxiv_2406_00831.matG_unique_fixed_point_of_matH_unique`

## Source correspondence

- `arXiv:2406.00831v1` §4 (`Theorem~\ref{thm:1}`, `\eqref{fixed_point_eq}`,
  `\eqref{smallest_largest_fixed_point}`, `\eqref{g_composition}`): `matS`, `matLE`, `matP`,
  `matF`, `matG`, `matH`, `matL`, `matW`, `thm_1`.
- `arXiv:2406.00831v1` §6.3 (`Lemma~\ref{lem:monotone_h}`): `matH_monotoneOn`, `thm_1`,
  `matG_unique_fixed_point_of_matH_unique`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2406_00831

/-! ### 1. Matrix operators and entrywise ordering -/

section MatrixOperators

/-- Compact unit cube $\mathcal{S} = [0,1]^{(\kappa-1)\times(\kappa-1)}$ of matrices. -/
def matS (κ : ℕ) : Set (Matrix (Fin (κ - 1)) (Fin (κ - 1)) ℝ) :=
  {X | ∀ i j, X i j ∈ Icc (0 : ℝ) 1}

/-- Entrywise ordering $A \preceq B$ on $(\kappa-1)\times(\kappa-1)$ real matrices. -/
def matLE {κ : ℕ} (A B : Matrix (Fin (κ - 1)) (Fin (κ - 1)) ℝ) : Prop :=
  ∀ i j, A i j ≤ B i j

/-- Definitional unfolding of `matLE`. -/
theorem matLE_def {κ : ℕ} (A B : Matrix (Fin (κ - 1)) (Fin (κ - 1)) ℝ) :
    matLE A B ↔ ∀ i j, A i j ≤ B i j := Iff.rfl

theorem matLE_refl {κ : ℕ} (A : Matrix (Fin (κ - 1)) (Fin (κ - 1)) ℝ) : matLE A A :=
  fun _ _ ↦ le_rfl

theorem matLE_trans {κ : ℕ} {A B C : Matrix (Fin (κ - 1)) (Fin (κ - 1)) ℝ}
    (h1 : matLE A B) (h2 : matLE B C) : matLE A C :=
  fun i j ↦ (h1 i j).trans (h2 i j)

theorem matLE_antisymm {κ : ℕ} {A B : Matrix (Fin (κ - 1)) (Fin (κ - 1)) ℝ}
    (h1 : matLE A B) (h2 : matLE B A) : A = B := by
  ext i j; exact le_antisymm (h1 i j) (h2 i j)

/-- All-ones matrix $J = \mathbf{1}\mathbf{1}^T$. -/
def matJ (κ : ℕ) : Matrix (Fin (κ - 1)) (Fin (κ - 1)) ℝ := Matrix.of fun _ _ ↦ 1

/-- First standard basis column vector $\mathbf{e}_1$. -/
def vecE1 (κ : ℕ) : Fin (κ - 1) → ℝ := fun i ↦ if (i : ℕ) = 0 then 1 else 0

/-- All-ones column vector $\mathbf{1}$. -/
def vecOne (κ : ℕ) : Fin (κ - 1) → ℝ := fun _ ↦ 1

/-- Tridiagonal transition matrix $P$ of size $(\kappa - 1) \times (\kappa - 1)$. -/
def matP (pm1 p0 p1 : ℝ) (κ : ℕ) : Matrix (Fin (κ - 1)) (Fin (κ - 1)) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = (j : ℕ) + 1 then pm1
    else if i = j then p0
    else if (i : ℕ) + 1 = (j : ℕ) then p1
    else 0

/-- Coordinatewise PGF matrix map $f(A)_{i,j} = G(A_{i,j})$. -/
def matF (χ : Measure ℕ) {κ : ℕ} (X : Matrix (Fin (κ - 1)) (Fin (κ - 1)) ℝ) :
    Matrix (Fin (κ - 1)) (Fin (κ - 1)) ℝ :=
  Matrix.of fun i j ↦ TauCeti.Probability.pgf id χ (X i j)

/-- Half-step matrix operator $g(X) = f(p_{-1}\mathbf{e}_1\mathbf{1}^T + P(J - X^T))$. -/
def matG (χ : Measure ℕ) (pm1 p0 p1 : ℝ) {κ : ℕ}
    (X : Matrix (Fin (κ - 1)) (Fin (κ - 1)) ℝ) :
    Matrix (Fin (κ - 1)) (Fin (κ - 1)) ℝ :=
  matF χ (pm1 • Matrix.vecMulVec (vecE1 κ) (vecOne κ) +
    matP pm1 p0 p1 κ * (matJ κ - X.transpose))

/-- Fixed-point matrix operator $h = g \circ g$. -/
def matH (χ : Measure ℕ) (pm1 p0 p1 : ℝ) {κ : ℕ}
    (X : Matrix (Fin (κ - 1)) (Fin (κ - 1)) ℝ) :
    Matrix (Fin (κ - 1)) (Fin (κ - 1)) ℝ :=
  matG χ pm1 p0 p1 (matG χ pm1 p0 p1 X)

/-- Matrix $L$ with $L_{i,j} = \ell_{i+1,j+1}$. -/
def matL (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ : ℕ) :
    Matrix (Fin (κ - 1)) (Fin (κ - 1)) ℝ :=
  Matrix.of fun i j ↦ lossProb χ pm1 p0 p1 κ (i.1 + 1) (j.1 + 1)

/-- Matrix $W$ with $W_{i,j} = w_{i+1,j+1}$. -/
def matW (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ : ℕ) :
    Matrix (Fin (κ - 1)) (Fin (κ - 1)) ℝ :=
  Matrix.of fun i j ↦ winProb χ pm1 p0 p1 κ (i.1 + 1) (j.1 + 1)

/-- Finite-horizon matrix $L^{(n)}$. -/
def matLFin (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ n : ℕ) :
    Matrix (Fin (κ - 1)) (Fin (κ - 1)) ℝ :=
  Matrix.of fun i j ↦ lossFinProb χ pm1 p0 p1 κ n (i.1 + 1) (j.1 + 1)

/-- Finite-horizon matrix $W^{(n)}$. -/
def matWFin (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ n : ℕ) :
    Matrix (Fin (κ - 1)) (Fin (κ - 1)) ℝ :=
  Matrix.of fun i j ↦ winFinProb χ pm1 p0 p1 κ n (i.1 + 1) (j.1 + 1)

theorem mem_matS_iff {κ : ℕ} {X : Matrix (Fin (κ - 1)) (Fin (κ - 1)) ℝ} :
    X ∈ matS κ ↔ ∀ i j, X i j ∈ Icc (0 : ℝ) 1 := Iff.rfl

theorem matJ_def (κ : ℕ) : matJ κ = Matrix.of fun _ _ ↦ (1 : ℝ) := rfl

@[simp, grind =]
theorem matJ_apply (κ : ℕ) (i j : Fin (κ - 1)) : matJ κ i j = 1 := rfl

theorem vecE1_def (κ : ℕ) :
    vecE1 κ = fun i : Fin (κ - 1) ↦ if (i : ℕ) = 0 then (1 : ℝ) else 0 := rfl

@[simp, grind =]
theorem vecE1_apply (κ : ℕ) (i : Fin (κ - 1)) :
    vecE1 κ i = if (i : ℕ) = 0 then 1 else 0 := rfl

theorem vecOne_def (κ : ℕ) : vecOne κ = fun _ : Fin (κ - 1) ↦ (1 : ℝ) := rfl

@[simp, grind =]
theorem vecOne_apply (κ : ℕ) (i : Fin (κ - 1)) : vecOne κ i = 1 := rfl

theorem matP_def (pm1 p0 p1 : ℝ) (κ : ℕ) :
    matP pm1 p0 p1 κ = Matrix.of fun i j : Fin (κ - 1) ↦
      if (i : ℕ) = (j : ℕ) + 1 then pm1
      else if i = j then p0
      else if (i : ℕ) + 1 = (j : ℕ) then p1
      else 0 := rfl

theorem matP_apply (pm1 p0 p1 : ℝ) (κ : ℕ) (i j : Fin (κ - 1)) :
    matP pm1 p0 p1 κ i j =
      if (i : ℕ) = (j : ℕ) + 1 then pm1
      else if i = j then p0
      else if (i : ℕ) + 1 = (j : ℕ) then p1
      else 0 := rfl

theorem matF_def (χ : Measure ℕ) {κ : ℕ}
    (X : Matrix (Fin (κ - 1)) (Fin (κ - 1)) ℝ) :
    matF χ X = Matrix.of fun i j ↦ TauCeti.Probability.pgf id χ (X i j) := rfl

@[simp, grind =]
theorem matF_apply (χ : Measure ℕ) {κ : ℕ}
    (X : Matrix (Fin (κ - 1)) (Fin (κ - 1)) ℝ) (i j : Fin (κ - 1)) :
    matF χ X i j = TauCeti.Probability.pgf id χ (X i j) := rfl

theorem matG_def (χ : Measure ℕ) (pm1 p0 p1 : ℝ) {κ : ℕ}
    (X : Matrix (Fin (κ - 1)) (Fin (κ - 1)) ℝ) :
    matG χ pm1 p0 p1 X =
      matF χ (pm1 • Matrix.vecMulVec (vecE1 κ) (vecOne κ) +
        matP pm1 p0 p1 κ * (matJ κ - X.transpose)) := rfl

theorem matG_apply (χ : Measure ℕ) (pm1 p0 p1 : ℝ) {κ : ℕ}
    (X : Matrix (Fin (κ - 1)) (Fin (κ - 1)) ℝ) (i j : Fin (κ - 1)) :
    matG χ pm1 p0 p1 X i j =
      TauCeti.Probability.pgf id χ
        ((pm1 • Matrix.vecMulVec (vecE1 κ) (vecOne κ) +
          matP pm1 p0 p1 κ * (matJ κ - X.transpose)) i j) := rfl

theorem matH_def (χ : Measure ℕ) (pm1 p0 p1 : ℝ) {κ : ℕ}
    (X : Matrix (Fin (κ - 1)) (Fin (κ - 1)) ℝ) :
    matH χ pm1 p0 p1 X = matG χ pm1 p0 p1 (matG χ pm1 p0 p1 X) := rfl

theorem matH_apply (χ : Measure ℕ) (pm1 p0 p1 : ℝ) {κ : ℕ}
    (X : Matrix (Fin (κ - 1)) (Fin (κ - 1)) ℝ) (i j : Fin (κ - 1)) :
    matH χ pm1 p0 p1 X i j = matG χ pm1 p0 p1 (matG χ pm1 p0 p1 X) i j := rfl

theorem matL_def (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ : ℕ) :
    matL χ pm1 p0 p1 κ =
      Matrix.of fun i j ↦ lossProb χ pm1 p0 p1 κ (i.1 + 1) (j.1 + 1) := rfl

@[simp, grind =]
theorem matL_apply (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ : ℕ) (i j : Fin (κ - 1)) :
    matL χ pm1 p0 p1 κ i j = lossProb χ pm1 p0 p1 κ (i.1 + 1) (j.1 + 1) := rfl

theorem matW_def (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ : ℕ) :
    matW χ pm1 p0 p1 κ =
      Matrix.of fun i j ↦ winProb χ pm1 p0 p1 κ (i.1 + 1) (j.1 + 1) := rfl

@[simp, grind =]
theorem matW_apply (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ : ℕ) (i j : Fin (κ - 1)) :
    matW χ pm1 p0 p1 κ i j = winProb χ pm1 p0 p1 κ (i.1 + 1) (j.1 + 1) := rfl

theorem matLFin_def (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ n : ℕ) :
    matLFin χ pm1 p0 p1 κ n =
      Matrix.of fun i j ↦ lossFinProb χ pm1 p0 p1 κ n (i.1 + 1) (j.1 + 1) := rfl

@[simp, grind =]
theorem matLFin_apply (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ n : ℕ) (i j : Fin (κ - 1)) :
    matLFin χ pm1 p0 p1 κ n i j = lossFinProb χ pm1 p0 p1 κ n (i.1 + 1) (j.1 + 1) := rfl

theorem matWFin_def (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ n : ℕ) :
    matWFin χ pm1 p0 p1 κ n =
      Matrix.of fun i j ↦ winFinProb χ pm1 p0 p1 κ n (i.1 + 1) (j.1 + 1) := rfl

@[simp, grind =]
theorem matWFin_apply (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (κ n : ℕ) (i j : Fin (κ - 1)) :
    matWFin χ pm1 p0 p1 κ n i j = winFinProb χ pm1 p0 p1 κ n (i.1 + 1) (j.1 + 1) := rfl

/-- Expansion of `matH` matching `\eqref{fixed_point_eq}`. -/
theorem matH_eq_formula (χ : Measure ℕ) (pm1 p0 p1 : ℝ) {κ : ℕ}
    (X : Matrix (Fin (κ - 1)) (Fin (κ - 1)) ℝ) :
    matH χ pm1 p0 p1 X =
      matF χ (pm1 • Matrix.vecMulVec (vecE1 κ) (vecOne κ) +
        matP pm1 p0 p1 κ * (matJ κ - matF χ (pm1 • Matrix.vecMulVec (vecOne κ) (vecE1 κ) +
          (matJ κ - X) * (matP pm1 p0 p1 κ).transpose))) := by
  have htr : (matG χ pm1 p0 p1 X).transpose =
      matF χ (pm1 • Matrix.vecMulVec (vecOne κ) (vecE1 κ) +
        (matJ κ - X) * (matP pm1 p0 p1 κ).transpose) := by
    ext i j
    simp only [Matrix.transpose_apply, matG, matF, Matrix.of_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Matrix.mul_apply,
      Matrix.sub_apply, matJ]
    congr 1; simp only [vecE1, vecOne]
    have hs : (∑ k : Fin (κ - 1), matP pm1 p0 p1 κ j k * (1 - X i k)) =
        ∑ k : Fin (κ - 1), (1 - X i k) * matP pm1 p0 p1 κ j k :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    linarith [hs]
  rw [matH, matG, htr]

private lemma matG_entry_eq_boundary_sum (pm1 p0 p1 : ℝ) {κ : ℕ}
    (X : Matrix (Fin (κ - 1)) (Fin (κ - 1)) ℝ) (u : ℕ → ℕ → ℝ)
    (hu_eq : ∀ i j : Fin (κ - 1), 1 - X j i = u (j.1 + 1) (i.1 + 1))
    (hu0 : ∀ j : Fin (κ - 1), u (j.1 + 1) 0 = 1)
    (huκ : ∀ j : Fin (κ - 1), u (j.1 + 1) κ = 0)
    (i j : Fin (κ - 1)) :
    (pm1 • Matrix.vecMulVec (vecE1 κ) (vecOne κ) +
        matP pm1 p0 p1 κ * (matJ κ - X.transpose)) i j =
      p1 * u (j.1 + 1) (i.1 + 2) + p0 * u (j.1 + 1) (i.1 + 1) + pm1 * u (j.1 + 1) i.1 := by
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, vecE1,
    vecOne, mul_one, Matrix.mul_apply, Matrix.sub_apply, matJ, Matrix.of_apply,
    Matrix.transpose_apply, hu_eq]
  have hi_bound : i.1 + 1 < κ := by have := i.isLt; omega
  have hsplit : ∀ k : Fin (κ - 1),
      matP pm1 p0 p1 κ i k * u (j.1 + 1) (k.1 + 1) =
        (if i.1 = k.1 + 1 then pm1 * u (j.1 + 1) i.1 else 0) +
        (if i = k then p0 * u (j.1 + 1) (i.1 + 1) else 0) +
        (if i.1 + 1 = k.1 then p1 * u (j.1 + 1) (i.1 + 2) else 0) := by
    intro k; simp only [matP, Matrix.of_apply]
    by_cases h1 : i.1 = k.1 + 1
    · have h2 : i ≠ k := fun h ↦ by omega
      have h3 : i.1 + 1 ≠ k.1 := by omega
      simp only [h1, h2, ite_true, ite_false]
      simp only [show k.1 + 1 + 1 ≠ k.1 by omega, ite_false, add_zero]
    · by_cases h2 : i = k
      · subst h2; simp only [show i.1 ≠ i.1 + 1 by omega, show i.1 + 1 ≠ i.1 by omega,
          ite_true, ite_false]; ring
      · by_cases h3 : i.1 + 1 = k.1
        · have h2' : i ≠ k := h2
          simp only [h1, h2', h3, ite_true, ite_false, zero_add]
          rw [← h3]
        · simp only [h1, h2, h3, ite_false]; ring
  have s1 : (∑ k : Fin (κ - 1), if i.1 = k.1 + 1 then pm1 * u (j.1 + 1) i.1 else 0) =
      if 0 < i.1 then pm1 * u (j.1 + 1) i.1 else 0 := by
    by_cases h0 : 0 < i.1
    · simp only [h0, ite_true]
      rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
      · simp only [Nat.sub_add_cancel h0, ite_true]
      · intro k _ hkne
        have hne : i.1 ≠ k.1 + 1 := fun h ↦ hkne (Fin.ext (by dsimp; omega))
        simp only [hne, ite_false]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · simp only [h0, ite_false]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [show i.1 ≠ k.1 + 1 by omega, ite_false]
  have s2 : (∑ k : Fin (κ - 1), if i = k then p0 * u (j.1 + 1) (i.1 + 1) else 0) =
      p0 * u (j.1 + 1) (i.1 + 1) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hkne; simp only [Ne.symm hkne, ite_false]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have s3 : (∑ k : Fin (κ - 1), if i.1 + 1 = k.1 then p1 * u (j.1 + 1) (i.1 + 2) else 0) =
      if i.1 + 1 < κ - 1 then p1 * u (j.1 + 1) (i.1 + 2) else 0 := by
    by_cases h1 : i.1 + 1 < κ - 1
    · simp only [h1, ite_true]
      rw [Finset.sum_eq_single ⟨i.1 + 1, h1⟩]
      · simp
      · intro k _ hkne
        have hne : i.1 + 1 ≠ k.1 := fun h ↦ hkne (Fin.ext h.symm)
        simp only [hne, ite_false]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · simp only [h1, ite_false]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk := k.isLt; simp only [show i.1 + 1 ≠ k.1 by omega, ite_false]
  have hsum_k : (∑ k : Fin (κ - 1), matP pm1 p0 p1 κ i k * u (j.1 + 1) (k.1 + 1)) =
      (if 0 < i.1 then pm1 * u (j.1 + 1) i.1 else 0) +
        p0 * u (j.1 + 1) (i.1 + 1) +
        (if i.1 + 1 < κ - 1 then p1 * u (j.1 + 1) (i.1 + 2) else 0) := by
    simp_rw [hsplit, Finset.sum_add_distrib, s1, s2, s3]
  rw [hsum_k]
  by_cases h0 : i.1 = 0
  · have hn0 : ¬ 0 < i.1 := by omega
    by_cases h1 : i.1 + 1 < κ - 1
    · simp only [hn0, h1, ite_true, ite_false]
      rw [h0]; simp only [ite_true, mul_one, hu0 j]; ring
    · have hκeq : i.1 + 2 = κ := by omega
      simp only [hn0, h1, ite_false]
      rw [hκeq, huκ j, h0]; simp only [ite_true, mul_one, hu0 j]; ring
  · have hpos : 0 < i.1 := Nat.pos_of_ne_zero h0
    by_cases h1 : i.1 + 1 < κ - 1
    · simp only [h0, hpos, h1, ite_false, ite_true]; ring
    · have hκeq : i.1 + 2 = κ := by omega
      simp only [h0, hpos, h1, ite_false, ite_true, hκeq, huκ j]; ring

end MatrixOperators

/-! ### 2. Monotonicity and `Theorem~\ref{thm:1}` -/

section FixedPointLemmas

private lemma matG_arg_mem_Icc {pm1 p0 p1 : ℝ}
    (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1)
    {κ : ℕ} {X : Matrix (Fin (κ - 1)) (Fin (κ - 1)) ℝ} (hX : X ∈ matS κ)
    (i j : Fin (κ - 1)) :
    (pm1 • Matrix.vecMulVec (vecE1 κ) (vecOne κ) +
      matP pm1 p0 p1 κ * (matJ κ - X.transpose)) i j ∈ Icc (0 : ℝ) 1 := by
  have hj_lt : j.1 + 1 < κ := by have := j.isLt; omega
  have hκ_ne : κ ≠ 0 := by omega
  let u : ℕ → ℕ → ℝ := fun a b ↦
    if ha : 1 ≤ a ∧ a < κ then
      if hb : 1 ≤ b ∧ b < κ then 1 - X ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩
      else if b = 0 then 1 else 0
    else 0
  have heq := matG_entry_eq_boundary_sum pm1 p0 p1 X u
    (fun a b ↦ by
      have ha : a.1 < κ - 1 := a.isLt; have hb : b.1 < κ - 1 := b.isLt
      simp [u, show 1 ≤ a.1 + 1 by omega, show a.1 + 1 < κ by omega,
        show 1 ≤ b.1 + 1 by omega, show b.1 + 1 < κ by omega])
    (fun a ↦ by
      have ha : a.1 < κ - 1 := a.isLt
      simp [u, show 1 ≤ a.1 + 1 by omega, show a.1 + 1 < κ by omega])
    (fun a ↦ by
      have ha : a.1 < κ - 1 := a.isLt
      simp [u, show 1 ≤ a.1 + 1 by omega, show a.1 + 1 < κ by omega, hκ_ne]) i j
  have hu_mem : ∀ b, u (j.1 + 1) b ∈ Icc (0 : ℝ) 1 := fun b ↦ by
    by_cases hb : 1 ≤ b ∧ b < κ
    · have hmem := hX ⟨j.1, by omega⟩ ⟨b - 1, by omega⟩
      have hu_val : u (j.1 + 1) b = 1 - X ⟨j.1, by omega⟩ ⟨b - 1, by omega⟩ := by
        simp only [u, show 1 ≤ j.1 + 1 by omega, hj_lt, hb, and_self, dite_true,
          Nat.add_sub_cancel]
      rw [hu_val, Set.mem_Icc]
      constructor <;> linarith [hmem.1, hmem.2]
    · simp only [u, show 1 ≤ j.1 + 1 by omega, hj_lt, hb, dite_false]
      split_ifs <;> simp
  rw [heq]
  have ha := hu_mem (i.1 + 2); have hb := hu_mem (i.1 + 1); have hc := hu_mem i.1
  constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2]

section WithParams

variable (χ : Measure ℕ) [IsProbabilityMeasure χ] {pm1 p0 p1 : ℝ}
  (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1)

include hpm1 hp0 hp1 hsum

/-- `matG` maps $\mathcal{S}$ into $\mathcal{S}$. -/
theorem matG_mapsTo (κ : ℕ) : MapsTo (matG χ pm1 p0 p1 (κ := κ)) (matS κ) (matS κ) :=
  fun _ hX i j ↦ mapsTo_pgf_Icc χ (matG_arg_mem_Icc hpm1 hp0 hp1 hsum hX i j)

/-- `matH` maps $\mathcal{S}$ into $\mathcal{S}$. -/
theorem matH_mapsTo (κ : ℕ) : MapsTo (matH χ pm1 p0 p1 (κ := κ)) (matS κ) (matS κ) :=
  (matG_mapsTo χ hpm1 hp0 hp1 hsum κ).comp (matG_mapsTo χ hpm1 hp0 hp1 hsum κ)

/-- Antitonicity of `matG` on $\mathcal{S}$ with respect to entrywise order `matLE`. -/
theorem matG_antitoneOn (κ : ℕ) :
    ∀ X₁ ∈ matS κ, ∀ X₂ ∈ matS κ, matLE X₁ X₂ →
      matLE (matG χ pm1 p0 p1 X₂) (matG χ pm1 p0 p1 X₁) := by
  intro X₁ hX₁ X₂ hX₂ hle i j
  have hm1 := matG_arg_mem_Icc hpm1 hp0 hp1 hsum hX₁ i j
  have hm2 := matG_arg_mem_Icc hpm1 hp0 hp1 hsum hX₂ i j
  have hP_nonneg : ∀ a b, 0 ≤ matP pm1 p0 p1 κ a b := fun a b ↦ by
    simp only [matP, Matrix.of_apply]; split_ifs <;> first | assumption | exact le_rfl
  have harg_le : (pm1 • Matrix.vecMulVec (vecE1 κ) (vecOne κ) +
      matP pm1 p0 p1 κ * (matJ κ - X₂.transpose)) i j ≤
      (pm1 • Matrix.vecMulVec (vecE1 κ) (vecOne κ) +
        matP pm1 p0 p1 κ * (matJ κ - X₁.transpose)) i j := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.sub_apply, Matrix.transpose_apply]
    gcongr with k _
    · exact hP_nonneg i k
    · exact hle j k
  exact monotoneOn_pgf_Icc χ hm2 hm1 harg_le

/-- Monotonicity of `matH` on $\mathcal{S}$ (`Lemma~\ref{lem:monotone_h}`). -/
theorem matH_monotoneOn (κ : ℕ) :
    ∀ X₁ ∈ matS κ, ∀ X₂ ∈ matS κ, matLE X₁ X₂ →
      matLE (matH χ pm1 p0 p1 X₁) (matH χ pm1 p0 p1 X₂) :=
  fun X₁ h₁ X₂ h₂ hle ↦
    matG_antitoneOn χ hpm1 hp0 hp1 hsum κ
      (matG χ pm1 p0 p1 X₂) (matG_mapsTo χ hpm1 hp0 hp1 hsum κ h₂)
      (matG χ pm1 p0 p1 X₁) (matG_mapsTo χ hpm1 hp0 hp1 hsum κ h₁)
      (matG_antitoneOn χ hpm1 hp0 hp1 hsum κ X₁ h₁ X₂ h₂ hle)

private lemma matLFin_succ_eq_matG (κ n : ℕ) :
    matLFin χ pm1 p0 p1 κ (n + 1) = matG χ pm1 p0 p1 (matJ κ - matWFin χ pm1 p0 p1 κ n) := by
  ext i j
  have hi := i.isLt; have hj := j.isLt
  rw [matLFin, Matrix.of_apply,
    lossFinProb_succ χ hpm1 hp0 hp1 hsum (by omega) (by omega) (by omega) (by omega),
    matG, matF, Matrix.of_apply]
  congr 1; symm
  refine matG_entry_eq_boundary_sum pm1 p0 p1 (matJ κ - matWFin χ pm1 p0 p1 κ n)
    (winFinProb χ pm1 p0 p1 κ n)
    (fun a b ↦ by simp [matJ, matWFin])
    (fun a ↦ winFinProb_of_win_boundary χ hpm1 hp0 hp1 hsum κ n (Or.inr rfl))
    (fun a ↦ winFinProb_of_loss_boundary χ κ n
      (by have := a.isLt; omega) (Or.inr le_rfl)) i j

private lemma matJ_sub_matWFin_succ_eq_matG (κ n : ℕ) :
    matJ κ - matWFin χ pm1 p0 p1 κ (n + 1) = matG χ pm1 p0 p1 (matLFin χ pm1 p0 p1 κ n) := by
  ext i j
  have hi := i.isLt; have hj := j.isLt
  simp only [Matrix.sub_apply, matJ, matWFin, Matrix.of_apply]
  rw [winFinProb_succ χ hpm1 hp0 hp1 hsum (by omega) (by omega) (by omega) (by omega),
    matG, matF, Matrix.of_apply, sub_sub_cancel]
  congr 1; symm
  have heq := matG_entry_eq_boundary_sum pm1 p0 p1 (matLFin χ pm1 p0 p1 κ n)
    (fun a b ↦ 1 - lossFinProb χ pm1 p0 p1 κ n a b)
    (fun a b ↦ by simp [matLFin])
    (fun a ↦ by rw [lossFinProb_of_win_boundary χ κ n (Or.inr rfl), sub_zero])
    (fun a ↦ by
      have ha := a.isLt
      rw [lossFinProb_of_loss_boundary χ hpm1 hp0 hp1 hsum κ n (by omega) (Or.inr le_rfl),
        sub_self])
    i j
  simp only [show i.1 + 1 + 1 = i.1 + 2 by omega, Nat.add_sub_cancel] at heq ⊢
  linarith [heq]

private lemma matL_eq_matG_matJ_sub_matW (κ : ℕ) :
    matL χ pm1 p0 p1 κ = matG χ pm1 p0 p1 (matJ κ - matW χ pm1 p0 p1 κ) := by
  ext i j
  have hi := i.isLt; have hj := j.isLt
  rw [matL, Matrix.of_apply,
    lossProb_eq χ hpm1 hp0 hp1 hsum (by omega) (by omega) (by omega) (by omega),
    matG, matF, Matrix.of_apply]
  congr 1; symm
  exact matG_entry_eq_boundary_sum pm1 p0 p1 (matJ κ - matW χ pm1 p0 p1 κ)
    (winProb χ pm1 p0 p1 κ)
    (fun a b ↦ by simp [matJ, matW])
    (fun a ↦ winProb_of_win_boundary χ hpm1 hp0 hp1 hsum κ (Or.inr rfl))
    (fun a ↦ winProb_of_loss_boundary χ hpm1 hp0 hp1 hsum κ
      (by have := a.isLt; omega) (Or.inr le_rfl)) i j

private lemma matJ_sub_matW_eq_matG_matL (κ : ℕ) :
    matJ κ - matW χ pm1 p0 p1 κ = matG χ pm1 p0 p1 (matL χ pm1 p0 p1 κ) := by
  ext i j
  have hi := i.isLt; have hj := j.isLt
  simp only [Matrix.sub_apply, matJ, matW, Matrix.of_apply]
  rw [winProb_eq χ hpm1 hp0 hp1 hsum (by omega) (by omega) (by omega) (by omega),
    matG, matF, Matrix.of_apply, sub_sub_cancel]
  congr 1; symm
  have heq := matG_entry_eq_boundary_sum pm1 p0 p1 (matL χ pm1 p0 p1 κ)
    (fun a b ↦ 1 - lossProb χ pm1 p0 p1 κ a b)
    (fun a b ↦ by simp [matL])
    (fun a ↦ by rw [lossProb_of_win_boundary χ hpm1 hp0 hp1 hsum κ (Or.inr rfl), sub_zero])
    (fun a ↦ by
      have ha := a.isLt
      rw [lossProb_of_loss_boundary χ hpm1 hp0 hp1 hsum κ (by omega) (Or.inr le_rfl), sub_self])
    i j
  simp only [show i.1 + 1 + 1 = i.1 + 2 by omega, Nat.add_sub_cancel] at heq ⊢
  linarith [heq]

end WithParams

private lemma mem_drawFinSet_exists_alive_length {t : GameTree} {κ n i j : ℕ} {u : List ℕ}
    (hi0 : 1 ≤ i) (hiκ : i < κ) (hj0 : 1 ≤ j) (hjκ : j < κ)
    (hu : u ∈ drawFinSet t κ n i j) :
    ∃ v ∈ ProbabilityTheory.ulamHarrisAliveSet t.1, v.length = u.length + n := by
  induction n generalizing i j u with
  | zero => exact ⟨u, (mem_drawFinSet_iff.mp hu).1, by simp⟩
  | succ m ih =>
    rcases mem_drawFinSet_iff.mp hu with ⟨hal, hnw, hnl⟩
    have hwin_ex : ∃ k < t.1 u,
        u ++ [k] ∉ winFinSet t κ m j (capStep i (t.2 (u ++ [k]))) := by
      by_contra hall; push Not at hall
      exact hnl ((mem_lossFinSet_succ_iff hi0 hiκ hj0 hjκ).mpr ⟨hal, hall⟩)
    rcases hwin_ex with ⟨k, hk, hnw_child⟩
    have hnl_child : u ++ [k] ∉ lossFinSet t κ m j (capStep i (t.2 (u ++ [k]))) := fun hl ↦
      hnw ((mem_winFinSet_succ_iff hi0 hiκ hj0 hjκ).mpr ⟨hal, k, hk, hl⟩)
    have hchild_al : u ++ [k] ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 :=
      ProbabilityTheory.mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨hal, hk⟩
    have hc_pos : 1 ≤ capStep i (t.2 (u ++ [k])) := by
      by_contra h0
      exact hnw_child (by
        rw [winFinSet_of_win_boundary t κ m (Or.inr (by omega))]; exact hchild_al)
    have hc_lt : capStep i (t.2 (u ++ [k])) < κ := by
      by_contra hge
      exact hnl_child (by
        rw [lossFinSet_of_loss_boundary t κ m (by omega) (Or.inr (by omega))]; exact hchild_al)
    have hdraw_child : u ++ [k] ∈ drawFinSet t κ m j (capStep i (t.2 (u ++ [k]))) :=
      mem_drawFinSet_iff.mpr ⟨hchild_al, hnw_child, hnl_child⟩
    obtain ⟨v, hval, hvlen⟩ := ih hj0 hjκ hc_pos hc_lt hdraw_child
    exact ⟨v, hval, by simp [hvlen]; omega⟩

/-- **`Theorem~\ref{thm:1}`** of `arXiv:2406.00831v1`:
1. `L` and `J - W` belong to $\mathcal{S}$ and are fixed points of `h = matH`.
2. Any fixed point $\hat{X} \in \mathcal{S}$ of `h` satisfies $L \preceq \hat{X} \preceq J - W$.
3. $d_{i,j} = 0$ for all $i,j \in \{1,\dots,\kappa-1\}$ iff `h` has a unique fixed point in
   $\mathcal{S}$.
4. Whenever `f = matF` has a unique fixed point in $\mathcal{S}$, `g = matG` has a unique fixed
   point in $\mathcal{S}$, and this fixed point equals both $L$ and $J - W$. -/
theorem thm_1 (χ : Measure ℕ) [IsProbabilityMeasure χ] {pm1 p0 p1 : ℝ}
    (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1) (κ : ℕ) :
    (matL χ pm1 p0 p1 κ ∈ matS κ ∧
      matH χ pm1 p0 p1 (matL χ pm1 p0 p1 κ) = matL χ pm1 p0 p1 κ ∧
      matJ κ - matW χ pm1 p0 p1 κ ∈ matS κ ∧
      matH χ pm1 p0 p1 (matJ κ - matW χ pm1 p0 p1 κ) = matJ κ - matW χ pm1 p0 p1 κ) ∧
    (∀ X ∈ matS κ, matH χ pm1 p0 p1 X = X →
      matLE (matL χ pm1 p0 p1 κ) X ∧ matLE X (matJ κ - matW χ pm1 p0 p1 κ)) ∧
    ((∀ i j, 1 ≤ i → i < κ → 1 ≤ j → j < κ → drawProb χ pm1 p0 p1 κ i j = 0) ↔
      ∃! X, X ∈ matS κ ∧ matH χ pm1 p0 p1 X = X) ∧
    ((∃! X, X ∈ matS κ ∧ matF χ (κ := κ) X = X) →
      (∃! X, X ∈ matS κ ∧ matG χ pm1 p0 p1 X = X) ∧
        matL χ pm1 p0 p1 κ ∈ matS κ ∧
        matG χ pm1 p0 p1 (matL χ pm1 p0 p1 κ) = matL χ pm1 p0 p1 κ ∧
        matL χ pm1 p0 p1 κ = matJ κ - matW χ pm1 p0 p1 κ) := by
  have hLS : matL χ pm1 p0 p1 κ ∈ matS κ := fun i j ↦
    ⟨lossProb_nonneg χ pm1 p0 p1 κ (i.1 + 1) (j.1 + 1),
      lossProb_le_one χ hpm1 hp0 hp1 hsum κ (i.1 + 1) (j.1 + 1)⟩
  have hJWS : matJ κ - matW χ pm1 p0 p1 κ ∈ matS κ := fun i j ↦ by
    have h0 := winProb_nonneg χ pm1 p0 p1 κ (i.1 + 1) (j.1 + 1)
    have h1 := winProb_le_one χ hpm1 hp0 hp1 hsum κ (i.1 + 1) (j.1 + 1)
    simp only [Matrix.sub_apply, matJ, matW, Matrix.of_apply, Set.mem_Icc]
    constructor <;> linarith
  have hL_fix : matH χ pm1 p0 p1 (matL χ pm1 p0 p1 κ) = matL χ pm1 p0 p1 κ := by
    rw [matH, ← matJ_sub_matW_eq_matG_matL χ hpm1 hp0 hp1 hsum,
      ← matL_eq_matG_matJ_sub_matW χ hpm1 hp0 hp1 hsum]
  have hJW_fix : matH χ pm1 p0 p1 (matJ κ - matW χ pm1 p0 p1 κ) =
      matJ κ - matW χ pm1 p0 p1 κ := by
    rw [matH, ← matL_eq_matG_matJ_sub_matW χ hpm1 hp0 hp1 hsum,
      ← matJ_sub_matW_eq_matG_matL χ hpm1 hp0 hp1 hsum]
  have hbounds : ∀ X ∈ matS κ, matH χ pm1 p0 p1 X = X →
      matLE (matL χ pm1 p0 p1 κ) X ∧ matLE X (matJ κ - matW χ pm1 p0 p1 κ) := by
    intro X hXS hXfix
    have hLFin_mem : ∀ n, matLFin χ pm1 p0 p1 κ n ∈ matS κ := fun n i j ↦
      ⟨lossFinProb_nonneg χ pm1 p0 p1 κ n (i.1 + 1) (j.1 + 1),
        lossFinProb_le_one χ hpm1 hp0 hp1 hsum κ n (i.1 + 1) (j.1 + 1)⟩
    have hJWFin_mem : ∀ n, matJ κ - matWFin χ pm1 p0 p1 κ n ∈ matS κ := fun n i j ↦ by
      have h0 := winFinProb_nonneg χ pm1 p0 p1 κ n (i.1 + 1) (j.1 + 1)
      have h1 := winFinProb_le_one χ hpm1 hp0 hp1 hsum κ n (i.1 + 1) (j.1 + 1)
      simp only [Matrix.sub_apply, matJ, matWFin, Matrix.of_apply, Set.mem_Icc]
      constructor <;> linarith
    have heven : ∀ k : ℕ, matLE (matLFin χ pm1 p0 p1 κ (2 * k)) X ∧
        matLE X (matJ κ - matWFin χ pm1 p0 p1 κ (2 * k)) := by
      intro k; induction k with
      | zero =>
        constructor
        · intro i j; have hi := i.isLt; have hj := j.isLt
          have hlz := lossFinProb_zero χ (pm1 := pm1) (p0 := p0) (p1 := p1) (κ := κ)
            (i := i.1 + 1) (j := j.1 + 1) (by omega) (by omega) (by omega) (by omega)
          simp only [Nat.mul_zero, matLFin, Matrix.of_apply, hlz]
          exact (hXS i j).1
        · intro i j; have hi := i.isLt; have hj := j.isLt
          have hwz := winFinProb_zero χ (pm1 := pm1) (p0 := p0) (p1 := p1) (κ := κ)
            (i := i.1 + 1) (j := j.1 + 1) (by omega) (by omega) (by omega) (by omega)
          simp only [Nat.mul_zero, Matrix.sub_apply, matJ, matWFin, Matrix.of_apply, hwz, sub_zero]
          exact (hXS i j).2
      | succ m ih =>
        have hL2 : matLFin χ pm1 p0 p1 κ (2 * (m + 1)) =
            matH χ pm1 p0 p1 (matLFin χ pm1 p0 p1 κ (2 * m)) := by
          rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
            matLFin_succ_eq_matG χ hpm1 hp0 hp1 hsum,
            matJ_sub_matWFin_succ_eq_matG χ hpm1 hp0 hp1 hsum, matH]
        have hJW2 : matJ κ - matWFin χ pm1 p0 p1 κ (2 * (m + 1)) =
            matH χ pm1 p0 p1 (matJ κ - matWFin χ pm1 p0 p1 κ (2 * m)) := by
          rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
            matJ_sub_matWFin_succ_eq_matG χ hpm1 hp0 hp1 hsum,
            matLFin_succ_eq_matG χ hpm1 hp0 hp1 hsum, matH]
        constructor
        · rw [hL2, ← hXfix]
          exact matH_monotoneOn χ hpm1 hp0 hp1 hsum κ _ (hLFin_mem _) X hXS ih.1
        · rw [hJW2, ← hXfix]
          exact matH_monotoneOn χ hpm1 hp0 hp1 hsum κ X hXS _ (hJWFin_mem _) ih.2
    have ht2 : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
      tendsto_atTop_mono (fun k : ℕ ↦ Nat.le_mul_of_pos_left k two_pos) tendsto_id
    constructor
    · intro i j
      exact le_of_tendsto ((tendsto_lossFinProb_lossProb χ hpm1 hp0 hp1 hsum κ (i.1 + 1)
        (j.1 + 1)).comp ht2) (Eventually.of_forall fun k ↦ (heven k).1 i j)
    · intro i j
      exact ge_of_tendsto ((tendsto_const_nhds.sub (tendsto_winFinProb_winProb χ hpm1 hp0 hp1 hsum
        κ (i.1 + 1) (j.1 + 1))).comp ht2) (Eventually.of_forall fun k ↦ (heven k).2 i j)
  have hdraw_iff :
      (∀ i j, 1 ≤ i → i < κ → 1 ≤ j → j < κ → drawProb χ pm1 p0 p1 κ i j = 0) ↔
        ∃! X, X ∈ matS κ ∧ matH χ pm1 p0 p1 X = X := by
    constructor
    · intro hdraw
      refine ⟨matL χ pm1 p0 p1 κ, ⟨hLS, hL_fix⟩, fun X ⟨hXS, hXfix⟩ ↦ ?_⟩
      have hbd := hbounds X hXS hXfix
      have hL_eq : matL χ pm1 p0 p1 κ = matJ κ - matW χ pm1 p0 p1 κ := by
        ext i j
        have hi := i.isLt; have hj := j.isLt
        have hd := hdraw (i.1 + 1) (j.1 + 1) (by omega) (by omega) (by omega) (by omega)
        rw [drawProb_eq_zero_iff χ hpm1 hp0 hp1 hsum] at hd
        simpa [matL, matJ, matW] using hd
      exact matLE_antisymm (hL_eq ▸ hbd.2) hbd.1
    · rintro ⟨X, _, huniq⟩ i j hi0 hiκ hj0 hjκ
      have h1 : matL χ pm1 p0 p1 κ = X := huniq _ ⟨hLS, hL_fix⟩
      have h2 : matJ κ - matW χ pm1 p0 p1 κ = X := huniq _ ⟨hJWS, hJW_fix⟩
      have heq : lossProb χ pm1 p0 p1 κ i j = 1 - winProb χ pm1 p0 p1 κ i j := by
        have hij := congrArg (fun M : Matrix (Fin (κ - 1)) (Fin (κ - 1)) ℝ ↦
          M ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩) (h1.trans h2.symm)
        simpa [matL, matJ, matW, show i - 1 + 1 = i by omega, show j - 1 + 1 = j by omega] using hij
      exact (drawProb_eq_zero_iff χ hpm1 hp0 hp1 hsum κ i j).mpr heq
  have hg_part : (∃! X, X ∈ matS κ ∧ matF χ (κ := κ) X = X) →
      (∃! X, X ∈ matS κ ∧ matG χ pm1 p0 p1 X = X) ∧
        matL χ pm1 p0 p1 κ ∈ matS κ ∧
        matG χ pm1 p0 p1 (matL χ pm1 p0 p1 κ) = matL χ pm1 p0 p1 κ ∧
        matL χ pm1 p0 p1 κ = matJ κ - matW χ pm1 p0 p1 κ := by
    intro ⟨Xf, _, hfun⟩
    by_cases hκ : κ ≤ 1
    · have : Subsingleton (Matrix (Fin (κ - 1)) (Fin (κ - 1)) ℝ) := by
        have : κ - 1 = 0 := by omega
        rw [this]; infer_instance
      exact ⟨⟨matL χ pm1 p0 p1 κ, ⟨hLS, Subsingleton.elim _ _⟩, fun Y _ ↦ Subsingleton.elim _ _⟩,
        hLS, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    · have hκ2 : 2 ≤ κ := by omega
      let i₀ : Fin (κ - 1) := ⟨0, by omega⟩
      have hJS : matJ κ ∈ matS κ := fun _ _ ↦ ⟨zero_le_one, le_rfl⟩
      have hJF : matF χ (κ := κ) (matJ κ) = matJ κ := by ext a b; simp [matF, matJ]
      let q := ProbabilityTheory.gwExtinctionProb χ
      have hq_mem := ProbabilityTheory.gwExtinctionProb_mem_Icc χ
      have hqJS : q • matJ κ ∈ matS κ := fun _ _ ↦ by simpa [matJ] using hq_mem
      have hqJF : matF χ (κ := κ) (q • matJ κ) = q • matJ κ := by
        ext a b
        simp only [matF, Matrix.of_apply, Matrix.smul_apply, matJ, smul_eq_mul, mul_one]
        exact ProbabilityTheory.pgf_gwExtinctionProb χ
      have hq_eq : q • matJ κ = matJ κ := (hfun _ ⟨hqJS, hqJF⟩).trans (hfun _ ⟨hJS, hJF⟩).symm
      have hq1 : q = 1 := by
        simpa [matJ] using congrArg (fun M : Matrix (Fin (κ - 1)) (Fin (κ - 1)) ℝ ↦ M i₀ i₀) hq_eq
      have hsurv : ProbabilityTheory.gwSurvivalProb χ = 0 := by
        rw [ProbabilityTheory.gwSurvivalProb_def]
        change 1 - q = 0
        rw [hq1, sub_self]
      have hray : (ProbabilityTheory.gwTreeMeasure χ).real
          {ω | ProbabilityTheory.HasInfiniteUlamHarrisRay ω} = 0 := by
        rw [ProbabilityTheory.gwTreeMeasure_real_hasInfiniteUlamHarrisRay χ, hsurv]
      have hdraw : ∀ i j, 1 ≤ i → i < κ → 1 ≤ j → j < κ → drawProb χ pm1 p0 p1 κ i j = 0 := by
        intro i j hi0 hiκ hj0 hjκ
        have hsub : {t : GameTree | [] ∈ drawSet t κ i j} ⊆
            {t : GameTree | ProbabilityTheory.HasInfiniteUlamHarrisRay t.1} := by
          intro t ht
          dsimp only [Set.mem_ofPred_eq] at ht ⊢
          rw [ProbabilityTheory.hasInfiniteUlamHarrisRay_iff_forall_ulamHarrisGenSize_pos]
          intro n
          have hd_n : [] ∈ drawFinSet t κ n i j :=
            Set.mem_iInter.mp (drawSet_eq_iInter_drawFinSet t κ i j ▸ ht) n
          obtain ⟨v, hval, hvlen⟩ := mem_drawFinSet_exists_alive_length hi0 hiκ hj0 hjκ hd_n
          have hpos : 0 < {u : List ℕ | u.length = n ∧
              ProbabilityTheory.ulamHarrisAlive t.1 u = true}.ncard := by
            refine Set.ncard_pos (s := {u : List ℕ | u.length = n ∧
                ProbabilityTheory.ulamHarrisAlive t.1 u = true}) ?_ |>.mpr
              ⟨v, by simpa using hvlen, hval⟩
            rw [show {u : List ℕ | u.length = n ∧
                ProbabilityTheory.ulamHarrisAlive t.1 u = true} =
                (ProbabilityTheory.ulamHarrisGenFinset t.1 n : Set (List ℕ)) by ext u; simp]
            exact Finset.finite_toSet _
          rwa [ProbabilityTheory.ulamHarrisGenSize_eq_ncard] at hpos
        have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
        have hle := measureReal_mono hsub (μ := gwEdgeWeightedMeasure χ pm1 p0 p1)
          (measure_ne_top _ _)
        have hpre : {t : GameTree | ProbabilityTheory.HasInfiniteUlamHarrisRay t.1} =
            {ω | ProbabilityTheory.HasInfiniteUlamHarrisRay ω} ×ˢ Set.univ := by
          ext t; simp
        have heq_ray : (gwEdgeWeightedMeasure χ pm1 p0 p1).real
            {t : GameTree | ProbabilityTheory.HasInfiniteUlamHarrisRay t.1} = 0 := by
          have := isProbabilityMeasure_edgeWeightMeasure hpm1 hp0 hp1 hsum
          rw [hpre, gwEdgeWeightedMeasure_def, Measure.real, Measure.prod_prod, measure_univ,
            mul_one]
          simpa [Measure.real] using hray
        exact le_antisymm (hle.trans_eq heq_ray) (drawProb_nonneg χ pm1 p0 p1 κ i j)
      obtain ⟨Xh, _, hXh_uniq⟩ := hdraw_iff.mp hdraw
      have hL_eq_JW : matL χ pm1 p0 p1 κ = matJ κ - matW χ pm1 p0 p1 κ :=
        (hXh_uniq _ ⟨hLS, hL_fix⟩).trans (hXh_uniq _ ⟨hJWS, hJW_fix⟩).symm
      have hLg : matG χ pm1 p0 p1 (matL χ pm1 p0 p1 κ) = matL χ pm1 p0 p1 κ := by
        rw [← matJ_sub_matW_eq_matG_matL χ hpm1 hp0 hp1 hsum, hL_eq_JW]
      refine ⟨⟨matL χ pm1 p0 p1 κ, ⟨hLS, hLg⟩, fun Y ⟨hYS, hYg⟩ ↦ ?_⟩, hLS, hLg, hL_eq_JW⟩
      have hYh : matH χ pm1 p0 p1 Y = Y := by rw [matH, hYg, hYg]
      exact (hXh_uniq _ ⟨hYS, hYh⟩).trans (hXh_uniq _ ⟨hLS, hL_fix⟩).symm
  exact ⟨⟨hLS, hL_fix, hJWS, hJW_fix⟩, hbounds, hdraw_iff, hg_part⟩

/-- Companion to `Theorem~\ref{thm:1}` (§6.3): whenever `h = matH` has a unique fixed point in
$\mathcal{S}$, `g = matG` also has a unique fixed point in $\mathcal{S}$, and this fixed point
equals both $L$ and $J - W$. -/
theorem matG_unique_fixed_point_of_matH_unique (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {pm1 p0 p1 : ℝ} (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1)
    {κ : ℕ} (huniq : ∃! X, X ∈ matS κ ∧ matH χ pm1 p0 p1 X = X) :
    (∃! X, X ∈ matS κ ∧ matG χ pm1 p0 p1 X = X) ∧
      matL χ pm1 p0 p1 κ ∈ matS κ ∧
      matG χ pm1 p0 p1 (matL χ pm1 p0 p1 κ) = matL χ pm1 p0 p1 κ ∧
      matL χ pm1 p0 p1 κ = matJ κ - matW χ pm1 p0 p1 κ := by
  obtain ⟨⟨hLS, hL_fix, hJWS, hJW_fix⟩, _, _, _⟩ := thm_1 χ hpm1 hp0 hp1 hsum κ
  obtain ⟨Xh, _, hXh_uniq⟩ := huniq
  have hL_eq_JW : matL χ pm1 p0 p1 κ = matJ κ - matW χ pm1 p0 p1 κ :=
    (hXh_uniq _ ⟨hLS, hL_fix⟩).trans (hXh_uniq _ ⟨hJWS, hJW_fix⟩).symm
  have hLg : matG χ pm1 p0 p1 (matL χ pm1 p0 p1 κ) = matL χ pm1 p0 p1 κ := by
    rw [← matJ_sub_matW_eq_matG_matL χ hpm1 hp0 hp1 hsum, hL_eq_JW]
  refine ⟨⟨matL χ pm1 p0 p1 κ, ⟨hLS, hLg⟩, fun Y ⟨hYS, hYg⟩ ↦ ?_⟩, hLS, hLg, hL_eq_JW⟩
  have hYh : matH χ pm1 p0 p1 Y = Y := by rw [matH, hYg, hYg]
  exact (hXh_uniq _ ⟨hYS, hYh⟩).trans (hXh_uniq _ ⟨hLS, hL_fix⟩).symm

end FixedPointLemmas

end Papers.arxiv_2406_00831
