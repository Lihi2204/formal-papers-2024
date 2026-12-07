/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hoon Hong and Ezra Nance, "Almost Bijective Parametrization of 3 x 3 Copositive Matrices",
arXiv:2401.06023v2 (2024-01-11), https://arxiv.org/abs/2401.06023. Original paper copyright (c)
2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_06023.Projection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scaling to Parametrize $\mathcal{CF}_3$ (Section 6, Theorem 3)

Formalization of Section 6 of Hoon Hong and Ezra Nance,
*Almost Bijective Parametrization of $3 \times 3$ Copositive Matrices* (`arXiv:2401.06023v2`,
2024-01-11):

* Naive diagonal scaling `naiveScale3`, its bijection on the positive-diagonal locus, and the
  motivating failure witness `example_naiveScale3_missing` (`A = symmMatrix3 0 1 1 1 1 1` vs
  `B = symmMatrix3 0 1 1 0 0 1`).
* Symmetric-group $S_3$ equivariance of `stdSimplex3`, `coordWeight3`, and `param3`.
* Well-definedness (`param3_mapsTo`), positive-diagonal bijection (`param3_bijOn_posDiag`),
  cross-domain fiber uniqueness (`param3_unique_of_posDiag`), zero-diagonal surjectivity, and
  Theorem 3 (`param3_surjOn`, `param3_surjective_and_almost_bijective`).
* Explicit non-injectivity witness (`param3_noninjective_zeroDiag`) when a diagonal parameter and
  $\lambda$ vanish, together with Lebesgue measure-zero and positive-volume theorems on both the
  $6$-dimensional parameter chart (`paramChartDomain3`, `paramChart3_bijOn`,
  `volume_paramChartDomain3_zeroDiag_eq_zero`, `volume_paramChartDomain3_pos`) and the
  $6$-dimensional vectorized copositive cone (`volume_copositiveSvecCone3_zeroDiag_eq_zero`,
  `volume_copositiveSvecCone3_pos`), plus the $4$-dimensional parameter slice
  `volume_paramSpace_zeroDiag_eq_zero`.

## Main declarations

* `Papers.arxiv_2401_06023.naiveScale3`, `Papers.arxiv_2401_06023.naiveScale3_bijOn_posDiag`,
  `Papers.arxiv_2401_06023.example_naiveScale3_missing`.
* `Papers.arxiv_2401_06023.coordWeight3_comp_perm`,
  `Papers.arxiv_2401_06023.param3_comp_perm`.
* `Papers.arxiv_2401_06023.param3_mapsTo`, `Papers.arxiv_2401_06023.param3_unique_of_posDiag`,
  `Papers.arxiv_2401_06023.param3_bijOn_posDiag`, `Papers.arxiv_2401_06023.param3_surjOn`,
  `Papers.arxiv_2401_06023.param3_surjective_and_almost_bijective`.
* `Papers.arxiv_2401_06023.param3_noninjective_zeroDiag`,
  `Papers.arxiv_2401_06023.paramChartDomain3`, `Papers.arxiv_2401_06023.paramChart3`,
  `Papers.arxiv_2401_06023.paramChart3_bijOn`,
  `Papers.arxiv_2401_06023.volume_paramChartDomain3_zeroDiag_eq_zero`,
  `Papers.arxiv_2401_06023.volume_paramChartDomain3_pos`,
  `Papers.arxiv_2401_06023.volume_paramSpace_zeroDiag_eq_zero`,
  `Papers.arxiv_2401_06023.volume_copositiveSvecCone3_zeroDiag_eq_zero`,
  `Papers.arxiv_2401_06023.volume_copositiveSvecCone3_pos`.

## Source correspondence

Read against `paper.tex` (`arXiv:2401.06023v2`, 2024-01-11):

* Section 6 naive scaling and matrices $A, B$ (`paper.tex:717-753`):
  `naiveScale3`, `naiveScale3_bijOn_posDiag`, `example_naiveScale3_missing`.
* Section 6 final parametrization $\Phi : \mathbb{R}_{\ge 0}^4 \times \Delta_3 \to \mathcal{CF}_3$
  and Theorem 3 (`paper.tex:785-840`): `param3_mapsTo`, `param3_unique_of_posDiag`,
  `param3_bijOn_posDiag`, `param3_surjOn`, `param3_surjective_and_almost_bijective`,
  `param3_noninjective_zeroDiag`, `paramChart3_bijOn`,
  `volume_paramChartDomain3_zeroDiag_eq_zero`, `volume_paramChartDomain3_pos`,
  `volume_paramSpace_zeroDiag_eq_zero`, `volume_copositiveSvecCone3_zeroDiag_eq_zero`,
  `volume_copositiveSvecCone3_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_06023

open MeasureTheory
open scoped Matrix

/-! ### Motivating naive diagonal scaling and counterexample (`paper.tex:717-753`) -/

/-- Naive diagonal congruence scaling $(s, A) \mapsto \mathrm{diag}(s)\, A\, \mathrm{diag}(s)$. -/
def naiveScale3 (s : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal s * A * Matrix.diagonal s

/-- Definitional formula for `naiveScale3`. -/
theorem naiveScale3_def (s : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    naiveScale3 s A = Matrix.diagonal s * A * Matrix.diagonal s := by rfl

/-- Entry formula for `naiveScale3`. -/
@[simp, grind =] theorem naiveScale3_apply (s : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (i j : Fin 3) :
    naiveScale3 s A i j = s i * A i j * s j := by
  simp [naiveScale3_def, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- `naiveScale3` maps $\mathbb{R}_{\ge 0}^3 \times \widehat{\mathcal{CF}}_3$ into
$\mathcal{CF}_3$. -/
theorem naiveScale3_mapsTo :
    Set.MapsTo (fun p : (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ ↦ naiveScale3 p.1 p.2)
      ({s : Fin 3 → ℝ | ∀ i, 0 ≤ s i} ×ˢ unitDiagCopositiveMatrices3)
      (copositiveMatrices 3) := by
  rintro ⟨s, A⟩ ⟨hs, hA⟩
  exact mem_copositiveMatrices_iff.2 ((mem_unitDiagCopositiveMatrices3_iff.1 hA).1.conj_diagonal hs)

/-- `naiveScale3` restricts to a bijection between $\mathbb{R}_{>0}^3 \times
\widehat{\mathcal{CF}}_3$ and the positive-diagonal locus of $\mathcal{CF}_3$. -/
theorem naiveScale3_bijOn_posDiag :
    Set.BijOn (fun p : (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ ↦ naiveScale3 p.1 p.2)
      ({s : Fin 3 → ℝ | ∀ i, 0 < s i} ×ˢ unitDiagCopositiveMatrices3)
      {M ∈ copositiveMatrices 3 | ∀ i, 0 < M i i} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, A⟩ ⟨hs, hA⟩
    have hs' : ∀ i, 0 < s i := hs
    have hA' : A ∈ unitDiagCopositiveMatrices3 := hA
    have hAdiag := (mem_unitDiagCopositiveMatrices3_iff.1 hA').2
    refine ⟨naiveScale3_mapsTo ⟨fun i ↦ (hs' i).le, hA'⟩, fun i ↦ ?_⟩
    change 0 < naiveScale3 s A i i
    rw [naiveScale3_apply, hAdiag i, mul_one]
    exact mul_pos (hs' i) (hs' i)
  · rintro ⟨s₁, A₁⟩ ⟨hs₁, hA₁⟩ ⟨s₂, A₂⟩ ⟨hs₂, hA₂⟩ hEq
    have hs₁' : ∀ i, 0 < s₁ i := hs₁
    have hs₂' : ∀ i, 0 < s₂ i := hs₂
    have hd₁ := (mem_unitDiagCopositiveMatrices3_iff.1 (show A₁ ∈ _ from hA₁)).2
    have hd₂ := (mem_unitDiagCopositiveMatrices3_iff.1 (show A₂ ∈ _ from hA₂)).2
    have hs_eq : s₁ = s₂ := funext fun i ↦ by
      have hii : naiveScale3 s₁ A₁ i i = naiveScale3 s₂ A₂ i i := congrFun (congrFun hEq i) i
      rw [naiveScale3_apply, naiveScale3_apply, hd₁ i, hd₂ i, mul_one, mul_one] at hii
      nlinarith [hs₁' i, hs₂' i]
    subst hs_eq
    refine Prod.ext rfl (Matrix.ext fun i j ↦ ?_)
    have hij := congrFun (congrFun hEq i) j
    simp only [naiveScale3_apply] at hij
    have hsi : s₁ i ≠ 0 := (hs₁ i).ne'
    have hsj : s₁ j ≠ 0 := (hs₁ j).ne'
    have h1 : s₁ i * A₁ i j = s₁ i * A₂ i j := mul_right_cancel₀ hsj hij
    exact mul_left_cancel₀ hsi h1
  · rintro M ⟨hM, hdiag⟩
    obtain ⟨hUnit, hSymm⟩ := (isCopositive_iff_scaled_unitDiag hdiag).1 hM
    let s : Fin 3 → ℝ := fun i ↦ Real.sqrt (M i i)
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      unitDiagSymm3
        (M 0 1 / Real.sqrt (M 0 0 * M 1 1))
        (M 0 2 / Real.sqrt (M 0 0 * M 2 2))
        (M 1 2 / Real.sqrt (M 1 1 * M 2 2))
    refine ⟨⟨s, A⟩, ⟨fun i ↦ Real.sqrt_pos.2 (hdiag i),
      mem_unitDiagCopositiveMatrices3_iff.2 ⟨mem_copositiveMatrices_iff.1 hUnit,
        fun i ↦ unitDiagSymm3_diag _ _ _ i⟩⟩, ?_⟩
    have h10 : M 1 0 = M 0 1 := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hSymm 0) 1
    have h20 : M 2 0 = M 0 2 := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hSymm 0) 2
    have h21 : M 2 1 = M 1 2 := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hSymm 1) 2
    have hoff : ∀ i j : Fin 3,
        s i * (M i j / Real.sqrt (M i i * M j j)) * s j = M i j := fun i j ↦ by
      have hrt : s i * s j = Real.sqrt (M i i * M j j) :=
        (Real.sqrt_mul (hdiag i).le _).symm
      have hne : Real.sqrt (M i i * M j j) ≠ 0 :=
        (Real.sqrt_pos.2 (mul_pos (hdiag i) (hdiag j))).ne'
      calc s i * (M i j / Real.sqrt (M i i * M j j)) * s j
          = M i j * (s i * s j) / Real.sqrt (M i i * M j j) := by ring
        _ = M i j := by rw [hrt, mul_div_cancel_right₀ _ hne]
    ext i j
    simp only [naiveScale3_apply]
    match i, j with
    | 0, 0 => simp [A, s, Real.mul_self_sqrt (hdiag 0).le]
    | 1, 1 => simp [A, s, Real.mul_self_sqrt (hdiag 1).le]
    | 2, 2 => simp [A, s, Real.mul_self_sqrt (hdiag 2).le]
    | 0, 1 => simp only [A, unitDiagSymm3_apply_zero_one]; exact hoff 0 1
    | 1, 0 =>
      rw [show A 1 0 = M 1 0 / Real.sqrt (M 1 1 * M 0 0) by
        simp [A, h10, mul_comm (M 0 0) (M 1 1)]]
      exact hoff 1 0
    | 0, 2 => simp only [A, unitDiagSymm3_apply_zero_two]; exact hoff 0 2
    | 2, 0 =>
      rw [show A 2 0 = M 2 0 / Real.sqrt (M 2 2 * M 0 0) by
        simp [A, h20, mul_comm (M 0 0) (M 2 2)]]
      exact hoff 2 0
    | 1, 2 => simp only [A, unitDiagSymm3_apply_one_two]; exact hoff 1 2
    | 2, 1 =>
      rw [show A 2 1 = M 2 1 / Real.sqrt (M 2 2 * M 1 1) by
        simp [A, h21, mul_comm (M 1 1) (M 2 2)]]
      exact hoff 2 1

/-- Both $A = \mathrm{symmMatrix3}(0, 1, 1, 1, 1, 1)$ and
$B = \mathrm{symmMatrix3}(0, 1, 1, 0, 0, 1)$ belong to $\mathcal{CF}_3$; $B$ lies in the image of
`naiveScale3` on $\mathbb{R}_{\ge 0}^3 \times \widehat{\mathcal{CF}}_3$, whereas $A$ does not. -/
theorem example_naiveScale3_missing :
    let A := symmMatrix3 0 1 1 1 1 1
    let B := symmMatrix3 0 1 1 0 0 1
    A ∈ copositiveMatrices 3 ∧
      B ∈ copositiveMatrices 3 ∧
      (∃ s : Fin 3 → ℝ, (∀ i, 0 ≤ s i) ∧ ∃ U ∈ unitDiagCopositiveMatrices3,
        naiveScale3 s U = B) ∧
      ¬ (∃ s : Fin 3 → ℝ, (∀ i, 0 ≤ s i) ∧ ∃ U ∈ unitDiagCopositiveMatrices3,
        naiveScale3 s U = A) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine mem_copositiveMatrices_iff.2 (isCopositive_of_nonneg (isSymm_symmMatrix3 _ _ _ _ _ _)
      fun i j ↦ ?_)
    fin_cases i <;> fin_cases j <;> norm_num
  · refine mem_copositiveMatrices_iff.2 (isCopositive_of_nonneg (isSymm_symmMatrix3 _ _ _ _ _ _)
      fun i j ↦ ?_)
    fin_cases i <;> fin_cases j <;> norm_num
  · refine ⟨fun | 0 => 0 | 1 => 1 | 2 => 1, fun i ↦ by fin_cases i <;> norm_num,
      symmMatrix3 1 1 1 1 1 1, ?_, ?_⟩
    · refine mem_unitDiagCopositiveMatrices3_iff.2
        ⟨isCopositive_of_nonneg (isSymm_symmMatrix3 _ _ _ _ _ _)
          fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num,
          fun i ↦ by fin_cases i <;> simp⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
  · rintro ⟨s, _, U, hU, hEq⟩
    have hU00 := (mem_unitDiagCopositiveMatrices3_iff.1 hU).2 0
    have h00 := congrFun (congrFun hEq 0) 0
    have h01 := congrFun (congrFun hEq 0) 1
    simp only [naiveScale3_apply, hU00, mul_one, symmMatrix3_apply_zero_zero,
      symmMatrix3_apply_zero_one] at h00 h01
    have hs0 : s 0 = 0 := mul_self_eq_zero.1 h00
    rw [hs0, zero_mul, zero_mul] at h01
    norm_num at h01

/-! ### Permutation symmetry and well-definedness of `param3` -/

/-- Coordinate permutation preserves `IsCopositive`. -/
theorem IsCopositive.submatrix_perm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : IsCopositive M) (σ : Equiv.Perm ι) :
    IsCopositive (M.submatrix σ σ) := by
  refine isCopositive_iff.2 ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    simpa [Matrix.transpose_apply, Matrix.submatrix_apply] using
      congrFun (congrFun hM.isSymm (σ i)) (σ j)
  · have hq : dotProduct x ((M.submatrix σ σ) *ᵥ x) =
        dotProduct (x ∘ σ.symm) (M *ᵥ (x ∘ σ.symm)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Function.comp_apply]
      rw [← Equiv.sum_comp σ (fun i ↦ x (σ.symm i) * ∑ j, M i j * x (σ.symm j))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Equiv.symm_apply_apply]
      congr 1
      rw [← Equiv.sum_comp σ (fun j ↦ M (σ i) j * x (σ.symm j))]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Equiv.symm_apply_apply]
    rw [hq]
    exact hM.dotProduct_mulVec_nonneg fun i ↦ hx (σ.symm i)

/-- `stdSimplex3` is invariant under coordinate permutations `σ : Equiv.Perm (Fin 3)`. -/
theorem comp_perm_mem_stdSimplex3 {t : Fin 3 → ℝ} (ht : t ∈ stdSimplex3)
    (σ : Equiv.Perm (Fin 3)) :
    (t ∘ σ) ∈ stdSimplex3 := by
  obtain ⟨hnn, hsum⟩ := mem_stdSimplex3_iff.1 ht
  refine mem_stdSimplex3_iff.2 ⟨fun i ↦ hnn (σ i), ?_⟩
  change ∑ i, t (σ i) = 1
  rw [Equiv.sum_comp σ]
  exact hsum

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  match i with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr rfl)

private lemma perm_fin3_cases (σ : Equiv.Perm (Fin 3)) :
    (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2) ∨
      (σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1) ∨
      (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2) ∨
      (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0) ∨
      (σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1) ∨
      (σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0) := by
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  rcases fin3_cases (σ 0) with h0 | h0 | h0 <;>
    rcases fin3_cases (σ 1) with h1 | h1 | h1 <;>
    rcases fin3_cases (σ 2) with h2 | h2 | h2 <;>
    simp_all

/-- `coordWeight3` is equivariant under all permutations `σ : Equiv.Perm (Fin 3)`. -/
theorem coordWeight3_comp_perm (t : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    coordWeight3 (t ∘ σ) i j = coordWeight3 t (σ i) (σ j) := by
  rcases perm_fin3_cases σ with
    ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    simp only [Function.comp_apply, h0, h1, h2, coordWeight3_diag,
      coordWeight3_zero_one, coordWeight3_one_zero, coordWeight3_zero_two, coordWeight3_two_zero,
      coordWeight3_one_two, coordWeight3_two_one] <;>
    ring

/-- `param3` is equivariant under simultaneous permutation of `s`, `t`, and matrix indices. -/
theorem param3_comp_perm (s : Fin 3 → ℝ) (lam : ℝ) (t : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    param3 (s ∘ σ) lam (t ∘ σ) = (param3 s lam t).submatrix σ σ := by
  ext i j
  rcases perm_fin3_cases σ with
    ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    simp only [Matrix.submatrix_apply, coordWeight3_comp_perm, Function.comp_apply, h0, h1, h2,
      param3_apply_zero_zero, param3_apply_one_one, param3_apply_two_two,
      param3_apply_zero_one, param3_apply_one_zero, param3_apply_zero_two, param3_apply_two_zero,
      param3_apply_one_two, param3_apply_two_one,
      coordWeight3_symm t 1 0, coordWeight3_symm t 2 0, coordWeight3_symm t 2 1] <;>
    ring

/-- Decomposition of `param3 s lam t` into diagonally scaled `boundaryParam3 t` plus a symmetric
off-diagonal perturbation proportional to `lam`. -/
theorem param3_eq_conj_boundaryParam3_add (s : Fin 3 → ℝ) (lam : ℝ) (t : Fin 3 → ℝ) :
    param3 s lam t =
      Matrix.diagonal s * boundaryParam3 t * Matrix.diagonal s +
        symmMatrix3 0 0 0
          (lam * coordWeight3 t 0 1)
          (lam * coordWeight3 t 0 2)
          (lam * coordWeight3 t 1 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul] <;> ring

/-- `param3` maps `paramDomain3 = ℝ≥0³ × ℝ≥0 × Δ₃` into $\mathcal{CF}_3$. -/
theorem param3_mapsTo :
    Set.MapsTo (fun p : (Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ) ↦ param3 p.1 p.2.1 p.2.2)
      paramDomain3 (copositiveMatrices 3) := by
  rintro ⟨s, lam, t⟩ hp
  obtain ⟨hs, hlam, ht⟩ := mem_paramDomain3_iff.1 hp
  change param3 s lam t ∈ copositiveMatrices 3
  rw [mem_copositiveMatrices_iff, param3_eq_conj_boundaryParam3_add]
  have hB_front := (mem_curvedBoundary3_iff.1 (boundaryParam3_mapsTo ht)).1
  have hB_cop := (mem_unitDiagCopositiveMatrices3_iff.1
    (intrinsicFrontier_subset isClosed_unitDiagCopositiveMatrices3 hB_front)).1
  refine isCopositive_add_of_nonneg (hB_cop.conj_diagonal hs)
    (isSymm_symmMatrix3 _ _ _ _ _ _) fun i j ↦ ?_
  have hc01 := coordWeight3_nonneg ht 0 1
  have hc02 := coordWeight3_nonneg ht 0 2
  have hc12 := coordWeight3_nonneg ht 1 2
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 => simp
  | 0, 1 | 1, 0 =>
    simp only [symmMatrix3_apply_zero_one, symmMatrix3_apply_one_zero]
    exact mul_nonneg hlam hc01
  | 0, 2 | 2, 0 =>
    simp only [symmMatrix3_apply_zero_two, symmMatrix3_apply_two_zero]
    exact mul_nonneg hlam hc02
  | 1, 2 | 2, 1 =>
    simp only [symmMatrix3_apply_one_two, symmMatrix3_apply_two_one]
    exact mul_nonneg hlam hc12

/-! ### Positive-diagonal bijection and fiber uniqueness (`paper.tex:803-815`) -/

private lemma boundaryParam3_eq_rayCurve3_of_param3_eq {s : Fin 3 → ℝ} {lam : ℝ} {t : Fin 3 → ℝ}
    {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hs : ∀ i, 0 < s i) (hlam : 0 ≤ lam) (hp : param3 s lam t = M) :
    boundaryParam3 t =
      rayCurve3
        (M 0 1 / (s 0 * s 1) + 1)
        (M 0 2 / (s 0 * s 2) + 1)
        (M 1 2 / (s 1 * s 2) + 1)
        2 2 2
        (1 / (s 0 * s 1))
        (1 / (s 0 * s 2))
        (1 / (s 1 * s 2))
        lam := by
  have hd01 : 2 + 1 / (s 0 * s 1) * lam ≠ 0 := by
    have := mul_pos (hs 0) (hs 1); positivity
  have hd02 : 2 + 1 / (s 0 * s 2) * lam ≠ 0 := by
    have := mul_pos (hs 0) (hs 2); positivity
  have hd12 : 2 + 1 / (s 1 * s 2) * lam ≠ 0 := by
    have := mul_pos (hs 1) (hs 2); positivity
  have h01 := congrFun (congrFun hp 0) 1
  have h02 := congrFun (congrFun hp 0) 2
  have h12 := congrFun (congrFun hp 1) 2
  simp only [param3_apply_zero_one, param3_apply_zero_two, param3_apply_one_two] at h01 h02 h12
  rw [boundaryParam3_def, rayCurve3_def]
  congr 1
  · rw [sub_left_inj, eq_div_iff hd01]
    have hs0 := (hs 0).ne'; have hs1 := (hs 1).ne'
    field_simp [hs0, hs1]
    linear_combination h01
  · rw [sub_left_inj, eq_div_iff hd02]
    have hs0 := (hs 0).ne'; have hs2 := (hs 2).ne'
    field_simp [hs0, hs2]
    linear_combination h02
  · rw [sub_left_inj, eq_div_iff hd12]
    have hs1 := (hs 1).ne'; have hs2 := (hs 2).ne'
    field_simp [hs1, hs2]
    linear_combination h12

private lemma param3_eq_of_entries {s : Fin 3 → ℝ} {lam : ℝ} {t : Fin 3 → ℝ}
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hSymm : M.IsSymm)
    (hd : ∀ i, s i ^ 2 = M i i)
    (h01 : (2 * s 0 * s 1 + lam) * coordWeight3 t 0 1 - s 0 * s 1 = M 0 1)
    (h02 : (2 * s 0 * s 2 + lam) * coordWeight3 t 0 2 - s 0 * s 2 = M 0 2)
    (h12 : (2 * s 1 * s 2 + lam) * coordWeight3 t 1 2 - s 1 * s 2 = M 1 2) :
    param3 s lam t = M := by
  have h10 : M 1 0 = M 0 1 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hSymm 0) 1
  have h20 : M 2 0 = M 0 2 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hSymm 0) 2
  have h21 : M 2 1 = M 1 2 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hSymm 1) 2
  ext i j
  match i, j with
  | 0, 0 => rw [param3_apply_zero_zero, hd 0]
  | 1, 1 => rw [param3_apply_one_one, hd 1]
  | 2, 2 => rw [param3_apply_two_two, hd 2]
  | 0, 1 => rw [param3_apply_zero_one, h01]
  | 1, 0 => rw [param3_apply_one_zero, h01, h10]
  | 0, 2 => rw [param3_apply_zero_two, h02]
  | 2, 0 => rw [param3_apply_two_zero, h02, h20]
  | 1, 2 => rw [param3_apply_one_two, h12]
  | 2, 1 => rw [param3_apply_two_one, h12, h21]

/-- Strong cross-domain fiber uniqueness on the positive-diagonal locus: if `p ∈ paramDomain3`
has `∀ i, 0 < p.1 i` and `q ∈ paramDomain3` satisfies `param3 p = param3 q`, then `p = q`. -/
theorem param3_unique_of_posDiag {p q : (Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ)}
    (hp : p ∈ paramDomain3) (hq : q ∈ paramDomain3)
    (hpos : ∀ i, 0 < p.1 i)
    (hEq : param3 p.1 p.2.1 p.2.2 = param3 q.1 q.2.1 q.2.2) :
    p = q := by
  obtain ⟨hps, hplam, hpt⟩ := mem_paramDomain3_iff.1 hp
  obtain ⟨hqs, hqlam, hqt⟩ := mem_paramDomain3_iff.1 hq
  have hs_eq : p.1 = q.1 := funext fun i ↦ by
    have hii := congrFun (congrFun hEq i) i
    rw [param3_diag, param3_diag] at hii
    nlinarith [hps i, hqs i]
  let M := param3 p.1 p.2.1 p.2.2
  have hMcop : IsCopositive M := mem_copositiveMatrices_iff.1 (param3_mapsTo hp)
  have hsqrt : ∀ i j : Fin 3, Real.sqrt (M i i * M j j) = p.1 i * p.1 j := fun i j ↦ by
    dsimp only [M]
    rw [param3_diag, param3_diag, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (hps i), Real.sqrt_sq (hps j)]
  let r₀₁ : ℝ := M 0 1 / (p.1 0 * p.1 1) + 1
  let r₀₂ : ℝ := M 0 2 / (p.1 0 * p.1 2) + 1
  let r₁₂ : ℝ := M 1 2 / (p.1 1 * p.1 2) + 1
  have hr₀₁ : 0 ≤ r₀₁ := by
    have h := hMcop.neg_sqrt_mul_le 0 1
    rw [hsqrt 0 1] at h
    have hs01 : 0 < p.1 0 * p.1 1 := mul_pos (hpos 0) (hpos 1)
    dsimp only [r₀₁]
    rw [div_add_one hs01.ne']
    exact div_nonneg (by linarith) hs01.le
  have hr₀₂ : 0 ≤ r₀₂ := by
    have h := hMcop.neg_sqrt_mul_le 0 2
    rw [hsqrt 0 2] at h
    have hs02 : 0 < p.1 0 * p.1 2 := mul_pos (hpos 0) (hpos 2)
    dsimp only [r₀₂]
    rw [div_add_one hs02.ne']
    exact div_nonneg (by linarith) hs02.le
  have hr₁₂ : 0 ≤ r₁₂ := by
    have h := hMcop.neg_sqrt_mul_le 1 2
    rw [hsqrt 1 2] at h
    have hs12 : 0 < p.1 1 * p.1 2 := mul_pos (hpos 1) (hpos 2)
    dsimp only [r₁₂]
    rw [div_add_one hs12.ne']
    exact div_nonneg (by linarith) hs12.le
  let e₀₁ : ℝ := 1 / (p.1 0 * p.1 1)
  let e₀₂ : ℝ := 1 / (p.1 0 * p.1 2)
  let e₁₂ : ℝ := 1 / (p.1 1 * p.1 2)
  have he₀₁ : 0 < e₀₁ := div_pos one_pos (mul_pos (hpos 0) (hpos 1))
  have he₀₂ : 0 < e₀₂ := div_pos one_pos (mul_pos (hpos 0) (hpos 2))
  have he₁₂ : 0 < e₁₂ := div_pos one_pos (mul_pos (hpos 1) (hpos 2))
  have hBp_eq : boundaryParam3 p.2.2 = rayCurve3 r₀₁ r₀₂ r₁₂ 2 2 2 e₀₁ e₀₂ e₁₂ p.2.1 :=
    boundaryParam3_eq_rayCurve3_of_param3_eq hpos hplam rfl
  have hBq_eq : boundaryParam3 q.2.2 = rayCurve3 r₀₁ r₀₂ r₁₂ 2 2 2 e₀₁ e₀₂ e₁₂ q.2.1 := by
    have hEq' : param3 p.1 q.2.1 q.2.2 = M := by rw [hs_eq]; exact hEq.symm
    exact boundaryParam3_eq_rayCurve3_of_param3_eq hpos hqlam hEq'
  have hBp : rayCurve3 r₀₁ r₀₂ r₁₂ 2 2 2 e₀₁ e₀₂ e₁₂ p.2.1 ∈ curvedBoundary3 :=
    hBp_eq ▸ boundaryParam3_mapsTo hpt
  have hBq : rayCurve3 r₀₁ r₀₂ r₁₂ 2 2 2 e₀₁ e₀₂ e₁₂ q.2.1 ∈ curvedBoundary3 :=
    hBq_eq ▸ boundaryParam3_mapsTo hqt
  have hlam_eq : p.2.1 = q.2.1 := by
    rcases lt_trichotomy p.2.1 q.2.1 with hlt | heq | hgt
    · exact absurd (rayCurve3_not_lt_mem_curvedBoundary3 hr₀₁ hr₀₂ hr₁₂ he₀₁ he₀₂ he₁₂
        (by positivity) (by positivity) (by positivity) hlt hBp hBq) id
    · exact heq
    · exact absurd (rayCurve3_not_lt_mem_curvedBoundary3 hr₀₁ hr₀₂ hr₁₂ he₀₁ he₀₂ he₁₂
        (by positivity) (by positivity) (by positivity) hgt hBq hBp) id
  have ht_eq : p.2.2 = q.2.2 := by
    apply boundaryParam3_injOn hpt hqt
    rw [hBp_eq, hBq_eq, hlam_eq]
  exact Prod.ext hs_eq (Prod.ext hlam_eq ht_eq)

/-- `param3` restricts to a bijection between `{p ∈ paramDomain3 | ∀ i, 0 < p.1 i}` and the
positive-diagonal locus `{M ∈ copositiveMatrices 3 | ∀ i, 0 < M i i}`. -/
theorem param3_bijOn_posDiag :
    Set.BijOn (fun p : (Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ) ↦ param3 p.1 p.2.1 p.2.2)
      {p ∈ paramDomain3 | ∀ i, 0 < p.1 i}
      {M ∈ copositiveMatrices 3 | ∀ i, 0 < M i i} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro p ⟨hp, hpos⟩
    refine ⟨param3_mapsTo hp, fun i ↦ ?_⟩
    change 0 < param3 p.1 p.2.1 p.2.2 i i
    rw [param3_diag]
    exact sq_pos_of_pos (hpos i)
  · rintro p ⟨hp, hpos⟩ q ⟨hq, _⟩ hEq
    exact param3_unique_of_posDiag hp hq hpos hEq
  · rintro M ⟨hM, hdiag⟩
    have hMcop : IsCopositive M := mem_copositiveMatrices_iff.1 hM
    let s : Fin 3 → ℝ := fun i ↦ Real.sqrt (M i i)
    have hs_pos : ∀ i, 0 < s i := fun i ↦ Real.sqrt_pos.2 (hdiag i)
    have hsqrt : ∀ i j : Fin 3, Real.sqrt (M i i * M j j) = s i * s j := fun i j ↦
      Real.sqrt_mul (hdiag i).le _
    let r₀₁ : ℝ := M 0 1 / (s 0 * s 1) + 1
    let r₀₂ : ℝ := M 0 2 / (s 0 * s 2) + 1
    let r₁₂ : ℝ := M 1 2 / (s 1 * s 2) + 1
    have hr₀₁ : 0 ≤ r₀₁ := by
      have h := hMcop.neg_sqrt_mul_le 0 1
      rw [hsqrt 0 1] at h
      have hs01 : 0 < s 0 * s 1 := mul_pos (hs_pos 0) (hs_pos 1)
      dsimp only [r₀₁]
      rw [div_add_one hs01.ne']
      exact div_nonneg (by linarith) hs01.le
    have hr₀₂ : 0 ≤ r₀₂ := by
      have h := hMcop.neg_sqrt_mul_le 0 2
      rw [hsqrt 0 2] at h
      have hs02 : 0 < s 0 * s 2 := mul_pos (hs_pos 0) (hs_pos 2)
      dsimp only [r₀₂]
      rw [div_add_one hs02.ne']
      exact div_nonneg (by linarith) hs02.le
    have hr₁₂ : 0 ≤ r₁₂ := by
      have h := hMcop.neg_sqrt_mul_le 1 2
      rw [hsqrt 1 2] at h
      have hs12 : 0 < s 1 * s 2 := mul_pos (hs_pos 1) (hs_pos 2)
      dsimp only [r₁₂]
      rw [div_add_one hs12.ne']
      exact div_nonneg (by linarith) hs12.le
    let e₀₁ : ℝ := 1 / (s 0 * s 1)
    let e₀₂ : ℝ := 1 / (s 0 * s 2)
    let e₁₂ : ℝ := 1 / (s 1 * s 2)
    have he₀₁ : 0 < e₀₁ := div_pos one_pos (mul_pos (hs_pos 0) (hs_pos 1))
    have he₀₂ : 0 < e₀₂ := div_pos one_pos (mul_pos (hs_pos 0) (hs_pos 2))
    have he₁₂ : 0 < e₁₂ := div_pos one_pos (mul_pos (hs_pos 1) (hs_pos 2))
    have hinit : rayCurve3 r₀₁ r₀₂ r₁₂ 2 2 2 e₀₁ e₀₂ e₁₂ 0 ∈ unitDiagCopositiveMatrices3 := by
      obtain ⟨hUnit, _⟩ := (isCopositive_iff_scaled_unitDiag hdiag).1 hM
      have hEq0 : rayCurve3 r₀₁ r₀₂ r₁₂ 2 2 2 e₀₁ e₀₂ e₁₂ 0 =
          unitDiagSymm3
            (M 0 1 / Real.sqrt (M 0 0 * M 1 1))
            (M 0 2 / Real.sqrt (M 0 0 * M 2 2))
            (M 1 2 / Real.sqrt (M 1 1 * M 2 2)) := by
        rw [rayCurve3_def, hsqrt 0 1, hsqrt 0 2, hsqrt 1 2]
        congr 1 <;> (simp only [r₀₁, r₀₂, r₁₂]; ring)
      rw [hEq0]
      exact mem_unitDiagCopositiveMatrices3_iff.2
        ⟨mem_copositiveMatrices_iff.1 hUnit, fun i ↦ unitDiagSymm3_diag _ _ _ i⟩
    obtain ⟨lam, hlam, hB⟩ := rayCurve3_exists_mem_curvedBoundary3 hr₀₁ hr₀₂ hr₁₂
      he₀₁ he₀₂ he₁₂ (by norm_num) (by norm_num) (by norm_num) hinit
    obtain ⟨t, ht, ht_eq⟩ := boundaryParam3_surjOn hB
    refine ⟨⟨s, lam, t⟩, ⟨mem_paramDomain3_iff.2 ⟨fun i ↦ (hs_pos i).le, hlam, ht⟩, hs_pos⟩, ?_⟩
    change param3 s lam t = M
    have hs0 : s 0 ≠ 0 := (hs_pos 0).ne'
    have hs1 : s 1 ≠ 0 := (hs_pos 1).ne'
    have hs2 : s 2 ≠ 0 := (hs_pos 2).ne'
    have hd01 : 2 + e₀₁ * lam ≠ 0 := by positivity
    have hd02 : 2 + e₀₂ * lam ≠ 0 := by positivity
    have hd12 : 2 + e₁₂ * lam ≠ 0 := by positivity
    have hc01 : (2 * s 0 * s 1 + lam) * coordWeight3 t 0 1 - s 0 * s 1 = M 0 1 := by
      have hb01 := congrFun (congrFun ht_eq 0) 1
      simp only [boundaryParam3_apply_zero_one, rayCurve3_apply_zero_one] at hb01
      dsimp only [r₀₁, e₀₁] at hb01 hd01
      have hb01' : 2 * coordWeight3 t 0 1 * (2 + 1 / (s 0 * s 1) * lam) =
          2 * (M 0 1 / (s 0 * s 1) + 1) := (eq_div_iff hd01).1 (sub_left_inj.1 hb01)
      field_simp [hs0, hs1] at hb01'
      linear_combination hb01'
    have hc02 : (2 * s 0 * s 2 + lam) * coordWeight3 t 0 2 - s 0 * s 2 = M 0 2 := by
      have hb02 := congrFun (congrFun ht_eq 0) 2
      simp only [boundaryParam3_apply_zero_two, rayCurve3_apply_zero_two] at hb02
      dsimp only [r₀₂, e₀₂] at hb02 hd02
      have hb02' : 2 * coordWeight3 t 0 2 * (2 + 1 / (s 0 * s 2) * lam) =
          2 * (M 0 2 / (s 0 * s 2) + 1) := (eq_div_iff hd02).1 (sub_left_inj.1 hb02)
      field_simp [hs0, hs2] at hb02'
      linear_combination hb02'
    have hc12 : (2 * s 1 * s 2 + lam) * coordWeight3 t 1 2 - s 1 * s 2 = M 1 2 := by
      have hb12 := congrFun (congrFun ht_eq 1) 2
      simp only [boundaryParam3_apply_one_two, rayCurve3_apply_one_two] at hb12
      dsimp only [r₁₂, e₁₂] at hb12 hd12
      have hb12' : 2 * coordWeight3 t 1 2 * (2 + 1 / (s 1 * s 2) * lam) =
          2 * (M 1 2 / (s 1 * s 2) + 1) := (eq_div_iff hd12).1 (sub_left_inj.1 hb12)
      field_simp [hs1, hs2] at hb12'
      linear_combination hb12'
    exact param3_eq_of_entries hMcop.isSymm (fun i ↦ Real.sq_sqrt (hdiag i).le) hc01 hc02 hc12

/-! ### Zero-diagonal surjectivity and Theorem 3 (`paper.tex:816-840`) -/

private lemma isCopositive_unitDiagSymm3_of_one_ge_one {b₀₁ b₀₂ b₁₂ : ℝ}
    (hb₀₁ : -1 ≤ b₀₁) (hb₀₂ : -1 ≤ b₀₂) (hb₁₂ : -1 ≤ b₁₂)
    (hge : 1 ≤ b₀₁ ∨ 1 ≤ b₀₂ ∨ 1 ≤ b₁₂) :
    IsCopositive (unitDiagSymm3 b₀₁ b₀₂ b₁₂) := by
  rcases hge with h1 | h2 | h3
  · have hbase : IsCopositive (unitDiagSymm3 b₀₁ (-1) (-1)) :=
      (isCopositive_unitDiagSymm3_neg_one_last_iff b₀₁ (-1)).2 ⟨hb₀₁, le_rfl, by linarith⟩
    have hEq : unitDiagSymm3 b₀₁ b₀₂ b₁₂ =
        unitDiagSymm3 b₀₁ (-1) (-1) + symmMatrix3 0 0 0 0 (b₀₂ + 1) (b₁₂ + 1) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [unitDiagSymm3_def]
    rw [hEq]
    refine isCopositive_add_of_nonneg hbase (isSymm_symmMatrix3 _ _ _ _ _ _) fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  · have hbase : IsCopositive (unitDiagSymm3 (-1) b₀₂ (-1)) :=
      (isCopositive_unitDiagSymm3_neg_one_iff b₀₂ (-1)).2 ⟨hb₀₂, le_rfl, by linarith⟩
    have hEq : unitDiagSymm3 b₀₁ b₀₂ b₁₂ =
        unitDiagSymm3 (-1) b₀₂ (-1) + symmMatrix3 0 0 0 (b₀₁ + 1) 0 (b₁₂ + 1) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [unitDiagSymm3_def]
    rw [hEq]
    refine isCopositive_add_of_nonneg hbase (isSymm_symmMatrix3 _ _ _ _ _ _) fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  · have hbase : IsCopositive (unitDiagSymm3 (-1) (-1) b₁₂) :=
      (isCopositive_unitDiagSymm3_neg_one_iff (-1) b₁₂).2 ⟨le_rfl, hb₁₂, by linarith⟩
    have hEq : unitDiagSymm3 b₀₁ b₀₂ b₁₂ =
        unitDiagSymm3 (-1) (-1) b₁₂ + symmMatrix3 0 0 0 (b₀₁ + 1) (b₀₂ + 1) 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [unitDiagSymm3_def]
    rw [hEq]
    refine isCopositive_add_of_nonneg hbase (isSymm_symmMatrix3 _ _ _ _ _ _) fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp <;> linarith

private lemma exists_param3_of_zero_zero {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ copositiveMatrices 3) (h00 : M 0 0 = 0) :
    ∃ p ∈ paramDomain3, param3 p.1 p.2.1 p.2.2 = M := by
  have hMcop : IsCopositive M := mem_copositiveMatrices_iff.1 hM
  have h11_nn : 0 ≤ M 1 1 := hMcop.diag_nonneg 1
  have h22_nn : 0 ≤ M 2 2 := hMcop.diag_nonneg 2
  let s : Fin 3 → ℝ := fun | 0 => 0 | 1 => Real.sqrt (M 1 1) | 2 => Real.sqrt (M 2 2)
  have hs_nn : ∀ i, 0 ≤ s i := fun i ↦ by
    match i with | 0 => exact le_rfl | 1 => positivity | 2 => positivity
  have hs0 : s 0 = 0 := rfl
  have hs_sq : ∀ i, s i ^ 2 = M i i := fun i ↦ by
    match i with
    | 0 => simp [s, h00]
    | 1 => exact Real.sq_sqrt h11_nn
    | 2 => exact Real.sq_sqrt h22_nn
  have h01_nn : 0 ≤ M 0 1 := by
    have h := hMcop.neg_sqrt_mul_le 0 1; rw [h00, zero_mul, Real.sqrt_zero, neg_zero] at h; exact h
  have h02_nn : 0 ≤ M 0 2 := by
    have h := hMcop.neg_sqrt_mul_le 0 2; rw [h00, zero_mul, Real.sqrt_zero, neg_zero] at h; exact h
  have hγ_nn : 0 ≤ M 1 2 + s 1 * s 2 := by
    have h := hMcop.neg_sqrt_mul_le 1 2
    have hrt : Real.sqrt (M 1 1 * M 2 2) = s 1 * s 2 := Real.sqrt_mul h11_nn _
    linarith
  let e₀ : Fin 3 → ℝ := fun | 0 => 1 | 1 => 0 | 2 => 0
  have he₀_mem : e₀ ∈ stdSimplex3 :=
    mem_stdSimplex3_iff.2 ⟨fun i ↦ by fin_cases i <;> norm_num [e₀],
      by rw [Fin.sum_univ_three]; norm_num [e₀]⟩
  rcases (mul_nonneg (hs_nn 1) (hs_nn 2)).eq_or_lt with hs12_z | hs12_pos
  · have hs12 : s 1 * s 2 = 0 := hs12_z.symm
    have h12_nn : 0 ≤ M 1 2 := by linarith
    rcases (add_nonneg (add_nonneg h01_nn h02_nn) h12_nn).eq_or_lt with hall_z | hsum_pos
    · have hm01 : M 0 1 = 0 := by linarith
      have hm02 : M 0 2 = 0 := by linarith
      have hm12 : M 1 2 = 0 := by linarith
      refine ⟨⟨s, 0, e₀⟩, mem_paramDomain3_iff.2 ⟨hs_nn, le_rfl, he₀_mem⟩,
        show param3 s 0 e₀ = M from param3_eq_of_entries hMcop.isSymm hs_sq
          (by rw [hs0, hm01]; ring) (by rw [hs0, hm02]; ring)
          (by linear_combination (2 * coordWeight3 e₀ 1 2 - 1) * hs12 - hm12)⟩
    · let a : ℝ := (M 0 1 + M 0 2 + M 1 2) / 3
      have ha_pos : 0 < a := by dsimp only [a]; linarith
      have hge1 : 1 ≤ 2 * M 0 1 / a - 1 ∨ 1 ≤ 2 * M 0 2 / a - 1 ∨ 1 ≤ 2 * M 1 2 / a - 1 := by
        by_contra hnot
        push Not at hnot
        obtain ⟨h1, h2, h3⟩ := hnot
        have hm1 : M 0 1 < a := by
          have := (div_lt_iff₀ ha_pos).1 (show 2 * M 0 1 / a < 2 by linarith); linarith
        have hm2 : M 0 2 < a := by
          have := (div_lt_iff₀ ha_pos).1 (show 2 * M 0 2 / a < 2 by linarith); linarith
        have hm3 : M 1 2 < a := by
          have := (div_lt_iff₀ ha_pos).1 (show 2 * M 1 2 / a < 2 by linarith); linarith
        dsimp only [a] at hm1 hm2 hm3
        linarith
      have hinit : rayCurve3 (M 0 1) (M 0 2) (M 1 2) 0 0 0 1 1 1 a ∈
          unitDiagCopositiveMatrices3 := by
        rw [rayCurve3_def]
        refine mem_unitDiagCopositiveMatrices3_iff.2 ⟨?_, fun i ↦ unitDiagSymm3_diag _ _ _ i⟩
        simp only [zero_add, one_mul]
        refine isCopositive_unitDiagSymm3_of_one_ge_one ?_ ?_ ?_ hge1
        · have := div_nonneg (mul_nonneg two_pos.le h01_nn) ha_pos.le; linarith
        · have := div_nonneg (mul_nonneg two_pos.le h02_nn) ha_pos.le; linarith
        · have := div_nonneg (mul_nonneg two_pos.le h12_nn) ha_pos.le; linarith
      obtain ⟨lam, hlam_a, hB⟩ := rayCurve3_exists_mem_curvedBoundary3 h01_nn h02_nn h12_nn
        one_pos one_pos one_pos (by linarith) (by linarith) (by linarith) hinit
      have hlam_pos : 0 < lam := lt_of_lt_of_le ha_pos hlam_a
      obtain ⟨t, ht, ht_eq⟩ := boundaryParam3_surjOn hB
      have hc01 : lam * coordWeight3 t 0 1 = M 0 1 := by
        have hb := congrFun (congrFun ht_eq 0) 1
        simp only [boundaryParam3_apply_zero_one, rayCurve3_apply_zero_one, zero_add,
          one_mul] at hb
        have hb' := (eq_div_iff hlam_pos.ne').1 (sub_left_inj.1 hb)
        linear_combination hb' / 2
      have hc02 : lam * coordWeight3 t 0 2 = M 0 2 := by
        have hb := congrFun (congrFun ht_eq 0) 2
        simp only [boundaryParam3_apply_zero_two, rayCurve3_apply_zero_two, zero_add,
          one_mul] at hb
        have hb' := (eq_div_iff hlam_pos.ne').1 (sub_left_inj.1 hb)
        linear_combination hb' / 2
      have hc12 : lam * coordWeight3 t 1 2 = M 1 2 := by
        have hb := congrFun (congrFun ht_eq 1) 2
        simp only [boundaryParam3_apply_one_two, rayCurve3_apply_one_two, zero_add,
          one_mul] at hb
        have hb' := (eq_div_iff hlam_pos.ne').1 (sub_left_inj.1 hb)
        linear_combination hb' / 2
      refine ⟨⟨s, lam, t⟩, mem_paramDomain3_iff.2 ⟨hs_nn, hlam_pos.le, ht⟩,
        show param3 s lam t = M from param3_eq_of_entries hMcop.isSymm hs_sq
          (by rw [hs0]; linarith) (by rw [hs0]; linarith)
          (by linear_combination (2 * coordWeight3 t 1 2 - 1) * hs12 + hc12)⟩
  · let γ : ℝ := M 1 2 + s 1 * s 2
    rcases (add_nonneg h01_nn h02_nn).eq_or_lt with h012_z | h012_pos
    · have hm01 : M 0 1 = 0 := by linarith
      have hm02 : M 0 2 = 0 := by linarith
      by_cases hγ_le : γ ≤ 2 * (s 1 * s 2)
      · have hu_icc : -(M 1 2 / (s 1 * s 2)) ∈ Set.Icc (-1 : ℝ) 1 := by
          refine ⟨?_, ?_⟩
          · have hle : M 1 2 / (s 1 * s 2) ≤ 1 :=
              (div_le_one hs12_pos).2 (by dsimp only [γ] at hγ_le; linarith)
            linarith
          · have hge : -1 ≤ M 1 2 / (s 1 * s 2) := by
              rw [le_div_iff₀ hs12_pos]; linarith
            linarith
        obtain ⟨v, hv, hv_eq⟩ := edgeRatio3_bijOn.surjOn hu_icc
        let t : Fin 3 → ℝ := fun | 0 => v | 1 => 1 - v | 2 => 0
        have ht_mem : t ∈ stdSimplex3 :=
          mem_stdSimplex3_iff.2
            ⟨fun i ↦ by
              match i with
              | 0 => exact hv.1
              | 1 => exact sub_nonneg.2 hv.2
              | 2 => exact le_rfl,
              by rw [Fin.sum_univ_three]; dsimp [t]; ring⟩
        have hc12 : (2 * s 1 * s 2) * coordWeight3 t 1 2 - s 1 * s 2 = M 1 2 := by
          have hden : v ^ 2 - v + 1 ≠ 0 := by nlinarith [sq_nonneg (v - 1 / 2)]
          have hcw : 2 * coordWeight3 t 1 2 - 1 = -edgeRatio3 v := by
            simp only [t, coordWeight3_one_two, edgeRatio3_def]
            rw [show (1 - v * (1 - v)) * (1 - v * 0) = v ^ 2 - v + 1 by ring,
              mul_div_assoc', div_sub_one hden, ← neg_div]
            congr 1; ring
          rw [hv_eq, neg_neg] at hcw
          have hmul : s 1 * s 2 * (2 * coordWeight3 t 1 2 - 1) = M 1 2 := by
            rw [hcw, mul_div_cancel₀ _ hs12_pos.ne']
          linarith
        refine ⟨⟨s, 0, t⟩, mem_paramDomain3_iff.2 ⟨hs_nn, le_rfl, ht_mem⟩,
          show param3 s 0 t = M from param3_eq_of_entries hMcop.isSymm hs_sq
            (by rw [hs0, hm01]; ring) (by rw [hs0, hm02]; ring) (by linarith)⟩
      · push Not at hγ_le
        let lam : ℝ := γ - 2 * s 1 * s 2
        have hlam_pos : 0 < lam := by dsimp only [lam]; linarith
        have hc01 : coordWeight3 e₀ 0 1 = 0 := by simp [e₀]
        have hc02 : coordWeight3 e₀ 0 2 = 0 := by simp [e₀]
        have hc12 : coordWeight3 e₀ 1 2 = 1 := by simp [e₀]
        have hm12 : (2 * s 1 * s 2 + lam) * coordWeight3 e₀ 1 2 - s 1 * s 2 = M 1 2 := by
          rw [hc12]; dsimp only [lam, γ]; ring
        refine ⟨⟨s, lam, e₀⟩, mem_paramDomain3_iff.2 ⟨hs_nn, hlam_pos.le, he₀_mem⟩,
          show param3 s lam e₀ = M from param3_eq_of_entries hMcop.isSymm hs_sq
            (by rw [hs0, hc01, hm01]; ring)
            (by rw [hs0, hc02, hm02]; ring)
            hm12⟩
    · let a : ℝ := (M 0 1 + M 0 2) / 2
      have ha_pos : 0 < a := half_pos h012_pos
      have hge1 : 1 ≤ 2 * M 0 1 / a - 1 ∨ 1 ≤ 2 * M 0 2 / a - 1 ∨
          1 ≤ 2 * γ / (2 * s 1 * s 2 + a) - 1 := by
        by_contra hnot
        push Not at hnot
        obtain ⟨h1, h2, _⟩ := hnot
        have hm1 : M 0 1 < a := by
          have := (div_lt_iff₀ ha_pos).1 (show 2 * M 0 1 / a < 2 by linarith); linarith
        have hm2 : M 0 2 < a := by
          have := (div_lt_iff₀ ha_pos).1 (show 2 * M 0 2 / a < 2 by linarith); linarith
        dsimp only [a] at hm1 hm2
        linarith
      have hd3_pos : 0 < 2 * s 1 * s 2 + 1 * a := by linarith
      have hinit : rayCurve3 (M 0 1) (M 0 2) γ 0 0 (2 * s 1 * s 2) 1 1 1 a ∈
          unitDiagCopositiveMatrices3 := by
        rw [rayCurve3_def]
        refine mem_unitDiagCopositiveMatrices3_iff.2 ⟨?_, fun i ↦ unitDiagSymm3_diag _ _ _ i⟩
        simp only [zero_add, one_mul]
        refine isCopositive_unitDiagSymm3_of_one_ge_one ?_ ?_ ?_ hge1
        · have := div_nonneg (mul_nonneg two_pos.le h01_nn) ha_pos.le; linarith
        · have := div_nonneg (mul_nonneg two_pos.le h02_nn) ha_pos.le; linarith
        · have := div_nonneg (mul_nonneg two_pos.le (show 0 ≤ γ from hγ_nn))
            (show 0 ≤ 2 * s 1 * s 2 + a by linarith)
          linarith
      obtain ⟨lam, hlam_a, hB⟩ := rayCurve3_exists_mem_curvedBoundary3 h01_nn h02_nn hγ_nn
        one_pos one_pos one_pos (by linarith) (by linarith) hd3_pos hinit
      have hlam_pos : 0 < lam := lt_of_lt_of_le ha_pos hlam_a
      have hd3_lam : 2 * s 1 * s 2 + lam ≠ 0 := by linarith
      obtain ⟨t, ht, ht_eq⟩ := boundaryParam3_surjOn hB
      have hc01 : lam * coordWeight3 t 0 1 = M 0 1 := by
        have hb := congrFun (congrFun ht_eq 0) 1
        simp only [boundaryParam3_apply_zero_one, rayCurve3_apply_zero_one, zero_add,
          one_mul] at hb
        have hb' := (eq_div_iff hlam_pos.ne').1 (sub_left_inj.1 hb)
        linear_combination hb' / 2
      have hc02 : lam * coordWeight3 t 0 2 = M 0 2 := by
        have hb := congrFun (congrFun ht_eq 0) 2
        simp only [boundaryParam3_apply_zero_two, rayCurve3_apply_zero_two, zero_add,
          one_mul] at hb
        have hb' := (eq_div_iff hlam_pos.ne').1 (sub_left_inj.1 hb)
        linear_combination hb' / 2
      have hc12 : (2 * s 1 * s 2 + lam) * coordWeight3 t 1 2 - s 1 * s 2 = M 1 2 := by
        have hb := congrFun (congrFun ht_eq 1) 2
        simp only [boundaryParam3_apply_one_two, rayCurve3_apply_one_two, one_mul] at hb
        have hb' := (eq_div_iff hd3_lam).1 (sub_left_inj.1 hb)
        linear_combination hb' / 2
      exact ⟨⟨s, lam, t⟩, mem_paramDomain3_iff.2 ⟨hs_nn, hlam_pos.le, ht⟩,
        show param3 s lam t = M from param3_eq_of_entries hMcop.isSymm hs_sq
          (by rw [hs0]; linarith) (by rw [hs0]; linarith) hc12⟩

/-- `param3` surjects from $\mathbb{R}_{\ge 0}^3 \times \mathbb{R}_{\ge 0} \times \Delta_3$ onto
$\mathcal{CF}_3$. -/
theorem param3_surjOn :
    Set.SurjOn (fun p : (Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ) ↦ param3 p.1 p.2.1 p.2.2)
      paramDomain3 (copositiveMatrices 3) := by
  intro M hM
  have hMcop : IsCopositive M := mem_copositiveMatrices_iff.1 hM
  by_cases hpos : ∀ i, 0 < M i i
  · obtain ⟨p, ⟨hp, _⟩, hp_eq⟩ := param3_bijOn_posDiag.surjOn ⟨hM, hpos⟩
    exact ⟨p, hp, hp_eq⟩
  · push Not at hpos
    obtain ⟨i₀, hi₀⟩ := hpos
    have hi₀_eq : M i₀ i₀ = 0 := le_antisymm hi₀ (hMcop.diag_nonneg i₀)
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 i₀
    have hMσ : M.submatrix σ σ ∈ copositiveMatrices 3 :=
      mem_copositiveMatrices_iff.2 (hMcop.submatrix_perm σ)
    have hMσ00 : (M.submatrix σ σ) 0 0 = 0 := by
      simpa [σ, Matrix.submatrix_apply] using hi₀_eq
    obtain ⟨p, hp, hp_eq⟩ := exists_param3_of_zero_zero hMσ hMσ00
    obtain ⟨hps, hplam, hpt⟩ := mem_paramDomain3_iff.1 hp
    refine ⟨⟨p.1 ∘ σ.symm, p.2.1, p.2.2 ∘ σ.symm⟩,
      mem_paramDomain3_iff.2
        ⟨fun j ↦ hps (σ.symm j), hplam, comp_perm_mem_stdSimplex3 hpt σ.symm⟩, ?_⟩
    change param3 (p.1 ∘ σ.symm) p.2.1 (p.2.2 ∘ σ.symm) = M
    rw [param3_comp_perm, hp_eq]
    ext i j
    simp [Matrix.submatrix_apply]

/-! ### Non-injectivity at zero diagonal and measure-zero loci (`paper.tex:798-827`) -/

/-- Explicit infinite-fiber non-injectivity witness: whenever `s 0 = 0` and `lam = 0`, all points
`(0, u, 1 - u) ∈ Δ₃` (`u ∈ [0, 1]`) map to the same copositive matrix
`symmMatrix3 0 (s₁ ^ 2) (s₂ ^ 2) 0 0 (-(s₁ * s₂))`. -/
theorem param3_noninjective_zeroDiag {s₁ s₂ u : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (let s : Fin 3 → ℝ := fun | 0 => 0 | 1 => s₁ | 2 => s₂
     let t : Fin 3 → ℝ := fun | 0 => 0 | 1 => u | 2 => 1 - u
     (s, (0 : ℝ), t) ∈ paramDomain3 ∧
       param3 s 0 t = symmMatrix3 0 (s₁ ^ 2) (s₂ ^ 2) 0 0 (-(s₁ * s₂))) := by
  dsimp only
  refine ⟨mem_paramDomain3_iff.2 ⟨fun i ↦ by fin_cases i <;> simp [hs₁, hs₂], le_rfl,
    mem_stdSimplex3_iff.2 ⟨fun i ↦ by
      match i with | 0 => exact le_rfl | 1 => exact hu.1 | 2 => exact sub_nonneg.2 hu.2,
      by rw [Fin.sum_univ_three]; dsimp; ring⟩⟩, ?_⟩
  have hc12 : coordWeight3 (fun | 0 => (0 : ℝ) | 1 => u | 2 => 1 - u) 1 2 = 0 := by
    simp [coordWeight3_one_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hc12]

/-- The $6$-dimensional intrinsic chart domain
$\{(s, \lambda, u) \in \mathbb{R}^3 \times \mathbb{R} \times \mathbb{R}^2 :
s \ge 0,\ \lambda \ge 0,\ u_0 \ge 0,\ u_1 \ge 0,\ u_0 + u_1 \le 1\}$ for `paramDomain3`. -/
def paramChartDomain3 : Set ((Fin 3 → ℝ) × ℝ × (Fin 2 → ℝ)) :=
  {q | (∀ i, 0 ≤ q.1 i) ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 0 ∧ 0 ≤ q.2.2 1 ∧ q.2.2 0 + q.2.2 1 ≤ 1}

/-- Definitional formula for `paramChartDomain3`. -/
theorem paramChartDomain3_def :
    paramChartDomain3 =
      {q : (Fin 3 → ℝ) × ℝ × (Fin 2 → ℝ) |
        (∀ i, 0 ≤ q.1 i) ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 0 ∧ 0 ≤ q.2.2 1 ∧ q.2.2 0 + q.2.2 1 ≤ 1} := by
  rfl

/-- Membership characterization for `paramChartDomain3`. -/
@[simp, grind =] theorem mem_paramChartDomain3_iff {q : (Fin 3 → ℝ) × ℝ × (Fin 2 → ℝ)} :
    q ∈ paramChartDomain3 ↔
      (∀ i, 0 ≤ q.1 i) ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 0 ∧ 0 ≤ q.2.2 1 ∧ q.2.2 0 + q.2.2 1 ≤ 1 :=
  Iff.rfl

/-- Affine chart `(s, λ, (u₀, u₁)) ↦ (s, λ, (u₀, u₁, 1 - u₀ - u₁))` identifying
`paramChartDomain3` in $\mathbb{R}^6$ with `paramDomain3 = ℝ≥0³ × ℝ≥0 × Δ₃`. -/
def paramChart3 (q : (Fin 3 → ℝ) × ℝ × (Fin 2 → ℝ)) : (Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ) :=
  (q.1, q.2.1, fun | 0 => q.2.2 0 | 1 => q.2.2 1 | 2 => 1 - q.2.2 0 - q.2.2 1)

/-- Definitional formula for `paramChart3`. -/
theorem paramChart3_def (q : (Fin 3 → ℝ) × ℝ × (Fin 2 → ℝ)) :
    paramChart3 q =
      (q.1, q.2.1, fun | 0 => q.2.2 0 | 1 => q.2.2 1 | 2 => 1 - q.2.2 0 - q.2.2 1) := by rfl

/-- `paramChart3` maps `paramChartDomain3` bijectively onto `paramDomain3`. -/
theorem paramChart3_bijOn : Set.BijOn paramChart3 paramChartDomain3 paramDomain3 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, lam, u⟩ hq
    obtain ⟨hs, hlam, hu0, hu1, husum⟩ := mem_paramChartDomain3_iff.1 hq
    dsimp only at hs hlam hu0 hu1 husum
    rw [paramChart3_def]
    refine mem_paramDomain3_iff.2 ⟨hs, hlam, mem_stdSimplex3_iff.2 ⟨fun i ↦ ?_, ?_⟩⟩
    · match i with | 0 => exact hu0 | 1 => exact hu1 | 2 => linarith
    · rw [Fin.sum_univ_three]; ring
  · rintro ⟨s₁, lam₁, u₁⟩ _ ⟨s₂, lam₂, u₂⟩ _ hEq
    rw [paramChart3_def, paramChart3_def] at hEq
    have hs := congrArg Prod.fst hEq
    have hlam := congrArg (Prod.fst ∘ Prod.snd) hEq
    have ht := congrArg (Prod.snd ∘ Prod.snd) hEq
    have hu0 : u₁ 0 = u₂ 0 := congrFun ht 0
    have hu1 : u₁ 1 = u₂ 1 := congrFun ht 1
    refine Prod.ext hs (Prod.ext hlam (funext fun k ↦ ?_))
    fin_cases k
    · exact hu0
    · exact hu1
  · rintro ⟨s, lam, t⟩ hp
    obtain ⟨hs, hlam, ht⟩ := mem_paramDomain3_iff.1 hp
    dsimp only at hs hlam ht
    obtain ⟨ht_nn, ht_sum⟩ := mem_stdSimplex3_iff.1 ht
    rw [Fin.sum_univ_three] at ht_sum
    let u : Fin 2 → ℝ := fun | 0 => t 0 | 1 => t 1
    refine ⟨(s, lam, u),
      mem_paramChartDomain3_iff.2 ⟨hs, hlam, ht_nn 0, ht_nn 1, by dsimp [u]; linarith [ht_nn 2]⟩,
      ?_⟩
    rw [paramChart3_def]
    refine Prod.ext rfl (Prod.ext rfl (funext fun i ↦ ?_))
    match i with | 0 => rfl | 1 => rfl | 2 => dsimp [u]; linarith

private lemma volume_pi3_zeroCoord_eq_zero :
    volume {s : Fin 3 → ℝ | ∃ i : Fin 3, s i = 0} = 0 := by
  have hsub : {s : Fin 3 → ℝ | ∃ i : Fin 3, s i = 0} ⊆
      ⋃ i : Fin 3,
        (LinearMap.ker (LinearMap.proj i : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) : Set (Fin 3 → ℝ)) := by
    rintro s ⟨i, hi⟩
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  refine Measure.addHaar_submodule volume _ (fun htop ↦ ?_)
  have hmem : (fun _ : Fin 3 ↦ (1 : ℝ)) ∈
      LinearMap.ker (LinearMap.proj i : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) := by
    rw [htop]; trivial
  exact one_ne_zero hmem

/-- The $6$-dimensional charted parameter domain `paramChartDomain3` has strictly positive
Lebesgue volume. -/
theorem volume_paramChartDomain3_pos : 0 < volume paramChartDomain3 := by
  let S₃ : Set (Fin 3 → ℝ) := Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1
  let S₁ : Set ℝ := Set.Ioo (0 : ℝ) 1
  let S₂ : Set (Fin 2 → ℝ) := Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) (1 / 3)
  have hS₃_open : IsOpen S₃ := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hS₁_open : IsOpen S₁ := isOpen_Ioo
  have hS₂_open : IsOpen S₂ := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hS₃_pos : 0 < volume S₃ :=
    hS₃_open.measure_pos volume ⟨fun _ ↦ 1 / 2, fun _ _ ↦ by norm_num⟩
  have hS₁_pos : 0 < volume S₁ :=
    hS₁_open.measure_pos volume ⟨1 / 2, by dsimp [S₁]; norm_num⟩
  have hS₂_pos : 0 < volume S₂ :=
    hS₂_open.measure_pos volume ⟨fun _ ↦ 1 / 6, fun _ _ ↦ by norm_num⟩
  have hsub : S₃ ×ˢ (S₁ ×ˢ S₂) ⊆ paramChartDomain3 := by
    rintro ⟨s, lam, u⟩ ⟨hs, hlam, hu⟩
    have hu0 : u 0 ∈ Set.Ioo (0 : ℝ) (1 / 3) := hu 0 trivial
    have hu1 : u 1 ∈ Set.Ioo (0 : ℝ) (1 / 3) := hu 1 trivial
    exact mem_paramChartDomain3_iff.2
      ⟨fun i ↦ (hs i trivial).1.le, hlam.1.le, hu0.1.le, hu1.1.le, by linarith [hu0.2, hu1.2]⟩
  have hprod_pos : 0 < volume (S₃ ×ˢ (S₁ ×ˢ S₂)) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_pos hS₃_pos.ne' (ENNReal.mul_pos hS₁_pos.ne' hS₂_pos.ne').ne'
  exact lt_of_lt_of_le hprod_pos (measure_mono hsub)

/-- Inside the $6$-dimensional parameter chart `paramChartDomain3`, the zero-diagonal locus
$\{s_1 = 0 \lor s_2 = 0 \lor s_3 = 0\}$ has Lebesgue measure zero. -/
theorem volume_paramChartDomain3_zeroDiag_eq_zero :
    volume {q ∈ paramChartDomain3 | ∃ i : Fin 3, q.1 i = 0} = 0 := by
  have hsub : {q ∈ paramChartDomain3 | ∃ i : Fin 3, q.1 i = 0} ⊆
      {s : Fin 3 → ℝ | ∃ i : Fin 3, s i = 0} ×ˢ
        (Set.univ : Set (ℝ × (Fin 2 → ℝ))) := by
    rintro ⟨s, lam, u⟩ ⟨_, i, hi⟩
    exact ⟨⟨i, hi⟩, trivial⟩
  refine measure_mono_null hsub ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, volume_pi3_zeroCoord_eq_zero, zero_mul]

/-- In the $4$-dimensional nonnegative scaling/ray parameter space $(s, \lambda) \in
(\mathrm{Fin}\ 3 \to \mathbb{R}) \times \mathbb{R}$, the exceptional locus
$\{s_1 = 0 \lor s_2 = 0 \lor s_3 = 0\}$ has Lebesgue measure zero. -/
theorem volume_paramSpace_zeroDiag_eq_zero :
    volume {p : (Fin 3 → ℝ) × ℝ | ∃ i : Fin 3, p.1 i = 0} = 0 := by
  have hEq : {p : (Fin 3 → ℝ) × ℝ | ∃ i : Fin 3, p.1 i = 0} =
      {s : Fin 3 → ℝ | ∃ i : Fin 3, s i = 0} ×ˢ (Set.univ : Set ℝ) := by
    ext ⟨s, lam⟩
    simp
  rw [hEq, Measure.volume_eq_prod, Measure.prod_prod, volume_pi3_zeroCoord_eq_zero, zero_mul]

/-- In the $6$-dimensional vectorized copositive cone $\mathcal{CF}_3 \subset \mathbb{R}^6$
(`copositiveSvecCone 3`), the zero-diagonal locus $\{v \in \mathcal{CF}_3 : \exists i,\,
(\mathrm{svec}^{-1} v)_{ii} = 0\}$ has Lebesgue measure zero. -/
theorem volume_copositiveSvecCone3_zeroDiag_eq_zero :
    volume {v ∈ copositiveSvecCone 3 | ∃ i : Fin 3, Matrix.svecInv v.ofLp i i = 0} = 0 := by
  let diagLin (i : Fin 3) : EuclideanSpace ℝ (Matrix.UpperTriIdx 3) →ₗ[ℝ] ℝ :=
    (LinearMap.proj (⟨(i, i), le_rfl⟩ : Matrix.UpperTriIdx 3)).comp
      (EuclideanSpace.equiv (Matrix.UpperTriIdx 3) ℝ).toLinearEquiv.toLinearMap
  have hsub : {v ∈ copositiveSvecCone 3 | ∃ i : Fin 3, Matrix.svecInv v.ofLp i i = 0} ⊆
      ⋃ i : Fin 3, (LinearMap.ker (diagLin i) :
        Set (EuclideanSpace ℝ (Matrix.UpperTriIdx 3))) := by
    rintro v ⟨_, i, hi⟩
    rw [Matrix.svecInv_apply_diag] at hi
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  have hHaar : Measure.IsAddHaarMeasure
      (volume : Measure (EuclideanSpace ℝ (Matrix.UpperTriIdx 3))) := by
    rw [← (EuclideanSpace.basisFun (Matrix.UpperTriIdx 3) ℝ).addHaar_eq_volume]
    infer_instance
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  refine Measure.addHaar_submodule volume _ (fun htop ↦ ?_)
  have hmem : WithLp.toLp 2 (fun _ : Matrix.UpperTriIdx 3 ↦ (1 : ℝ)) ∈
      LinearMap.ker (diagLin i) := by
    rw [htop]; trivial
  exact one_ne_zero hmem

/-- Non-vacuity of the measure-zero comparison: the $6$-dimensional copositive cone
`copositiveSvecCone 3` has strictly positive Lebesgue volume (`0 < volume (copositiveSvecCone 3)`).
-/
theorem volume_copositiveSvecCone3_pos :
    0 < volume (copositiveSvecCone 3) := by
  have hHaar : Measure.IsAddHaarMeasure
      (volume : Measure (EuclideanSpace ℝ (Matrix.UpperTriIdx 3))) := by
    rw [← (EuclideanSpace.basisFun (Matrix.UpperTriIdx 3) ℝ).addHaar_eq_volume]
    infer_instance
  let U : Set (EuclideanSpace ℝ (Matrix.UpperTriIdx 3)) :=
    {v | ∀ u : Matrix.UpperTriIdx 3, 0 < v.ofLp u}
  have hU_open : IsOpen U := by
    have hEq : U = ⋂ u : Matrix.UpperTriIdx 3,
        {v : EuclideanSpace ℝ (Matrix.UpperTriIdx 3) | 0 < v.ofLp u} := by
      ext v; simp [U]
    rw [hEq]
    exact isOpen_iInter_of_finite fun u ↦
      isOpen_lt continuous_const ((continuous_apply u).comp (PiLp.continuous_ofLp 2 _))
  have hU_ne : U.Nonempty :=
    ⟨WithLp.toLp 2 fun _ ↦ 1, fun _ ↦ one_pos⟩
  have hU_sub : U ⊆ copositiveSvecCone 3 := fun v hv ↦ by
    rw [mem_copositiveSvecCone_iff]
    refine isCopositive_of_nonneg (Matrix.isSymm_svecInv _) fun i j ↦ ?_
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · rw [Matrix.svecInv_apply_of_lt _ hlt]
      exact div_nonneg (hv ⟨(i, j), hlt.le⟩).le (Real.sqrt_nonneg 2)
    · rw [Matrix.svecInv_apply_diag]
      exact (hv ⟨(i, i), le_rfl⟩).le
    · rw [Matrix.svecInv_apply_of_gt _ hgt]
      exact div_nonneg (hv ⟨(j, i), hgt.le⟩).le (Real.sqrt_nonneg 2)
  exact lt_of_lt_of_le (hU_open.measure_pos volume hU_ne) (measure_mono hU_sub)

/-- The parametrization $\Phi : \mathbb{R}_{\ge 0}^4 \times \Delta_3 \to \mathcal{CF}_3$
(`param3` on `paramDomain3`) maps into and surjects onto $\mathcal{CF}_3$, restricts to a bijection
between the positive-diagonal parameter domain and the positive-diagonal copositive matrices (with
full cross-domain fiber uniqueness), while its exceptional zero-diagonal loci in both the
$6$-dimensional parameter chart and the $6$-dimensional vectorized cone $\mathcal{CF}_3$ have
Lebesgue measure zero inside positive-volume domains. -/
theorem param3_surjective_and_almost_bijective :
    Set.MapsTo (fun p : (Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ) ↦ param3 p.1 p.2.1 p.2.2)
        paramDomain3 (copositiveMatrices 3) ∧
      Set.SurjOn (fun p : (Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ) ↦ param3 p.1 p.2.1 p.2.2)
        paramDomain3 (copositiveMatrices 3) ∧
      Set.BijOn (fun p : (Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ) ↦ param3 p.1 p.2.1 p.2.2)
        {p ∈ paramDomain3 | ∀ i, 0 < p.1 i}
        {M ∈ copositiveMatrices 3 | ∀ i, 0 < M i i} ∧
      (∀ p ∈ paramDomain3, ∀ q ∈ paramDomain3, (∀ i, 0 < p.1 i) →
        param3 p.1 p.2.1 p.2.2 = param3 q.1 q.2.1 q.2.2 → p = q) ∧
      Set.BijOn paramChart3 paramChartDomain3 paramDomain3 ∧
      volume {q ∈ paramChartDomain3 | ∃ i : Fin 3, q.1 i = 0} = 0 ∧
      0 < volume paramChartDomain3 ∧
      volume {v ∈ copositiveSvecCone 3 | ∃ i : Fin 3, Matrix.svecInv v.ofLp i i = 0} = 0 ∧
      0 < volume (copositiveSvecCone 3) :=
  ⟨param3_mapsTo, param3_surjOn, param3_bijOn_posDiag,
    fun _ hp _ hq hpos hEq ↦ param3_unique_of_posDiag hp hq hpos hEq,
    paramChart3_bijOn,
    volume_paramChartDomain3_zeroDiag_eq_zero,
    volume_paramChartDomain3_pos,
    volume_copositiveSvecCone3_zeroDiag_eq_zero,
    volume_copositiveSvecCone3_pos⟩

end Papers.arxiv_2401_06023
