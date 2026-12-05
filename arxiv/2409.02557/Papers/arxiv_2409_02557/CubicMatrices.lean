module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Viktor Abramov, "Ternary Associativity and Ternary Lie Algebra at Cube Root of Unity",
arXiv:2409.02557, https://arxiv.org/abs/2409.02557. Original paper copyright (c) 2024 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2409_02557.Defs
public import Papers.arxiv_2409_02557.BasicIdentity
public import Papers.arxiv_2409_02557.StructureConstants

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Three-Dimensional Cubic Matrices and Traceless Realization of $\mathcal{L}_2$

Formalization of Section 4, Part 2 (`main.tex`, lines 593–753) of
Viktor Abramov, *Ternary Associativity and Ternary Lie Algebra at Cube Root of Unity*
(`arXiv:2409.02557`).

## Main declarations

* `CubicMatrix`: complex $N \times N \times N$ three-dimensional matrices
  `Fin N → Fin N → Fin N → ℂ`.
* `cubicMul₁`, `cubicMul₂`, `cubicMul₃`, `cubicMul₄`: the four ternary multiplications of cubic
  matrices (`\label{theorem_ternary_multiplications}`, lines 598, 610, 622, 634), with trilinearity
  (`cubicMul₁_isComplexTernaryAlgebra`–`cubicMul₄_isComplexTernaryAlgebra`), second-kind
  associativity (`cubicMul₁_isTernaryAssocSecondKind`–`cubicMul₄_isTernaryAssocSecondKind`), and
  induced ternary $\omega$-Lie algebra structures
  (`cubicMul₁_isTernaryOmegaLieAlgebra`–`cubicMul₄_isTernaryOmegaLieAlgebra`).
* `cubicDiagramLeft₁`, `cubicDiagramRight₁`: the two diagrammatic index-contraction families
  parametrized by `σ : Equiv.Perm (Fin 3)` (specializing via
  `cubicDiagramLeft₁_one_eq_cubicMul₁`, `cubicDiagramLeft₁_swap12_eq_cubicMul₂`,
  `cubicDiagramRight₁_one_eq_cubicMul₃`, `cubicDiagramRight₁_swap01_eq_cubicMul₄`), and Theorem 2
  (`\label{theorem_ternary_multiplications}`): none satisfies first-kind associativity for `N ≥ 2`
  (`cubicDiagramLeft₁_not_isTernaryAssocFirstKind`,
  `cubicDiagramRight₁_not_isTernaryAssocFirstKind`), and only the two permutations yielding
  `cubicMul₁, cubicMul₂` (resp. `cubicMul₃, cubicMul₄`) satisfy second-kind associativity
  (`cubicDiagramLeft₁_isTernaryAssocSecondKind_iff`,
  `cubicDiagramRight₁_isTernaryAssocSecondKind_iff`).
* `IsTracelessCubic2`, `tracelessCubic2Submodule`, `isTracelessCubic2_iff_params`,
  `finrank_tracelessCubic2Submodule`: second-order ($N = 2$) traceless cubic matrices
  (`\label{traceless}`, lines 649–657) forming a 2-dimensional subspace closed under the ternary
  commutator `cubicBracket₃ ω` (`cubicBracket₃_mem_tracelessCubic2`,
  `isTernaryOmegaLieAlgebra_tracelessCubic2`).
* `cubicE₁`, `cubicE₂`, `cubicF₁`, `cubicF₂`: the cube-vertex generators $E_1, E_2$ and normalized
  generators $F_1, F_2 = -\frac{i}{2\sqrt{2}} E_{1,2}$ (lines 688–738), satisfying
  $[F_1, F_2, F_1] = F_2$ and $[F_2, F_1, F_2] = F_1$ (`cubicBracket₃_F1_F2_F1`,
  `cubicBracket₃_F2_F1_F2`, line 750), realizing an isomorphism with $\mathcal{L}_2$
  (`nonempty_ternaryOmegaLieIso_tracelessCubic2_L2`, line 752).
-/

@[expose] public section

namespace Papers.arxiv_2409_02557

open Complex

/-! ### 1. Three-Dimensional Cubic Matrices and the Four Ternary Multiplications -/

/-- Complex three-dimensional cubic matrices of order `N`. -/
abbrev CubicMatrix (N : ℕ) := Fin N → Fin N → Fin N → ℂ

/-- First ternary multiplication of cubic matrices (`\label{theorem_ternary_multiplications}`, 1):
`(A ⊙₁ B ⊙₁ C)_{ijk} = ∑_{l,m,n} A_{ilm} B_{nlm} C_{njk}`. -/
def cubicMul₁ {N : ℕ} (A B C : CubicMatrix N) : CubicMatrix N :=
  fun i j k ↦ ∑ l : Fin N, ∑ m : Fin N, ∑ n : Fin N, A i l m * B n l m * C n j k

/-- Second ternary multiplication of cubic matrices (`\label{theorem_ternary_multiplications}`, 2):
`(A ⊙₂ B ⊙₂ C)_{ijk} = ∑_{l,m,n} A_{ilm} B_{nml} C_{njk}`. -/
def cubicMul₂ {N : ℕ} (A B C : CubicMatrix N) : CubicMatrix N :=
  fun i j k ↦ ∑ l : Fin N, ∑ m : Fin N, ∑ n : Fin N, A i l m * B n m l * C n j k

/-- Third ternary multiplication of cubic matrices (`\label{theorem_ternary_multiplications}`, 3):
`(A ⊙₃ B ⊙₃ C)_{ijk} = ∑_{l,m,n} A_{ijl} B_{nml} C_{mnk}`. -/
def cubicMul₃ {N : ℕ} (A B C : CubicMatrix N) : CubicMatrix N :=
  fun i j k ↦ ∑ l : Fin N, ∑ m : Fin N, ∑ n : Fin N, A i j l * B n m l * C m n k

/-- Fourth ternary multiplication of cubic matrices (`\label{theorem_ternary_multiplications}`, 4):
`(A ⊙₄ B ⊙₄ C)_{ijk} = ∑_{l,m,n} A_{ijl} B_{mnl} C_{mnk}`. -/
def cubicMul₄ {N : ℕ} (A B C : CubicMatrix N) : CubicMatrix N :=
  fun i j k ↦ ∑ l : Fin N, ∑ m : Fin N, ∑ n : Fin N, A i j l * B m n l * C m n k

theorem cubicMul₁_def {N : ℕ} (A B C : CubicMatrix N) (i j k : Fin N) :
    cubicMul₁ A B C i j k =
      ∑ l : Fin N, ∑ m : Fin N, ∑ n : Fin N, A i l m * B n l m * C n j k := rfl

theorem cubicMul₂_def {N : ℕ} (A B C : CubicMatrix N) (i j k : Fin N) :
    cubicMul₂ A B C i j k =
      ∑ l : Fin N, ∑ m : Fin N, ∑ n : Fin N, A i l m * B n m l * C n j k := rfl

theorem cubicMul₃_def {N : ℕ} (A B C : CubicMatrix N) (i j k : Fin N) :
    cubicMul₃ A B C i j k =
      ∑ l : Fin N, ∑ m : Fin N, ∑ n : Fin N, A i j l * B n m l * C m n k := rfl

theorem cubicMul₄_def {N : ℕ} (A B C : CubicMatrix N) (i j k : Fin N) :
    cubicMul₄ A B C i j k =
      ∑ l : Fin N, ∑ m : Fin N, ∑ n : Fin N, A i j l * B m n l * C m n k := rfl

private theorem tripleSum_isComplexTernaryAlgebra {N : ℕ}
    (ia ja ka ib jb kb ic jc kc : Fin N → Fin N → Fin N → Fin N → Fin N → Fin N → Fin N) :
    @IsComplexTernaryAlgebra (CubicMatrix N) _ _
      (TernaryMul.mk fun A B C i j k ↦ ∑ l : Fin N, ∑ m : Fin N, ∑ n : Fin N,
        A (ia i j k l m n) (ja i j k l m n) (ka i j k l m n) *
        B (ib i j k l m n) (jb i j k l m n) (kb i j k l m n) *
        C (ic i j k l m n) (jc i j k l m n) (kc i j k l m n)) := by
  let _ : TernaryMul (CubicMatrix N) :=
    ⟨fun A B C i j k ↦ ∑ l : Fin N, ∑ m : Fin N, ∑ n : Fin N,
      A (ia i j k l m n) (ja i j k l m n) (ka i j k l m n) *
      B (ib i j k l m n) (jb i j k l m n) (kb i j k l m n) *
      C (ic i j k l m n) (jc i j k l m n) (kc i j k l m n)⟩
  refine
    { tmul_add_left := fun A₁ A₂ B C ↦ by
        ext i j k
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      tmul_smul_left := fun r A B C ↦ by
        ext i j k
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦
          Finset.sum_congr rfl fun n _ ↦ by ring
      tmul_add_mid := fun A B₁ B₂ C ↦ by
        ext i j k
        simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
      tmul_smul_mid := fun r A B C ↦ by
        ext i j k
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦
          Finset.sum_congr rfl fun n _ ↦ by ring
      tmul_add_right := fun A B C₁ C₂ ↦ by
        ext i j k
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      tmul_smul_right := fun r A B C ↦ by
        ext i j k
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦
          Finset.sum_congr rfl fun n _ ↦ by ring }

/-- `cubicMul₁` is `ℂ`-trilinear on `CubicMatrix N`. -/
theorem cubicMul₁_isComplexTernaryAlgebra (N : ℕ) :
    @IsComplexTernaryAlgebra (CubicMatrix N) _ _ (TernaryMul.mk cubicMul₁) :=
  tripleSum_isComplexTernaryAlgebra
    (fun i _ _ _ _ _ ↦ i) (fun _ _ _ l _ _ ↦ l) (fun _ _ _ _ m _ ↦ m)
    (fun _ _ _ _ _ n ↦ n) (fun _ _ _ l _ _ ↦ l) (fun _ _ _ _ m _ ↦ m)
    (fun _ _ _ _ _ n ↦ n) (fun _ j _ _ _ _ ↦ j) (fun _ _ k _ _ _ ↦ k)

/-- `cubicMul₂` is `ℂ`-trilinear on `CubicMatrix N`. -/
theorem cubicMul₂_isComplexTernaryAlgebra (N : ℕ) :
    @IsComplexTernaryAlgebra (CubicMatrix N) _ _ (TernaryMul.mk cubicMul₂) :=
  tripleSum_isComplexTernaryAlgebra
    (fun i _ _ _ _ _ ↦ i) (fun _ _ _ l _ _ ↦ l) (fun _ _ _ _ m _ ↦ m)
    (fun _ _ _ _ _ n ↦ n) (fun _ _ _ _ m _ ↦ m) (fun _ _ _ l _ _ ↦ l)
    (fun _ _ _ _ _ n ↦ n) (fun _ j _ _ _ _ ↦ j) (fun _ _ k _ _ _ ↦ k)

/-- `cubicMul₃` is `ℂ`-trilinear on `CubicMatrix N`. -/
theorem cubicMul₃_isComplexTernaryAlgebra (N : ℕ) :
    @IsComplexTernaryAlgebra (CubicMatrix N) _ _ (TernaryMul.mk cubicMul₃) :=
  tripleSum_isComplexTernaryAlgebra
    (fun i _ _ _ _ _ ↦ i) (fun _ j _ _ _ _ ↦ j) (fun _ _ _ l _ _ ↦ l)
    (fun _ _ _ _ _ n ↦ n) (fun _ _ _ _ m _ ↦ m) (fun _ _ _ l _ _ ↦ l)
    (fun _ _ _ _ m _ ↦ m) (fun _ _ _ _ _ n ↦ n) (fun _ _ k _ _ _ ↦ k)

/-- `cubicMul₄` is `ℂ`-trilinear on `CubicMatrix N`. -/
theorem cubicMul₄_isComplexTernaryAlgebra (N : ℕ) :
    @IsComplexTernaryAlgebra (CubicMatrix N) _ _ (TernaryMul.mk cubicMul₄) :=
  tripleSum_isComplexTernaryAlgebra
    (fun i _ _ _ _ _ ↦ i) (fun _ j _ _ _ _ ↦ j) (fun _ _ _ l _ _ ↦ l)
    (fun _ _ _ _ m _ ↦ m) (fun _ _ _ _ _ n ↦ n) (fun _ _ _ l _ _ ↦ l)
    (fun _ _ _ _ m _ ↦ m) (fun _ _ _ _ _ n ↦ n) (fun _ _ k _ _ _ ↦ k)

private def revCubic {N : ℕ} (A : CubicMatrix N) : CubicMatrix N :=
  fun i j k ↦ A k j i

private theorem revCubic_involutive {N : ℕ} (A : CubicMatrix N) :
    revCubic (revCubic A) = A := rfl

private theorem isTernaryAssocFirstKind_of_rev {N : ℕ}
    {m₁ m₂ : CubicMatrix N → CubicMatrix N → CubicMatrix N → CubicMatrix N}
    (hconj : ∀ A B C : CubicMatrix N,
      revCubic (m₁ (revCubic C) (revCubic B) (revCubic A)) = m₂ A B C)
    (h1 : @IsTernaryAssocFirstKind (CubicMatrix N) (TernaryMul.mk m₁)) :
    @IsTernaryAssocFirstKind (CubicMatrix N) (TernaryMul.mk m₂) := by
  let _ : TernaryMul (CubicMatrix N) := ⟨m₂⟩
  refine ⟨fun A B C D F ↦ ?_⟩
  obtain ⟨hlm, hmr⟩ := @IsTernaryAssocFirstKind.assoc_first _ (TernaryMul.mk m₁) h1
    (revCubic F) (revCubic D) (revCubic C) (revCubic B) (revCubic A)
  have hL : revCubic (m₁ (m₁ (revCubic F) (revCubic D) (revCubic C)) (revCubic B) (revCubic A)) =
      m₂ A B (m₂ C D F) := by
    have hCD : m₁ (revCubic F) (revCubic D) (revCubic C) = revCubic (m₂ C D F) := by
      rw [← hconj C D F, revCubic_involutive]
    rw [hCD]
    exact hconj A B (m₂ C D F)
  have hM : revCubic (m₁ (revCubic F) (m₁ (revCubic D) (revCubic C) (revCubic B)) (revCubic A)) =
      m₂ A (m₂ B C D) F := by
    have hBC : m₁ (revCubic D) (revCubic C) (revCubic B) = revCubic (m₂ B C D) := by
      rw [← hconj B C D, revCubic_involutive]
    rw [hBC]
    exact hconj A (m₂ B C D) F
  have hR : revCubic (m₁ (revCubic F) (revCubic D) (m₁ (revCubic C) (revCubic B) (revCubic A))) =
      m₂ (m₂ A B C) D F := by
    have hAB : m₁ (revCubic C) (revCubic B) (revCubic A) = revCubic (m₂ A B C) := by
      rw [← hconj A B C, revCubic_involutive]
    rw [hAB]
    exact hconj (m₂ A B C) D F
  change m₂ (m₂ A B C) D F = m₂ A (m₂ B C D) F ∧ m₂ A (m₂ B C D) F = m₂ A B (m₂ C D F)
  refine ⟨?_, ?_⟩
  · rw [← hR, ← hM]
    exact (congrArg revCubic hmr).symm
  · rw [← hM, ← hL]
    exact (congrArg revCubic hlm).symm

private theorem isTernaryAssocSecondKind_of_rev {N : ℕ}
    {m₁ m₂ : CubicMatrix N → CubicMatrix N → CubicMatrix N → CubicMatrix N}
    (hconj : ∀ A B C : CubicMatrix N,
      revCubic (m₁ (revCubic C) (revCubic B) (revCubic A)) = m₂ A B C)
    (h1 : @IsTernaryAssocSecondKind (CubicMatrix N) (TernaryMul.mk m₁)) :
    @IsTernaryAssocSecondKind (CubicMatrix N) (TernaryMul.mk m₂) := by
  let _ : TernaryMul (CubicMatrix N) := ⟨m₂⟩
  refine ⟨fun A B C D F ↦ ?_⟩
  obtain ⟨hlm, hmr⟩ := @IsTernaryAssocSecondKind.assoc_second _ (TernaryMul.mk m₁) h1
    (revCubic F) (revCubic D) (revCubic C) (revCubic B) (revCubic A)
  have hL : revCubic (m₁ (m₁ (revCubic F) (revCubic D) (revCubic C)) (revCubic B) (revCubic A)) =
      m₂ A B (m₂ C D F) := by
    have hCD : m₁ (revCubic F) (revCubic D) (revCubic C) = revCubic (m₂ C D F) := by
      rw [← hconj C D F, revCubic_involutive]
    rw [hCD]
    exact hconj A B (m₂ C D F)
  have hM : revCubic (m₁ (revCubic F) (m₁ (revCubic B) (revCubic C) (revCubic D)) (revCubic A)) =
      m₂ A (m₂ D C B) F := by
    have hDC : m₁ (revCubic B) (revCubic C) (revCubic D) = revCubic (m₂ D C B) := by
      rw [← hconj D C B, revCubic_involutive]
    rw [hDC]
    exact hconj A (m₂ D C B) F
  have hR : revCubic (m₁ (revCubic F) (revCubic D) (m₁ (revCubic C) (revCubic B) (revCubic A))) =
      m₂ (m₂ A B C) D F := by
    have hAB : m₁ (revCubic C) (revCubic B) (revCubic A) = revCubic (m₂ A B C) := by
      rw [← hconj A B C, revCubic_involutive]
    rw [hAB]
    exact hconj (m₂ A B C) D F
  change m₂ (m₂ A B C) D F = m₂ A (m₂ D C B) F ∧ m₂ A (m₂ D C B) F = m₂ A B (m₂ C D F)
  refine ⟨?_, ?_⟩
  · rw [← hR, ← hM]
    exact (congrArg revCubic hmr).symm
  · rw [← hM, ← hL]
    exact (congrArg revCubic hlm).symm

private theorem sum6_perm_left {N : ℕ} (f : Fin N → Fin N → Fin N → Fin N → Fin N → Fin N → ℂ) :
    (∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ l : Fin N, ∑ m : Fin N, ∑ n : Fin N,
      f p q r l m n) =
    ∑ l : Fin N, ∑ m : Fin N, ∑ r : Fin N, ∑ p : Fin N, ∑ q : Fin N, ∑ n : Fin N,
      f p q r l m n := by
  conv_lhs =>
    arg 2; ext p; arg 2; ext q
    rw [Finset.sum_comm]; arg 2; ext l; rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext p
    rw [Finset.sum_comm]; arg 2; ext l; rw [Finset.sum_comm]
  conv_lhs =>
    rw [Finset.sum_comm]; arg 2; ext l; rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext l; arg 2; ext m
    rw [Finset.sum_comm]; arg 2; ext q; rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext l; arg 2; ext m
    rw [Finset.sum_comm]; arg 2; ext r; rw [Finset.sum_comm]

private theorem sum6_perm_mid {N : ℕ} (f : Fin N → Fin N → Fin N → Fin N → Fin N → Fin N → ℂ) :
    (∑ l : Fin N, ∑ m : Fin N, ∑ n : Fin N, ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N,
      f l m n p q r) =
    ∑ l : Fin N, ∑ m : Fin N, ∑ r : Fin N, ∑ p : Fin N, ∑ q : Fin N, ∑ n : Fin N,
      f l m n p q r := by
  conv_lhs =>
    arg 2; ext l; arg 2; ext m
    rw [Finset.sum_comm]; arg 2; ext p; rw [Finset.sum_comm]
  conv_rhs =>
    arg 2; ext l; arg 2; ext m
    rw [Finset.sum_comm]; arg 2; ext p; rw [Finset.sum_comm]; arg 2; ext q; rw [Finset.sum_comm]

/-- `cubicMul₁` satisfies ternary associativity of the second kind for every order `N`. -/
theorem cubicMul₁_isTernaryAssocSecondKind (N : ℕ) :
    @IsTernaryAssocSecondKind (CubicMatrix N) (TernaryMul.mk cubicMul₁) := by
  let _ : TernaryMul (CubicMatrix N) := ⟨cubicMul₁⟩
  refine ⟨fun A B C D F ↦ ⟨?_, ?_⟩⟩
  · ext i j k
    simp only [cubicMul₁_def, Finset.sum_mul, Finset.mul_sum]
    rw [sum6_perm_left]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦
      Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun p _ ↦
      Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  · ext i j k
    simp only [cubicMul₁_def, Finset.sum_mul, Finset.mul_sum]
    rw [sum6_perm_mid]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦
      Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun p _ ↦
      Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring

/-- `cubicMul₂` satisfies ternary associativity of the second kind for every order `N`. -/
theorem cubicMul₂_isTernaryAssocSecondKind (N : ℕ) :
    @IsTernaryAssocSecondKind (CubicMatrix N) (TernaryMul.mk cubicMul₂) := by
  let _ : TernaryMul (CubicMatrix N) := ⟨cubicMul₂⟩
  refine ⟨fun A B C D F ↦ ⟨?_, ?_⟩⟩
  · ext i j k
    simp only [cubicMul₂_def, Finset.sum_mul, Finset.mul_sum]
    rw [sum6_perm_left]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦
      Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
      Finset.sum_congr rfl fun n _ ↦ by ring
  · ext i j k
    simp only [cubicMul₂_def, Finset.sum_mul, Finset.mul_sum]
    rw [sum6_perm_mid]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦
      Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
      Finset.sum_congr rfl fun n _ ↦ by ring

private theorem sum3_rev_comm {N : ℕ} (f g : Fin N → Fin N → Fin N → ℂ)
    (hfg : ∀ l m n : Fin N, f l m n = g n m l) :
    (∑ l : Fin N, ∑ m : Fin N, ∑ n : Fin N, f l m n) =
      ∑ l : Fin N, ∑ m : Fin N, ∑ n : Fin N, g l m n := by
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2; ext m'
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  refine Finset.sum_congr rfl fun l _ ↦ hfg n m l

private theorem revCubic_cubicMul₂_eq_cubicMul₃ {N : ℕ} (A B C : CubicMatrix N) :
    revCubic (cubicMul₂ (revCubic C) (revCubic B) (revCubic A)) = cubicMul₃ A B C := by
  ext i j k
  simp only [revCubic, cubicMul₂_def, cubicMul₃_def]
  exact sum3_rev_comm _ _ fun _ _ _ ↦ by ring

private theorem revCubic_cubicMul₁_eq_cubicMul₄ {N : ℕ} (A B C : CubicMatrix N) :
    revCubic (cubicMul₁ (revCubic C) (revCubic B) (revCubic A)) = cubicMul₄ A B C := by
  ext i j k
  simp only [revCubic, cubicMul₁_def, cubicMul₄_def]
  exact sum3_rev_comm _ _ fun _ _ _ ↦ by ring

/-- `cubicMul₃` satisfies ternary associativity of the second kind for every order `N`. -/
theorem cubicMul₃_isTernaryAssocSecondKind (N : ℕ) :
    @IsTernaryAssocSecondKind (CubicMatrix N) (TernaryMul.mk cubicMul₃) :=
  isTernaryAssocSecondKind_of_rev revCubic_cubicMul₂_eq_cubicMul₃
    (cubicMul₂_isTernaryAssocSecondKind N)

/-- `cubicMul₄` satisfies ternary associativity of the second kind for every order `N`. -/
theorem cubicMul₄_isTernaryAssocSecondKind (N : ℕ) :
    @IsTernaryAssocSecondKind (CubicMatrix N) (TernaryMul.mk cubicMul₄) :=
  isTernaryAssocSecondKind_of_rev revCubic_cubicMul₁_eq_cubicMul₄
    (cubicMul₁_isTernaryAssocSecondKind N)

/-- The ternary commutator built from `cubicMul₁` makes `CubicMatrix N` a ternary `ω`-Lie
algebra for any primitive cube root of unity `ω`. -/
theorem cubicMul₁_isTernaryOmegaLieAlgebra (N : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    @IsTernaryOmegaLieAlgebra ω (CubicMatrix N) _ _
      (TernaryBracket.mk (@ternaryBracket (CubicMatrix N) _ _ (TernaryMul.mk cubicMul₁) ω)) :=
  @ternaryBracket_isTernaryOmegaLieAlgebra (CubicMatrix N) _ _ (TernaryMul.mk cubicMul₁)
    ⟨cubicMul₁_isComplexTernaryAlgebra N, Or.inr (cubicMul₁_isTernaryAssocSecondKind N)⟩ ω hω

/-- The ternary commutator built from `cubicMul₂` makes `CubicMatrix N` a ternary `ω`-Lie
algebra for any primitive cube root of unity `ω`. -/
theorem cubicMul₂_isTernaryOmegaLieAlgebra (N : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    @IsTernaryOmegaLieAlgebra ω (CubicMatrix N) _ _
      (TernaryBracket.mk (@ternaryBracket (CubicMatrix N) _ _ (TernaryMul.mk cubicMul₂) ω)) :=
  @ternaryBracket_isTernaryOmegaLieAlgebra (CubicMatrix N) _ _ (TernaryMul.mk cubicMul₂)
    ⟨cubicMul₂_isComplexTernaryAlgebra N, Or.inr (cubicMul₂_isTernaryAssocSecondKind N)⟩ ω hω

/-- The ternary commutator built from `cubicMul₃` makes `CubicMatrix N` a ternary `ω`-Lie
algebra for any primitive cube root of unity `ω`. -/
theorem cubicMul₃_isTernaryOmegaLieAlgebra (N : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    @IsTernaryOmegaLieAlgebra ω (CubicMatrix N) _ _
      (TernaryBracket.mk (@ternaryBracket (CubicMatrix N) _ _ (TernaryMul.mk cubicMul₃) ω)) :=
  @ternaryBracket_isTernaryOmegaLieAlgebra (CubicMatrix N) _ _ (TernaryMul.mk cubicMul₃)
    ⟨cubicMul₃_isComplexTernaryAlgebra N, Or.inr (cubicMul₃_isTernaryAssocSecondKind N)⟩ ω hω

/-- The ternary commutator built from `cubicMul₄` makes `CubicMatrix N` a ternary `ω`-Lie
algebra for any primitive cube root of unity `ω`. -/
theorem cubicMul₄_isTernaryOmegaLieAlgebra (N : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    @IsTernaryOmegaLieAlgebra ω (CubicMatrix N) _ _
      (TernaryBracket.mk (@ternaryBracket (CubicMatrix N) _ _ (TernaryMul.mk cubicMul₄) ω)) :=
  @ternaryBracket_isTernaryOmegaLieAlgebra (CubicMatrix N) _ _ (TernaryMul.mk cubicMul₄)
    ⟨cubicMul₄_isComplexTernaryAlgebra N, Or.inr (cubicMul₄_isTernaryAssocSecondKind N)⟩ ω hω

/-! ### 2. Diagrammatic Index-Contraction Classification (Theorem 2) -/

/-- Left-contracted diagrammatic family of triple products of cubic matrices parametrized by
`σ : Equiv.Perm (Fin 3)` contracting `B`'s three slots with `(n, l, m)` where `A` has free index `i`
and contracted `(l, m)` and `C` has contracted `n` and free `(j, k)`
(`\label{theorem_ternary_multiplications}`, items 1–2). -/
def cubicDiagramLeft₁ (σ : Equiv.Perm (Fin 3)) {N : ℕ} (A B C : CubicMatrix N) :
    CubicMatrix N :=
  fun i j k ↦ ∑ l : Fin N, ∑ m : Fin N, ∑ n : Fin N,
    let v : Fin 3 → Fin N := ![n, l, m]
    A i l m * B (v (σ 0)) (v (σ 1)) (v (σ 2)) * C n j k

/-- Right-contracted diagrammatic family of triple products of cubic matrices parametrized by
`σ : Equiv.Perm (Fin 3)` contracting `B`'s three slots with `(n, m, l)` where `A` has free `(i, j)`
and contracted `l` and `C` has contracted `(m, n)` and free `k`
(`\label{theorem_ternary_multiplications}`, items 3–4). -/
def cubicDiagramRight₁ (σ : Equiv.Perm (Fin 3)) {N : ℕ} (A B C : CubicMatrix N) :
    CubicMatrix N :=
  fun i j k ↦ ∑ l : Fin N, ∑ m : Fin N, ∑ n : Fin N,
    let w : Fin 3 → Fin N := ![n, m, l]
    A i j l * B (w (σ 0)) (w (σ 1)) (w (σ 2)) * C m n k

/-- `cubicDiagramLeft₁` at the identity permutation `1` equals `cubicMul₁`. -/
theorem cubicDiagramLeft₁_one_eq_cubicMul₁ (N : ℕ) :
    @cubicDiagramLeft₁ (1 : Equiv.Perm (Fin 3)) N = @cubicMul₁ N := rfl

/-- `cubicDiagramLeft₁` at `Equiv.swap 1 2` equals `cubicMul₂`. -/
theorem cubicDiagramLeft₁_swap12_eq_cubicMul₂ (N : ℕ) :
    @cubicDiagramLeft₁ (Equiv.swap 1 2) N = @cubicMul₂ N := rfl

/-- `cubicDiagramRight₁` at the identity permutation `1` equals `cubicMul₃`. -/
theorem cubicDiagramRight₁_one_eq_cubicMul₃ (N : ℕ) :
    @cubicDiagramRight₁ (1 : Equiv.Perm (Fin 3)) N = @cubicMul₃ N := rfl

/-- `cubicDiagramRight₁` at `Equiv.swap 0 1` equals `cubicMul₄`. -/
theorem cubicDiagramRight₁_swap01_eq_cubicMul₄ (N : ℕ) :
    @cubicDiagramRight₁ (Equiv.swap 0 1) N = @cubicMul₄ N := rfl

private def cycleLeft3 : Equiv.Perm (Fin 3) where
  toFun
    | 0 => 2
    | 1 => 0
    | 2 => 1
  invFun
    | 0 => 1
    | 1 => 2
    | 2 => 0
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private theorem revCubic_diagramLeft_eq_diagramRight {N : ℕ} (σ : Equiv.Perm (Fin 3))
    (A B C : CubicMatrix N) :
    revCubic (cubicDiagramLeft₁ σ (revCubic C) (revCubic B) (revCubic A)) =
      cubicDiagramRight₁ (cycleLeft3 * σ * Equiv.swap 0 2) A B C := by
  ext i j k
  simp only [revCubic, cubicDiagramLeft₁, cubicDiagramRight₁]
  refine sum3_rev_comm _ _ fun l m n ↦ ?_
  have hv : ∀ r : Fin 3,
      (![n, l, m] : Fin 3 → Fin N) (σ (Equiv.swap 0 2 r)) =
        (![l, m, n] : Fin 3 → Fin N)
          ((cycleLeft3 * σ * Equiv.swap 0 2 : Equiv.Perm (Fin 3)) r) := by
    intro r
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    generalize σ (Equiv.swap 0 2 r) = s
    fin_cases s <;> rfl
  have hv0 := hv 0
  have hv1 := hv 1
  have hv2 := hv 2
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at hv0 hv2
  rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)] at hv1
  rw [hv0, hv1, hv2]
  ring

private def cubicBasis {N : ℕ} (a b c : Fin N) : CubicMatrix N :=
  fun i j k ↦ if i = a ∧ j = b ∧ k = c then 1 else 0

private theorem cubicDiagramLeft₁_basis (σ : Equiv.Perm (Fin 3)) {N : ℕ}
    (a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ i j k : Fin N) :
    cubicDiagramLeft₁ σ (cubicBasis a₀ a₁ a₂) (cubicBasis b₀ b₁ b₂) (cubicBasis c₀ c₁ c₂) i j k =
      let v : Fin 3 → Fin N := ![c₀, a₁, a₂]
      if (i = a₀ ∧ j = c₁ ∧ k = c₂) ∧
          (b₀ = v (σ 0) ∧ b₁ = v (σ 1) ∧ b₂ = v (σ 2)) then 1 else 0 := by
  simp only [cubicDiagramLeft₁, cubicBasis]
  have h1 : ∀ l m n : Fin N,
      (if i = a₀ ∧ l = a₁ ∧ m = a₂ then (1 : ℂ) else 0) *
        (if (![n, l, m] : Fin 3 → Fin N) (σ 0) = b₀ ∧
            (![n, l, m] : Fin 3 → Fin N) (σ 1) = b₁ ∧
            (![n, l, m] : Fin 3 → Fin N) (σ 2) = b₂ then 1 else 0) *
        (if n = c₀ ∧ j = c₁ ∧ k = c₂ then 1 else 0) =
      if l = a₁ then if m = a₂ then if n = c₀ then
        if (i = a₀ ∧ j = c₁ ∧ k = c₂) ∧
            (b₀ = (![c₀, a₁, a₂] : Fin 3 → Fin N) (σ 0) ∧
             b₁ = (![c₀, a₁, a₂] : Fin 3 → Fin N) (σ 1) ∧
             b₂ = (![c₀, a₁, a₂] : Fin 3 → Fin N) (σ 2)) then 1 else 0
      else 0 else 0 else 0 := by
    intro l m n
    by_cases hl : l = a₁ <;> by_cases hm : m = a₂ <;> by_cases hn : n = c₀ <;>
      by_cases hi : i = a₀ <;> by_cases hj : j = c₁ <;> by_cases hk : k = c₂ <;>
      by_cases hb : b₀ = (![c₀, a₁, a₂] : Fin 3 → Fin N) (σ 0) ∧
        b₁ = (![c₀, a₁, a₂] : Fin 3 → Fin N) (σ 1) ∧
        b₂ = (![c₀, a₁, a₂] : Fin 3 → Fin N) (σ 2) <;>
      simp [hl, hm, hn, hi, hj, hk, hb, eq_comm]
  have h2 :
      (∑ l : Fin N, ∑ m : Fin N, ∑ n : Fin N,
        (if i = a₀ ∧ l = a₁ ∧ m = a₂ then (1 : ℂ) else 0) *
          (if (![n, l, m] : Fin 3 → Fin N) (σ 0) = b₀ ∧
              (![n, l, m] : Fin 3 → Fin N) (σ 1) = b₁ ∧
              (![n, l, m] : Fin 3 → Fin N) (σ 2) = b₂ then 1 else 0) *
          (if n = c₀ ∧ j = c₁ ∧ k = c₂ then 1 else 0)) =
      ∑ l : Fin N, ∑ m : Fin N, ∑ n : Fin N,
        if l = a₁ then if m = a₂ then if n = c₀ then
          if (i = a₀ ∧ j = c₁ ∧ k = c₂) ∧
              (b₀ = (![c₀, a₁, a₂] : Fin 3 → Fin N) (σ 0) ∧
               b₁ = (![c₀, a₁, a₂] : Fin 3 → Fin N) (σ 1) ∧
               b₂ = (![c₀, a₁, a₂] : Fin 3 → Fin N) (σ 2)) then 1 else 0
        else 0 else 0 else 0 :=
    Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦
      Finset.sum_congr rfl fun n _ ↦ h1 l m n
  rw [h2]
  simp

private theorem cubicDiagramLeft₁_basis_eq (σ : Equiv.Perm (Fin 3)) {N : ℕ}
    (a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : Fin N)
    (hb : let v : Fin 3 → Fin N := ![c₀, a₁, a₂]; b₀ = v (σ 0) ∧ b₁ = v (σ 1) ∧ b₂ = v (σ 2)) :
    cubicDiagramLeft₁ σ (cubicBasis a₀ a₁ a₂) (cubicBasis b₀ b₁ b₂) (cubicBasis c₀ c₁ c₂) =
      cubicBasis a₀ c₁ c₂ := by
  ext i j k
  rw [cubicDiagramLeft₁_basis]
  dsimp only at hb ⊢
  simp only [cubicBasis, hb, and_true]

private theorem perm3_trichotomy (σ : Equiv.Perm (Fin 3)) (r : Fin 3) :
    r = σ 0 ∨ r = σ 1 ∨ r = σ 2 := by
  obtain ⟨x, rfl⟩ := σ.surjective r
  fin_cases x <;> simp

/-- **Theorem 2, Part 1** (`\label{theorem_ternary_multiplications}`, line 593): for every order
`N ≥ 2` and every permutation `σ : Equiv.Perm (Fin 3)`, `cubicDiagramLeft₁ σ` fails ternary
associativity of the first kind. -/
theorem cubicDiagramLeft₁_not_isTernaryAssocFirstKind {N : ℕ} (hN : 2 ≤ N)
    (σ : Equiv.Perm (Fin 3)) :
    ¬ @IsTernaryAssocFirstKind (CubicMatrix N) (TernaryMul.mk (cubicDiagramLeft₁ σ)) := by
  intro hassoc
  let e0 : Fin N := ⟨0, by omega⟩
  let e1 : Fin N := ⟨1, by omega⟩
  have he : e0 ≠ e1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [e0, e1] at hv
  let c₁ : Fin N := if σ 1 = 0 then e0 else e1
  let c₂ : Fin N := if σ 1 = 0 then e1 else e0
  let v : Fin 3 → Fin N := ![e0, c₁, c₂]
  let A := cubicBasis e0 e0 e0
  let B := cubicBasis e0 e0 e0
  let C := cubicBasis e0 c₁ c₂
  let D := cubicBasis (v (σ 0)) (v (σ 1)) (v (σ 2))
  let F := cubicBasis e0 e0 e0
  have hABC : cubicDiagramLeft₁ σ A B C = cubicBasis e0 c₁ c₂ := by
    refine cubicDiagramLeft₁_basis_eq σ e0 e0 e0 e0 e0 e0 e0 c₁ c₂ ⟨?_, ?_, ?_⟩ <;>
      · generalize σ _ = r; fin_cases r <;> rfl
  have hL : (cubicDiagramLeft₁ σ (cubicDiagramLeft₁ σ A B C) D F) e0 e0 e0 = 1 := by
    rw [hABC, cubicDiagramLeft₁_basis_eq σ e0 c₁ c₂ (v (σ 0)) (v (σ 1)) (v (σ 2)) e0 e0 e0
      ⟨rfl, rfl, rfl⟩]
    simp [cubicBasis]
  have hM : (cubicDiagramLeft₁ σ A (cubicDiagramLeft₁ σ B C D) F) e0 e0 e0 = 0 := by
    have hnot2 : ¬ (e0 = (![v (σ 0), e0, e0] : Fin 3 → Fin N) (σ 0) ∧
          c₁ = (![v (σ 0), e0, e0] : Fin 3 → Fin N) (σ 1) ∧
          c₂ = (![v (σ 0), e0, e0] : Fin 3 → Fin N) (σ 2)) := by
      rintro ⟨_, h1, h2⟩
      have perm_val : ∀ r : Fin 3, σ r = 0 ∨ σ r = 1 ∨ σ r = 2 := by
        intro r; generalize σ r = x; fin_cases x <;> simp
      by_cases hs1 : σ 1 = 0
      · have hc1 : c₁ = e0 := by simp [c₁, hs1]
        have hc2 : c₂ = e1 := by simp [c₂, hs1]
        rw [hs1, hc1] at h1
        have hv0 : v (σ 0) = e0 := h1.symm
        have hne01 : σ 0 ≠ 0 := fun h ↦ absurd (σ.injective (h.trans hs1.symm)) (by decide)
        have hne21 : σ 2 ≠ 0 := fun h ↦ absurd (σ.injective (h.trans hs1.symm)) (by decide)
        have hne02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
        rcases perm_val 0 with h0 | h0 | h0
        · exact absurd h0 hne01
        · have hs2 : σ 2 = 2 := by
            rcases perm_val 2 with h2' | h2' | h2'
            · exact absurd h2' hne21
            · exact absurd (h0.trans h2'.symm) hne02
            · exact h2'
          rw [hs2, hc2] at h2
          exact he.symm h2
        · rw [h0] at hv0
          simp [v, hc2] at hv0
          exact he hv0.symm
      · have hc1 : c₁ = e1 := by simp [c₁, hs1]
        rw [hc1] at h1
        rcases perm_val 1 with h1' | h1' | h1'
        · exact absurd h1' hs1
        · rw [h1'] at h1; exact he.symm h1
        · rw [h1'] at h1; exact he.symm h1
    have hBCD_zero : cubicDiagramLeft₁ σ B C D = 0 := by
      ext i j k
      rw [cubicDiagramLeft₁_basis]
      dsimp only
      simp [hnot2]
    rw [hBCD_zero]
    simp [cubicDiagramLeft₁]
  have heq := congrFun (congrFun (congrFun (hassoc.assoc_first A B C D F).1 e0) e0) e0
  change (cubicDiagramLeft₁ σ (cubicDiagramLeft₁ σ A B C) D F) e0 e0 e0 =
    (cubicDiagramLeft₁ σ A (cubicDiagramLeft₁ σ B C D) F) e0 e0 e0 at heq
  rw [hL, hM] at heq
  norm_num at heq

/-- **Theorem 2, Part 1** (`\label{theorem_ternary_multiplications}`, line 593): for every order
`N ≥ 2` and every permutation `σ : Equiv.Perm (Fin 3)`, `cubicDiagramRight₁ σ` fails ternary
associativity of the first kind. -/
theorem cubicDiagramRight₁_not_isTernaryAssocFirstKind {N : ℕ} (hN : 2 ≤ N)
    (σ : Equiv.Perm (Fin 3)) :
    ¬ @IsTernaryAssocFirstKind (CubicMatrix N) (TernaryMul.mk (cubicDiagramRight₁ σ)) := by
  intro hassoc
  let σ' := cycleLeft3⁻¹ * σ * (Equiv.swap 0 2)⁻¹
  have hconj : ∀ A B C : CubicMatrix N,
      revCubic (cubicDiagramRight₁ σ (revCubic C) (revCubic B) (revCubic A)) =
        cubicDiagramLeft₁ σ' A B C := by
    intro A B C
    have h1 := revCubic_diagramLeft_eq_diagramRight σ' (revCubic C) (revCubic B) (revCubic A)
    have hperm : cycleLeft3 * σ' * Equiv.swap 0 2 = σ := by
      dsimp only [σ']
      group
    rw [hperm, revCubic_involutive, revCubic_involutive, revCubic_involutive] at h1
    rw [← h1, revCubic_involutive]
  exact cubicDiagramLeft₁_not_isTernaryAssocFirstKind hN σ'
    (isTernaryAssocFirstKind_of_rev hconj hassoc)

/-- **Theorem 2, Part 2** (`\label{theorem_ternary_multiplications}`, items 1–2): for `N ≥ 2`,
`cubicDiagramLeft₁ σ` satisfies ternary associativity of the second kind if and only if
`σ = 1` (`cubicMul₁`) or `σ = Equiv.swap 1 2` (`cubicMul₂`). -/
theorem cubicDiagramLeft₁_isTernaryAssocSecondKind_iff {N : ℕ} (hN : 2 ≤ N)
    (σ : Equiv.Perm (Fin 3)) :
    @IsTernaryAssocSecondKind (CubicMatrix N) (TernaryMul.mk (cubicDiagramLeft₁ σ)) ↔
      σ = 1 ∨ σ = Equiv.swap 1 2 := by
  constructor
  · intro hassoc
    have perm_val : ∀ r : Fin 3, σ r = 0 ∨ σ r = 1 ∨ σ r = 2 := by
      intro r; generalize σ r = x; fin_cases x <;> simp
    by_cases h0 : σ 0 = 0
    · have hne10 : σ 1 ≠ 0 := h0 ▸ σ.injective.ne (by decide)
      have hne20 : σ 2 ≠ 0 := h0 ▸ σ.injective.ne (by decide)
      have hne12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
      have h1 : σ 1 = 1 ∨ σ 1 = 2 := by
        rcases perm_val 1 with h | h | h
        · exact absurd h hne10
        · exact Or.inl h
        · exact Or.inr h
      rcases h1 with h11 | h12
      · have h22 : σ 2 = 2 := by
          rcases perm_val 2 with h | h | h
          · exact absurd h hne20
          · exact absurd (h.trans h11.symm) hne12.symm
          · exact h
        left
        refine Equiv.ext fun x ↦ ?_
        fin_cases x <;> simp [h0, h11, h22]
      · have h21 : σ 2 = 1 := by
          rcases perm_val 2 with h | h | h
          · exact absurd h hne20
          · exact h
          · exact absurd (h.trans h12.symm) hne12.symm
        right
        refine Equiv.ext fun x ↦ ?_
        fin_cases x
        · exact h0
        · exact h12
        · exact h21
    · exfalso
      let e0 : Fin N := ⟨0, by omega⟩
      let e1 : Fin N := ⟨1, by omega⟩
      have he : e0 ≠ e1 := by
        intro h
        have hv := congrArg Fin.val h
        simp [e0, e1] at hv
      let a₁ : Fin N := if σ 0 = 1 then e1 else e0
      let a₂ : Fin N := if σ 0 = 2 then e1 else e0
      let v : Fin 3 → Fin N := ![e0, a₁, a₂]
      have hne10 : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
      have hne20 : σ 2 ≠ σ 0 := σ.injective.ne (by decide)
      have h0_cases : σ 0 = 1 ∨ σ 0 = 2 := by
        rcases perm_val 0 with h | h | h
        · exact absurd h h0
        · exact Or.inl h
        · exact Or.inr h
      have hv0 : v (σ 0) = e1 := by
        rcases h0_cases with h01 | h02
        · simp [v, a₁, h01]
        · simp [v, a₂, h02]
      have hv_ne : ∀ r : Fin 3, r ≠ 0 → v (σ r) = e0 := by
        intro r hr
        have hne : σ r ≠ σ 0 := σ.injective.ne hr
        rcases perm_val r with h | h | h
        · rw [h]; rfl
        · rcases h0_cases with h01 | h02
          · exact absurd (h.trans h01.symm) hne
          · have ha1 : a₁ = e0 := by simp [a₁, h02]
            rw [h]; simp [v, ha1]
        · rcases h0_cases with h01 | h02
          · have ha2 : a₂ = e0 := by simp [a₂, h01]
            rw [h]; simp [v, ha2]
          · exact absurd (h.trans h02.symm) hne
      have hv1 : v (σ 1) = e0 := hv_ne 1 (by decide)
      have hv2 : v (σ 2) = e0 := hv_ne 2 (by decide)
      let A := cubicBasis e0 a₁ a₂
      let B := cubicBasis e1 e0 e0
      let C := cubicBasis e0 e0 e0
      let D := cubicBasis e0 e0 e0
      let F := cubicBasis e0 e0 e0
      have hABC : cubicDiagramLeft₁ σ A B C = cubicBasis e0 e0 e0 :=
        cubicDiagramLeft₁_basis_eq σ e0 a₁ a₂ e1 e0 e0 e0 e0 e0 ⟨hv0.symm, hv1.symm, hv2.symm⟩
      have h000 : ∀ r : Fin 3, e0 = (![e0, e0, e0] : Fin 3 → Fin N) (σ r) := by
        intro r; generalize σ r = x; fin_cases x <;> rfl
      have hL : (cubicDiagramLeft₁ σ (cubicDiagramLeft₁ σ A B C) D F) e0 e0 e0 = 1 := by
        rw [hABC, cubicDiagramLeft₁_basis_eq σ e0 e0 e0 e0 e0 e0 e0 e0 e0
          ⟨h000 0, h000 1, h000 2⟩]
        simp [cubicBasis]
      have hDCB : cubicDiagramLeft₁ σ D C B = 0 := by
        ext i j k
        rw [cubicDiagramLeft₁_basis]
        dsimp only
        have hnot : ¬ (e0 = (![e1, e0, e0] : Fin 3 → Fin N) (σ 0) ∧
            e0 = (![e1, e0, e0] : Fin 3 → Fin N) (σ 1) ∧
            e0 = (![e1, e0, e0] : Fin 3 → Fin N) (σ 2)) := by
          intro h2
          rcases h2 with ⟨c0, c1, c2⟩
          rcases perm3_trichotomy σ 0 with h0' | h1' | h2'
          · rw [← h0'] at c0; exact he c0
          · rw [← h1'] at c1; exact he c1
          · rw [← h2'] at c2; exact he c2
        simp [hnot]
      have hM : (cubicDiagramLeft₁ σ A (cubicDiagramLeft₁ σ D C B) F) e0 e0 e0 = 0 := by
        rw [hDCB]
        simp [cubicDiagramLeft₁]
      have heq := congrFun (congrFun (congrFun (hassoc.assoc_second A B C D F).1 e0) e0) e0
      change (cubicDiagramLeft₁ σ (cubicDiagramLeft₁ σ A B C) D F) e0 e0 e0 =
        (cubicDiagramLeft₁ σ A (cubicDiagramLeft₁ σ D C B) F) e0 e0 e0 at heq
      rw [hL, hM] at heq
      norm_num at heq
  · rintro (rfl | rfl)
    · exact cubicMul₁_isTernaryAssocSecondKind N
    · exact cubicMul₂_isTernaryAssocSecondKind N

/-- **Theorem 2, Part 2** (`\label{theorem_ternary_multiplications}`, items 3–4): for `N ≥ 2`,
`cubicDiagramRight₁ σ` satisfies ternary associativity of the second kind if and only if
`σ = 1` (`cubicMul₃`) or `σ = Equiv.swap 0 1` (`cubicMul₄`). -/
theorem cubicDiagramRight₁_isTernaryAssocSecondKind_iff {N : ℕ} (hN : 2 ≤ N)
    (σ : Equiv.Perm (Fin 3)) :
    @IsTernaryAssocSecondKind (CubicMatrix N) (TernaryMul.mk (cubicDiagramRight₁ σ)) ↔
      σ = 1 ∨ σ = Equiv.swap 0 1 := by
  let σ' := cycleLeft3⁻¹ * σ * (Equiv.swap 0 2)⁻¹
  have hconj1 : ∀ A B C : CubicMatrix N,
      revCubic (cubicDiagramRight₁ σ (revCubic C) (revCubic B) (revCubic A)) =
        cubicDiagramLeft₁ σ' A B C := by
    intro A B C
    have h1 := revCubic_diagramLeft_eq_diagramRight σ' (revCubic C) (revCubic B) (revCubic A)
    have hperm : cycleLeft3 * σ' * Equiv.swap 0 2 = σ := by
      dsimp only [σ']
      group
    rw [hperm, revCubic_involutive, revCubic_involutive, revCubic_involutive] at h1
    rw [← h1, revCubic_involutive]
  constructor
  · intro hassoc
    have hleft := (cubicDiagramLeft₁_isTernaryAssocSecondKind_iff hN σ').mp
      (isTernaryAssocSecondKind_of_rev hconj1 hassoc)
    have hperm : σ = cycleLeft3 * σ' * Equiv.swap 0 2 := by dsimp only [σ']; group
    rcases hleft with h1 | h2
    · right
      rw [hperm, h1]
      refine Equiv.ext fun x ↦ ?_
      fin_cases x <;> rfl
    · left
      rw [hperm, h2]
      refine Equiv.ext fun x ↦ ?_
      fin_cases x <;> rfl
  · rintro (rfl | rfl)
    · exact cubicMul₃_isTernaryAssocSecondKind N
    · exact cubicMul₄_isTernaryAssocSecondKind N

/-! ### 3. Traceless Second-Order ($N = 2$) Cubic Matrices and Realization of $\mathcal{L}_2$ -/

/-- A $2 \times 2 \times 2$ cubic matrix `A` is *traceless* (`\label{traceless}`, line 651) if the
trace with respect to every pair of indices vanishes: `A 0 0 k + A 1 1 k = 0`,
`A 0 k 0 + A 1 k 1 = 0`, and `A k 0 0 + A k 1 1 = 0` for all `k : Fin 2`. -/
def IsTracelessCubic2 (A : CubicMatrix 2) : Prop :=
  (∀ k : Fin 2, A 0 0 k + A 1 1 k = 0) ∧
    (∀ k : Fin 2, A 0 k 0 + A 1 k 1 = 0) ∧
    (∀ k : Fin 2, A k 0 0 + A k 1 1 = 0)

theorem isTracelessCubic2_def (A : CubicMatrix 2) :
    IsTracelessCubic2 A =
      ((∀ k : Fin 2, A 0 0 k + A 1 1 k = 0) ∧
        (∀ k : Fin 2, A 0 k 0 + A 1 k 1 = 0) ∧
        (∀ k : Fin 2, A k 0 0 + A k 1 1 = 0)) := rfl

/-- Two-parameter characterization of traceless $2 \times 2 \times 2$ cubic matrices
(`main.tex`, line 656): all six off-diagonal entries are uniquely determined by `A 0 0 0` and
`A 1 1 1`. -/
theorem isTracelessCubic2_iff_params (A : CubicMatrix 2) :
    IsTracelessCubic2 A ↔
      A 1 1 0 = -A 0 0 0 ∧ A 1 0 1 = -A 0 0 0 ∧ A 0 1 1 = -A 0 0 0 ∧
        A 0 0 1 = -A 1 1 1 ∧ A 0 1 0 = -A 1 1 1 ∧ A 1 0 0 = -A 1 1 1 := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination h1 0
    · linear_combination h2 0
    · linear_combination h3 0
    · linear_combination h1 1
    · linear_combination h2 1
    · linear_combination h3 1
  · rintro ⟨e1, e2, e3, e4, e5, e6⟩
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩ <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, e1, e2, e3, e4, e5, e6] <;> ring

/-- Submodule of traceless $2 \times 2 \times 2$ complex cubic matrices. -/
def tracelessCubic2Submodule : Submodule ℂ (CubicMatrix 2) where
  carrier := {A | IsTracelessCubic2 A}
  add_mem' {A B} hA hB := by
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩ <;> simp only [Pi.add_apply]
    · linear_combination hA.1 k + hB.1 k
    · linear_combination hA.2.1 k + hB.2.1 k
    · linear_combination hA.2.2 k + hB.2.2 k
  zero_mem' := ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩
  smul_mem' c {A} hA := by
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul]
    · linear_combination c * hA.1 k
    · linear_combination c * hA.2.1 k
    · linear_combination c * hA.2.2 k

@[simp]
theorem mem_tracelessCubic2Submodule_iff {A : CubicMatrix 2} :
    A ∈ tracelessCubic2Submodule ↔ IsTracelessCubic2 A :=
  Iff.rfl

/-- Ternary commutator on $2 \times 2 \times 2$ cubic matrices induced by `cubicMul₃`
(`main.tex`, lines 742–747). -/
def cubicBracket₃ (ω : ℂ) (A B C : CubicMatrix 2) : CubicMatrix 2 :=
  @ternaryBracket (CubicMatrix 2) _ _ (TernaryMul.mk cubicMul₃) ω A B C

theorem cubicBracket₃_def (ω : ℂ) (A B C : CubicMatrix 2) :
    cubicBracket₃ ω A B C =
      @ternaryBracket (CubicMatrix 2) _ _ (TernaryMul.mk cubicMul₃) ω A B C := rfl

/-- First cube-vertex generator `E₁` of traceless $2 \times 2 \times 2$ cubic matrices
(`main.tex`, line 697), with `(E₁)_{0,0,0} = 1`, `(E₁)_{1,1,1} = 0`, and `-1` on the remaining
three even-parity vertices. -/
def cubicE₁ : CubicMatrix 2 :=
  fun i j k ↦
    if i = 0 ∧ j = 0 ∧ k = 0 then 1
    else if (i = 1 ∧ j = 1 ∧ k = 0) ∨ (i = 1 ∧ j = 0 ∧ k = 1) ∨ (i = 0 ∧ j = 1 ∧ k = 1) then -1
    else 0

/-- Second cube-vertex generator `E₂` of traceless $2 \times 2 \times 2$ cubic matrices
(`main.tex`, line 721), with `(E₂)_{1,1,1} = 1`, `(E₂)_{0,0,0} = 0`, and `-1` on the remaining
three odd-parity vertices. -/
def cubicE₂ : CubicMatrix 2 :=
  fun i j k ↦
    if i = 1 ∧ j = 1 ∧ k = 1 then 1
    else if (i = 0 ∧ j = 0 ∧ k = 1) ∨ (i = 0 ∧ j = 1 ∧ k = 0) ∨ (i = 1 ∧ j = 0 ∧ k = 0) then -1
    else 0

/-- Normalized generator `F₁ = -(i / (2√2)) • E₁` (`main.tex`, line 688). -/
noncomputable def cubicF₁ : CubicMatrix 2 :=
  (-(Complex.I / (2 * Real.sqrt 2))) • cubicE₁

/-- Normalized generator `F₂ = -(i / (2√2)) • E₂` (`main.tex`, line 688). -/
noncomputable def cubicF₂ : CubicMatrix 2 :=
  (-(Complex.I / (2 * Real.sqrt 2))) • cubicE₂

theorem cubicE₁_mem_tracelessCubic2 : cubicE₁ ∈ tracelessCubic2Submodule := by
  rw [mem_tracelessCubic2Submodule_iff, isTracelessCubic2_iff_params]
  simp [cubicE₁]

theorem cubicE₂_mem_tracelessCubic2 : cubicE₂ ∈ tracelessCubic2Submodule := by
  rw [mem_tracelessCubic2Submodule_iff, isTracelessCubic2_iff_params]
  simp [cubicE₂]

theorem cubicF₁_mem_tracelessCubic2 : cubicF₁ ∈ tracelessCubic2Submodule :=
  tracelessCubic2Submodule.smul_mem _ cubicE₁_mem_tracelessCubic2

theorem cubicF₂_mem_tracelessCubic2 : cubicF₂ ∈ tracelessCubic2Submodule :=
  tracelessCubic2Submodule.smul_mem _ cubicE₂_mem_tracelessCubic2

private theorem tracelessCubic2_decomp {A : CubicMatrix 2} (hA : A ∈ tracelessCubic2Submodule) :
    A = A 0 0 0 • cubicE₁ + A 1 1 1 • cubicE₂ := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := (isTracelessCubic2_iff_params A).mp hA
  ext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [cubicE₁, cubicE₂, e1, e2, e3, e4, e5, e6]

/-- Normalization scalar `-(i / (2√2))` for the generators `F₁, F₂` (`main.tex`, line 688). -/
noncomputable def normFactor2 : ℂ :=
  -(Complex.I / (2 * Real.sqrt 2))

/-- Multiplicative inverse `2√2 i` of `normFactor2`. -/
noncomputable def invNormFactor2 : ℂ :=
  2 * Real.sqrt 2 * Complex.I

private theorem normFactor2_mul_inv : normFactor2 * invNormFactor2 = 1 := by
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  dsimp only [normFactor2, invNormFactor2]
  field_simp
  linear_combination -hI2

private theorem inv_mul_normFactor2 : invNormFactor2 * normFactor2 = 1 := by
  rw [mul_comm, normFactor2_mul_inv]

/-- Linear combination `x 0 • F₁ + x 1 • F₂` in `CubicMatrix 2`. -/
noncomputable def tracelessCubic2Param (x : Fin 2 → ℂ) : CubicMatrix 2 :=
  x 0 • cubicF₁ + x 1 • cubicF₂

theorem tracelessCubic2Param_mem (x : Fin 2 → ℂ) :
    tracelessCubic2Param x ∈ tracelessCubic2Submodule :=
  tracelessCubic2Submodule.add_mem
    (tracelessCubic2Submodule.smul_mem (x 0) cubicF₁_mem_tracelessCubic2)
    (tracelessCubic2Submodule.smul_mem (x 1) cubicF₂_mem_tracelessCubic2)

/-- `ℂ`-linear map `(Fin 2 → ℂ) →ₗ[ℂ] tracelessCubic2Submodule` sending `![a, b]` to
`a • F₁ + b • F₂`. -/
noncomputable def tracelessCubic2ToLin : (Fin 2 → ℂ) →ₗ[ℂ] tracelessCubic2Submodule where
  toFun x := ⟨tracelessCubic2Param x, tracelessCubic2Param_mem x⟩
  map_add' x y := by
    ext1
    simp only [tracelessCubic2Param, Submodule.coe_add, Pi.add_apply]
    module
  map_smul' r x := by
    ext1
    simp only [tracelessCubic2Param, RingHom.id_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    module

/-- Coordinate inverse `tracelessCubic2Submodule →ₗ[ℂ] (Fin 2 → ℂ)` with respect to `(F₁, F₂)`. -/
noncomputable def tracelessCubic2InvLin : tracelessCubic2Submodule →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun A := ![invNormFactor2 * A.1 0 0 0, invNormFactor2 * A.1 1 1 1]
  map_add' A B := by
    ext idx
    fin_cases idx <;> simp <;> ring
  map_smul' r A := by
    ext idx
    fin_cases idx <;> simp <;> ring

/-- Explicit `ℂ`-linear isomorphism `(Fin 2 → ℂ) ≃ₗ[ℂ] tracelessCubic2Submodule` sending the
standard basis vectors to `⟨cubicF₁, ...⟩` and `⟨cubicF₂, ...⟩`. -/
noncomputable def tracelessCubic2Equiv : (Fin 2 → ℂ) ≃ₗ[ℂ] tracelessCubic2Submodule :=
  LinearEquiv.ofLinearMap tracelessCubic2ToLin tracelessCubic2InvLin
    (LinearMap.ext fun A ↦ by
      ext1
      dsimp only [LinearMap.comp_apply, LinearMap.id_apply, tracelessCubic2InvLin,
        tracelessCubic2ToLin, LinearMap.coe_mk, AddHom.coe_mk, tracelessCubic2Param,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      change (invNormFactor2 * A.1 0 0 0) • (normFactor2 • cubicE₁) +
        (invNormFactor2 * A.1 1 1 1) • (normFactor2 • cubicE₂) = A.1
      rw [smul_smul, smul_smul,
        show invNormFactor2 * A.1 0 0 0 * normFactor2 = A.1 0 0 0 by
          calc
            invNormFactor2 * A.1 0 0 0 * normFactor2 = (invNormFactor2 * normFactor2) * A.1 0 0 0 :=
              by ring
            _ = A.1 0 0 0 := by rw [inv_mul_normFactor2, one_mul],
        show invNormFactor2 * A.1 1 1 1 * normFactor2 = A.1 1 1 1 by
          calc
            invNormFactor2 * A.1 1 1 1 * normFactor2 = (invNormFactor2 * normFactor2) * A.1 1 1 1 :=
              by ring
            _ = A.1 1 1 1 := by rw [inv_mul_normFactor2, one_mul]]
      exact (tracelessCubic2_decomp A.2).symm)
    (LinearMap.ext fun x ↦ by
      ext idx
      fin_cases idx
      · suffices h0 : -(invNormFactor2 * (x 0 * (I / (2 * ↑√2)))) = x 0 by
          simpa [tracelessCubic2InvLin, tracelessCubic2ToLin, tracelessCubic2Param,
            cubicF₁, cubicF₂, cubicE₁, cubicE₂] using h0
        calc
          -(invNormFactor2 * (x 0 * (I / (2 * ↑√2))))
              = (invNormFactor2 * normFactor2) * x 0 := by dsimp only [normFactor2]; ring
          _ = 1 * x 0 := by rw [inv_mul_normFactor2]
          _ = x 0 := one_mul _
      · suffices h1 : -(invNormFactor2 * (x 1 * (I / (2 * ↑√2)))) = x 1 by
          simpa [tracelessCubic2InvLin, tracelessCubic2ToLin, tracelessCubic2Param,
            cubicF₁, cubicF₂, cubicE₁, cubicE₂] using h1
        calc
          -(invNormFactor2 * (x 1 * (I / (2 * ↑√2))))
              = (invNormFactor2 * normFactor2) * x 1 := by dsimp only [normFactor2]; ring
          _ = 1 * x 1 := by rw [inv_mul_normFactor2]
          _ = x 1 := one_mul _)

/-- The subspace of traceless $2 \times 2 \times 2$ cubic matrices has complex dimension 2
(`main.tex`, line 654). -/
theorem finrank_tracelessCubic2Submodule :
    Module.finrank ℂ tracelessCubic2Submodule = 2 := by
  rw [← tracelessCubic2Equiv.finrank_eq]
  exact Module.finrank_eq_of_rank_eq (rank_fun' (R := ℂ) (η := Fin 2))

private theorem cubicMul₃_E1_E1_E1 :
    cubicMul₃ cubicE₁ cubicE₁ cubicE₁ = (2 : ℂ) • cubicE₁ := by
  ext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [cubicMul₃, Fin.sum_univ_two, cubicE₁] <;> norm_num

private theorem cubicMul₃_E2_E2_E2 :
    cubicMul₃ cubicE₂ cubicE₂ cubicE₂ = (2 : ℂ) • cubicE₂ := by
  ext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [cubicMul₃, Fin.sum_univ_two, cubicE₂] <;> norm_num

private theorem cubicMul₃_E1_E2_E1 :
    cubicMul₃ cubicE₁ cubicE₂ cubicE₁ = (-2 : ℂ) • cubicE₂ := by
  ext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [cubicMul₃, Fin.sum_univ_two, cubicE₁, cubicE₂] <;> norm_num

private theorem cubicMul₃_E2_E1_E1 :
    cubicMul₃ cubicE₂ cubicE₁ cubicE₁ = (2 : ℂ) • cubicE₂ := by
  ext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [cubicMul₃, Fin.sum_univ_two, cubicE₁, cubicE₂] <;> norm_num

private theorem cubicMul₃_E1_E1_E2 :
    cubicMul₃ cubicE₁ cubicE₁ cubicE₂ = (2 : ℂ) • cubicE₂ := by
  ext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [cubicMul₃, Fin.sum_univ_two, cubicE₁, cubicE₂] <;> norm_num

private theorem cubicMul₃_E2_E1_E2 :
    cubicMul₃ cubicE₂ cubicE₁ cubicE₂ = (-2 : ℂ) • cubicE₁ := by
  ext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [cubicMul₃, Fin.sum_univ_two, cubicE₁, cubicE₂] <;> norm_num

private theorem cubicMul₃_E1_E2_E2 :
    cubicMul₃ cubicE₁ cubicE₂ cubicE₂ = (2 : ℂ) • cubicE₁ := by
  ext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [cubicMul₃, Fin.sum_univ_two, cubicE₁, cubicE₂] <;> norm_num

private theorem cubicMul₃_E2_E2_E1 :
    cubicMul₃ cubicE₂ cubicE₂ cubicE₁ = (2 : ℂ) • cubicE₁ := by
  ext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [cubicMul₃, Fin.sum_univ_two, cubicE₁, cubicE₂] <;> norm_num

/-- `[E₁, E₂, E₁] = -8 • E₂` under `cubicBracket₃ ω`. -/
theorem cubicBracket₃_E1_E2_E1 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    cubicBracket₃ ω cubicE₁ cubicE₂ cubicE₁ = (-8 : ℂ) • cubicE₂ := by
  let _ : TernaryMul (CubicMatrix 2) := TernaryMul.mk cubicMul₃
  rw [cubicBracket₃_def, ternaryBracket_def]
  change cubicMul₃ cubicE₁ cubicE₂ cubicE₁ + ω • cubicMul₃ cubicE₂ cubicE₁ cubicE₁ +
      starRingEnd ℂ ω • cubicMul₃ cubicE₁ cubicE₁ cubicE₂ +
      cubicMul₃ cubicE₁ cubicE₂ cubicE₁ +
      starRingEnd ℂ ω • cubicMul₃ cubicE₂ cubicE₁ cubicE₁ +
      ω • cubicMul₃ cubicE₁ cubicE₁ cubicE₂ = (-8 : ℂ) • cubicE₂
  rw [cubicMul₃_E1_E2_E1, cubicMul₃_E2_E1_E1, cubicMul₃_E1_E1_E2, smul_smul, smul_smul]
  have h1w : 1 + ω + starRingEnd ℂ ω = 0 := cubeRoot_one_add_add_conj hω
  have hcoeff :
      (-2 : ℂ) + ω * 2 + starRingEnd ℂ ω * 2 + (-2) + starRingEnd ℂ ω * 2 + ω * 2 = -8 := by
    linear_combination 4 * h1w
  rw [← add_smul, ← add_smul, ← add_smul, ← add_smul, ← add_smul, hcoeff]

/-- `[E₂, E₁, E₂] = -8 • E₁` under `cubicBracket₃ ω`. -/
theorem cubicBracket₃_E2_E1_E2 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    cubicBracket₃ ω cubicE₂ cubicE₁ cubicE₂ = (-8 : ℂ) • cubicE₁ := by
  let _ : TernaryMul (CubicMatrix 2) := TernaryMul.mk cubicMul₃
  rw [cubicBracket₃_def, ternaryBracket_def]
  change cubicMul₃ cubicE₂ cubicE₁ cubicE₂ + ω • cubicMul₃ cubicE₁ cubicE₂ cubicE₂ +
      starRingEnd ℂ ω • cubicMul₃ cubicE₂ cubicE₂ cubicE₁ +
      cubicMul₃ cubicE₂ cubicE₁ cubicE₂ +
      starRingEnd ℂ ω • cubicMul₃ cubicE₁ cubicE₂ cubicE₂ +
      ω • cubicMul₃ cubicE₂ cubicE₂ cubicE₁ = (-8 : ℂ) • cubicE₁
  rw [cubicMul₃_E2_E1_E2, cubicMul₃_E1_E2_E2, cubicMul₃_E2_E2_E1, smul_smul, smul_smul]
  have h1w : 1 + ω + starRingEnd ℂ ω = 0 := cubeRoot_one_add_add_conj hω
  have hcoeff :
      (-2 : ℂ) + ω * 2 + starRingEnd ℂ ω * 2 + (-2) + starRingEnd ℂ ω * 2 + ω * 2 = -8 := by
    linear_combination 4 * h1w
  rw [← add_smul, ← add_smul, ← add_smul, ← add_smul, ← add_smul, hcoeff]

private theorem normFactor2_cube_mul_neg_eight :
    normFactor2 ^ 3 * (-8 : ℂ) = normFactor2 := by
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  dsimp only [normFactor2]
  field_simp
  rw [hI2, hsq2]
  ring

/-- Commutation relation `[F₁, F₂, F₁] = F₂` (`main.tex`, line 750). -/
theorem cubicBracket₃_F1_F2_F1 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    cubicBracket₃ ω cubicF₁ cubicF₂ cubicF₁ = cubicF₂ := by
  let _ : TernaryMul (CubicMatrix 2) := TernaryMul.mk cubicMul₃
  have _ : IsComplexTernaryAlgebra (CubicMatrix 2) := cubicMul₃_isComplexTernaryAlgebra 2
  change ternaryBracket ω (normFactor2 • cubicE₁) (normFactor2 • cubicE₂)
    (normFactor2 • cubicE₁) = normFactor2 • cubicE₂
  rw [ternaryBracket_smul_left, ternaryBracket_smul_mid, ternaryBracket_smul_right,
    smul_smul, smul_smul, ← cubicBracket₃_def, cubicBracket₃_E1_E2_E1 hω, smul_smul,
    show normFactor2 * normFactor2 * normFactor2 * -8 = normFactor2 ^ 3 * (-8 : ℂ) by ring,
    normFactor2_cube_mul_neg_eight]

/-- Commutation relation `[F₂, F₁, F₂] = F₁` (`main.tex`, line 750). -/
theorem cubicBracket₃_F2_F1_F2 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    cubicBracket₃ ω cubicF₂ cubicF₁ cubicF₂ = cubicF₁ := by
  let _ : TernaryMul (CubicMatrix 2) := TernaryMul.mk cubicMul₃
  have _ : IsComplexTernaryAlgebra (CubicMatrix 2) := cubicMul₃_isComplexTernaryAlgebra 2
  change ternaryBracket ω (normFactor2 • cubicE₂) (normFactor2 • cubicE₁)
    (normFactor2 • cubicE₂) = normFactor2 • cubicE₁
  rw [ternaryBracket_smul_left, ternaryBracket_smul_mid, ternaryBracket_smul_right,
    smul_smul, smul_smul, ← cubicBracket₃_def, cubicBracket₃_E2_E1_E2 hω, smul_smul,
    show normFactor2 * normFactor2 * normFactor2 * -8 = normFactor2 ^ 3 * (-8 : ℂ) by ring,
    normFactor2_cube_mul_neg_eight]

/-- Traceless $2 \times 2 \times 2$ cubic matrices are closed under `cubicBracket₃ ω`
(`main.tex`, line 654). -/
theorem cubicBracket₃_mem_tracelessCubic2 (ω : ℂ) {A B C : CubicMatrix 2}
    (hA : A ∈ tracelessCubic2Submodule) (hB : B ∈ tracelessCubic2Submodule)
    (hC : C ∈ tracelessCubic2Submodule) :
    cubicBracket₃ ω A B C ∈ tracelessCubic2Submodule := by
  let _ : TernaryMul (CubicMatrix 2) := TernaryMul.mk cubicMul₃
  have _ : IsComplexTernaryAlgebra (CubicMatrix 2) := cubicMul₃_isComplexTernaryAlgebra 2
  have h111 : cubicBracket₃ ω cubicE₁ cubicE₁ cubicE₁ ∈ tracelessCubic2Submodule := by
    rw [cubicBracket₃_def, ternaryBracket_def]
    change cubicMul₃ cubicE₁ cubicE₁ cubicE₁ + ω • cubicMul₃ cubicE₁ cubicE₁ cubicE₁ +
        starRingEnd ℂ ω • cubicMul₃ cubicE₁ cubicE₁ cubicE₁ +
        cubicMul₃ cubicE₁ cubicE₁ cubicE₁ +
        starRingEnd ℂ ω • cubicMul₃ cubicE₁ cubicE₁ cubicE₁ +
        ω • cubicMul₃ cubicE₁ cubicE₁ cubicE₁ ∈ tracelessCubic2Submodule
    rw [cubicMul₃_E1_E1_E1, smul_smul, smul_smul,
      ← add_smul, ← add_smul, ← add_smul, ← add_smul, ← add_smul]
    exact tracelessCubic2Submodule.smul_mem _ cubicE₁_mem_tracelessCubic2
  have h222 : cubicBracket₃ ω cubicE₂ cubicE₂ cubicE₂ ∈ tracelessCubic2Submodule := by
    rw [cubicBracket₃_def, ternaryBracket_def]
    change cubicMul₃ cubicE₂ cubicE₂ cubicE₂ + ω • cubicMul₃ cubicE₂ cubicE₂ cubicE₂ +
        starRingEnd ℂ ω • cubicMul₃ cubicE₂ cubicE₂ cubicE₂ +
        cubicMul₃ cubicE₂ cubicE₂ cubicE₂ +
        starRingEnd ℂ ω • cubicMul₃ cubicE₂ cubicE₂ cubicE₂ +
        ω • cubicMul₃ cubicE₂ cubicE₂ cubicE₂ ∈ tracelessCubic2Submodule
    rw [cubicMul₃_E2_E2_E2, smul_smul, smul_smul,
      ← add_smul, ← add_smul, ← add_smul, ← add_smul, ← add_smul]
    exact tracelessCubic2Submodule.smul_mem _ cubicE₂_mem_tracelessCubic2
  have h121 : cubicBracket₃ ω cubicE₁ cubicE₂ cubicE₁ ∈ tracelessCubic2Submodule := by
    rw [cubicBracket₃_def, ternaryBracket_def]
    change cubicMul₃ cubicE₁ cubicE₂ cubicE₁ + ω • cubicMul₃ cubicE₂ cubicE₁ cubicE₁ +
        starRingEnd ℂ ω • cubicMul₃ cubicE₁ cubicE₁ cubicE₂ +
        cubicMul₃ cubicE₁ cubicE₂ cubicE₁ +
        starRingEnd ℂ ω • cubicMul₃ cubicE₂ cubicE₁ cubicE₁ +
        ω • cubicMul₃ cubicE₁ cubicE₁ cubicE₂ ∈ tracelessCubic2Submodule
    rw [cubicMul₃_E1_E2_E1, cubicMul₃_E2_E1_E1, cubicMul₃_E1_E1_E2, smul_smul, smul_smul,
      ← add_smul, ← add_smul, ← add_smul, ← add_smul, ← add_smul]
    exact tracelessCubic2Submodule.smul_mem _ cubicE₂_mem_tracelessCubic2
  have h112 : cubicBracket₃ ω cubicE₁ cubicE₁ cubicE₂ ∈ tracelessCubic2Submodule := by
    rw [cubicBracket₃_def, ternaryBracket_def]
    change cubicMul₃ cubicE₁ cubicE₁ cubicE₂ + ω • cubicMul₃ cubicE₁ cubicE₂ cubicE₁ +
        starRingEnd ℂ ω • cubicMul₃ cubicE₂ cubicE₁ cubicE₁ +
        cubicMul₃ cubicE₂ cubicE₁ cubicE₁ +
        starRingEnd ℂ ω • cubicMul₃ cubicE₁ cubicE₁ cubicE₂ +
        ω • cubicMul₃ cubicE₁ cubicE₂ cubicE₁ ∈ tracelessCubic2Submodule
    rw [cubicMul₃_E1_E2_E1, cubicMul₃_E2_E1_E1, cubicMul₃_E1_E1_E2, smul_smul, smul_smul,
      ← add_smul, ← add_smul, ← add_smul, ← add_smul, ← add_smul]
    exact tracelessCubic2Submodule.smul_mem _ cubicE₂_mem_tracelessCubic2
  have h211 : cubicBracket₃ ω cubicE₂ cubicE₁ cubicE₁ ∈ tracelessCubic2Submodule := by
    rw [cubicBracket₃_def, ternaryBracket_def]
    change cubicMul₃ cubicE₂ cubicE₁ cubicE₁ + ω • cubicMul₃ cubicE₁ cubicE₁ cubicE₂ +
        starRingEnd ℂ ω • cubicMul₃ cubicE₁ cubicE₂ cubicE₁ +
        cubicMul₃ cubicE₁ cubicE₁ cubicE₂ +
        starRingEnd ℂ ω • cubicMul₃ cubicE₁ cubicE₂ cubicE₁ +
        ω • cubicMul₃ cubicE₂ cubicE₁ cubicE₁ ∈ tracelessCubic2Submodule
    rw [cubicMul₃_E1_E2_E1, cubicMul₃_E2_E1_E1, cubicMul₃_E1_E1_E2, smul_smul, smul_smul,
      ← add_smul, ← add_smul, ← add_smul, ← add_smul, ← add_smul]
    exact tracelessCubic2Submodule.smul_mem _ cubicE₂_mem_tracelessCubic2
  have h212 : cubicBracket₃ ω cubicE₂ cubicE₁ cubicE₂ ∈ tracelessCubic2Submodule := by
    rw [cubicBracket₃_def, ternaryBracket_def]
    change cubicMul₃ cubicE₂ cubicE₁ cubicE₂ + ω • cubicMul₃ cubicE₁ cubicE₂ cubicE₂ +
        starRingEnd ℂ ω • cubicMul₃ cubicE₂ cubicE₂ cubicE₁ +
        cubicMul₃ cubicE₂ cubicE₁ cubicE₂ +
        starRingEnd ℂ ω • cubicMul₃ cubicE₁ cubicE₂ cubicE₂ +
        ω • cubicMul₃ cubicE₂ cubicE₂ cubicE₁ ∈ tracelessCubic2Submodule
    rw [cubicMul₃_E2_E1_E2, cubicMul₃_E1_E2_E2, cubicMul₃_E2_E2_E1, smul_smul, smul_smul,
      ← add_smul, ← add_smul, ← add_smul, ← add_smul, ← add_smul]
    exact tracelessCubic2Submodule.smul_mem _ cubicE₁_mem_tracelessCubic2
  have h221 : cubicBracket₃ ω cubicE₂ cubicE₂ cubicE₁ ∈ tracelessCubic2Submodule := by
    rw [cubicBracket₃_def, ternaryBracket_def]
    change cubicMul₃ cubicE₂ cubicE₂ cubicE₁ + ω • cubicMul₃ cubicE₂ cubicE₁ cubicE₂ +
        starRingEnd ℂ ω • cubicMul₃ cubicE₁ cubicE₂ cubicE₂ +
        cubicMul₃ cubicE₁ cubicE₂ cubicE₂ +
        starRingEnd ℂ ω • cubicMul₃ cubicE₂ cubicE₂ cubicE₁ +
        ω • cubicMul₃ cubicE₂ cubicE₁ cubicE₂ ∈ tracelessCubic2Submodule
    rw [cubicMul₃_E2_E1_E2, cubicMul₃_E1_E2_E2, cubicMul₃_E2_E2_E1, smul_smul, smul_smul,
      ← add_smul, ← add_smul, ← add_smul, ← add_smul, ← add_smul]
    exact tracelessCubic2Submodule.smul_mem _ cubicE₁_mem_tracelessCubic2
  have h122 : cubicBracket₃ ω cubicE₁ cubicE₂ cubicE₂ ∈ tracelessCubic2Submodule := by
    rw [cubicBracket₃_def, ternaryBracket_def]
    change cubicMul₃ cubicE₁ cubicE₂ cubicE₂ + ω • cubicMul₃ cubicE₂ cubicE₂ cubicE₁ +
        starRingEnd ℂ ω • cubicMul₃ cubicE₂ cubicE₁ cubicE₂ +
        cubicMul₃ cubicE₂ cubicE₂ cubicE₁ +
        starRingEnd ℂ ω • cubicMul₃ cubicE₂ cubicE₁ cubicE₂ +
        ω • cubicMul₃ cubicE₁ cubicE₂ cubicE₂ ∈ tracelessCubic2Submodule
    rw [cubicMul₃_E2_E1_E2, cubicMul₃_E1_E2_E2, cubicMul₃_E2_E2_E1, smul_smul, smul_smul,
      ← add_smul, ← add_smul, ← add_smul, ← add_smul, ← add_smul]
    exact tracelessCubic2Submodule.smul_mem _ cubicE₁_mem_tracelessCubic2
  rw [tracelessCubic2_decomp hA, tracelessCubic2_decomp hB, tracelessCubic2_decomp hC,
    cubicBracket₃_def]
  simp only [ternaryBracket_add_left, ternaryBracket_add_mid, ternaryBracket_add_right,
    ternaryBracket_smul_left, ternaryBracket_smul_mid, ternaryBracket_smul_right,
    ← cubicBracket₃_def]
  refine tracelessCubic2Submodule.add_mem
    (tracelessCubic2Submodule.smul_mem _ (tracelessCubic2Submodule.add_mem
      (tracelessCubic2Submodule.smul_mem _ (tracelessCubic2Submodule.add_mem
        (tracelessCubic2Submodule.smul_mem _ h111) (tracelessCubic2Submodule.smul_mem _ h211)))
      (tracelessCubic2Submodule.smul_mem _ (tracelessCubic2Submodule.add_mem
        (tracelessCubic2Submodule.smul_mem _ h121) (tracelessCubic2Submodule.smul_mem _ h221)))))
    (tracelessCubic2Submodule.smul_mem _ (tracelessCubic2Submodule.add_mem
      (tracelessCubic2Submodule.smul_mem _ (tracelessCubic2Submodule.add_mem
        (tracelessCubic2Submodule.smul_mem _ h112) (tracelessCubic2Submodule.smul_mem _ h212)))
      (tracelessCubic2Submodule.smul_mem _ (tracelessCubic2Submodule.add_mem
        (tracelessCubic2Submodule.smul_mem _ h122) (tracelessCubic2Submodule.smul_mem _ h222)))))

/-- Induced ternary bracket on `tracelessCubic2Submodule`. -/
@[instance_reducible]
def tracelessCubic2Bracket (ω : ℂ) : TernaryBracket tracelessCubic2Submodule where
  bracket A B C :=
    ⟨cubicBracket₃ ω A.1 B.1 C.1, cubicBracket₃_mem_tracelessCubic2 ω A.2 B.2 C.2⟩

/-- `tracelessCubic2Submodule` equipped with `tracelessCubic2Bracket ω` is a ternary $\omega$-Lie
algebra for any primitive cube root of unity `ω` (`main.tex`, line 654). -/
theorem isTernaryOmegaLieAlgebra_tracelessCubic2 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    @IsTernaryOmegaLieAlgebra ω tracelessCubic2Submodule _ _ (tracelessCubic2Bracket ω) := by
  have hfull := cubicMul₃_isTernaryOmegaLieAlgebra 2 hω
  let _ : TernaryBracket (CubicMatrix 2) :=
    TernaryBracket.mk (@ternaryBracket (CubicMatrix 2) _ _ (TernaryMul.mk cubicMul₃) ω)
  let _ : TernaryBracket tracelessCubic2Submodule := tracelessCubic2Bracket ω
  refine
    { bracket_add_left := fun A₁ A₂ B C ↦ Subtype.ext (hfull.bracket_add_left A₁.1 A₂.1 B.1 C.1)
      bracket_smul_left := fun r A B C ↦ Subtype.ext (hfull.bracket_smul_left r A.1 B.1 C.1)
      bracket_add_mid := fun A B₁ B₂ C ↦ Subtype.ext (hfull.bracket_add_mid A.1 B₁.1 B₂.1 C.1)
      bracket_smul_mid := fun r A B C ↦ Subtype.ext (hfull.bracket_smul_mid r A.1 B.1 C.1)
      bracket_add_right := fun A B C₁ C₂ ↦ Subtype.ext (hfull.bracket_add_right A.1 B.1 C₁.1 C₂.1)
      bracket_smul_right := fun r A B C ↦ Subtype.ext (hfull.bracket_smul_right r A.1 B.1 C.1)
      omega_symm_left := fun A B C ↦ Subtype.ext (hfull.omega_symm_left A.1 B.1 C.1)
      basic_identity := fun A B C D F ↦ Subtype.ext (hfull.basic_identity A.1 B.1 C.1 D.1 F.1) }

/-- Basis of `tracelessCubic2Submodule` consisting of `F₁` and `F₂`. -/
noncomputable def tracelessCubic2Basis : Module.Basis (Fin 2) ℂ tracelessCubic2Submodule :=
  Module.Basis.ofEquivFun tracelessCubic2Equiv.symm

@[simp]
theorem tracelessCubic2Basis_zero :
    tracelessCubic2Basis 0 = ⟨cubicF₁, cubicF₁_mem_tracelessCubic2⟩ := by
  ext1
  rw [tracelessCubic2Basis, Module.Basis.coe_ofEquivFun]
  dsimp only [LinearEquiv.symm_symm, tracelessCubic2Equiv]
  rw [LinearEquiv.coe_ofLinearMap]
  simp [tracelessCubic2ToLin, tracelessCubic2Param]

@[simp]
theorem tracelessCubic2Basis_one :
    tracelessCubic2Basis 1 = ⟨cubicF₂, cubicF₂_mem_tracelessCubic2⟩ := by
  ext1
  rw [tracelessCubic2Basis, Module.Basis.coe_ofEquivFun]
  dsimp only [LinearEquiv.symm_symm, tracelessCubic2Equiv]
  rw [LinearEquiv.coe_ofLinearMap]
  simp [tracelessCubic2ToLin, tracelessCubic2Param]

/-- **Isomorphism with $\mathcal{L}_2$** (`main.tex`, line 752): the 2-dimensional ternary
$\omega$-Lie algebra of traceless $2 \times 2 \times 2$ cubic matrices is isomorphic to
$\mathcal{L}_2$. -/
theorem nonempty_ternaryOmegaLieIso_tracelessCubic2_L2 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Nonempty (@TernaryOmegaLieIso tracelessCubic2Submodule (Fin 2 → ℂ) _ _
      (tracelessCubic2Bracket ω) _ _ (L2Bracket ω)) := by
  let _ : TernaryBracket tracelessCubic2Submodule := tracelessCubic2Bracket ω
  have _ : IsTernaryOmegaLieAlgebra ω tracelessCubic2Submodule :=
    isTernaryOmegaLieAlgebra_tracelessCubic2 hω
  refine nonempty_ternaryOmegaLieIso_L2_of_antiDiag hω tracelessCubic2Basis
    one_ne_zero one_ne_zero ?_ ?_
  · ext1
    simp only [tracelessCubic2Basis_zero, tracelessCubic2Basis_one, one_smul]
    exact cubicBracket₃_F1_F2_F1 hω
  · ext1
    simp only [tracelessCubic2Basis_zero, tracelessCubic2Basis_one, one_smul]
    exact cubicBracket₃_F2_F1_F2 hω

end Papers.arxiv_2409_02557
