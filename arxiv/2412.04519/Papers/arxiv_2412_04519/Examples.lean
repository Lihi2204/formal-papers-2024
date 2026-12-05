module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. C. Hsu, P. R. Raickwade, K. C.
   Sivakumar, "Generalized Inverse Preservers of Hadamard Circulant Majorization",
   arXiv:2412.04519 (v1), https://arxiv.org/abs/2412.04519v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_04519/README.md.
-/

public import Papers.arxiv_2412_04519.GeneralizedInverses

import Mathlib.Tactic.FinCases

/-!
# Concrete Counterexamples and Illustrations on $M_3(\mathbb{R})$

Formalization of all five concrete $3 \times 3$ matrix examples from C. C. Hsu, P. R. Raickwade,
and K. C. Sivakumar, *Generalized Inverse Preservers of Hadamard Circulant Majorization*
(`arXiv:2412.04519v1`):

* Example 1.4 (`example1_4Op`): a linear operator on $M_3(\mathbb{R})$ that preserves Hadamard
  majorization (`example1_4Op_preservesHadamardMajorization`) but fails to preserve Hadamard
  circulant majorization (`example1_4Op_not_preservesHadamardCirculantMajorization`).
* Example 1.5 (`example1_5Op`): a linear operator on $M_3(\mathbb{R})$ that preserves Hadamard
  circulant majorization (`example1_5Op_preservesHadamardCirculantMajorization`) but fails to
  preserve Hadamard majorization (`example1_5Op_not_preservesHadamardMajorization`).
* Example 2.4 (`example2_4Op`): a linear preserver of Hadamard circulant majorization whose range
  is invariant under circulant doubly stochastic matrices, yet fails to be invariant under
  Hadamard multiplication by a general doubly stochastic permutation matrix
  (`example2_4_not_mem_range`).
* Example 2.8 (`example2_8GroupInvOp`): explicit computation of the group inverse $T^{\#}$ of
  `example1_5Op`, verification of `IsGroupInvertible example1_5Op`, and verification that both
  $T$ and $T^{\#}$ preserve Hadamard circulant majorization.
* Example 2.11 (`example2_11Op`, `example2_11MoorePenroseOp`): explicit computation of the
  Moore–Penrose inverse $T^\dagger$ of $T(X) = x_{11} C_1 + x_{12} C_2 + x_{13} C_3$ on
  $M_3(\mathbb{R})$ and verification that both $T$ and $T^\dagger$ preserve Hadamard circulant
  majorization.

## Main declarations

* `example1_4Op`, `example1_4Op_preservesHadamardMajorization`,
  `example1_4Op_not_preservesHadamardCirculantMajorization`.
* `example1_5Op`, `example1_5Op_preservesHadamardCirculantMajorization`,
  `example1_5Op_not_preservesHadamardMajorization`.
* `example2_4Op`, `example2_4Op_preservesHadamardCirculantMajorization`, `example2_4_mem_range`,
  `example2_4_not_mem_range`.
* `example2_8GroupInvOp`, `example1_5Op_isGroupInvertible`, `drazinInverse_example1_5Op`,
  `drazinInverse_example1_5Op_preservesHadamardCirculantMajorization`.
* `example2_11Op`, `example2_11MoorePenroseOp`, `moorePenroseInverse_example2_11Op`,
  `example2_11Op_preservesHadamardCirculantMajorization`,
  `moorePenroseInverse_example2_11Op_preservesHadamardCirculantMajorization`.

## Source correspondence

* `main.tex` (`arXiv:2412.04519v1`):
  - Example 1.4: `example1_4Op`,
    `example1_4Op_preservesHadamardMajorization`,
    `example1_4Op_not_preservesHadamardCirculantMajorization`.
  - Example 1.5: `example1_5Op`,
    `example1_5Op_preservesHadamardCirculantMajorization`,
    `example1_5Op_not_preservesHadamardMajorization`.
  - Example 2.4: `example2_4Op`, `example2_4Op_preservesHadamardCirculantMajorization`,
    `example2_4_mem_range`, `example2_4_not_mem_range`.
  - Example 2.8: `example2_8GroupInvOp`, `example1_5Op_isGroupInvertible`,
    `drazinInverse_example1_5Op`,
    `drazinInverse_example1_5Op_preservesHadamardCirculantMajorization`.
  - Example 2.11: `example2_11Op`,
    `example2_11MoorePenroseOp`, `moorePenroseInverse_example2_11Op`,
    `example2_11Op_preservesHadamardCirculantMajorization`,
    `moorePenroseInverse_example2_11Op_preservesHadamardCirculantMajorization`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_04519

open Finset Matrix
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### Example 1.4: Hadamard majorization preserver not preserving circulant majorization -/

section Example1_4

/-- The linear operator $T : M_3(\mathbb{R}) \to M_3(\mathbb{R})$ of Example 1.4 sending $A$ to
$a_{11}(E_{11} + E_{23} + E_{32})$ (0-indexed: $a_{00}(E_{00} + E_{12} + E_{21})$). -/
def example1_4Op : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun A := Matrix.of fun i j : Fin 3 ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then A 0 0 else 0
  map_add' A B := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> ring
  map_smul' c A := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- Entrywise evaluation of `example1_4Op`. -/
@[simp, grind =]
theorem example1_4Op_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    example1_4Op A i j =
      if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then A 0 0 else 0 := rfl

private def hatDoublyStochastic (D : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦ D 0 (i + j)

private lemma hatDoublyStochastic_mem {D : Matrix (Fin 3) (Fin 3) ℝ}
    (hD : D ∈ doublyStochastic ℝ (Fin 3)) :
    hatDoublyStochastic D ∈ doublyStochastic ℝ (Fin 3) := by
  rw [mem_doublyStochastic_iff_sum] at hD ⊢
  refine ⟨fun i j ↦ hD.1 0 (i + j), fun i ↦ ?_, fun j ↦ ?_⟩
  · have hrow := hD.2.1 0
    simp only [Fin.sum_univ_three] at hrow
    simp only [hatDoublyStochastic, Matrix.of_apply, Fin.sum_univ_three]
    fin_cases i <;> simp <;> linarith
  · have hrow := hD.2.1 0
    simp only [Fin.sum_univ_three] at hrow
    simp only [hatDoublyStochastic, Matrix.of_apply, Fin.sum_univ_three]
    fin_cases j <;> simp <;> linarith

/-- The operator `example1_4Op` preserves Hadamard majorization. -/
theorem example1_4Op_preservesHadamardMajorization :
    PreservesHadamardMajorization example1_4Op := by
  intro X Y ⟨D, hD, hXY⟩
  refine ⟨hatDoublyStochastic D, hatDoublyStochastic_mem hD, ?_⟩
  ext i j
  have h00 : X 0 0 = D 0 0 * Y 0 0 := by
    simpa [Matrix.hadamard_apply] using congrFun (congrFun hXY 0) 0
  simp only [example1_4Op_apply, Matrix.hadamard_apply, hatDoublyStochastic, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp [h00]

/-- Evaluation of $T(C_1 \odot I) = 0$ in Example 1.4. -/
theorem example1_4Op_hadamard_one_eq_zero :
    example1_4Op (circulantPermMatrix (1 : Fin 3) ⊙ (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.hadamard_apply, circulantPermMatrix_apply]

/-- The operator `example1_4Op` does not preserve Hadamard circulant majorization. -/
theorem example1_4Op_not_preservesHadamardCirculantMajorization :
    ¬ PreservesHadamardCirculantMajorization example1_4Op := by
  intro hT
  have hmaj : HadamardCirculantMajorizedBy
      (circulantPermMatrix (1 : Fin 3) ⊙ (1 : Matrix (Fin 3) (Fin 3) ℝ))
      (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
    ⟨circulantPermMatrix (1 : Fin 3), circulantPermMatrix_mem_circulantDoublyStochastic 1, rfl⟩
  obtain ⟨C, hC, hCeq⟩ := (hadamardCirculantMajorizedBy_iff).mp (hT _ _ hmaj)
  obtain ⟨r, _, hr1, rfl⟩ := (mem_circulantDoublyStochastic_iff).mp hC
  rw [example1_4Op_hadamard_one_eq_zero] at hCeq
  have h00 := congrFun (congrFun hCeq 0) 0
  have h12 := congrFun (congrFun hCeq 1) 2
  have h21 := congrFun (congrFun hCeq 2) 1
  simp only [Matrix.zero_apply, Matrix.hadamard_apply, example1_4Op_apply, Matrix.one_apply,
    Fin.sum_univ_three] at h00 h12 h21 hr1
  norm_num at h00 h12 h21
  linarith

end Example1_4

/-! ### Example 1.5: Circulant majorization preserver not preserving Hadamard majorization -/

section Example1_5

/-- The linear operator $T : M_3(\mathbb{R}) \to M_3(\mathbb{R})$ of Example 1.5 and Example 2.8. -/
def example1_5Op : Module.End ℝ (Matrix (Fin 3) (Fin 3) ℝ) where
  toFun A := Matrix.of fun i j : Fin 3 ↦
    match i.1, j.1 with
    | 0, 0 => A 0 1 + A 1 2 + A 2 0
    | 0, 1 => A 0 0
    | 1, 1 => A 0 1 - A 1 2 + A 2 0
    | 1, 2 => A 1 1
    | 2, 0 => A 2 2
    | 2, 2 => A 2 0
    | _, _ => 0
  map_add' A B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Entrywise evaluation of `example1_5Op`. -/
@[simp, grind =]
theorem example1_5Op_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    example1_5Op A i j =
      match i.1, j.1 with
      | 0, 0 => A 0 1 + A 1 2 + A 2 0
      | 0, 1 => A 0 0
      | 1, 1 => A 0 1 - A 1 2 + A 2 0
      | 1, 2 => A 1 1
      | 2, 0 => A 2 2
      | 2, 2 => A 2 0
      | _, _ => 0 := rfl

/-- Permutation intertwining identities for `example1_5Op` on circulant slices
$C_1, C_2, C_0$: $T(A \odot C_0) = C_1 \odot T(A)$, $T(A \odot C_1) = C_0 \odot T(A)$, and
$T(A \odot C_2) = C_2 \odot T(A) = 0$. -/
theorem example1_5Op_hadamard_circulantPermMatrix (k : Fin 3)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    example1_5Op (A ⊙ circulantPermMatrix k) =
      circulantPermMatrix (Equiv.swap (0 : Fin 3) 1 k) ⊙ example1_5Op A := by
  have h0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
  have h1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
  have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.hadamard_apply, circulantPermMatrix_apply, h0, h1, h2]

/-- The operator `example1_5Op` preserves Hadamard circulant majorization. -/
theorem example1_5Op_preservesHadamardCirculantMajorization :
    PreservesHadamardCirculantMajorization example1_5Op := by
  rw [preservesHadamardCirculantMajorization_iff_forall_exists_circulantDoublyStochastic]
  intro k A
  exact ⟨circulantPermMatrix (Equiv.swap (0 : Fin 3) 1 k),
    circulantPermMatrix_mem_circulantDoublyStochastic _,
    example1_5Op_hadamard_circulantPermMatrix k A⟩

/-- The operator `example1_5Op` does not preserve Hadamard majorization:
$(T(E_{12}) \odot T(E_{23}))_{11} = 1 \neq 0$. -/
theorem example1_5Op_not_preservesHadamardMajorization :
    ¬ PreservesHadamardMajorization example1_5Op := by
  intro hT
  have hzero := hadamard_single_eq_zero_of_preservesHadamardMajorization (by decide : 3 ≤ 3) hT
    (i := (0 : Fin 3)) (j := (1 : Fin 3)) (k := (1 : Fin 3)) (l := (2 : Fin 3))
    (by decide)
  have h00 := congrFun (congrFun hzero 0) 0
  simp [Matrix.hadamard_apply] at h00

end Example1_5

/-! ### Example 2.4: Necessity of circulant doubly stochasticity for range invariance -/

section Example2_4

/-- The linear operator $T : M_3(\mathbb{R}) \to M_3(\mathbb{R})$ of Example 2.4. -/
def example2_4Op : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun X := Matrix.of fun i j : Fin 3 ↦
    match i.1, j.1 with
    | 0, 0 => X 0 1
    | 0, 1 => X 0 0
    | 1, 1 => X 0 1
    | 1, 2 => X 1 1
    | 2, 0 => X 2 2
    | 2, 2 => X 2 0
    | _, _ => 0
  map_add' A B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_smul' c A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- Entrywise evaluation of `example2_4Op`. -/
@[simp, grind =]
theorem example2_4Op_apply (X : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    example2_4Op X i j =
      match i.1, j.1 with
      | 0, 0 => X 0 1
      | 0, 1 => X 0 0
      | 1, 1 => X 0 1
      | 1, 2 => X 1 1
      | 2, 0 => X 2 2
      | 2, 2 => X 2 0
      | _, _ => 0 := rfl

/-- The operator `example2_4Op` preserves Hadamard circulant majorization. -/
theorem example2_4Op_preservesHadamardCirculantMajorization :
    PreservesHadamardCirculantMajorization example2_4Op := by
  have h0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
  have h1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
  have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  rw [preservesHadamardCirculantMajorization_iff_forall_exists_circulantDoublyStochastic]
  intro k X
  refine ⟨circulantPermMatrix (Equiv.swap (0 : Fin 3) 1 k),
    circulantPermMatrix_mem_circulantDoublyStochastic _, ?_⟩
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.hadamard_apply, circulantPermMatrix_apply, h0, h1, h2]

/-- The matrix $X = E_{11} + E_{22}$ in Example 2.4. -/
def example2_4MatX : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦ if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 else 0

/-- The non-circulant permutation matrix $P$ in Example 2.4. -/
def example2_4PermP : Matrix (Fin 3) (Fin 3) ℝ :=
  (Equiv.swap (1 : Fin 3) 2).permMatrix ℝ

/-- `example2_4PermP` is doubly stochastic. -/
theorem example2_4PermP_mem_doublyStochastic :
    example2_4PermP ∈ doublyStochastic ℝ (Fin 3) :=
  permMatrix_mem_doublyStochastic

/-- $X \in \mathrm{im}\,T$ in Example 2.4 (witnessed by $A = E_{12}$). -/
theorem example2_4_mem_range : example2_4MatX ∈ LinearMap.range example2_4Op := by
  refine ⟨Matrix.of fun i j : Fin 3 ↦ if i = 0 ∧ j = 1 then 1 else 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [example2_4MatX]

/-- $P \odot X \notin \mathrm{im}\,T$ in Example 2.4, showing that range invariance fails for a
non-circulant doubly stochastic matrix $P$. -/
theorem example2_4_not_mem_range :
    example2_4PermP ⊙ example2_4MatX ∉ LinearMap.range example2_4Op := by
  rintro ⟨Y, hY⟩
  have h00 := congrFun (congrFun hY 0) 0
  have h11 := congrFun (congrFun hY 1) 1
  have hswap : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
  simp [example2_4PermP, example2_4MatX, Matrix.hadamard_apply, Equiv.Perm.permMatrix, hswap]
    at h00 h11
  linarith

end Example2_4

/-! ### Example 2.8: Group inverse of `example1_5Op` -/

section Example2_8

/-- The explicit group inverse $T^{\#}$ of `example1_5Op` from Example 2.8. -/
noncomputable def example2_8GroupInvOp : Module.End ℝ (Matrix (Fin 3) (Fin 3) ℝ) where
  toFun X := Matrix.of fun i j : Fin 3 ↦
    match i.1, j.1 with
    | 0, 0 => X 0 1
    | 0, 1 => (X 0 0 + X 1 1) / 2 - X 2 2
    | 1, 1 => X 1 2
    | 1, 2 => (X 0 0 - X 1 1) / 2
    | 2, 0 => X 2 2
    | 2, 2 => X 2 0
    | _, _ => 0
  map_add' A B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Entrywise evaluation of `example2_8GroupInvOp`. -/
@[simp, grind =]
theorem example2_8GroupInvOp_apply (X : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    example2_8GroupInvOp X i j =
      match i.1, j.1 with
      | 0, 0 => X 0 1
      | 0, 1 => (X 0 0 + X 1 1) / 2 - X 2 2
      | 1, 1 => X 1 2
      | 1, 2 => (X 0 0 - X 1 1) / 2
      | 2, 0 => X 2 2
      | 2, 2 => X 2 0
      | _, _ => 0 := rfl

/-- `example2_8GroupInvOp` satisfies the three group-inverse equations for `example1_5Op`. -/
theorem example1_5Op_isDrazinInverseOf_example2_8 :
    IsDrazinInverseOf example1_5Op example2_8GroupInvOp 1 := by
  refine isDrazinInverseOf_iff.mpr ⟨?_, ?_, ?_⟩
  · rw [Commute, SemiconjBy]
    ext X i j
    simp only [_root_.mul_apply_eq_comp]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · ext X i j
    simp only [_root_.mul_apply_eq_comp]
    fin_cases i <;> fin_cases j <;> simp; ring
  · ext X i j
    simp only [pow_one, _root_.mul_apply_eq_comp]
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The operator `example1_5Op` is group invertible. -/
theorem example1_5Op_isGroupInvertible : IsGroupInvertible example1_5Op :=
  ⟨example2_8GroupInvOp, example1_5Op_isDrazinInverseOf_example2_8⟩

/-- The Drazin/group inverse of `example1_5Op` equals `example2_8GroupInvOp`. -/
theorem drazinInverse_example1_5Op :
    _root_.drazinInverse example1_5Op = example2_8GroupInvOp :=
  example1_5Op_isDrazinInverseOf_example2_8.eq_drazinInverse.symm

/-- Direct verification that the group inverse `drazinInverse example1_5Op` preserves Hadamard
circulant majorization. -/
theorem drazinInverse_example1_5Op_preservesHadamardCirculantMajorization :
    PreservesHadamardCirculantMajorization (_root_.drazinInverse example1_5Op) :=
  example1_5Op_preservesHadamardCirculantMajorization.groupInverse example1_5Op_isGroupInvertible

end Example2_8

/-! ### Example 2.11: Moore–Penrose inverse of $T(X) = x_{11} C_1 + x_{12} C_2 + x_{13} C_3$ -/

section Example2_11

/-- The linear operator $T : M_3(\mathbb{R}) \to M_3(\mathbb{R})$ of Example 2.11 defined by
$T(X) = x_{11} C_1 + x_{12} C_2 + x_{13} C_3$. -/
def example2_11Op : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun X :=
    X 0 0 • circulantPermMatrix (1 : Fin 3) +
      X 0 1 • circulantPermMatrix (2 : Fin 3) +
      X 0 2 • circulantPermMatrix (0 : Fin 3)
  map_add' A B := by
    simp only [Matrix.add_apply, add_smul]
    abel
  map_smul' c A := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, smul_add]

/-- The explicit Moore–Penrose inverse $T^\dagger$ of `example2_11Op` from Example 2.11. -/
noncomputable def example2_11MoorePenroseOp :
    Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun Y :=
    ((1 : ℝ) / 3) •
      ((Y 0 1 + Y 1 2 + Y 2 0) • Matrix.single (0 : Fin 3) (0 : Fin 3) 1 +
        (Y 0 2 + Y 1 0 + Y 2 1) • Matrix.single (0 : Fin 3) (1 : Fin 3) 1 +
        (Y 0 0 + Y 1 1 + Y 2 2) • Matrix.single (0 : Fin 3) (2 : Fin 3) 1)
  map_add' A B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.add_apply, Matrix.smul_apply] <;> ring
  map_smul' c A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.smul_apply] <;> ring

/-- `example2_11MoorePenroseOp` satisfies all four Moore–Penrose conditions for
`example2_11Op`. -/
theorem example2_11Op_isFrobeniusMoorePenroseInverse :
    IsFrobeniusMoorePenroseInverse example2_11Op example2_11MoorePenroseOp := by
  rw [isFrobeniusMoorePenroseInverse_iff_penrose]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext X i j
    simp only [LinearMap.comp_apply, example2_11Op, example2_11MoorePenroseOp, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
      circulantPermMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · ext Y i j
    simp only [LinearMap.comp_apply, example2_11Op, example2_11MoorePenroseOp, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
      circulantPermMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · refine LinearMap.ext fun X ↦ ext_frobenius_inner_right fun Y ↦ ?_
    rw [frobeniusAdjoint_inner_left]
    simp only [Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_three,
      LinearMap.comp_apply, example2_11Op, example2_11MoorePenroseOp, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
      circulantPermMatrix_apply]
    norm_num
    ring
  · refine LinearMap.ext fun X ↦ ext_frobenius_inner_right fun Y ↦ ?_
    rw [frobeniusAdjoint_inner_left]
    simp only [Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_three,
      LinearMap.comp_apply, example2_11Op, example2_11MoorePenroseOp, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
      circulantPermMatrix_apply]
    norm_num
    ring

/-- The Moore–Penrose inverse of `example2_11Op` equals `example2_11MoorePenroseOp`. -/
theorem frobeniusMoorePenrose_example2_11Op :
    frobeniusMoorePenrose example2_11Op = example2_11MoorePenroseOp :=
  ((isFrobeniusMoorePenroseInverse_iff_eq_frobeniusMoorePenrose).mp
    example2_11Op_isFrobeniusMoorePenroseInverse).symm

/-- Intertwining identities for `example2_11Op` on circulant slices:
$T(C_1 \odot X) = C_2 \odot T(X)$, $T(C_2 \odot X) = C_3 \odot T(X)$, and
$T(C_3 \odot X) = C_1 \odot T(X)$. -/
theorem example2_11Op_hadamard_circulantPermMatrix (k : Fin 3)
    (X : Matrix (Fin 3) (Fin 3) ℝ) :
    example2_11Op (circulantPermMatrix k ⊙ X) =
      circulantPermMatrix (k + 1) ⊙ example2_11Op X := by
  ext i j
  simp only [example2_11Op, LinearMap.coe_mk, AddHom.coe_mk, Matrix.hadamard_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, circulantPermMatrix_apply]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp

/-- Intertwining identities for $T^\dagger$ in Example 2.11:
$T^\dagger(C_1 \odot X) = C_3 \odot T^\dagger(X)$,
$T^\dagger(C_2 \odot X) = C_1 \odot T^\dagger(X)$, and
$T^\dagger(C_3 \odot X) = C_2 \odot T^\dagger(X)$. -/
theorem frobeniusMoorePenrose_example2_11Op_hadamard_circulantPermMatrix (k : Fin 3)
    (X : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusMoorePenrose example2_11Op (circulantPermMatrix k ⊙ X) =
      circulantPermMatrix (k - 1) ⊙ frobeniusMoorePenrose example2_11Op X := by
  have hk0 : (0 : Fin 3) - 1 = 2 := by decide
  have hk2 : (2 : Fin 3) - 1 = 1 := by decide
  rw [frobeniusMoorePenrose_example2_11Op]
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [example2_11MoorePenroseOp, Matrix.hadamard_apply, circulantPermMatrix_apply,
      hk0, hk2]

/-- The operator `example2_11Op` preserves Hadamard circulant majorization. -/
theorem example2_11Op_preservesHadamardCirculantMajorization :
    PreservesHadamardCirculantMajorization example2_11Op := by
  rw [preservesHadamardCirculantMajorization_iff_forall_exists_circulantDoublyStochastic]
  intro k X
  refine ⟨circulantPermMatrix (k + 1), circulantPermMatrix_mem_circulantDoublyStochastic (k + 1),
    ?_⟩
  rw [Matrix.hadamard_comm]
  exact example2_11Op_hadamard_circulantPermMatrix k X

/-- The Moore–Penrose inverse of `example2_11Op` preserves Hadamard circulant majorization. -/
theorem frobeniusMoorePenrose_example2_11Op_preservesHadamardCirculantMajorization :
    PreservesHadamardCirculantMajorization (frobeniusMoorePenrose example2_11Op) :=
  example2_11Op_preservesHadamardCirculantMajorization.frobeniusMoorePenrose

end Example2_11

end Papers.arxiv_2412_04519
