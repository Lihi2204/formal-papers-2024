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

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.FinCases

/-!
# Circulant Doubly Stochastic Matrices, Hadamard Circulant Majorization, and Linear Preservers

Foundational definitions and algebraic/inner-product lemmas for Section 1 and Section 2 of
C. C. Hsu, P. R. Raickwade, and K. C. Sivakumar, *Generalized Inverse Preservers of Hadamard
Circulant Majorization* (`arXiv:2412.04519v1`):

* Circulant shift matrix `circulantShiftMatrix` ($C$), circulant permutations
  `circulantPerm` ($\sigma_j$), and circulant permutation matrices `circulantPermMatrix` ($C_j$).
* Circulant doubly stochastic matrices `circulantDoublyStochastic` (convex combinations of
  $C_1, \dots, C_n$, proved equal to the convex hull of $\mathscr{C}_n$ and contained in
  `doublyStochastic ℝ (Fin n)`).
* Hadamard majorization `HadamardMajorizedBy` ($\prec_H$), Hadamard circulant majorization
  `HadamardCirculantMajorizedBy` ($\prec_{HC}$), and the corresponding linear preserver
  predicates `PreservesHadamardMajorization` and `PreservesHadamardCirculantMajorization`.
* Frobenius inner product compatibility with Hadamard products `inner_hadamard_left`
  (`⟨X ⊙ Y, Z⟩ = ⟨Y, X ⊙ Z⟩`).

## Main declarations

* `circulantShiftMatrix`, `circulantPerm`, `circulantPermMatrix`, `circulantPermMatrix_eq_pow`.
* `circulantDoublyStochastic`, `circulantDoublyStochastic_eq_convexHull`,
  `circulantDoublyStochastic_subset_doublyStochastic`.
* `HadamardMajorizedBy`, `HadamardCirculantMajorizedBy`,
  `HadamardCirculantMajorizedBy.hadamardMajorizedBy`.
* `PreservesHadamardMajorization`, `PreservesHadamardCirculantMajorization`,
  `PreservesHadamardCirculantMajorization.comp`, `PreservesHadamardCirculantMajorization.pow`.
* `inner_hadamard_left`, `inner_hadamard_right`, `frobeniusEquiv`, `frobeniusOrthogonal`,
  `exists_add_mem_mem_frobeniusOrthogonal`.

## Source correspondence

* `main.tex` (`arXiv:2412.04519v1`), Section `\label{sec1}` and
  Equation `\eqref{<C.X,Y=X,C.Y>}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_04519

open Finset Matrix
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### Circulant permutations and circulant permutation matrices -/

section CirculantPerms

/-- The cyclic shift permutation $\sigma_j = \sigma_1^j$ on `Fin n` sending $i \mapsto i + j$. -/
def circulantPerm {n : ℕ} (j : Fin n) : Equiv.Perm (Fin n) :=
  finCycle j

/-- Definitional unfolding of `circulantPerm`. -/
theorem circulantPerm_def {n : ℕ} (j : Fin n) : circulantPerm j = finCycle j := rfl

/-- Evaluation of `circulantPerm j` on `i : Fin n`. -/
@[simp, grind =]
theorem circulantPerm_apply {n : ℕ} (j i : Fin n) : circulantPerm j i = i + j :=
  finCycle_apply j i

/-- Inverse evaluation of `circulantPerm j` on `i : Fin n`. -/
@[simp, grind =]
theorem circulantPerm_symm_apply {n : ℕ} (j i : Fin n) : (circulantPerm j).symm i = i - j :=
  finCycle_symm_apply j i

/-- `circulantPerm 0` is the identity permutation when `n ≠ 0`. -/
@[simp, grind =]
theorem circulantPerm_zero {n : ℕ} [NeZero n] : circulantPerm (0 : Fin n) = 1 := by
  ext i
  simp

/-- `circulantPerm j` equals the iterate `(finRotate n)^[j.1]`. -/
theorem circulantPerm_eq_finRotate_iterate {n : ℕ} (j : Fin n) :
    circulantPerm j = (finRotate n)^[j.1] :=
  finCycle_eq_finRotate_iterate

/-- Composition of circulant permutations adds their indices in `Fin n`. -/
theorem circulantPerm_mul {n : ℕ} [NeZero n] (j k : Fin n) :
    circulantPerm j * circulantPerm k = circulantPerm (j + k) := by
  ext i
  simp [add_assoc, add_comm j k]

/-- The inverse of `circulantPerm j` is `circulantPerm (-j)`. -/
theorem circulantPerm_inv {n : ℕ} [NeZero n] (j : Fin n) :
    (circulantPerm j)⁻¹ = circulantPerm (-j) := by
  ext i
  simp [sub_eq_add_neg]

/-- The basic circulant shift matrix $C := [e_n, e_1, \dots, e_{n-1}]$ in $M_n(\mathbb{R})$. -/
def circulantShiftMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (finRotate n).permMatrix ℝ

/-- Definitional unfolding of `circulantShiftMatrix`. -/
theorem circulantShiftMatrix_def (n : ℕ) :
    circulantShiftMatrix n = (finRotate n).permMatrix ℝ := rfl

/-- Entrywise evaluation of `circulantShiftMatrix n`. -/
@[simp, grind =]
theorem circulantShiftMatrix_apply (n : ℕ) (i k : Fin n) :
    circulantShiftMatrix n i k = if finRotate n i = k then 1 else 0 := by
  rw [circulantShiftMatrix_def]
  dsimp only [Equiv.Perm.permMatrix]
  rw [PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply]
  simp only [eq_comm]

/-- The circulant permutation matrix $C_j$ whose rows are $e_{\sigma_j(i)}^\top$. -/
def circulantPermMatrix {n : ℕ} (j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  (circulantPerm j).permMatrix ℝ

/-- Definitional unfolding of `circulantPermMatrix`. -/
theorem circulantPermMatrix_def {n : ℕ} (j : Fin n) :
    circulantPermMatrix j = (circulantPerm j).permMatrix ℝ := rfl

/-- Entrywise evaluation of `circulantPermMatrix j`: `1` iff $i + j = k$, and `0` otherwise. -/
@[simp, grind =]
theorem circulantPermMatrix_apply {n : ℕ} (j i k : Fin n) :
    circulantPermMatrix j i k = if i + j = k then 1 else 0 := by
  rw [circulantPermMatrix_def]
  dsimp only [Equiv.Perm.permMatrix]
  rw [PEquiv.toMatrix_toPEquiv_apply, circulantPerm_apply, Pi.single_apply]
  simp only [eq_comm]

private theorem permMatrix_pow_eq_pow_permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : ℕ) :
    (σ ^ m).permMatrix ℝ = (σ.permMatrix ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ', Matrix.permMatrix_mul, ih, ← pow_succ, ← pow_succ']

/-- Each circulant permutation matrix $C_j$ equals $C^{j}$ (`circulantShiftMatrix n ^ j.1`). -/
theorem circulantPermMatrix_eq_pow {n : ℕ} (j : Fin n) :
    circulantPermMatrix j = circulantShiftMatrix n ^ (j : ℕ) := by
  have hperm : circulantPerm j = (finRotate n) ^ (j : ℕ) :=
    Equiv.ext fun i ↦ by
      rw [Equiv.Perm.coe_pow]
      exact congrFun (circulantPerm_eq_finRotate_iterate j) i
  rw [circulantPermMatrix_def, hperm, circulantShiftMatrix_def, permMatrix_pow_eq_pow_permMatrix]

/-- `circulantPermMatrix 0` is the identity matrix $I_n$ (corresponding to $C_n = C^n = I_n$). -/
@[simp, grind =]
theorem circulantPermMatrix_zero {n : ℕ} [NeZero n] :
    circulantPermMatrix (0 : Fin n) = 1 := by
  simp [circulantPermMatrix_def]

/-- Every circulant permutation matrix $C_j$ is doubly stochastic. -/
theorem circulantPermMatrix_mem_doublyStochastic {n : ℕ} (j : Fin n) :
    circulantPermMatrix j ∈ doublyStochastic ℝ (Fin n) := by
  rw [circulantPermMatrix_def]
  exact permMatrix_mem_doublyStochastic

/-- Multiplication of circulant permutation matrices adds their indices in `Fin n`. -/
theorem circulantPermMatrix_mul {n : ℕ} [NeZero n] (j k : Fin n) :
    circulantPermMatrix j * circulantPermMatrix k = circulantPermMatrix (j + k) := by
  rw [circulantPermMatrix_def, circulantPermMatrix_def, circulantPermMatrix_def,
    ← Matrix.permMatrix_mul, circulantPerm_mul, add_comm]

/-- The transpose of $C_j$ is $C_{-j}$. -/
theorem transpose_circulantPermMatrix {n : ℕ} [NeZero n] (j : Fin n) :
    (circulantPermMatrix j)ᵀ = circulantPermMatrix (-j) := by
  rw [circulantPermMatrix_def, circulantPermMatrix_def, Matrix.transpose_permMatrix,
    circulantPerm_inv]

/-- Self-Hadamard idempotency: $C_j \odot C_j = C_j$. -/
@[simp]
theorem circulantPermMatrix_hadamard_self {n : ℕ} (j : Fin n) :
    circulantPermMatrix j ⊙ circulantPermMatrix j = circulantPermMatrix j := by
  ext i k
  simp [Matrix.hadamard_apply]

/-- Disjointness of distinct circulant permutation matrices: $C_j \odot C_k = 0$ for $j \neq k$. -/
theorem circulantPermMatrix_hadamard_ne {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    circulantPermMatrix j ⊙ circulantPermMatrix k = 0 := by
  have := j.neZero
  ext i l
  simp only [Matrix.hadamard_apply, circulantPermMatrix_apply, Matrix.zero_apply]
  split_ifs with h1 h2
  · exact absurd (add_left_cancel (h1.trans h2.symm)) hjk
  · simp
  · simp
  · simp

/-- The sum of all $C_j$ over $j \in \mathrm{Fin}\,n$ is the all-ones matrix $J_n$. -/
theorem sum_circulantPermMatrix (n : ℕ) :
    ∑ j : Fin n, circulantPermMatrix j = Matrix.of fun _ _ ↦ (1 : ℝ) := by
  ext i l
  rcases n with _ | m
  · exact i.elim0
  · simp only [Matrix.sum_apply, circulantPermMatrix_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (l - i)]
    · simp
    · intro j _ hj
      simp [show i + j ≠ l from fun h ↦ hj (eq_sub_of_add_eq' h)]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- Decomposition of any matrix along the circulant permutation matrices:
$A = \sum_{j} A \odot C_j$. -/
theorem eq_sum_hadamard_circulantPermMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A = ∑ j : Fin n, A ⊙ circulantPermMatrix j := by
  ext i l
  rcases n with _ | m
  · exact i.elim0
  · have hsum := congrFun (congrFun (sum_circulantPermMatrix (m + 1)) i) l
    simp only [Matrix.sum_apply, Matrix.of_apply] at hsum ⊢
    calc A i l = A i l * (∑ j : Fin (m + 1), circulantPermMatrix j i l) := by
          rw [hsum, mul_one]
      _ = ∑ j : Fin (m + 1), (A ⊙ circulantPermMatrix j) i l := by
          rw [Finset.mul_sum]
          rfl

/-- Frobenius inner product of $C_j$ with itself equals $n$. -/
theorem inner_circulantPermMatrix_self {n : ℕ} (j : Fin n) :
    ⟪circulantPermMatrix j, circulantPermMatrix j⟫_ℝ = (n : ℝ) := by
  have := j.neZero
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  calc ∑ i : Fin n, ∑ l : Fin n, circulantPermMatrix j i l * circulantPermMatrix j i l
      = ∑ i : Fin n, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single (i + j)]
        · simp
        · intro l _ hl
          simp [circulantPermMatrix_apply, hl.symm]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
    _ = (n : ℝ) := by simp

/-- Distinct circulant permutation matrices are orthogonal in the Frobenius inner product. -/
theorem inner_circulantPermMatrix_ne {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    ⟪circulantPermMatrix j, circulantPermMatrix k⟫_ℝ = 0 := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  have h := congrFun (congrFun (circulantPermMatrix_hadamard_ne hjk) i) l
  simpa [Matrix.hadamard_apply] using h

end CirculantPerms

/-! ### Circulant doubly stochastic matrices and Hadamard majorization -/

section MajorizationDefs

/-- A matrix $C \in M_n(\mathbb{R})$ is *circulant doubly stochastic* if it is a convex
combination of the circulant permutation matrices $C_1, \dots, C_n$. -/
def circulantDoublyStochastic (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {C | ∃ r : Fin n → ℝ, (∀ j, 0 ≤ r j) ∧ ∑ j, r j = 1 ∧
    C = ∑ j : Fin n, r j • circulantPermMatrix j}

/-- Definitional unfolding of `circulantDoublyStochastic`. -/
theorem circulantDoublyStochastic_def (n : ℕ) :
    circulantDoublyStochastic n =
      {C | ∃ r : Fin n → ℝ, (∀ j, 0 ≤ r j) ∧ ∑ j, r j = 1 ∧
        C = ∑ j : Fin n, r j • circulantPermMatrix j} := rfl

/-- Membership characterization for `circulantDoublyStochastic`. -/
@[simp, grind =]
theorem mem_circulantDoublyStochastic_iff {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} :
    C ∈ circulantDoublyStochastic n ↔
      ∃ r : Fin n → ℝ, (∀ j, 0 ≤ r j) ∧ ∑ j, r j = 1 ∧
        C = ∑ j : Fin n, r j • circulantPermMatrix j := Iff.rfl

/-- `circulantDoublyStochastic n` coincides with the convex hull of the circulant permutation
matrices $\mathscr{C}_n$. -/
theorem circulantDoublyStochastic_eq_convexHull (n : ℕ) :
    circulantDoublyStochastic n = convexHull ℝ (Set.range (circulantPermMatrix (n := n))) := by
  ext C
  rw [mem_circulantDoublyStochastic_iff, convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨r, hr0, hr1, rfl⟩
    refine ⟨Finset.univ, r, fun j _ ↦ hr0 j, hr1, ?_⟩
    simp [Finset.affineCombination_eq_linear_combination _ _ _ hr1]
  · rintro ⟨s, w, hw0, hw1, hC⟩
    refine ⟨fun j ↦ if j ∈ s then w j else 0, fun j ↦ ?_, ?_, ?_⟩
    · dsimp only
      split_ifs with hj
      · exact hw0 j hj
      · exact le_rfl
    · rw [← Finset.sum_filter (p := fun j ↦ j ∈ s)]
      simpa using hw1
    · rw [← hC, Finset.affineCombination_eq_linear_combination _ _ _ hw1]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ s)]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [hj]
      · intro j _ hj
        simp [hj]

/-- The set of circulant doubly stochastic matrices is convex. -/
theorem convex_circulantDoublyStochastic (n : ℕ) : Convex ℝ (circulantDoublyStochastic n) := by
  rw [circulantDoublyStochastic_eq_convexHull]
  exact convex_convexHull ℝ _

/-- Every circulant permutation matrix $C_j$ is circulant doubly stochastic. -/
theorem circulantPermMatrix_mem_circulantDoublyStochastic {n : ℕ} (j : Fin n) :
    circulantPermMatrix j ∈ circulantDoublyStochastic n := by
  rw [circulantDoublyStochastic_eq_convexHull]
  exact subset_convexHull ℝ _ ⟨j, rfl⟩

/-- The identity matrix belongs to `circulantDoublyStochastic n` whenever `n ≠ 0`. -/
theorem one_mem_circulantDoublyStochastic {n : ℕ} [NeZero n] :
    (1 : Matrix (Fin n) (Fin n) ℝ) ∈ circulantDoublyStochastic n := by
  rw [← circulantPermMatrix_zero]
  exact circulantPermMatrix_mem_circulantDoublyStochastic 0

/-- Every circulant doubly stochastic matrix is doubly stochastic. -/
theorem circulantDoublyStochastic_subset_doublyStochastic (n : ℕ) :
    circulantDoublyStochastic n ⊆
      (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  rw [circulantDoublyStochastic_eq_convexHull]
  refine convexHull_min ?_ convex_doublyStochastic
  rintro _ ⟨j, rfl⟩
  exact circulantPermMatrix_mem_doublyStochastic j

/-- Entrywise evaluation of a convex combination of circulant permutation matrices. -/
theorem sum_smul_circulantPermMatrix_apply {n : ℕ} (r : Fin n → ℝ) (i l : Fin n) :
    (∑ j : Fin n, r j • circulantPermMatrix j) i l = r (l - i) := by
  have := i.neZero
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, circulantPermMatrix_apply]
  rw [Finset.sum_eq_single (l - i)]
  · simp
  · intro j _ hj
    simp [show i + j ≠ l from fun h ↦ hj (eq_sub_of_add_eq' h)]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Every entry of a circulant doubly stochastic matrix lies in `[0, 1]`. -/
theorem mem_circulantDoublyStochastic_entry_bounds {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C ∈ circulantDoublyStochastic n) (i l : Fin n) :
    0 ≤ C i l ∧ C i l ≤ 1 := by
  have hD := circulantDoublyStochastic_subset_doublyStochastic n hC
  exact ⟨nonneg_of_mem_doublyStochastic hD, le_one_of_mem_doublyStochastic hD⟩

/-- Hadamard majorization $X \prec_H Y$: there exists a doubly stochastic matrix $D \in M_n$ such
that $X = D \odot Y$. -/
def HadamardMajorizedBy {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ D ∈ doublyStochastic ℝ (Fin n), X = D ⊙ Y

/-- Definitional unfolding of `HadamardMajorizedBy`. -/
theorem hadamardMajorizedBy_def {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) :
    HadamardMajorizedBy X Y ↔ ∃ D ∈ doublyStochastic ℝ (Fin n), X = D ⊙ Y := Iff.rfl

/-- Characterization of `HadamardMajorizedBy`. -/
@[simp, grind =]
theorem hadamardMajorizedBy_iff {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ} :
    HadamardMajorizedBy X Y ↔ ∃ D ∈ doublyStochastic ℝ (Fin n), X = D ⊙ Y := Iff.rfl

/-- Hadamard circulant majorization $X \prec_{HC} Y$: there exists a circulant doubly stochastic
matrix $C \in M_n$ such that $X = C \odot Y$. -/
def HadamardCirculantMajorizedBy {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ C ∈ circulantDoublyStochastic n, X = C ⊙ Y

/-- Definitional unfolding of `HadamardCirculantMajorizedBy`. -/
theorem hadamardCirculantMajorizedBy_def {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) :
    HadamardCirculantMajorizedBy X Y ↔ ∃ C ∈ circulantDoublyStochastic n, X = C ⊙ Y := Iff.rfl

/-- Characterization of `HadamardCirculantMajorizedBy`. -/
@[simp, grind =]
theorem hadamardCirculantMajorizedBy_iff {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ} :
    HadamardCirculantMajorizedBy X Y ↔ ∃ C ∈ circulantDoublyStochastic n, X = C ⊙ Y := Iff.rfl

/-- Hadamard circulant majorization implies Hadamard majorization: $X \prec_{HC} Y \implies
X \prec_H Y$. -/
theorem HadamardCirculantMajorizedBy.hadamardMajorizedBy {n : ℕ}
    {X Y : Matrix (Fin n) (Fin n) ℝ} (h : HadamardCirculantMajorizedBy X Y) :
    HadamardMajorizedBy X Y :=
  let ⟨C, hC, hXY⟩ := h
  ⟨C, circulantDoublyStochastic_subset_doublyStochastic n hC, hXY⟩

/-- Every Hadamard slice $B \odot C_k$ is Hadamard circulant majorized by $B$. -/
theorem hadamard_circulantPermMatrix_circulantMajorizedBy {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    HadamardCirculantMajorizedBy (B ⊙ circulantPermMatrix k) B :=
  ⟨circulantPermMatrix k, circulantPermMatrix_mem_circulantDoublyStochastic k,
    Matrix.hadamard_comm _ _⟩

/-- A linear operator $T : M_n \to M_n$ preserves Hadamard majorization if
$X \prec_H Y \implies T(X) \prec_H T(Y)$. -/
def PreservesHadamardMajorization {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ X Y : Matrix (Fin n) (Fin n) ℝ,
    HadamardMajorizedBy X Y → HadamardMajorizedBy (T X) (T Y)

/-- Definitional unfolding of `PreservesHadamardMajorization`. -/
theorem preservesHadamardMajorization_def {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) :
    PreservesHadamardMajorization T ↔
      ∀ X Y : Matrix (Fin n) (Fin n) ℝ,
        HadamardMajorizedBy X Y → HadamardMajorizedBy (T X) (T Y) := Iff.rfl

/-- Characterization of `PreservesHadamardMajorization`. -/
@[simp, grind =]
theorem preservesHadamardMajorization_iff {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ} :
    PreservesHadamardMajorization T ↔
      ∀ X Y : Matrix (Fin n) (Fin n) ℝ,
        HadamardMajorizedBy X Y → HadamardMajorizedBy (T X) (T Y) := Iff.rfl

/-- A linear operator $T : M_n \to M_n$ preserves Hadamard circulant majorization if
$X \prec_{HC} Y \implies T(X) \prec_{HC} T(Y)$. -/
def PreservesHadamardCirculantMajorization {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ X Y : Matrix (Fin n) (Fin n) ℝ,
    HadamardCirculantMajorizedBy X Y → HadamardCirculantMajorizedBy (T X) (T Y)

/-- Definitional unfolding of `PreservesHadamardCirculantMajorization`. -/
theorem preservesHadamardCirculantMajorization_def {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) :
    PreservesHadamardCirculantMajorization T ↔
      ∀ X Y : Matrix (Fin n) (Fin n) ℝ,
        HadamardCirculantMajorizedBy X Y → HadamardCirculantMajorizedBy (T X) (T Y) := Iff.rfl

/-- Characterization of `PreservesHadamardCirculantMajorization`. -/
@[simp, grind =]
theorem preservesHadamardCirculantMajorization_iff {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ} :
    PreservesHadamardCirculantMajorization T ↔
      ∀ X Y : Matrix (Fin n) (Fin n) ℝ,
        HadamardCirculantMajorizedBy X Y → HadamardCirculantMajorizedBy (T X) (T Y) := Iff.rfl

/-- The identity operator on $M_n$ preserves Hadamard circulant majorization. -/
theorem preservesHadamardCirculantMajorization_id (n : ℕ) :
    PreservesHadamardCirculantMajorization
      (LinearMap.id : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) :=
  fun _ _ h ↦ h

/-- Composition of two linear preservers of Hadamard circulant majorization preserves Hadamard
circulant majorization. -/
theorem PreservesHadamardCirculantMajorization.comp {n : ℕ}
    {T₁ T₂ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    (h₁ : PreservesHadamardCirculantMajorization T₁)
    (h₂ : PreservesHadamardCirculantMajorization T₂) :
    PreservesHadamardCirculantMajorization (T₁ ∘ₗ T₂) :=
  fun X Y hXY ↦ h₁ (T₂ X) (T₂ Y) (h₂ X Y hXY)

/-- Every power $T^m$ of a linear preserver of Hadamard circulant majorization preserves Hadamard
circulant majorization. -/
theorem PreservesHadamardCirculantMajorization.pow {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    (hT : PreservesHadamardCirculantMajorization T) (m : ℕ) :
    PreservesHadamardCirculantMajorization (T ^ m) := by
  induction m with
  | zero => exact preservesHadamardCirculantMajorization_id n
  | succ m ih => exact ih.comp hT

end MajorizationDefs

/-! ### Frobenius inner product and Hadamard self-adjointness -/

section InnerHadamard

/-- Frobenius inner product equals $\mathrm{trace}(X Y^\top)$. -/
theorem frobenius_real_inner_eq_trace_mul_transpose {n : ℕ}
    (X Y : Matrix (Fin n) (Fin n) ℝ) :
    ⟪X, Y⟫_ℝ = (X * Yᵀ).trace := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  have h : Xᴴ = Xᵀ := rfl
  rw [h, Matrix.trace_mul_comm, ← Matrix.transpose_transpose Y, ← Matrix.transpose_mul,
    Matrix.trace_transpose, Matrix.transpose_transpose]

/-- Self-adjointness of Hadamard multiplication in the Frobenius inner product:
$\langle X \odot Y, Z \rangle = \langle Y, X \odot Z \rangle$. -/
theorem inner_hadamard_left {n : ℕ} (X Y Z : Matrix (Fin n) (Fin n) ℝ) :
    ⟪X ⊙ Y, Z⟫_ℝ = ⟪Y, X ⊙ Z⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.hadamard_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Associative form of Hadamard self-adjointness in the Frobenius inner product:
$\langle X \odot Y, Z \rangle = \langle X, Y \odot Z \rangle$. -/
theorem inner_hadamard_right {n : ℕ} (X Y Z : Matrix (Fin n) (Fin n) ℝ) :
    ⟪X ⊙ Y, Z⟫_ℝ = ⟪X, Y ⊙ Z⟫_ℝ := by
  rw [Matrix.hadamard_comm X Y, inner_hadamard_left]

/-- Canonical linear equivalence identifying $M_n(\mathbb{R})$ with the Euclidean space
$\mathbb{R}^{\mathrm{Fin}\,n \times \mathrm{Fin}\,n}$. -/
noncomputable def frobeniusEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin n) where
  toFun X := (WithLp.linearEquiv 2 ℝ (Fin n × Fin n → ℝ)).symm (fun p ↦ X p.1 p.2)
  invFun v := Matrix.of fun i j ↦ (WithLp.linearEquiv 2 ℝ (Fin n × Fin n → ℝ) v) (i, j)
  left_inv X := by
    ext i j
    rfl
  right_inv v := by
    ext p
    rfl
  map_add' X Y := by
    ext p
    rfl
  map_smul' c X := by
    ext p
    rfl

/-- Evaluation of `frobeniusEquiv n` at a coordinate `(i, j)`. -/
@[simp, grind =]
theorem frobeniusEquiv_apply {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (p : Fin n × Fin n) :
    frobeniusEquiv n X p = X p.1 p.2 := rfl

/-- Evaluation of `(frobeniusEquiv n).symm` at entry `(i, j)`. -/
@[simp, grind =]
theorem frobeniusEquiv_symm_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n × Fin n)) (i j : Fin n) :
    (frobeniusEquiv n).symm v i j = v (i, j) := rfl

/-- `frobeniusEquiv n` preserves the Frobenius inner product. -/
@[simp]
theorem inner_frobeniusEquiv {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) :
    ⟪frobeniusEquiv n X, frobeniusEquiv n Y⟫_ℝ = ⟪X, Y⟫_ℝ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

/-- Extensionality for `Matrix (Fin n) (Fin n) ℝ` via the Frobenius inner product on the right. -/
theorem ext_frobenius_inner_right {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ Z : Matrix (Fin n) (Fin n) ℝ, ⟪X, Z⟫_ℝ = ⟪Y, Z⟫_ℝ) : X = Y := by
  apply (frobeniusEquiv n).injective
  refine ext_inner_right ℝ fun v ↦ ?_
  have hv := h ((frobeniusEquiv n).symm v)
  rw [← inner_frobeniusEquiv, (frobeniusEquiv n).apply_symm_apply,
    ← inner_frobeniusEquiv, (frobeniusEquiv n).apply_symm_apply] at hv
  exact hv

/-- The orthogonal complement $K^\perp$ of a subspace $K \subseteq M_n(\mathbb{R})$ with respect
to the Frobenius inner product. -/
def frobeniusOrthogonal {n : ℕ} (K : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {X | ∀ Z ∈ K, ⟪X, Z⟫_ℝ = 0}
  zero_mem' Z _ := inner_zero_left Z
  add_mem' {X Y} hX hY Z hZ := by
    rw [inner_add_left, hX Z hZ, hY Z hZ, add_zero]
  smul_mem' c {X} hX Z hZ := by
    have hXZ := hX Z hZ
    simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
      mul_assoc, ← Finset.mul_sum] at hXZ ⊢
    rw [hXZ, mul_zero]

/-- Definitional unfolding of `frobeniusOrthogonal`. -/
theorem frobeniusOrthogonal_def {n : ℕ} (K : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    frobeniusOrthogonal K = {X | ∀ Z ∈ K, ⟪X, Z⟫_ℝ = 0} := rfl

/-- Membership characterization for `frobeniusOrthogonal`. -/
@[simp, grind =]
theorem mem_frobeniusOrthogonal_iff {n : ℕ} {K : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {X : Matrix (Fin n) (Fin n) ℝ} :
    X ∈ frobeniusOrthogonal K ↔ ∀ Z ∈ K, ⟪X, Z⟫_ℝ = 0 := Iff.rfl

/-- Orthogonal decomposition $M_n(\mathbb{R}) = K \oplus K^\perp$ for any subspace $K$. -/
theorem exists_add_mem_mem_frobeniusOrthogonal {n : ℕ}
    (K : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) (B : Matrix (Fin n) (Fin n) ℝ) :
    ∃ X ∈ K, ∃ Y ∈ frobeniusOrthogonal K, X + Y = B := by
  let f : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin n) :=
    (frobeniusEquiv n : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin n))
  let K' : Submodule ℝ (EuclideanSpace ℝ (Fin n × Fin n)) := K.map f
  obtain ⟨x, hx, y, hy, hxy⟩ := K'.exists_add_mem_mem_orthogonal (frobeniusEquiv n B)
  obtain ⟨X, hXK, rfl⟩ := Submodule.mem_map.mp hx
  refine ⟨X, hXK, (frobeniusEquiv n).symm y, fun Z hZ ↦ ?_, ?_⟩
  · have hmem : frobeniusEquiv n Z ∈ K' := Submodule.mem_map_of_mem hZ
    have horth := (Submodule.mem_orthogonal' K' y).mp hy _ hmem
    rw [← inner_frobeniusEquiv, (frobeniusEquiv n).apply_symm_apply]
    exact horth
  · apply (frobeniusEquiv n).injective
    rw [map_add, (frobeniusEquiv n).apply_symm_apply]
    exact hxy.symm

end InnerHadamard

end Papers.arxiv_2412_04519
