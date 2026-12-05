module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Brojatsch, Bastian Harrach, "On the
   required number of electrodes for uniqueness and convex reformulation in an inverse
   coefficient problem", arXiv:2411.00482, https://arxiv.org/abs/2411.00482, DOI:
   https://doi.org/10.1088/1361-6420/ae1055. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.Calculus.Gateaux
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Deriv

/-!
# Parameter Grid Primitives, Spectral–Loewner Bridge, and Matrix Calculus

For maps `F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ` taking values in real symmetric matrices
equipped with the spectral `ℓ²` operator norm (`Matrix.Norms.L2Operator`) and the Loewner partial
order (`MatrixOrder`), this module develops the positive orthant, coordinate boxes, standard and
complementary basis directions, finite-grid evaluation points and step-count bounds, the
spectral–Loewner bridge for real symmetric matrices, and first-order Fréchet characterizations of
Loewner antitonicity and Loewner convexity.

## Main declarations

* Cones, parameter boxes, basis directions, and finite test grids:
  `posOrthant`, `box`, `stdBasis`, `negStdBasis`, `evalPoint`, `testDir`, `uniqStepBound`,
  `convexStepBound`, `convexStepBound_two`.
* Spectral–Loewner bridge for real symmetric matrices:
  `le_iff_dotProduct_le`, `symmMaxEigenvalue`, `le_zero_iff_maxEigenvalue_nonpos`,
  `not_le_zero_iff_maxEigenvalue_pos`, `maxEigenvalue_le_maxEigenvalue_of_le`,
  `abs_maxEigenvalue_le_l2_opNorm_of_isSymm`, `maxEigenvalue_le_l2_opNorm_of_isSymm`,
  `maxEigenvalue_smul_of_nonneg`, `norm_sub_le_iff_loewner_sandwich`,
  `not_le_zero_iff_symmMaxEigenvalue_pos`, `symmMaxEigenvalue_le_of_le`,
  `symmMaxEigenvalue_le_l2_opNorm`, `symmMaxEigenvalue_smul_of_nonneg`, `symmMaxEigenvalue_one`,
  `symmMaxEigenvalue_smul_one`, `symm_norm_sub_le_iff_loewner_sandwich`.
* Matrix-valued symmetry, Loewner antitonicity, and Loewner convexity predicates and first-order
  Fréchet characterizations:
  `IsSymmOn`, `isSymm_fderiv_of_isSymmOn`, `IsLoewnerAntitoneOn`,
  `fderiv_nonpos_of_isLoewnerAntitoneOn`, `fderiv_le_fderiv_of_isLoewnerAntitoneOn`,
  `isLoewnerAntitoneOn_iff_forall_fderiv_nonpos`, `IsLoewnerConvexOn`,
  `isLoewnerConvexOn_iff_forall_fderiv_le`.

## Source correspondence

`requirednumberofelectrodes.tex` (`arXiv:2411.00482`), lines 285–385
and 504–508:
* Lines 285–288: `posOrthant`, `box`, `stdBasis`, `negStdBasis`.
* `\label{uniqshunt}` & `\label{criterion1}` (lines 289–309): `evalPoint`, `testDir`,
  `uniqStepBound`.
* `\label{mainsemidefishunt}` & `Remark` (lines 329–358, 504–508): `convexStepBound`,
  `convexStepBound_two`.
* `\label{monoton}` (lines 369–385): `IsSymmOn`, `IsLoewnerAntitoneOn`, `IsLoewnerConvexOn`,
  `isLoewnerAntitoneOn_iff_forall_fderiv_nonpos`, `isLoewnerConvexOn_iff_forall_fderiv_le`.

## Formalization Notes

* **Step-bound constant in `\label{mainsemidefishunt}` (line 334) and `Remark` (line 507)**:
  Solving `a + K (a / (4C)) ≥ b + a / (4C)` at `C = n - 1` gives `K ≥ ⌈4(n - 1)b / a⌉ - 4n + 5`.
  Lines 334 and 507 write `- 4n - 3` (off by `8`, failing at `n = 2, a = 1, b = 3`).
  `convexStepBound` uses `- 4 * n + 5`, recovering `convexStepBound 2 a b = uniqStepBound a b`.
-/

public section

namespace Papers.arxiv_2411_00482

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder Topology

/-! ### Cones, Parameter Boxes, Basis Vectors, and Finite Test Grids -/

section GridPrimitives

/-- The strictly positive orthant `ℝ^n_+ = {γ : Fin n → ℝ | ∀ i, 0 < γ i}`. -/
def posOrthant (n : ℕ) : Set (Fin n → ℝ) := {γ | ∀ i, 0 < γ i}
theorem posOrthant_def (n : ℕ) : posOrthant n = {γ | ∀ i, 0 < γ i} := by rfl
@[simp, grind =] theorem mem_posOrthant {n : ℕ} {γ : Fin n → ℝ} :
    γ ∈ posOrthant n ↔ ∀ i, 0 < γ i := by rfl

/-- The strictly positive orthant `posOrthant n` is open in `Fin n → ℝ`. -/
theorem isOpen_posOrthant (n : ℕ) : IsOpen (posOrthant n) := by
  have heq : posOrthant n = ⋂ i : Fin n, (fun γ : Fin n → ℝ ↦ γ i) ⁻¹' Set.Ioi (0 : ℝ) := by
    ext γ; simp
  rw [heq]; exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)

/-- The strictly positive orthant `posOrthant n` is convex over `ℝ`. -/
theorem convex_posOrthant (n : ℕ) : Convex ℝ (posOrthant n) := by
  intro x hx y hy u v hu hv huv i
  simp only [mem_posOrthant, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [zero_add] at huv; subst huv; simpa using hy i
  · exact add_pos_of_pos_of_nonneg (mul_pos hu_pos (hx i)) (mul_nonneg hv (hy i).le)

/-- The compact coordinate box `[a, b]^n = {γ : Fin n → ℝ | ∀ i, a ≤ γ i ∧ γ i ≤ b}`. -/
def box (n : ℕ) (a b : ℝ) : Set (Fin n → ℝ) := {γ | ∀ i, a ≤ γ i ∧ γ i ≤ b}
theorem box_def (n : ℕ) (a b : ℝ) : box n a b = {γ | ∀ i, a ≤ γ i ∧ γ i ≤ b} := by rfl
@[simp, grind =] theorem mem_box {n : ℕ} {a b : ℝ} {γ : Fin n → ℝ} :
    γ ∈ box n a b ↔ ∀ i, a ≤ γ i ∧ γ i ≤ b := by rfl

private lemma box_eq_univ_pi (n : ℕ) (a b : ℝ) :
    box n a b = Set.univ.pi fun _ : Fin n ↦ Set.Icc a b := by
  ext γ; simp only [mem_box, Set.mem_univ_pi, Set.mem_Icc]

/-- The coordinate box `box n a b` is compact. -/
theorem isCompact_box (n : ℕ) (a b : ℝ) : IsCompact (box n a b) := by
  rw [box_eq_univ_pi]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The coordinate box `box n a b` is closed. -/
theorem isClosed_box (n : ℕ) (a b : ℝ) : IsClosed (box n a b) := (isCompact_box n a b).isClosed

/-- For `a ≤ b`, the coordinate box `box n a b` is nonempty. -/
theorem box_nonempty {n : ℕ} {a b : ℝ} (hab : a ≤ b) : (box n a b).Nonempty := by
  exact ⟨fun _ ↦ a, fun _ ↦ ⟨le_rfl, hab⟩⟩

/-- The coordinate box `box n a b` is convex over `ℝ`. -/
theorem convex_box (n : ℕ) (a b : ℝ) : Convex ℝ (box n a b) := by
  rw [box_eq_univ_pi]; exact convex_pi fun _ _ ↦ convex_Icc a b

/-- Whenever `0 < a`, `box n a b` lies inside `posOrthant n`. -/
theorem box_subset_posOrthant {n : ℕ} {a b : ℝ} (ha : 0 < a) : box n a b ⊆ posOrthant n := by
  exact fun _ hγ i ↦ ha.trans_le (hγ i).1

/-- The `j`-th standard basis vector `e_j : Fin n → ℝ`. -/
noncomputable def stdBasis (n : ℕ) (j : Fin n) : Fin n → ℝ := Pi.single j 1
theorem stdBasis_def (n : ℕ) (j : Fin n) : stdBasis n j = Pi.single j 1 := by rfl
@[simp, grind =] theorem stdBasis_self {n : ℕ} (j : Fin n) : stdBasis n j j = 1 := by
  exact Pi.single_eq_same j 1
/-- Off-diagonal coordinate evaluation `stdBasis n j i = 0` for `i ≠ j`. -/
theorem stdBasis_ne {n : ℕ} {j i : Fin n} (h : i ≠ j) : stdBasis n j i = 0 := by
  exact Pi.single_eq_of_ne h 1
theorem stdBasis_apply {n : ℕ} (j i : Fin n) : stdBasis n j i = if i = j then 1 else 0 := by
  exact Pi.single_apply j (1 : ℝ) i

/-- The complementary basis vector `e'_j = 1 - e_j : Fin n → ℝ` (`0` at `j`, `1` at `i ≠ j`). -/
noncomputable def negStdBasis (n : ℕ) (j : Fin n) : Fin n → ℝ := (fun _ ↦ 1) - stdBasis n j
theorem negStdBasis_def (n : ℕ) (j : Fin n) :
    negStdBasis n j = (fun _ ↦ 1) - stdBasis n j := by rfl
@[simp, grind =] theorem negStdBasis_self {n : ℕ} (j : Fin n) : negStdBasis n j j = 0 := by
  simp [negStdBasis_def]
/-- Off-diagonal coordinate evaluation `negStdBasis n j i = 1` for `i ≠ j`. -/
theorem negStdBasis_ne {n : ℕ} {j i : Fin n} (h : i ≠ j) : negStdBasis n j i = 1 := by
  simp [negStdBasis_def, stdBasis_ne h]
theorem negStdBasis_apply {n : ℕ} (j i : Fin n) : negStdBasis n j i = if i = j then 0 else 1 := by
  by_cases h : i = j
  · subst h; simp
  · simp [h, negStdBasis_ne h]

/-- Every coordinate of `negStdBasis n j` is nonnegative (`0 ≤ e'_j`). -/
theorem negStdBasis_nonneg {n : ℕ} (j : Fin n) : 0 ≤ negStdBasis n j := fun i ↦ by
  rw [negStdBasis_apply]; split_ifs <;> norm_num

/-- Finite-grid evaluation point `z_{j, k} = (a / 2) e'_j + (a + k (a / (4 C))) e_j`. -/
noncomputable def evalPoint (n : ℕ) (a C : ℝ) (j : Fin n) (k : ℕ) : Fin n → ℝ :=
  (a / 2) • negStdBasis n j + (a + (k : ℝ) * (a / (4 * C))) • stdBasis n j
theorem evalPoint_def (n : ℕ) (a C : ℝ) (j : Fin n) (k : ℕ) : evalPoint n a C j k =
    (a / 2) • negStdBasis n j + (a + (k : ℝ) * (a / (4 * C))) • stdBasis n j := by rfl
@[simp, grind =] theorem evalPoint_self {n : ℕ} (a C : ℝ) (j : Fin n) (k : ℕ) :
    evalPoint n a C j k j = a + (k : ℝ) * (a / (4 * C)) := by simp [evalPoint_def]
/-- Off-diagonal coordinate evaluation `evalPoint n a C j k i = a / 2` for `i ≠ j`. -/
theorem evalPoint_ne {n : ℕ} (a C : ℝ) {j i : Fin n} (h : i ≠ j) (k : ℕ) :
    evalPoint n a C j k i = a / 2 := by simp [evalPoint_def, negStdBasis_ne h, stdBasis_ne h]

/-- For `0 < a` and `0 < C`, `evalPoint n a C j k` belongs to `posOrthant n`. -/
theorem evalPoint_mem_posOrthant {n : ℕ} {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (j : Fin n) (k : ℕ) : evalPoint n a C j k ∈ posOrthant n := fun i ↦ by
  by_cases h : i = j
  · subst h; rw [evalPoint_self]; exact add_pos_of_pos_of_nonneg ha (by positivity)
  · rw [evalPoint_ne a C h k]; positivity

/-- Finite-grid test direction `d_j = ((2 b - a) / a * C) e'_j - (1 / 2) e_j`. -/
noncomputable def testDir (n : ℕ) (a b C : ℝ) (j : Fin n) : Fin n → ℝ :=
  ((2 * b - a) / a * C) • negStdBasis n j - (1 / 2 : ℝ) • stdBasis n j
theorem testDir_def (n : ℕ) (a b C : ℝ) (j : Fin n) : testDir n a b C j =
    ((2 * b - a) / a * C) • negStdBasis n j - (1 / 2 : ℝ) • stdBasis n j := by rfl
@[simp, grind =] theorem testDir_self {n : ℕ} (a b C : ℝ) (j : Fin n) :
    testDir n a b C j j = -(1 / 2 : ℝ) := by simp [testDir_def]
/-- Off-diagonal coordinate evaluation `testDir n a b C j i = (2 b - a) / a * C` for `i ≠ j`. -/
theorem testDir_ne {n : ℕ} (a b C : ℝ) {j i : Fin n} (h : i ≠ j) :
    testDir n a b C j i = (2 * b - a) / a * C := by
  simp [testDir_def, negStdBasis_ne h, stdBasis_ne h]

/-- Step-count upper bound `K = max(⌈4 b / a⌉ - 3, 2)` for the uniqueness criterion (`C = 1`). -/
noncomputable def uniqStepBound (a b : ℝ) : ℕ := max (Int.toNat (⌈4 * b / a⌉ - 3)) 2
theorem uniqStepBound_def (a b : ℝ) :
    uniqStepBound a b = max (Int.toNat (⌈4 * b / a⌉ - 3)) 2 := by rfl

/-- `uniqStepBound a b` is always at least `2`. -/
theorem two_le_uniqStepBound (a b : ℝ) : 2 ≤ uniqStepBound a b := by exact le_max_right _ _

/-- Repaired step-count upper bound `K = max(⌈4 (n - 1) b / a⌉ - 4 n + 5, 2)` (`C = n - 1`). -/
noncomputable def convexStepBound (n : ℕ) (a b : ℝ) : ℕ :=
  max (Int.toNat (⌈4 * ((n : ℝ) - 1) * b / a⌉ - 4 * (n : ℤ) + 5)) 2
theorem convexStepBound_def (n : ℕ) (a b : ℝ) : convexStepBound n a b =
    max (Int.toNat (⌈4 * ((n : ℝ) - 1) * b / a⌉ - 4 * (n : ℤ) + 5)) 2 := by rfl

/-- `convexStepBound n a b` is always at least `2`. -/
theorem two_le_convexStepBound (n : ℕ) (a b : ℝ) : 2 ≤ convexStepBound n a b := by
  exact le_max_right _ _

/-- At dimension `n = 2` (`C = n - 1 = 1`), `convexStepBound 2 a b` equals `uniqStepBound a b`. -/
@[simp, grind =] theorem convexStepBound_two (a b : ℝ) :
    convexStepBound 2 a b = uniqStepBound a b := by
  rw [convexStepBound_def, uniqStepBound_def]
  have hreal : 4 * (((2 : ℕ) : ℝ) - 1) * b / a = 4 * b / a := by push_cast; ring
  rw [hreal]; congr 2; omega

end GridPrimitives

/-! ### Spectral–Loewner Bridge for Real Symmetric Matrices -/

section SpectralLoewnerBridge

private lemma dotProduct_self_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

/-- For real symmetric matrices `A, B`, `A ≤ B` holds iff `v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v)` for all
vectors `v`. -/
theorem le_iff_dotProduct_le {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) : A ≤ B ↔ ∀ v : ι → ℝ, v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v) := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hBA : (B - A).IsHermitian :=
    (Matrix.isHermitian_iff_isSymm.mpr hB).sub (Matrix.isHermitian_iff_isSymm.mpr hA)
  simp only [hBA, true_and, star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]

/-- Largest real eigenvalue of a real symmetric `m × m` matrix when `0 < m`. -/
noncomputable def symmMaxEigenvalue {m : ℕ} (hm : 0 < m) {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsSymm) : ℝ :=
  let _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  (Matrix.isHermitian_iff_isSymm.mpr hA).maxEigenvalue
theorem symmMaxEigenvalue_def {m : ℕ} (hm : 0 < m) {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) :
    symmMaxEigenvalue hm hA = @Matrix.IsHermitian.maxEigenvalue ℝ (Fin m) _ _ _
      (Fin.pos_iff_nonempty.mp hm) A (Matrix.isHermitian_iff_isSymm.mpr hA) := by rfl
@[simp, grind =] theorem symmMaxEigenvalue_eq_maxEigenvalue {m : ℕ} [Nonempty (Fin m)] (hm : 0 < m)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) :
    symmMaxEigenvalue hm hA = (Matrix.isHermitian_iff_isSymm.mpr hA).maxEigenvalue := by rfl

private lemma unit_eigenvector_dotProduct_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (i : ι) :
    (hM.eigenvectorBasis i).ofLp ⬝ᵥ (hM.eigenvectorBasis i).ofLp = 1 := by
  have h1 : ‖hM.eigenvectorBasis i‖ ^ 2 = (1 : ℝ) ^ 2 := by rw [hM.eigenvectorBasis.norm_eq_one]
  rw [EuclideanSpace.norm_sq_eq] at h1; simpa [dotProduct, Real.norm_eq_abs, sq] using h1

section NonemptyIndex

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- For symmetric `A` on a nonempty finite index type, `A ≤ 0` iff `λ_max(A) ≤ 0`. -/
theorem le_zero_iff_maxEigenvalue_nonpos {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    A ≤ 0 ↔ (Matrix.isHermitian_iff_isSymm.mpr hA).maxEigenvalue ≤ 0 := by
  have hAh : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  rw [Matrix.le_iff, zero_sub, hAh.neg.posSemidef_iff_minEigenvalue_nonneg, hAh.minEigenvalue_neg,
    neg_nonneg]

/-- For symmetric `A` on a nonempty finite index type, `¬ (A ≤ 0)` iff `0 < λ_max(A)`. -/
theorem not_le_zero_iff_maxEigenvalue_pos {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    ¬ (A ≤ 0) ↔ 0 < (Matrix.isHermitian_iff_isSymm.mpr hA).maxEigenvalue := by
  rw [le_zero_iff_maxEigenvalue_nonpos hA, not_le]

/-- Monotonicity of `maxEigenvalue` with respect to the Loewner partial order. -/
theorem maxEigenvalue_le_maxEigenvalue_of_le {A B : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hAB : A ≤ B) :
    (Matrix.isHermitian_iff_isSymm.mpr hA).maxEigenvalue ≤
      (Matrix.isHermitian_iff_isSymm.mpr hB).maxEigenvalue := by
  have hAh : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  have hBh : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB
  have hpsd := (hBh.sub hAh).posSemidef_iff_minEigenvalue_nonneg.mp hAB
  have hadd := hBh.neg.le_minEigenvalue_add (hBh.sub hAh)
  rw [(hBh.neg.add (hBh.sub hAh)).minEigenvalue_congr (by abel : -B + (B - A) = -A) hAh.neg,
    hBh.minEigenvalue_neg, hAh.minEigenvalue_neg] at hadd
  exact neg_le_neg_iff.mp ((le_add_of_nonneg_right hpsd).trans hadd)

/-- For symmetric `A` on a nonempty finite index type, `|λ_max(A)| ≤ ‖A‖`. -/
theorem abs_maxEigenvalue_le_l2_opNorm_of_isSymm {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    |(Matrix.isHermitian_iff_isSymm.mpr hA).maxEigenvalue| ≤ ‖A‖ := by
  rw [(Matrix.isHermitian_iff_isSymm.mpr hA).l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue]
  exact le_max_right _ _

/-- For symmetric `A` on a nonempty finite index type, `λ_max(A) ≤ ‖A‖`. -/
theorem maxEigenvalue_le_l2_opNorm_of_isSymm {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (Matrix.isHermitian_iff_isSymm.mpr hA).maxEigenvalue ≤ ‖A‖ :=
  (le_abs_self _).trans (abs_maxEigenvalue_le_l2_opNorm_of_isSymm hA)

/-- Nonnegative scalar homogeneity of `maxEigenvalue`: for `0 ≤ c`, `λ_max(c • A) = c * λ_max(A)`.
-/
theorem maxEigenvalue_smul_of_nonneg {A : Matrix ι ι ℝ} (hA : A.IsSymm) {c : ℝ} (hc : 0 ≤ c) :
    (Matrix.isHermitian_iff_isSymm.mpr (hA.smul c)).maxEigenvalue =
      c * (Matrix.isHermitian_iff_isSymm.mpr hA).maxEigenvalue := by
  have hAh : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  have hCAh : (c • A).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (hA.smul c)
  apply le_antisymm
  · obtain ⟨i, hi⟩ := hCAh.isGreatest_range_eigenvalues_maxEigenvalue.1
    let u : ι → ℝ := (hCAh.eigenvectorBasis i).ofLp
    have hu1 : u ⬝ᵥ u = 1 := unit_eigenvector_dotProduct_self hCAh i
    have heig : hCAh.maxEigenvalue = u ⬝ᵥ ((c • A) *ᵥ u) := by
      rw [hCAh.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hi, hu1, mul_one]
    rw [heig, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      ((hAh.dotProduct_le_maxEigenvalue_mul u).trans_eq (by rw [hu1, mul_one])) hc
  · obtain ⟨i, hi⟩ := hAh.isGreatest_range_eigenvalues_maxEigenvalue.1
    let u : ι → ℝ := (hAh.eigenvectorBasis i).ofLp
    have hu1 : u ⬝ᵥ u = 1 := unit_eigenvector_dotProduct_self hAh i
    have heig : c * hAh.maxEigenvalue = u ⬝ᵥ ((c • A) *ᵥ u) := by
      rw [Matrix.smul_mulVec, hAh.mulVec_eigenvectorBasis i, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, hi, hu1, mul_one]
    rw [heig]; exact (hCAh.dotProduct_le_maxEigenvalue_mul u).trans_eq (by rw [hu1, mul_one])

/-- **Spectral-norm / Loewner sandwich equivalence**: for symmetric `A, B` on a nonempty finite
index type, `‖B - A‖ ≤ δ` holds iff `A - δ • 1 ≤ B` and `B ≤ A + δ • 1`. -/
theorem norm_sub_le_iff_loewner_sandwich {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    {δ : ℝ} : ‖B - A‖ ≤ δ ↔ A - δ • (1 : Matrix ι ι ℝ) ≤ B ∧ B ≤ A + δ • (1 : Matrix ι ι ℝ) := by
  have hM : (B - A).IsHermitian :=
    (Matrix.isHermitian_iff_isSymm.mpr hB).sub (Matrix.isHermitian_iff_isSymm.mpr hA)
  have hAsym_sub : (A - δ • (1 : Matrix ι ι ℝ)).IsSymm := hA.sub (Matrix.isSymm_one.smul δ)
  have hAsym_add : (A + δ • (1 : Matrix ι ι ℝ)).IsSymm := hA.add (Matrix.isSymm_one.smul δ)
  constructor
  · intro hnorm
    rw [hM.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue, max_le_iff, abs_le, abs_le] at hnorm
    refine ⟨(le_iff_dotProduct_le hAsym_sub hB).mpr fun v ↦ ?_,
      (le_iff_dotProduct_le hB hAsym_add).mpr fun v ↦ ?_⟩
    · have h3 := (mul_le_mul_of_nonneg_right hnorm.1.1 (dotProduct_self_nonneg v)).trans
        (hM.minEigenvalue_mul_dotProduct_le v)
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul] at h3 ⊢; linarith
    · have h3 := (hM.dotProduct_le_maxEigenvalue_mul v).trans
        (mul_le_mul_of_nonneg_right hnorm.2.2 (dotProduct_self_nonneg v))
      simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h3 ⊢; linarith
  · rintro ⟨hlow_loew, hhigh_loew⟩
    rw [hM.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue, max_le_iff, abs_le, abs_le]
    have hmin_le_max := hM.minEigenvalue_le_maxEigenvalue
    obtain ⟨imin, himin⟩ := hM.isLeast_range_eigenvalues_minEigenvalue.1
    let umin : ι → ℝ := (hM.eigenvectorBasis imin).ofLp
    have humin1 : umin ⬝ᵥ umin = 1 := unit_eigenvector_dotProduct_self hM imin
    have hq_min := (le_iff_dotProduct_le hAsym_sub hB).mp hlow_loew umin
    have hmin_ge : -δ ≤ hM.minEigenvalue := by
      have hexp : umin ⬝ᵥ (B *ᵥ umin) - umin ⬝ᵥ ((A - δ • (1 : Matrix ι ι ℝ)) *ᵥ umin) =
          hM.minEigenvalue + δ := by
        calc umin ⬝ᵥ (B *ᵥ umin) - umin ⬝ᵥ ((A - δ • (1 : Matrix ι ι ℝ)) *ᵥ umin)
            = umin ⬝ᵥ ((B - A) *ᵥ umin) + δ * (umin ⬝ᵥ umin) := by
                simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
                  dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
          _ = hM.minEigenvalue + δ := by
                rw [hM.mulVec_eigenvectorBasis imin, dotProduct_smul, smul_eq_mul, himin, humin1,
                  mul_one, mul_one]
      linarith [hexp ▸ sub_nonneg.mpr hq_min]
    obtain ⟨imax, himax⟩ := hM.isGreatest_range_eigenvalues_maxEigenvalue.1
    let umax : ι → ℝ := (hM.eigenvectorBasis imax).ofLp
    have humax1 : umax ⬝ᵥ umax = 1 := unit_eigenvector_dotProduct_self hM imax
    have hq_max := (le_iff_dotProduct_le hB hAsym_add).mp hhigh_loew umax
    have hmax_le : hM.maxEigenvalue ≤ δ := by
      have hexp : umax ⬝ᵥ ((A + δ • (1 : Matrix ι ι ℝ)) *ᵥ umax) - umax ⬝ᵥ (B *ᵥ umax) =
          δ - hM.maxEigenvalue := by
        calc umax ⬝ᵥ ((A + δ • (1 : Matrix ι ι ℝ)) *ᵥ umax) - umax ⬝ᵥ (B *ᵥ umax)
            = δ * (umax ⬝ᵥ umax) - umax ⬝ᵥ ((B - A) *ᵥ umax) := by
                simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
                  Matrix.one_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul,
                  smul_eq_mul]; ring
          _ = δ - hM.maxEigenvalue := by
                rw [hM.mulVec_eigenvectorBasis imax, dotProduct_smul, smul_eq_mul, himax, humax1,
                  mul_one, mul_one]
      linarith [hexp ▸ sub_nonneg.mpr hq_max]
    exact ⟨⟨hmin_ge, hmin_le_max.trans hmax_le⟩, ⟨hmin_ge.trans hmin_le_max, hmax_le⟩⟩

end NonemptyIndex

/-- For symmetric `A : Matrix (Fin m) (Fin m) ℝ` (`0 < m`), `¬ (A ≤ 0)` iff
`0 < symmMaxEigenvalue hm hA`. -/
theorem not_le_zero_iff_symmMaxEigenvalue_pos {m : ℕ} (hm : 0 < m)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) : ¬ (A ≤ 0) ↔ 0 < symmMaxEigenvalue hm hA := by
  let _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm; exact not_le_zero_iff_maxEigenvalue_pos hA

/-- Monotonicity of `symmMaxEigenvalue` with respect to the Loewner partial order. -/
theorem symmMaxEigenvalue_le_of_le {m : ℕ} (hm : 0 < m)
    {A B : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (hAB : A ≤ B) :
    symmMaxEigenvalue hm hA ≤ symmMaxEigenvalue hm hB := by
  let _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  exact maxEigenvalue_le_maxEigenvalue_of_le hA hB hAB

/-- For symmetric `A : Matrix (Fin m) (Fin m) ℝ` (`0 < m`), `symmMaxEigenvalue hm hA ≤ ‖A‖`. -/
theorem symmMaxEigenvalue_le_l2_opNorm {m : ℕ} (hm : 0 < m)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) : symmMaxEigenvalue hm hA ≤ ‖A‖ := by
  let _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  exact maxEigenvalue_le_l2_opNorm_of_isSymm hA

/-- Nonnegative scalar homogeneity of `symmMaxEigenvalue`: for `0 ≤ c`,
`symmMaxEigenvalue hm (hA.smul c) = c * symmMaxEigenvalue hm hA`. -/
theorem symmMaxEigenvalue_smul_of_nonneg {m : ℕ} (hm : 0 < m)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) {c : ℝ} (hc : 0 ≤ c) :
    symmMaxEigenvalue hm (hA.smul c) = c * symmMaxEigenvalue hm hA := by
  let _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm; exact maxEigenvalue_smul_of_nonneg hA hc

/-- The largest eigenvalue of the `m × m` identity matrix (`0 < m`) is `1`. -/
theorem symmMaxEigenvalue_one {m : ℕ} (hm : 0 < m) :
    symmMaxEigenvalue hm (Matrix.isSymm_one : (1 : Matrix (Fin m) (Fin m) ℝ).IsSymm) = 1 := by
  let _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  rw [symmMaxEigenvalue_eq_maxEigenvalue]
  exact (congrArg Matrix.IsHermitian.maxEigenvalue
    (Subsingleton.elim _ Matrix.isHermitian_one)).trans Matrix.IsHermitian.maxEigenvalue_one

/-- For `0 < m` and `c : ℝ`, the largest eigenvalue of `c • (1 : Matrix (Fin m) (Fin m) ℝ)`
equals `c`. -/
theorem symmMaxEigenvalue_smul_one {m : ℕ} (hm : 0 < m) (c : ℝ) :
    symmMaxEigenvalue hm (Matrix.isSymm_one.smul c) = c := by
  let _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hI : (c • (1 : Matrix (Fin m) (Fin m) ℝ)).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.smul c)
  rw [symmMaxEigenvalue_eq_maxEigenvalue]
  obtain ⟨i, hi⟩ := hI.isGreatest_range_eigenvalues_maxEigenvalue.1
  let u : Fin m → ℝ := (hI.eigenvectorBasis i).ofLp
  have hu1 : u ⬝ᵥ u = 1 := unit_eigenvector_dotProduct_self hI i
  calc hI.maxEigenvalue = hI.maxEigenvalue * (u ⬝ᵥ u) := by rw [hu1, mul_one]
    _ = u ⬝ᵥ (hI.eigenvalues i • u) := by rw [hi, dotProduct_smul, smul_eq_mul, mul_comm]
    _ = u ⬝ᵥ ((c • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ u) := by
        rw [hI.mulVec_eigenvectorBasis i]
    _ = c * (u ⬝ᵥ u) := by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    _ = c := by rw [hu1, mul_one]

/-- **Spectral-norm / Loewner sandwich equivalence** for `Fin m` (`0 < m`): `‖B - A‖ ≤ δ` holds iff
`A - δ • 1 ≤ B` and `B ≤ A + δ • 1`. -/
theorem symm_norm_sub_le_iff_loewner_sandwich {m : ℕ} (hm : 0 < m)
    {A B : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) (hB : B.IsSymm) {δ : ℝ} :
    ‖B - A‖ ≤ δ ↔ A - δ • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ B ∧
      B ≤ A + δ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  let _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  exact norm_sub_le_iff_loewner_sandwich hA hB

end SpectralLoewnerBridge

/-! ### Symmetric, Loewner-Antitone, and Loewner-Convex Matrix Maps -/

section MatrixCalculus

/-- `F` takes real symmetric matrix values at every point of `s`. -/
@[expose] def IsSymmOn {n m : ℕ} (s : Set (Fin n → ℝ))
    (F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ) : Prop := ∀ x ∈ s, (F x).IsSymm
theorem isSymmOn_def {n m : ℕ} (s : Set (Fin n → ℝ))
    (F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ) : IsSymmOn s F = ∀ x ∈ s, (F x).IsSymm := by rfl
@[simp, grind =] theorem isSymmOn_iff {n m : ℕ} {s : Set (Fin n → ℝ)}
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ} : IsSymmOn s F ↔ ∀ x ∈ s, (F x).IsSymm := by rfl

/-- `F` is monotonically non-increasing in the Loewner partial order on `s`. -/
@[expose] def IsLoewnerAntitoneOn {n m : ℕ} (s : Set (Fin n → ℝ))
    (F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ) : Prop := ∀ x ∈ s, ∀ y ∈ s, x ≤ y → F y ≤ F x
theorem isLoewnerAntitoneOn_def {n m : ℕ} (s : Set (Fin n → ℝ))
    (F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ) :
    IsLoewnerAntitoneOn s F = ∀ x ∈ s, ∀ y ∈ s, x ≤ y → F y ≤ F x := by rfl
@[simp, grind =] theorem isLoewnerAntitoneOn_iff {n m : ℕ} {s : Set (Fin n → ℝ)}
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ} :
    IsLoewnerAntitoneOn s F ↔ ∀ x ∈ s, ∀ y ∈ s, x ≤ y → F y ≤ F x := by rfl

/-- `F` is convex in the Loewner partial order on `s`. -/
@[expose] def IsLoewnerConvexOn {n m : ℕ} (s : Set (Fin n → ℝ))
    (F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ t ∈ Set.Icc (0 : ℝ) 1, F ((1 - t) • x + t • y) ≤ (1 - t) • F x + t • F y
theorem isLoewnerConvexOn_def {n m : ℕ} (s : Set (Fin n → ℝ))
    (F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ) : IsLoewnerConvexOn s F =
      ∀ x ∈ s, ∀ y ∈ s, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        F ((1 - t) • x + t • y) ≤ (1 - t) • F x + t • F y := by rfl
@[simp, grind =] theorem isLoewnerConvexOn_iff {n m : ℕ} {s : Set (Fin n → ℝ)}
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ} : IsLoewnerConvexOn s F ↔
      ∀ x ∈ s, ∀ y ∈ s, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        F ((1 - t) • x + t • y) ≤ (1 - t) • F x + t • F y := by rfl

private noncomputable def entryCLM {m : ℕ} (i j : Fin m) : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp] private lemma entryCLM_apply {m : ℕ} (i j : Fin m) (M : Matrix (Fin m) (Fin m) ℝ) :
    entryCLM i j M = M i j := rfl

private noncomputable def quadFormCLM {m : ℕ} (v : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ v ⬝ᵥ (M *ᵥ v)
      map_add' := fun A B ↦ by simp only [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c A ↦ by simp only [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply] }
@[simp] private lemma quadFormCLM_apply {m : ℕ} (v : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ) :
    quadFormCLM v M = v ⬝ᵥ (M *ᵥ v) := rfl

/-- On an open set `s`, if `F` takes symmetric values on `s`, then `fderiv ℝ F x d` is symmetric. -/
theorem isSymm_fderiv_of_isSymmOn {n m : ℕ} {s : Set (Fin n → ℝ)} (hs : IsOpen s)
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ} (hF : IsSymmOn s F)
    {x : Fin n → ℝ} (hx : x ∈ s) (d : Fin n → ℝ) : (fderiv ℝ F x d).IsSymm := by
  by_cases hdiff : DifferentiableAt ℝ F x
  · refine Matrix.IsSymm.ext fun i j ↦ ?_
    let L : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ := entryCLM j i - entryCLM i j
    have hLF : HasFDerivAt (fun y ↦ L (F y)) (L.comp (fderiv ℝ F x)) x :=
      L.hasFDerivAt.comp x hdiff.hasFDerivAt
    have hev : (fun y ↦ L (F y)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hs.mem_nhds hx] with y hy
      change F y j i - F y i j = 0; rw [(hF y hy).apply i j, sub_self]
    have h0 : HasFDerivAt (fun y ↦ L (F y)) (0 : (Fin n → ℝ) →L[ℝ] ℝ) x :=
      (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev
    have heq := DFunLike.congr_fun (hLF.unique h0) d
    change (fderiv ℝ F x d) j i - (fderiv ℝ F x d) i j = 0 at heq; exact sub_eq_zero.mp heq
  · rw [fderiv_zero_of_not_differentiableAt hdiff, zero_apply]; exact Matrix.isSymm_zero

/-- Pointwise Loewner antitonicity on an open set `s` implies `fderiv ℝ F x d ≤ 0` for `0 ≤ d`. -/
theorem fderiv_nonpos_of_isLoewnerAntitoneOn {n m : ℕ} {s : Set (Fin n → ℝ)} (hs : IsOpen s)
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ} (hF_symm : IsSymmOn s F)
    (hF_anti : IsLoewnerAntitoneOn s F) {x : Fin n → ℝ} (hx : x ∈ s)
    {d : Fin n → ℝ} (hd : 0 ≤ d) : fderiv ℝ F x d ≤ 0 := by
  by_cases hdiff : DifferentiableAt ℝ F x
  · rw [le_iff_dotProduct_le (isSymm_fderiv_of_isSymmOn hs hF_symm hx d) Matrix.isSymm_zero]
    intro v; simp only [Matrix.zero_mulVec, dotProduct_zero]
    let φ : ℝ → ℝ := (fun y ↦ quadFormCLM v (F y)) ∘ fun t ↦ x + t • d
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
    have hF0 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • d) := by
      rw [zero_smul, add_zero]; exact hdiff.hasFDerivAt
    have hφ : HasDerivAt φ (((quadFormCLM v).comp (fderiv ℝ F x)) d) 0 :=
      ((quadFormCLM v).hasFDerivAt.comp (x + (0 : ℝ) • d) hF0).comp_hasDerivAt 0 hline
    have htend := hφ.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ • (φ (0 + t) - φ 0) ≤ 0 := by
      have hcont : Continuous (fun t : ℝ ↦ x + t • d) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • d ∈ s :=
        ((hcont.tendsto' 0 x (by simp)).eventually (hs.mem_nhds hx)).filter_mono nhdsWithin_le_nhds
      filter_upwards [hmem, self_mem_nhdsWithin] with t ht_mem ht_pos
      have hxle : x ≤ x + t • d := fun i ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact le_add_of_nonneg_right (mul_nonneg (le_of_lt ht_pos) (hd i))
      have hFle : φ (0 + t) ≤ φ 0 := by
        simpa only [φ, Function.comp_apply, quadFormCLM_apply, zero_add, zero_smul, add_zero] using
          (le_iff_dotProduct_le (hF_symm _ ht_mem) (hF_symm x hx)).mp
            (hF_anti x hx _ ht_mem hxle) v
      rw [smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt ht_pos)) (sub_nonpos.mpr hFle)
    exact le_of_tendsto htend hev
  · rw [fderiv_zero_of_not_differentiableAt hdiff, zero_apply]

/-- On an open set `s`, if `F` is symmetric and Loewner-antitone on `s`, then `d₁ ≤ d₂` implies
`fderiv ℝ F x d₂ ≤ fderiv ℝ F x d₁`. -/
theorem fderiv_le_fderiv_of_isLoewnerAntitoneOn {n m : ℕ} {s : Set (Fin n → ℝ)} (hs : IsOpen s)
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ} (hF_symm : IsSymmOn s F)
    (hF_anti : IsLoewnerAntitoneOn s F) {x : Fin n → ℝ} (hx : x ∈ s)
    {d₁ d₂ : Fin n → ℝ} (hd : d₁ ≤ d₂) : fderiv ℝ F x d₂ ≤ fderiv ℝ F x d₁ := by
  have hnonpos := fderiv_nonpos_of_isLoewnerAntitoneOn hs hF_symm hF_anti hx (sub_nonneg.mpr hd)
  rw [map_sub] at hnonpos; simpa using add_le_add_right hnonpos (fderiv ℝ F x d₁)

/-- **First-order characterization of Loewner antitonicity**: for a `C¹` symmetric matrix-valued
map `F` on an open convex set `s`, `F` is Loewner-antitone on `s` iff `fderiv ℝ F x d ≤ 0` for all
`x ∈ s` and `0 ≤ d`. -/
theorem isLoewnerAntitoneOn_iff_forall_fderiv_nonpos {n m : ℕ} {s : Set (Fin n → ℝ)}
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s) {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hF_diff : ContDiffOn ℝ 1 F s) (hF_symm : IsSymmOn s F) :
    IsLoewnerAntitoneOn s F ↔ ∀ x ∈ s, ∀ d : Fin n → ℝ, 0 ≤ d → fderiv ℝ F x d ≤ 0 := by
  refine ⟨fun hanti x hx d hd ↦ fderiv_nonpos_of_isLoewnerAntitoneOn hs_open hF_symm hanti hx hd,
    fun hf x hx y hy hxy ↦ ?_⟩
  rw [le_iff_dotProduct_le (hF_symm y hy) (hF_symm x hx)]; intro v
  let φ : ℝ → ℝ := (fun z ↦ quadFormCLM v (F z)) ∘ fun t ↦ x + t • (y - x)
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (y - x) ∈ s := fun t ht ↦
    hs_conv.segment_subset hx hy (by rw [segment_eq_image']; exact Set.mem_image_of_mem _ ht)
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ (((quadFormCLM v).comp (fderiv ℝ F (x + t • (y - x)))) (y - x)) t :=
    fun t ht ↦ by
      have hdF := (hF_diff.contDiffAt (hs_open.mem_nhds (hseg t ht))).differentiableAt one_ne_zero
      have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • (y - x)) (y - x) t := by
        simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
      exact ((quadFormCLM v).hasFDerivAt.comp _ hdF.hasFDerivAt).comp_hasDerivAt t hline
  have hanti_φ : AntitoneOn φ (Set.Icc (0 : ℝ) 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hφ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht' : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
        rw [(hφ_deriv t ht').deriv]
        simpa using (le_iff_dotProduct_le
          (isSymm_fderiv_of_isSymmOn hs_open hF_symm (hseg t ht') (y - x)) Matrix.isSymm_zero).mp
          (hf (x + t • (y - x)) (hseg t ht') (y - x) (sub_nonneg.mpr hxy)) v
  simpa only [φ, Function.comp_apply, quadFormCLM_apply, one_smul, zero_smul, add_zero,
    add_sub_cancel] using
    hanti_φ (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one

/-- **First-order characterization of Loewner convexity**: for a `C¹` symmetric matrix-valued map
`F` on an open convex set `s`, `F` is Loewner-convex on `s` iff `fderiv ℝ F x (y - x) ≤ F y - F x`
for all `x, y ∈ s`. -/
theorem isLoewnerConvexOn_iff_forall_fderiv_le {n m : ℕ} {s : Set (Fin n → ℝ)}
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s) {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hF_diff : ContDiffOn ℝ 1 F s) (hF_symm : IsSymmOn s F) :
    IsLoewnerConvexOn s F ↔ ∀ x ∈ s, ∀ y ∈ s, fderiv ℝ F x (y - x) ≤ F y - F x := by
  have hgat : ∀ v : Fin m → ℝ, ∀ z ∈ s, HasGateauxDerivWithinAt (fun x ↦ quadFormCLM v (F x))
      ((quadFormCLM v).comp (fderiv ℝ F z)) s z := fun v z hz ↦
    (((quadFormCLM v).hasFDerivAt.comp z
      ((hF_diff.contDiffAt (hs_open.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt)
        |>.hasFDerivWithinAt (s := s)).hasGateauxDerivWithinAt
  have hconv_v :
      IsLoewnerConvexOn s F ↔ ∀ v : Fin m → ℝ, ConvexOn ℝ s (fun x ↦ v ⬝ᵥ (F x *ᵥ v)) := by
    refine ⟨fun hconv v ↦ ⟨hs_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩,
      fun hconv x hx y hy t ht ↦ ?_⟩
    · have ha_eq : a = 1 - b := by linarith
      have hcomb_mem : (1 - b) • x + b • y ∈ s := ha_eq ▸ hs_conv hx hy ha hb hab
      have hsym_rhs := ((hF_symm x hx).smul (1 - b)).add ((hF_symm y hy).smul b)
      have hq := (le_iff_dotProduct_le (hF_symm _ hcomb_mem) hsym_rhs).mp
        (hconv x hx y hy b ⟨hb, by linarith⟩) v
      rw [ha_eq]; simpa only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul] using hq
    · have hcomb_mem := hs_conv hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have hsym_rhs := ((hF_symm x hx).smul (1 - t)).add ((hF_symm y hy).smul t)
      rw [le_iff_dotProduct_le (hF_symm _ hcomb_mem) hsym_rhs]; intro v
      simpa only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul] using (hconv v).2 hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  rw [hconv_v]; refine ⟨fun hconv x hx y hy ↦ ?_, fun htan v ↦ ?_⟩
  · rw [le_iff_dotProduct_le (isSymm_fderiv_of_isSymmOn hs_open hF_symm hx (y - x))
      ((hF_symm y hy).sub (hF_symm x hx))]; intro v
    have htan := (hs_conv.convexOn_iff_forall_hasGateauxDerivWithinAt_le (hgat v)).mp
      (hconv v) x hx y hy
    simp only [quadFormCLM_apply, ContinuousLinearMap.comp_apply, Matrix.sub_mulVec,
      dotProduct_sub] at htan ⊢; linarith
  · change ConvexOn ℝ s fun x ↦ quadFormCLM v (F x)
    rw [hs_conv.convexOn_iff_forall_hasGateauxDerivWithinAt_le (hgat v)]; intro x hx y hy
    have hq := (le_iff_dotProduct_le (isSymm_fderiv_of_isSymmOn hs_open hF_symm hx (y - x))
      ((hF_symm y hy).sub (hF_symm x hx))).mp (htan x hx y hy) v
    simp only [quadFormCLM_apply, ContinuousLinearMap.comp_apply, Matrix.sub_mulVec,
      dotProduct_sub] at hq ⊢; linarith

end MatrixCalculus

end Papers.arxiv_2411_00482
