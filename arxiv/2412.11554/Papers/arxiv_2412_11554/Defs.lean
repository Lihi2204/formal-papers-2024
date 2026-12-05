module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungdong Lee, Joshua Bang, Youngrae Kim,
   Hyungwon Choi, Sang-Yun Oh, Joong-Ho Won, "Learning Massive-scale Partial Correlation
   Networks in Clinical Multi-omics Studies with HP-ACCORD", arXiv:2412.11554 (v1),
   https://arxiv.org/abs/2412.11554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.RankOneConvex
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.Matrix.SparsityNorm
public import PaperLib.Analysis.Matrix.SymmVec
public import PaperLib.LinearAlgebra.Matrix.MatrixSpectral
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import PaperLib.Probability.Concentration.HansonWright.Basic
public import PaperLib.Probability.Queueing.HypoexponentialRate
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Matrix.SampleSecondMoment

/-!
# Core Definitions and Bridges for ACCORD and HP-ACCORD

This module defines support operations, column-major vectorization, Kronecker Hessian operators,
ACCORD and CONCORD objectives, reparameterizations, partial correlation estimators,
Karush-Kuhn-Tucker conditions, general position predicates, forward-backward splitting operators,
extended pseudo-BIC criterion, support-constrained / oracle / debiased estimators,
irrepresentability condition, model complexity quantities, and Bregman restricted strong convexity
cones from arXiv:2412.11554v1 on canonical Mathlib/TauCeti/PaperLib matrix and covariance
carriers, using standard Lean axioms.
-/

public section

namespace Matrix

/-- Compatibility alias for `PaperLib.Matrix.frobNorm` preserving public theorem signatures. -/
noncomputable abbrev frobNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ℝ := PaperLib.Matrix.frobNorm A

/-- Compatibility alias for `PaperLib.Matrix.maxSingularValue` preserving public signatures. -/
noncomputable abbrev maxSingularValue {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) : ℝ := PaperLib.Matrix.maxSingularValue A

theorem frobNorm_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    A.frobNorm = Real.sqrt (∑ i, ∑ j, (A i j) ^ 2) := PaperLib.Matrix.frobNorm_def A

theorem frobNorm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    A.frobNorm ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := PaperLib.Matrix.frobNorm_sq_eq_sum_sq A

theorem frobNorm_sq_eq_sum_row_norm_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    A.frobNorm ^ 2 = ∑ i, ‖PaperLib.Matrix.rowVec A i‖ ^ 2 :=
  PaperLib.Matrix.frobNorm_sq_eq_sum_row_norm_sq A

theorem frobNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ A.frobNorm := PaperLib.Matrix.frobNorm_nonneg A

theorem frobNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    (0 : Matrix m n ℝ).frobNorm = 0 := PaperLib.Matrix.frobNorm_zero

theorem frobNorm_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) (A : Matrix m n ℝ) :
    (c • A).frobNorm = |c| * A.frobNorm := PaperLib.Matrix.frobNorm_smul c A

theorem frobNorm_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    A.frobNorm = 0 ↔ A = 0 := PaperLib.Matrix.frobNorm_eq_zero_iff A

open scoped Matrix.Norms.Frobenius in
theorem frobNorm_eq_frobenius_norm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    A.frobNorm = ‖A‖ := PaperLib.Matrix.frobNorm_eq_frobenius_norm A

end Matrix

namespace Papers.arxiv_2412_11554

open scoped BigOperators NNReal Matrix

section DiagAndDomain
variable {p : ℕ}

theorem diagPart_apply (M : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    M.diagPart i j = if i = j then M i i else 0 := by
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem diagPart_add (A B : Matrix (Fin p) (Fin p) ℝ) :
    (A + B).diagPart = A.diagPart + B.diagPart := by
  ext i j; by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem diagPart_sub (A B : Matrix (Fin p) (Fin p) ℝ) :
    (A - B).diagPart = A.diagPart - B.diagPart := by
  ext i j; by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem diagPart_smul (c : ℝ) (M : Matrix (Fin p) (Fin p) ℝ) :
    (c • M).diagPart = c • M.diagPart := by
  ext i j; by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem diagPart_transpose (M : Matrix (Fin p) (Fin p) ℝ) : M.diagPartᵀ = M.diagPart := by
  ext i j; by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

theorem diagPart_diagPart (M : Matrix (Fin p) (Fin p) ℝ) : M.diagPart.diagPart = M.diagPart := by
  ext i j; by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem diagPart_mul_apply (M N : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    (M.diagPart * N) i j = M i i * N i j := by
  rw [Matrix.diagPart_def, Matrix.diagonal_mul]; rfl

theorem mul_diagPart_apply (M N : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    (M * N.diagPart) i j = M i j * N j j := by
  rw [Matrix.diagPart_def, Matrix.mul_diagonal]; rfl

theorem offDiagPart_apply (M : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    M.offDiagPart i j = if i = j then 0 else M i j := by
  by_cases h : i = j
  · subst h; simp [Matrix.offDiagPart_apply_diag]
  · simp [h]

theorem offDiagPart_eq_sub_diagPart (M : Matrix (Fin p) (Fin p) ℝ) :
    M.offDiagPart = M - M.diagPart := by
  ext i j; by_cases h : i = j
  · subst h; simp [Matrix.offDiagPart_apply_diag]
  · simp [h]

theorem diagPart_add_offDiagPart (M : Matrix (Fin p) (Fin p) ℝ) :
    M.diagPart + M.offDiagPart = M := by
  rw [offDiagPart_eq_sub_diagPart, add_sub_cancel]

/-- Essential domain of the ACCORD risk consisting of matrices with strictly positive diagonal. -/
def accordDom (p : ℕ) : Set (Matrix (Fin p) (Fin p) ℝ) := {Ω | ∀ i : Fin p, 0 < Ω i i}

theorem accordDom_def (p : ℕ) : accordDom p = {Ω | ∀ i : Fin p, 0 < Ω i i} := by rfl

@[simp] theorem mem_accordDom_iff {Ω : Matrix (Fin p) (Fin p) ℝ} :
    Ω ∈ accordDom p ↔ ∀ i : Fin p, 0 < Ω i i := by rfl

theorem one_mem_accordDom (p : ℕ) : (1 : Matrix (Fin p) (Fin p) ℝ) ∈ accordDom p :=
  fun _ ↦ by simp

theorem PosDef.mem_accordDom {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosDef) :
    M ∈ accordDom p := fun _ ↦ hM.diag_pos

theorem convex_accordDom (p : ℕ) : Convex ℝ (accordDom p) := by
  intro A hA B hB a b ha hb hab i
  simp only [mem_accordDom_iff] at hA hB; change 0 < a * A i i + b * B i i
  rcases lt_or_eq_of_le ha with ha' | rfl
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hA i)) (mul_nonneg hb (hB i).le)
  · rw [zero_add] at hab; subst hab; simp [hB i]

theorem det_diagPart_pos {Ω : Matrix (Fin p) (Fin p) ℝ} (hΩ : Ω ∈ accordDom p) :
    0 < Ω.diagPart.det := by rw [Matrix.det_diagPart]; exact Finset.prod_pos fun i _ ↦ hΩ i

theorem inv_diagPart_of_mem_accordDom {Ω : Matrix (Fin p) (Fin p) ℝ} (hΩ : Ω ∈ accordDom p) :
    Ω.diagPart⁻¹ = Matrix.diagonal (fun i ↦ (Ω i i)⁻¹) := by
  apply Matrix.inv_eq_right_inv; rw [Matrix.diagPart_def]
  ext i j; rw [Matrix.mul_diagonal]; by_cases h : i = j
  · subst h; simp [Matrix.diag_apply, mul_inv_cancel₀ (ne_of_gt (hΩ i))]
  · simp [h, Matrix.one_apply_ne h]

theorem inv_diagPart_apply {Ω : Matrix (Fin p) (Fin p) ℝ} (hΩ : Ω ∈ accordDom p) (i j : Fin p) :
    Ω.diagPart⁻¹ i j = if i = j then (Ω i i)⁻¹ else 0 := by
  rw [inv_diagPart_of_mem_accordDom hΩ, Matrix.diagonal_apply]

theorem log_det_diagPart_eq_sum_log {Ω : Matrix (Fin p) (Fin p) ℝ} (hΩ : Ω ∈ accordDom p) :
    Real.log Ω.diagPart.det = ∑ i : Fin p, Real.log (Ω i i) := by
  rw [Matrix.det_diagPart, Real.log_prod fun i _ ↦ ne_of_gt (hΩ i)]

end DiagAndDomain

section Norms
variable {m n : Type*} [Fintype m] [Fintype n]

theorem entryL1Norm_one (p : ℕ) :
    Matrix.entryL1Norm (1 : Matrix (Fin p) (Fin p) ℝ) = p := by
  simp only [Matrix.entryL1Norm_def, Matrix.one_apply]
  have h : ∀ i : Fin p, (∑ j : Fin p, |(if i = j then (1 : ℝ) else 0)|) = 1 := fun i ↦ by
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp)]; simp
  simp [h]

/-- Entrywise `ℓ₁` seminorm restricted to an index subset `S`. -/
def entryL1NormOn {m' n' : Type*} (S : Finset (m' × n')) (M : Matrix m' n' ℝ) : ℝ :=
  ∑ ij ∈ S, |M ij.1 ij.2|

theorem entryL1NormOn_def {m' n' : Type*} (S : Finset (m' × n')) (M : Matrix m' n' ℝ) :
    entryL1NormOn S M = ∑ ij ∈ S, |M ij.1 ij.2| := by rfl
@[simp] theorem entryL1NormOn_empty {m' n' : Type*} (M : Matrix m' n' ℝ) :
    entryL1NormOn (∅ : Finset (m' × n')) M = 0 := by simp [entryL1NormOn]
@[simp] theorem entryL1NormOn_zero {m' n' : Type*} (S : Finset (m' × n')) :
    entryL1NormOn S (0 : Matrix m' n' ℝ) = 0 := by simp [entryL1NormOn]
@[simp] theorem entryL1NormOn_univ (M : Matrix m n ℝ) :
    entryL1NormOn Finset.univ M = M.entryL1Norm := by
  rw [entryL1NormOn, Matrix.entryL1Norm_def, ← Finset.univ_product_univ, Finset.sum_product]
theorem entryL1NormOn_nonneg {m' n' : Type*} (S : Finset (m' × n')) (M : Matrix m' n' ℝ) :
    0 ≤ entryL1NormOn S M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
@[simp] theorem entryL1NormOn_neg {m' n' : Type*} (S : Finset (m' × n')) (M : Matrix m' n' ℝ) :
    entryL1NormOn S (-M) = entryL1NormOn S M := by simp [entryL1NormOn]
theorem entryL1NormOn_add_le {m' n' : Type*} (S : Finset (m' × n')) (A B : Matrix m' n' ℝ) :
    entryL1NormOn S (A + B) ≤ entryL1NormOn S A + entryL1NormOn S B := by
  simp only [entryL1NormOn, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ abs_add_le _ _
theorem entryL1NormOn_add_compl {p : ℕ} (S : Finset (Fin p × Fin p))
    (M : Matrix (Fin p) (Fin p) ℝ) :
    entryL1NormOn S M + entryL1NormOn Sᶜ M = M.entryL1Norm := by
  rw [entryL1NormOn, entryL1NormOn, Finset.sum_add_sum_compl, ← entryL1NormOn_def,
    entryL1NormOn_univ]

theorem frobInner_eq_trace_transpose_mul (A B : Matrix m n ℝ) :
    Matrix.frobInner A B = (Aᵀ * B).trace := by
  rw [Matrix.frobInner_eq_sum]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

theorem frobNorm_sq_eq_frobInner (M : Matrix m n ℝ) : M.frobNorm ^ 2 = Matrix.frobInner M M := by
  rw [Matrix.frobNorm_sq_eq_sum_sq, Matrix.frobInner_eq_sum]; simp_rw [sq]

theorem frobNorm_sq_eq_trace (M : Matrix m n ℝ) : M.frobNorm ^ 2 = (Mᵀ * M).trace := by
  rw [frobNorm_sq_eq_frobInner, frobInner_eq_trace_transpose_mul]

theorem frobNorm_neg (M : Matrix m n ℝ) : (-M).frobNorm = M.frobNorm := by
  simpa using Matrix.frobNorm_smul (-1) M

theorem frobNorm_sq_sub (A B : Matrix m n ℝ) :
    (A - B).frobNorm ^ 2 = A.frobNorm ^ 2 - 2 * Matrix.frobInner A B + B.frobNorm ^ 2 := by
  simp only [frobNorm_sq_eq_frobInner, Matrix.frobInner_sub_left, Matrix.frobInner_sub_right,
    Matrix.frobInner_comm B A]; ring

theorem frobNorm_sq_add (A B : Matrix m n ℝ) :
    (A + B).frobNorm ^ 2 = A.frobNorm ^ 2 + 2 * Matrix.frobInner A B + B.frobNorm ^ 2 := by
  simp only [frobNorm_sq_eq_frobInner, Matrix.frobInner_add_left, Matrix.frobInner_add_right,
    Matrix.frobInner_comm B A]; ring

theorem abs_frobInner_le_frobNorm_mul (A B : Matrix m n ℝ) :
    |Matrix.frobInner A B| ≤ A.frobNorm * B.frobNorm := by
  rw [Matrix.frobInner_eq_sum]
  have h1 : |∑ i : m, ∑ j : n, A i j * B i j| ≤
      ∑ ij : m × n, |A ij.1 ij.2| * |B ij.1 ij.2| := by
    calc |∑ i : m, ∑ j : n, A i j * B i j|
        ≤ ∑ i : m, ∑ j : n, |A i j * B i j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ ij : m × n, |A ij.1 ij.2| * |B ij.1 ij.2| := by
          simp_rw [abs_mul, ← Finset.univ_product_univ, Finset.sum_product]
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (m × n))
    (fun ij ↦ |A ij.1 ij.2|) (fun ij ↦ |B ij.1 ij.2|)
  have hsq : ∀ M : Matrix m n ℝ, (∑ ij : m × n, |M ij.1 ij.2| ^ 2) = M.frobNorm ^ 2 :=
    fun M ↦ by
      simp_rw [sq_abs, ← Finset.univ_product_univ, Finset.sum_product, Matrix.frobNorm_sq_eq_sum_sq]
  rw [hsq A, hsq B, Real.sqrt_sq (Matrix.frobNorm_nonneg A),
    Real.sqrt_sq (Matrix.frobNorm_nonneg B)] at h2
  exact h1.trans h2

theorem frobNorm_add_le (A B : Matrix m n ℝ) : (A + B).frobNorm ≤ A.frobNorm + B.frobNorm := by
  have hcs := (le_abs_self (Matrix.frobInner A B)).trans (abs_frobInner_le_frobNorm_mul A B)
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Matrix.frobNorm_nonneg A) (Matrix.frobNorm_nonneg B),
    ?_⟩
  rw [← Matrix.frobNorm_sq_eq_sum_sq (A + B), frobNorm_sq_add, add_sq]; linarith

theorem frobNorm_sub_le (A B : Matrix m n ℝ) : (A - B).frobNorm ≤ A.frobNorm + B.frobNorm := by
  simpa [sub_eq_add_neg, frobNorm_neg] using frobNorm_add_le A (-B)

theorem entryMaxNorm_le_iff_of_nonneg {m' n' : Type*} [Finite m'] [Finite n']
    {M : Matrix m' n' ℝ} {c : ℝ} (hc : 0 ≤ c) :
    Matrix.entryMaxNorm M ≤ c ↔ ∀ i : m', ∀ j : n', |M i j| ≤ c := by
  rw [Matrix.entryMaxNorm_le_iff M, and_iff_right hc]

theorem linftyOpNorm_zero : Matrix.linftyOpNorm (0 : Matrix m n ℝ) = 0 := by
  simp [Matrix.linftyOpNorm_def]

theorem sum_abs_row_le_linftyOpNorm (M : Matrix m n ℝ) (i : m) :
    (∑ j : n, |M i j|) ≤ Matrix.linftyOpNorm M := by
  have h : ((∑ j : n, ‖M i j‖₊ : ℝ≥0) : ℝ) ≤ Matrix.linftyOpNorm M := by
    rw [Matrix.linftyOpNorm_def, NNReal.coe_le_coe]
    exact Finset.le_sup (f := fun k : m ↦ ∑ j : n, ‖M k j‖₊) (Finset.mem_univ i)
  simpa only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using h

theorem linftyOpNorm_le_iff {M : Matrix m n ℝ} {c : ℝ} (hc : 0 ≤ c) :
    Matrix.linftyOpNorm M ≤ c ↔ ∀ i : m, (∑ j : n, |M i j|) ≤ c := by
  refine ⟨fun h i ↦ (sum_abs_row_le_linftyOpNorm M i).trans h, fun h ↦ ?_⟩
  rw [Matrix.linftyOpNorm_def, ← Real.coe_toNNReal c hc, NNReal.coe_le_coe, Finset.sup_le_iff]
  intro i _; rw [← NNReal.coe_le_coe, Real.coe_toNNReal c hc, NNReal.coe_sum]
  simpa only [coe_nnNorm, Real.norm_eq_abs] using h i

theorem linftyOpNorm_neg (M : Matrix m n ℝ) : Matrix.linftyOpNorm (-M) = Matrix.linftyOpNorm M := by
  simp [Matrix.linftyOpNorm_def]

theorem linftyOpNorm_smul (c : ℝ) (M : Matrix m n ℝ) :
    Matrix.linftyOpNorm (c • M) = |c| * Matrix.linftyOpNorm M := by
  open scoped Matrix.Norms.Operator in
  rw [Matrix.linftyOpNorm_def, ← Matrix.linfty_opNorm_def, Matrix.linftyOpNorm_def,
    ← Matrix.linfty_opNorm_def, norm_smul, Real.norm_eq_abs]

theorem linftyOpNorm_add_le (A B : Matrix m n ℝ) :
    Matrix.linftyOpNorm (A + B) ≤ Matrix.linftyOpNorm A + Matrix.linftyOpNorm B := by
  open scoped Matrix.Norms.Operator in
  rw [Matrix.linftyOpNorm_def, ← Matrix.linfty_opNorm_def, Matrix.linftyOpNorm_def,
    ← Matrix.linfty_opNorm_def, Matrix.linftyOpNorm_def, ← Matrix.linfty_opNorm_def]
  exact norm_add_le A B

theorem norm_mulVec_le_linftyOpNorm (A : Matrix m n ℝ) (v : n → ℝ) :
    ‖A *ᵥ v‖ ≤ Matrix.linftyOpNorm A * ‖v‖ := by
  open scoped Matrix.Norms.Operator in
  rw [Matrix.linftyOpNorm_def, ← Matrix.linfty_opNorm_def]; exact Matrix.linfty_opNorm_mulVec A v

theorem linftyOpNorm_diagonal {p : ℕ} (d : Fin p → ℝ) :
    Matrix.linftyOpNorm (Matrix.diagonal d) = ‖d‖ := by
  open scoped Matrix.Norms.Operator in
  rw [Matrix.linftyOpNorm_def, ← Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_diagonal]

theorem linftyOpNorm_diagPart {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) :
    Matrix.linftyOpNorm M.diagPart = Matrix.entryMaxNorm M.diagPart := by
  apply le_antisymm
  · rw [linftyOpNorm_le_iff (Matrix.entryMaxNorm_nonneg _)]; intro i
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp)]
    exact Matrix.abs_entry_le_entryMaxNorm M.diagPart i i
  · rw [entryMaxNorm_le_iff_of_nonneg (Matrix.linftyOpNorm_nonneg _)]; intro i j
    exact (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
      (sum_abs_row_le_linftyOpNorm M.diagPart i)

theorem entryMaxNorm_le_linftyOpNorm (M : Matrix m n ℝ) :
    Matrix.entryMaxNorm M ≤ Matrix.linftyOpNorm M := by
  rw [entryMaxNorm_le_iff_of_nonneg (Matrix.linftyOpNorm_nonneg M)]; intro i j
  exact (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
    (sum_abs_row_le_linftyOpNorm M i)

theorem entryMaxNorm_diagPart_le {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) :
    Matrix.entryMaxNorm M.diagPart ≤ Matrix.entryMaxNorm M := by
  rw [entryMaxNorm_le_iff_of_nonneg (Matrix.entryMaxNorm_nonneg M)]; intro i j
  by_cases hij : i = j
  · subst hij; rw [Matrix.diagPart_apply_eq]; exact Matrix.abs_entry_le_entryMaxNorm M i i
  · simp [hij, Matrix.entryMaxNorm_nonneg]

theorem linftyOpNorm_diagPart_le {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) :
    Matrix.linftyOpNorm M.diagPart ≤ Matrix.linftyOpNorm M :=
  (linftyOpNorm_diagPart M).symm ▸
    (entryMaxNorm_diagPart_le M).trans (entryMaxNorm_le_linftyOpNorm M)

theorem entryMaxNorm_mul_le {l m' n' : Type*} [Fintype l] [Fintype m'] [Finite n']
    (A : Matrix l m' ℝ) (B : Matrix m' n' ℝ) :
    Matrix.entryMaxNorm (A * B) ≤ Matrix.linftyOpNorm A * Matrix.entryMaxNorm B := by
  rw [entryMaxNorm_le_iff_of_nonneg
    (mul_nonneg (Matrix.linftyOpNorm_nonneg A) (Matrix.entryMaxNorm_nonneg B))]
  intro i j
  calc |(A * B) i j| = |∑ k : m', A i k * B k j| := by rw [Matrix.mul_apply]
    _ ≤ ∑ k : m', |A i k| * |B k j| := by
        simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun k : m' ↦ A i k * B k j) Finset.univ
    _ ≤ ∑ k : m', |A i k| * Matrix.entryMaxNorm B := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (Matrix.abs_entry_le_entryMaxNorm B k j) (abs_nonneg _)
    _ = (∑ k : m', |A i k|) * Matrix.entryMaxNorm B := (Finset.sum_mul _ _ _).symm
    _ ≤ Matrix.linftyOpNorm A * Matrix.entryMaxNorm B :=
        mul_le_mul_of_nonneg_right (sum_abs_row_le_linftyOpNorm A i)
          (Matrix.entryMaxNorm_nonneg B)

theorem entryL1NormOn_le_sqrt_card_mul_frobNorm (S : Finset (m × n)) (M : Matrix m n ℝ) :
    entryL1NormOn S M ≤ Real.sqrt (S.card : ℝ) * M.frobNorm := by
  calc entryL1NormOn S M = ∑ ij ∈ S, (1 : ℝ) * |M ij.1 ij.2| := by simp [entryL1NormOn]
    _ ≤ Real.sqrt (∑ _ ∈ S, (1 : ℝ) ^ 2) * Real.sqrt (∑ ij ∈ S, |M ij.1 ij.2| ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt S (fun _ ↦ 1) (fun ij ↦ |M ij.1 ij.2|)
    _ ≤ Real.sqrt (S.card : ℝ) * M.frobNorm := by
        have hcard : (∑ _ ∈ S, (1 : ℝ) ^ 2) = (S.card : ℝ) := by simp
        rw [hcard, Matrix.frobNorm_def]
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
        calc (∑ ij ∈ S, |M ij.1 ij.2| ^ 2)
            ≤ ∑ ij ∈ (Finset.univ : Finset (m × n)), |M ij.1 ij.2| ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
          _ = ∑ i : m, ∑ j : n, (M i j) ^ 2 := by
              simp_rw [sq_abs, ← Finset.univ_product_univ, Finset.sum_product]

theorem frobNorm_le_entryL1Norm (M : Matrix m n ℝ) : M.frobNorm ≤ M.entryL1Norm := by
  rw [Matrix.frobNorm_def]
  refine Real.sqrt_le_iff.mpr ⟨Matrix.entryL1Norm_nonneg M, ?_⟩
  have h1 : (∑ i : m, ∑ j : n, (M i j) ^ 2) = ∑ ij : m × n, |M ij.1 ij.2| ^ 2 := by
    simp_rw [sq_abs, ← Finset.univ_product_univ, Finset.sum_product]
  have h2 : M.entryL1Norm = ∑ ij : m × n, |M ij.1 ij.2| := by
    simp_rw [← Finset.univ_product_univ, Finset.sum_product, Matrix.entryL1Norm_def]
  rw [h1, h2]; exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _

theorem entryMaxNorm_le_frobNorm (M : Matrix m n ℝ) : Matrix.entryMaxNorm M ≤ M.frobNorm := by
  rw [entryMaxNorm_le_iff_of_nonneg (Matrix.frobNorm_nonneg M)]; intro i j
  rw [← Real.sqrt_sq_eq_abs, Matrix.frobNorm_def]; apply Real.sqrt_le_sqrt
  exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i))

theorem spectralNorm_le_frobNorm {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) :
    Matrix.spectralNorm S ≤ S.frobNorm := by
  rw [Matrix.frobNorm_eq_frobenius_norm]; exact Matrix.spectralNorm_le_frobenius_norm S

theorem frobNorm_mul_spectralNorm_le {p : ℕ} (A : Matrix m (Fin p) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) : (A * S).frobNorm ≤ A.frobNorm * Matrix.spectralNorm S := by
  rw [Matrix.frobNorm_eq_frobenius_norm, Matrix.frobNorm_eq_frobenius_norm]
  exact Matrix.frobenius_norm_mul_le_mul_spectralNorm A S

theorem spectralNorm_eq_maxSingularValue {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) :
    Matrix.spectralNorm S = S.maxSingularValue := by
  rw [← Matrix.singularValue_zero_eq_spectralNorm]; rfl

end Norms

section SupportAndVec
variable {p : ℕ}

/-- Support `{(i, j) | M i j ≠ 0}` of a `p × p` real matrix. -/
noncomputable def matrixSupport (M : Matrix (Fin p) (Fin p) ℝ) : Finset (Fin p × Fin p) := by
  classical exact Finset.univ.filter fun ij ↦ M ij.1 ij.2 ≠ 0

@[simp] theorem mem_matrixSupport_iff {M : Matrix (Fin p) (Fin p) ℝ} {ij : Fin p × Fin p} :
    ij ∈ matrixSupport M ↔ M ij.1 ij.2 ≠ 0 := by classical simp [matrixSupport]

@[simp] theorem matrixSupport_zero : matrixSupport (0 : Matrix (Fin p) (Fin p) ℝ) = ∅ := by
  ext ij; simp

theorem mem_matrixSupport_swap_iff_of_isSymm {Θ : Matrix (Fin p) (Fin p) ℝ}
    (hΘ : Θ.IsSymm) (ij : Fin p × Fin p) :
    ij.swap ∈ matrixSupport Θ ↔ ij ∈ matrixSupport Θ := by
  have h : Θ ij.2 ij.1 = Θ ij.1 ij.2 := congr_fun (congr_fun hΘ ij.1) ij.2
  simp [h]

/-- Number of nonzero off-diagonal entries `‖M‖₀` of a `p × p` matrix. -/
noncomputable def offDiagNnz (M : Matrix (Fin p) (Fin p) ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun ij : Fin p × Fin p ↦ ij.1 ≠ ij.2 ∧ M ij.1 ij.2 ≠ 0).card

theorem offDiagNnz_eq_card_offDiagPart (M : Matrix (Fin p) (Fin p) ℝ) :
    offDiagNnz M = (matrixSupport M.offDiagPart).card := by
  classical simp only [offDiagNnz, matrixSupport]; congr 1
  ext ⟨i, j⟩; by_cases h : i = j <;> simp [h]

@[simp] theorem offDiagNnz_zero : offDiagNnz (0 : Matrix (Fin p) (Fin p) ℝ) = 0 := by
  classical simp [offDiagNnz]

/-- Maximum number of nonzero entries in any row of `M`. -/
noncomputable def maxRowDegree (M : Matrix (Fin p) (Fin p) ℝ) : ℕ := by
  classical
  exact Finset.univ.sup fun i : Fin p ↦ (Finset.univ.filter fun j : Fin p ↦ M i j ≠ 0).card

@[simp] theorem maxRowDegree_zero : maxRowDegree (0 : Matrix (Fin p) (Fin p) ℝ) = 0 := by
  classical simp [maxRowDegree]

@[simp] theorem maxRowDegree_one (hp : 1 ≤ p) :
    maxRowDegree (1 : Matrix (Fin p) (Fin p) ℝ) = 1 := by
  classical
  let i₀ : Fin p := ⟨0, hp⟩
  have hle : maxRowDegree (1 : Matrix (Fin p) (Fin p) ℝ) ≤ 1 := by
    simp only [maxRowDegree, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]
    intro i
    have hsub : (Finset.univ.filter fun j : Fin p ↦
        (1 : Matrix (Fin p) (Fin p) ℝ) i j ≠ 0) ⊆ {i} := by
      intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      by_contra hne
      simp only [Finset.mem_singleton] at hne
      exact hj (Matrix.one_apply_ne (Ne.symm hne))
    exact (Finset.card_le_card hsub).trans (by simp)
  have hge : 1 ≤ maxRowDegree (1 : Matrix (Fin p) (Fin p) ℝ) := by
    rw [maxRowDegree]
    have hmem : i₀ ∈ (Finset.univ.filter fun j : Fin p ↦
        (1 : Matrix (Fin p) (Fin p) ℝ) i₀ j ≠ 0) := by
      simp [Matrix.one_apply]
    exact Nat.succ_le_of_lt ((Finset.card_pos.mpr ⟨i₀, hmem⟩).trans_le
      (Finset.le_sup (f := fun i : Fin p ↦ (Finset.univ.filter fun j : Fin p ↦
        (1 : Matrix (Fin p) (Fin p) ℝ) i j ≠ 0).card) (Finset.mem_univ i₀)))
  exact le_antisymm hle hge

theorem maxRowDegree_mono_of_support_subset {M N : Matrix (Fin p) (Fin p) ℝ}
    (h : matrixSupport M ⊆ matrixSupport N) : maxRowDegree M ≤ maxRowDegree N := by
  classical
  simp only [maxRowDegree, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]; intro i
  refine (Finset.card_le_card fun j hj ↦ ?_).trans
    (Finset.le_sup (f := fun k : Fin p ↦ (Finset.univ.filter fun j ↦ N k j ≠ 0).card)
      (Finset.mem_univ i))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact mem_matrixSupport_iff.mp (h ((mem_matrixSupport_iff (ij := (i, j))).mpr hj))

theorem linftyOpNorm_le_maxRowDegree_mul_entryMaxNorm (M : Matrix (Fin p) (Fin p) ℝ) :
    Matrix.linftyOpNorm M ≤ (maxRowDegree M : ℝ) * Matrix.entryMaxNorm M := by
  classical
  rw [linftyOpNorm_le_iff (mul_nonneg (Nat.cast_nonneg _) (Matrix.entryMaxNorm_nonneg M))]; intro i
  let Si := Finset.univ.filter fun j : Fin p ↦ M i j ≠ 0
  have hsum : (∑ j : Fin p, |M i j|) = ∑ j ∈ Si, |M i j| := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    simp only [Si, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj; simp [hj]
  rw [hsum]
  calc (∑ j ∈ Si, |M i j|) ≤ ∑ _ ∈ Si, Matrix.entryMaxNorm M :=
        Finset.sum_le_sum fun j _ ↦ Matrix.abs_entry_le_entryMaxNorm M i j
    _ = (Si.card : ℝ) * Matrix.entryMaxNorm M := by simp
    _ ≤ (maxRowDegree M : ℝ) * Matrix.entryMaxNorm M := by
        refine mul_le_mul_of_nonneg_right ?_ (Matrix.entryMaxNorm_nonneg M); rw [maxRowDegree]
        exact_mod_cast Finset.le_sup
          (f := fun k : Fin p ↦ (Finset.univ.filter fun j : Fin p ↦ M k j ≠ 0).card)
          (Finset.mem_univ i)

theorem linftyOpNorm_le_of_support_subset {M N : Matrix (Fin p) (Fin p) ℝ}
    (h : matrixSupport M ⊆ matrixSupport N) :
    Matrix.linftyOpNorm M ≤ (maxRowDegree N : ℝ) * Matrix.entryMaxNorm M :=
  (linftyOpNorm_le_maxRowDegree_mul_entryMaxNorm M).trans <|
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (maxRowDegree_mono_of_support_subset h))
      (Matrix.entryMaxNorm_nonneg M)

/-- Coordinate projection setting entries outside `S` to zero. -/
def restrictSupport (S : Finset (Fin p × Fin p)) (M : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ := fun i j ↦ if (i, j) ∈ S then M i j else 0

theorem restrictSupport_def (S : Finset (Fin p × Fin p)) (M : Matrix (Fin p) (Fin p) ℝ) :
    restrictSupport S M = fun i j ↦ if (i, j) ∈ S then M i j else 0 := by rfl
@[simp] theorem restrictSupport_apply (S : Finset (Fin p × Fin p))
    (M : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    restrictSupport S M i j = if (i, j) ∈ S then M i j else 0 := by rfl
@[simp] theorem restrictSupport_zero (S : Finset (Fin p × Fin p)) :
    restrictSupport S (0 : Matrix (Fin p) (Fin p) ℝ) = 0 := by ext i j; simp
@[simp] theorem restrictSupport_add (S : Finset (Fin p × Fin p))
    (A B : Matrix (Fin p) (Fin p) ℝ) :
    restrictSupport S (A + B) = restrictSupport S A + restrictSupport S B := by
  ext i j; by_cases h : (i, j) ∈ S <;> simp [h]
@[simp] theorem restrictSupport_sub (S : Finset (Fin p × Fin p))
    (A B : Matrix (Fin p) (Fin p) ℝ) :
    restrictSupport S (A - B) = restrictSupport S A - restrictSupport S B := by
  ext i j; by_cases h : (i, j) ∈ S <;> simp [h]
@[simp] theorem restrictSupport_smul (S : Finset (Fin p × Fin p)) (c : ℝ)
    (M : Matrix (Fin p) (Fin p) ℝ) :
    restrictSupport S (c • M) = c • restrictSupport S M := by
  ext i j; by_cases h : (i, j) ∈ S <;> simp [h]
@[simp] theorem restrictSupport_idem (S : Finset (Fin p × Fin p)) (M : Matrix (Fin p) (Fin p) ℝ) :
    restrictSupport S (restrictSupport S M) = restrictSupport S M := by
  ext i j; by_cases h : (i, j) ∈ S <;> simp [h]
@[simp] theorem restrictSupport_add_compl (S : Finset (Fin p × Fin p))
    (M : Matrix (Fin p) (Fin p) ℝ) :
    restrictSupport S M + restrictSupport Sᶜ M = M := by
  ext i j; by_cases h : (i, j) ∈ S <;> simp [h]

@[simp] theorem entryL1Norm_restrictSupport (S : Finset (Fin p × Fin p))
    (M : Matrix (Fin p) (Fin p) ℝ) :
    (restrictSupport S M).entryL1Norm = entryL1NormOn S M := by
  rw [← entryL1NormOn_univ, entryL1NormOn, entryL1NormOn]
  simp only [restrictSupport_apply, Prod.mk.eta, apply_ite abs, abs_zero]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem entryMaxNorm_restrictSupport_le (S : Finset (Fin p × Fin p))
    (M : Matrix (Fin p) (Fin p) ℝ) :
    Matrix.entryMaxNorm (restrictSupport S M) ≤ Matrix.entryMaxNorm M := by
  rw [entryMaxNorm_le_iff_of_nonneg (Matrix.entryMaxNorm_nonneg M)]; intro i j
  by_cases h : (i, j) ∈ S <;> simp [h, Matrix.abs_entry_le_entryMaxNorm, Matrix.entryMaxNorm_nonneg]

theorem matrixSupport_restrictSupport_subset (S : Finset (Fin p × Fin p))
    (M : Matrix (Fin p) (Fin p) ℝ) : matrixSupport (restrictSupport S M) ⊆ S := by
  intro ⟨i, j⟩ hij; by_contra hns; simp [hns] at hij

/-- Column-major vectorization `vec(M)` indexed by `(col, row) : Fin p × Fin p`. -/
def vecColMajor (M : Matrix (Fin p) (Fin p) ℝ) : (Fin p × Fin p) → ℝ := fun ji ↦ M ji.2 ji.1

theorem vecColMajor_def (M : Matrix (Fin p) (Fin p) ℝ) :
    vecColMajor M = fun ji ↦ M ji.2 ji.1 := by rfl
@[simp] theorem vecColMajor_apply (M : Matrix (Fin p) (Fin p) ℝ) (ji : Fin p × Fin p) :
    vecColMajor M ji = M ji.2 ji.1 := by rfl
@[simp] theorem vecColMajor_zero : vecColMajor (0 : Matrix (Fin p) (Fin p) ℝ) = 0 := by rfl
@[simp] theorem vecColMajor_add (A B : Matrix (Fin p) (Fin p) ℝ) :
    vecColMajor (A + B) = vecColMajor A + vecColMajor B := by rfl
@[simp] theorem vecColMajor_sub (A B : Matrix (Fin p) (Fin p) ℝ) :
    vecColMajor (A - B) = vecColMajor A - vecColMajor B := by rfl
@[simp] theorem vecColMajor_smul (c : ℝ) (M : Matrix (Fin p) (Fin p) ℝ) :
    vecColMajor (c • M) = c • vecColMajor M := by rfl

@[simp] theorem norm_vecColMajor (M : Matrix (Fin p) (Fin p) ℝ) :
    ‖vecColMajor M‖ = Matrix.entryMaxNorm M := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (Matrix.entryMaxNorm_nonneg M)]; intro ji
    rw [vecColMajor_apply, Real.norm_eq_abs]; exact Matrix.abs_entry_le_entryMaxNorm M ji.2 ji.1
  · rw [entryMaxNorm_le_iff_of_nonneg (norm_nonneg (vecColMajor M))]; intro i j
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (vecColMajor M) (j, i)

@[simp] theorem dotProduct_vecColMajor (A B : Matrix (Fin p) (Fin p) ℝ) :
    dotProduct (vecColMajor A) (vecColMajor B) = Matrix.frobInner A B := by
  rw [dotProduct, Matrix.frobInner_eq_sum, ← Finset.univ_product_univ, Finset.sum_product,
    Finset.sum_comm]; rfl

@[simp] theorem kronecker_mulVec_vecColMajor (A B C : Matrix (Fin p) (Fin p) ℝ) :
    Matrix.kroneckerMap (· * ·) Cᵀ A *ᵥ vecColMajor B = vecColMajor (A * B * C) := by
  ext ⟨j, i⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
    vecColMajor_apply, Matrix.mul_apply]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  simp_rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end SupportAndVec

section ObjectivesAndAlgorithms
variable {n p : ℕ}

theorem sampleSecondMoment_apply_real (v : Fin n → Fin p → ℝ) (i j : Fin p) :
    TauCeti.sampleSecondMoment v i j = (1 / (n : ℝ)) * ∑ k : Fin n, v k i * v k j := by
  simp [TauCeti.sampleSecondMoment_apply, TauCeti.finiteMean_eq_inv_smul_sum]

theorem sampleSecondMoment_eq_inv_smul_transpose_mul (X : Matrix (Fin n) (Fin p) ℝ) :
    TauCeti.sampleSecondMoment (fun k : Fin n ↦ X k) = (1 / (n : ℝ)) • (Xᵀ * X) := by
  ext i j; rw [sampleSecondMoment_apply_real]; simp [Matrix.mul_apply]

theorem sampleSecondMoment_eq_sampleCovariance (X : Matrix (Fin n) (Fin p) ℝ) :
    TauCeti.sampleSecondMoment (fun k : Fin n ↦ X k) = Matrix.sampleCovariance Xᵀ := by
  rw [Matrix.sampleCovariance_eq_sampleSecondMoment]; rfl

theorem sampleSecondMoment_isSymm (v : Fin n → Fin p → ℝ) :
    (TauCeti.sampleSecondMoment v).IsSymm := by
  rw [Matrix.IsSymm]
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    TauCeti.isHermitian_sampleSecondMoment v

theorem sampleSecondMoment_posSemidef (v : Fin n → Fin p → ℝ) :
    (TauCeti.sampleSecondMoment v).PosSemidef :=
  TauCeti.posSemidef_sampleSecondMoment v

/-- Population CONCORD estimating equation residual `Θ_D⁻¹ - (1/2)(Θ Σ* + Σ* Θ)`. -/
noncomputable def concordPopResidual (SigmaStar Θ : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ := Θ.diagPart⁻¹ - (1 / 2 : ℝ) • (Θ * SigmaStar + SigmaStar * Θ)

theorem concordPopResidual_def (SigmaStar Θ : Matrix (Fin p) (Fin p) ℝ) :
    concordPopResidual SigmaStar Θ =
      Θ.diagPart⁻¹ - (1 / 2 : ℝ) • (Θ * SigmaStar + SigmaStar * Θ) := by rfl

@[simp] theorem concordPopResidual_apply (SigmaStar Θ : Matrix (Fin p) (Fin p) ℝ)
    (i j : Fin p) : concordPopResidual SigmaStar Θ i j =
      Θ.diagPart⁻¹ i j - (1 / 2 : ℝ) * ((Θ * SigmaStar) i j + (SigmaStar * Θ) i j) := by
  simp only [concordPopResidual, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul]

/-- ACCORD per-sample loss `L(Ω, x) = -∑_i log Ω_{ii} + (1/2) tr(Ωᵀ Ω x xᵀ)`. -/
noncomputable def accordLoss (Ω : Matrix (Fin p) (Fin p) ℝ) (x : Fin p → ℝ) : ℝ :=
  -(∑ i : Fin p, Real.log (Ω i i)) + (1 / 2 : ℝ) * (Ωᵀ * Ω * Matrix.vecMulVec x x).trace

theorem accordLoss_def (Ω : Matrix (Fin p) (Fin p) ℝ) (x : Fin p → ℝ) :
    accordLoss Ω x = -(∑ i : Fin p, Real.log (Ω i i)) +
      (1 / 2 : ℝ) * (Ωᵀ * Ω * Matrix.vecMulVec x x).trace := by rfl

theorem accordLoss_eq_sum_mulVec_sq (Ω : Matrix (Fin p) (Fin p) ℝ) (x : Fin p → ℝ) :
    accordLoss Ω x =
      -(∑ i : Fin p, Real.log (Ω i i)) + (1 / 2 : ℝ) * ∑ i : Fin p, ((Ω *ᵥ x) i) ^ 2 := by
  rw [accordLoss_def]; congr 2
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, sq]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Population or empirical ACCORD risk `R(Ω) = -∑_i log Ω_{ii} + (1/2) tr(Ωᵀ Ω Σ)`. -/
noncomputable def accordRisk (SigmaMat Ω : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  -(∑ i : Fin p, Real.log (Ω i i)) + (1 / 2 : ℝ) * (Ωᵀ * Ω * SigmaMat).trace

theorem accordRisk_def (SigmaMat Ω : Matrix (Fin p) (Fin p) ℝ) : accordRisk SigmaMat Ω =
    -(∑ i : Fin p, Real.log (Ω i i)) + (1 / 2 : ℝ) * (Ωᵀ * Ω * SigmaMat).trace := by rfl

theorem accordRisk_eq_neg_log_det_add (SigmaMat : Matrix (Fin p) (Fin p) ℝ)
    {Ω : Matrix (Fin p) (Fin p) ℝ} (hΩ : Ω ∈ accordDom p) : accordRisk SigmaMat Ω =
      -Real.log Ω.diagPart.det + (1 / 2 : ℝ) * (Ωᵀ * Ω * SigmaMat).trace := by
  rw [accordRisk_def, log_det_diagPart_eq_sum_log hΩ]

@[simp] theorem accordRisk_one (SigmaMat : Matrix (Fin p) (Fin p) ℝ) :
    accordRisk SigmaMat 1 = (1 / 2 : ℝ) * SigmaMat.trace := by simp [accordRisk]

theorem accordRisk_sampleSecondMoment_eq_mean_accordLoss (hn : 0 < n)
    (X : Matrix (Fin n) (Fin p) ℝ) (Ω : Matrix (Fin p) (Fin p) ℝ) :
    accordRisk (TauCeti.sampleSecondMoment (fun k : Fin n ↦ X k)) Ω =
      (1 / (n : ℝ)) * ∑ k : Fin n, accordLoss Ω (X k) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmat : TauCeti.sampleSecondMoment (fun k : Fin n ↦ X k) =
      (1 / (n : ℝ)) • ∑ k : Fin n, Matrix.vecMulVec (X k) (X k) := by
    ext i j; rw [sampleSecondMoment_apply_real]
    simp [Matrix.sum_apply, Matrix.vecMulVec_apply]
  rw [accordRisk_def, hmat, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum,
    Matrix.trace_sum]
  simp_rw [accordLoss_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  field_simp

/-- Penalized ACCORD objective `f(Ω) = accordRisk S Ω + λ ‖Ω‖₁`. -/
noncomputable def accordObj (S : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ)
    (Ω : Matrix (Fin p) (Fin p) ℝ) : ℝ := accordRisk S Ω + lam * Ω.entryL1Norm

theorem accordObj_def (S : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) (Ω : Matrix (Fin p) (Fin p) ℝ) :
    accordObj S lam Ω = accordRisk S Ω + lam * Ω.entryL1Norm := by rfl

@[simp] theorem accordObj_one (S : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) :
    accordObj S lam 1 = (1 / 2 : ℝ) * S.trace + lam * (p : ℝ) := by
  simp [accordObj, entryL1Norm_one]

/-- Predicate characterizing `ΩHat` as a global minimizer of the ACCORD objective. -/
def IsAccordEstimator (S : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ)
    (ΩHat : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  ΩHat ∈ accordDom p ∧ ∀ Ω ∈ accordDom p, accordObj S lam ΩHat ≤ accordObj S lam Ω

@[simp] theorem isAccordEstimator_iff {S : Matrix (Fin p) (Fin p) ℝ} {lam : ℝ}
    {ΩHat : Matrix (Fin p) (Fin p) ℝ} : IsAccordEstimator S lam ΩHat ↔
      ΩHat ∈ accordDom p ∧ ∀ Ω ∈ accordDom p, accordObj S lam ΩHat ≤ accordObj S lam Ω := by rfl

/-- ACCORD reparameterization `T(Θ) = Θ_D^{-1/2} Θ`. -/
noncomputable def accordTransform (Θ : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.diagonal (fun i ↦ (Real.sqrt (Θ i i))⁻¹) * Θ

theorem accordTransform_def (Θ : Matrix (Fin p) (Fin p) ℝ) :
    accordTransform Θ = Matrix.diagonal (fun i ↦ (Real.sqrt (Θ i i))⁻¹) * Θ := by rfl
@[simp] theorem accordTransform_apply (Θ : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    accordTransform Θ i j = (Real.sqrt (Θ i i))⁻¹ * Θ i j := by
  simp [accordTransform, Matrix.diagonal_mul]

theorem accordTransform_apply_self {Θ : Matrix (Fin p) (Fin p) ℝ}
    (hΘ : Θ ∈ accordDom p) (i : Fin p) : accordTransform Θ i i = Real.sqrt (Θ i i) := by
  have hne : Real.sqrt (Θ i i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hΘ i))
  rw [accordTransform_apply, inv_mul_eq_iff_eq_mul₀ hne, ← sq, Real.sq_sqrt (hΘ i).le]

theorem accordTransform_mem_accordDom {Θ : Matrix (Fin p) (Fin p) ℝ} (hΘ : Θ ∈ accordDom p) :
    accordTransform Θ ∈ accordDom p := fun i ↦ by
  rw [accordTransform_apply_self hΘ i]; exact Real.sqrt_pos.mpr (hΘ i)

/-- Inverse ACCORD reparameterization `T⁻¹(Ω) = Ω_D Ω`. -/
def accordInvTransform (Ω : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Ω.diagPart * Ω

theorem accordInvTransform_def (Ω : Matrix (Fin p) (Fin p) ℝ) :
    accordInvTransform Ω = Ω.diagPart * Ω := by rfl
@[simp] theorem accordInvTransform_apply (Ω : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    accordInvTransform Ω i j = Ω i i * Ω i j := by
  rw [accordInvTransform_def, diagPart_mul_apply]

theorem accordInvTransform_mem_accordDom {Ω : Matrix (Fin p) (Fin p) ℝ} (hΩ : Ω ∈ accordDom p) :
    accordInvTransform Ω ∈ accordDom p := fun i ↦ by simpa using mul_pos (hΩ i) (hΩ i)

theorem accordInvTransform_accordTransform {Θ : Matrix (Fin p) (Fin p) ℝ}
    (hΘ : Θ ∈ accordDom p) : accordInvTransform (accordTransform Θ) = Θ := by
  ext i j; rw [accordInvTransform_apply, accordTransform_apply_self hΘ i, accordTransform_apply,
    mul_inv_cancel_left₀ (ne_of_gt (Real.sqrt_pos.mpr (hΘ i)))]

theorem accordTransform_accordInvTransform {Ω : Matrix (Fin p) (Fin p) ℝ}
    (hΩ : Ω ∈ accordDom p) : accordTransform (accordInvTransform Ω) = Ω := by
  ext i j; rw [accordTransform_apply, accordInvTransform_apply, accordInvTransform_apply,
    ← sq, Real.sqrt_sq (hΩ i).le, inv_mul_cancel_left₀ (ne_of_gt (hΩ i))]

theorem matrixSupport_accordTransform {Θ : Matrix (Fin p) (Fin p) ℝ} (hΘ : Θ ∈ accordDom p) :
    matrixSupport (accordTransform Θ) = matrixSupport Θ := by
  ext ⟨i, j⟩; simp [inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (hΘ i)))]

theorem matrixSupport_accordInvTransform {Ω : Matrix (Fin p) (Fin p) ℝ} (hΩ : Ω ∈ accordDom p) :
    matrixSupport (accordInvTransform Ω) = matrixSupport Ω := by
  ext ⟨i, j⟩; simp [ne_of_gt (hΩ i)]

/-- True transformed ACCORD parameter `Ω* = T(Θ*) = Θ*_D^{-1/2} Θ*`. -/
noncomputable def trueAccordParam (ΘStar : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  accordTransform ΘStar

theorem trueAccordParam_def (ΘStar : Matrix (Fin p) (Fin p) ℝ) :
    trueAccordParam ΘStar = accordTransform ΘStar := by rfl
@[simp] theorem trueAccordParam_apply (ΘStar : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    trueAccordParam ΘStar i j = (Real.sqrt (ΘStar i i))⁻¹ * ΘStar i j :=
  accordTransform_apply ΘStar i j
theorem trueAccordParam_mem_accordDom {ΘStar : Matrix (Fin p) (Fin p) ℝ}
    (hΘ : ΘStar ∈ accordDom p) : trueAccordParam ΘStar ∈ accordDom p :=
  accordTransform_mem_accordDom hΘ
theorem matrixSupport_trueAccordParam {ΘStar : Matrix (Fin p) (Fin p) ℝ}
    (hΘ : ΘStar ∈ accordDom p) : matrixSupport (trueAccordParam ΘStar) = matrixSupport ΘStar :=
  matrixSupport_accordTransform hΘ

theorem trueAccordParam_mul_cov {SigmaStar ΘStar : Matrix (Fin p) (Fin p) ℝ}
    (hΘ : ΘStar ∈ accordDom p) (hInv : ΘStar * SigmaStar = 1) :
    trueAccordParam ΘStar * SigmaStar = (trueAccordParam ΘStar).diagPart⁻¹ := by
  have hR : (trueAccordParam ΘStar).diagPart⁻¹ =
      Matrix.diagonal (fun i ↦ (Real.sqrt (ΘStar i i))⁻¹) := by
    rw [inv_diagPart_of_mem_accordDom (trueAccordParam_mem_accordDom hΘ)]
    ext i j; by_cases h : i = j
    · subst h
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, trueAccordParam_def,
        accordTransform_apply_self hΘ i]
    · simp [Matrix.diagonal_apply_ne _ h]
  rw [hR, trueAccordParam_def, accordTransform_def, Matrix.mul_assoc, hInv, Matrix.mul_one]

/-- Population partial correlation matrix `ρ*_{ij} = -Θ_{ij} / √(Θ_{ii} Θ_{jj})`. -/
noncomputable def partialCorrMatrix (Θ : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j ↦ -Θ i j / Real.sqrt (Θ i i * Θ j j)

theorem partialCorrMatrix_def (Θ : Matrix (Fin p) (Fin p) ℝ) :
    partialCorrMatrix Θ = fun i j ↦ -Θ i j / Real.sqrt (Θ i i * Θ j j) := by rfl
@[simp] theorem partialCorrMatrix_apply (Θ : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    partialCorrMatrix Θ i j = -Θ i j / Real.sqrt (Θ i i * Θ j j) := by rfl

/-- Symmetrized ACCORD partial correlation estimator `ρ̂_{ij}` from an estimate `ΩHat`. -/
noncomputable def accordPartialCorrEst (ΩHat : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  fun i j ↦ -(1 / 2 : ℝ) * (ΩHat i j / ΩHat j j + ΩHat j i / ΩHat i i)

theorem accordPartialCorrEst_def (ΩHat : Matrix (Fin p) (Fin p) ℝ) :
    accordPartialCorrEst ΩHat =
      fun i j ↦ -(1 / 2 : ℝ) * (ΩHat i j / ΩHat j j + ΩHat j i / ΩHat i i) := by rfl
@[simp] theorem accordPartialCorrEst_apply (ΩHat : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    accordPartialCorrEst ΩHat i j =
      -(1 / 2 : ℝ) * (ΩHat i j / ΩHat j j + ΩHat j i / ΩHat i i) := by rfl

theorem accordPartialCorrEst_trueAccordParam {Θ : Matrix (Fin p) (Fin p) ℝ}
    (hΘ : Θ ∈ accordDom p) (hSymm : Θ.IsSymm) :
    accordPartialCorrEst (trueAccordParam Θ) = partialCorrMatrix Θ := by
  ext i j; have hji : Θ j i = Θ i j := congr_fun (congr_fun hSymm i) j
  rw [accordPartialCorrEst_apply, partialCorrMatrix_apply, trueAccordParam_def,
    accordTransform_apply_self hΘ i, accordTransform_apply_self hΘ j,
    accordTransform_apply, accordTransform_apply, hji, Real.sqrt_mul (hΘ i).le]
  have hsi : Real.sqrt (Θ i i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hΘ i))
  have hsj : Real.sqrt (Θ j j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hΘ j))
  field_simp; ring

/-- Subdifferential membership `Z ∈ ∂‖Ω‖₁` for the entrywise `ℓ₁` norm. -/
def MemEntryL1Subdiff (Ω Z : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  ∀ i j : Fin p,
    (Ω i j ≠ 0 → Z i j = Real.sign (Ω i j)) ∧ (Ω i j = 0 → Z i j ∈ Set.Icc (-1 : ℝ) 1)

@[simp] theorem memEntryL1Subdiff_iff {Ω Z : Matrix (Fin p) (Fin p) ℝ} :
    MemEntryL1Subdiff Ω Z ↔ ∀ i j : Fin p,
      (Ω i j ≠ 0 → Z i j = Real.sign (Ω i j)) ∧
        (Ω i j = 0 → Z i j ∈ Set.Icc (-1 : ℝ) 1) := by rfl

theorem MemEntryL1Subdiff.abs_le_one {Ω Z : Matrix (Fin p) (Fin p) ℝ}
    (h : MemEntryL1Subdiff Ω Z) (i j : Fin p) : |Z i j| ≤ 1 := by
  rcases eq_or_ne (Ω i j) 0 with h0 | hne
  · exact abs_le.mpr ((h i j).2 h0)
  · rw [(h i j).1 hne]; rcases lt_trichotomy (Ω i j) 0 with hlt | heq | hgt
    · simp [Real.sign_of_neg hlt]
    · exact absurd heq hne
    · simp [Real.sign_of_pos hgt]

theorem MemEntryL1Subdiff.entryMaxNorm_le_one {Ω Z : Matrix (Fin p) (Fin p) ℝ}
    (h : MemEntryL1Subdiff Ω Z) : Matrix.entryMaxNorm Z ≤ 1 :=
  (entryMaxNorm_le_iff_of_nonneg zero_le_one).mpr h.abs_le_one

theorem MemEntryL1Subdiff.subgrad_ineq {Ω Z : Matrix (Fin p) (Fin p) ℝ}
    (h : MemEntryL1Subdiff Ω Z) (Ω' : Matrix (Fin p) (Fin p) ℝ) :
    Ω.entryL1Norm + Matrix.frobInner Z (Ω' - Ω) ≤ Ω'.entryL1Norm := by
  rw [Matrix.entryL1Norm_def, Matrix.entryL1Norm_def, Matrix.frobInner_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun j _ ↦ ?_
  have hself : Z i j * Ω i j = |Ω i j| := by
    rcases eq_or_ne (Ω i j) 0 with h0 | hne
    · simp [h0]
    · rw [(h i j).1 hne]; rcases lt_trichotomy (Ω i j) 0 with hlt | heq | hgt
      · simp [Real.sign_of_neg hlt, abs_of_neg hlt]
      · exact absurd heq hne
      · simp [Real.sign_of_pos hgt, abs_of_pos hgt]
  calc |Ω i j| + Z i j * (Ω' - Ω) i j
      = Z i j * Ω' i j := by simp only [Matrix.sub_apply]; linarith
    _ ≤ |Z i j| * |Ω' i j| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ 1 * |Ω' i j| := mul_le_mul_of_nonneg_right (h.abs_le_one i j) (abs_nonneg _)
    _ = |Ω' i j| := one_mul _

/-- Karush-Kuhn-Tucker optimality system `-Ω_D⁻¹ + Ω S + λ Z = 0` with `Z ∈ ∂‖Ω‖₁`. -/
def IsAccordKKT (S : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ)
    (Ω Z : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  Ω ∈ accordDom p ∧ MemEntryL1Subdiff Ω Z ∧ -Ω.diagPart⁻¹ + Ω * S + lam • Z = 0

@[simp] theorem isAccordKKT_iff {S : Matrix (Fin p) (Fin p) ℝ} {lam : ℝ}
    {Ω Z : Matrix (Fin p) (Fin p) ℝ} : IsAccordKKT S lam Ω Z ↔
      Ω ∈ accordDom p ∧ MemEntryL1Subdiff Ω Z ∧ -Ω.diagPart⁻¹ + Ω * S + lam • Z = 0 := by rfl

/-- Support-constrained KKT optimality system `[ -Ω_D⁻¹ + Ω S + λ Z ]_{supp} = 0`. -/
def IsSupportConstrainedAccordKKT (S : Matrix (Fin p) (Fin p) ℝ)
    (supp : Finset (Fin p × Fin p)) (lam : ℝ) (Ω Z : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  Ω ∈ accordDom p ∧ (∀ ij, ij ∉ supp → Ω ij.1 ij.2 = 0) ∧
    MemEntryL1Subdiff Ω Z ∧ restrictSupport supp (-Ω.diagPart⁻¹ + Ω * S + lam • Z) = 0

@[simp] theorem isSupportConstrainedAccordKKT_iff {S : Matrix (Fin p) (Fin p) ℝ}
    {supp : Finset (Fin p × Fin p)} {lam : ℝ} {Ω Z : Matrix (Fin p) (Fin p) ℝ} :
    IsSupportConstrainedAccordKKT S supp lam Ω Z ↔
      Ω ∈ accordDom p ∧ (∀ ij, ij ∉ supp → Ω ij.1 ij.2 = 0) ∧
        MemEntryL1Subdiff Ω Z ∧
          restrictSupport supp (-Ω.diagPart⁻¹ + Ω * S + lam • Z) = 0 := by rfl

/-- General position condition as phrased in the text using `n`-element signed column subsets. -/
def ColumnsInGeneralPositionPaper (X : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  ∀ (idx : Fin n ↪ Fin p) (s : Fin n → ℝ), (∀ k, s k = 1 ∨ s k = -1) →
    ∀ j : Fin p, j ∉ Set.range idx → ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
      (sgn • fun r : Fin n ↦ X r j) ∉
        affineSpan ℝ (Set.range fun k : Fin n ↦ s k • fun r : Fin n ↦ X r (idx k))

theorem columnsInGeneralPositionPaper_def (X : Matrix (Fin n) (Fin p) ℝ) :
    ColumnsInGeneralPositionPaper X ↔
      ∀ (idx : Fin n ↪ Fin p) (s : Fin n → ℝ), (∀ k, s k = 1 ∨ s k = -1) →
        ∀ j : Fin p, j ∉ Set.range idx → ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
          (sgn • fun r : Fin n ↦ X r j) ∉
            affineSpan ℝ (Set.range fun k : Fin n ↦ s k • fun r : Fin n ↦ X r (idx k)) := by rfl

/-- Signed-subset general position over all subset sizes `1 ≤ k ≤ n`. -/
def ColumnsInGeneralPosition (X : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  ∀ (k : ℕ), 1 ≤ k → k ≤ n →
    ∀ (idx : Fin k ↪ Fin p) (s : Fin k → ℝ), (∀ m, s m = 1 ∨ s m = -1) →
      ∀ j : Fin p, j ∉ Set.range idx → ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
        (sgn • fun r : Fin n ↦ X r j) ∉
          affineSpan ℝ (Set.range fun m : Fin k ↦ s m • fun r : Fin n ↦ X r (idx m))

theorem columnsInGeneralPosition_def (X : Matrix (Fin n) (Fin p) ℝ) :
    ColumnsInGeneralPosition X ↔
      ∀ (k : ℕ), 1 ≤ k → k ≤ n →
        ∀ (idx : Fin k ↪ Fin p) (s : Fin k → ℝ), (∀ m, s m = 1 ∨ s m = -1) →
          ∀ j : Fin p, j ∉ Set.range idx → ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
            (sgn • fun r : Fin n ↦ X r j) ∉
              affineSpan ℝ (Set.range fun m : Fin k ↦ s m • fun r : Fin n ↦ X r (idx m)) := by rfl

theorem columnsInGeneralPositionPaper_iff {X : Matrix (Fin n) (Fin p) ℝ}
    (hn : 1 ≤ n) (hnp : n < p) :
    ColumnsInGeneralPositionPaper X ↔ ColumnsInGeneralPosition X := by
  refine ⟨fun h k _ hkn idx s hs j hj sgn hsgn hmem ↦ ?_,
    fun h idx s hs j hj sgn hsgn ↦ h n hn le_rfl idx s hs j hj sgn hsgn⟩
  let used : Finset (Fin p) := insert j (Finset.univ.map idx)
  have hj_not_map : j ∉ Finset.univ.map idx := by simpa using hj
  have hrem : n - k ≤ (Finset.univ \ used).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
      Finset.card_insert_of_notMem hj_not_map, Finset.card_map, Finset.card_fin]; omega
  obtain ⟨extra, hextra_sub, hextra_card⟩ := Finset.exists_subset_card_eq hrem
  let e : Fin (n - k) ≃ extra :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hextra_card])
  let idx' : Fin n → Fin p := fun m ↦
    if hm : (m : ℕ) < k then idx ⟨m, hm⟩ else (e ⟨(m : ℕ) - k, by omega⟩ : Fin p)
  have hidx'_inj : Function.Injective idx' := by
    intro a b hab; by_cases ha : (a : ℕ) < k <;> by_cases hb : (b : ℕ) < k
    · simp only [idx', ha, hb, ↓reduceDIte] at hab
      exact Fin.ext (by simpa using congr_arg Fin.val (idx.injective hab))
    · simp only [idx', ha, hb, ↓reduceDIte] at hab
      exact absurd
        (hab ▸ Finset.mem_insert_of_mem (Finset.mem_map_of_mem idx (Finset.mem_univ _)))
        (Finset.mem_sdiff.mp (hextra_sub (e _).2)).2
    · simp only [idx', ha, hb, ↓reduceDIte] at hab
      exact absurd (hab.symm ▸
          Finset.mem_insert_of_mem (Finset.mem_map_of_mem idx (Finset.mem_univ _)))
        (Finset.mem_sdiff.mp (hextra_sub (e _).2)).2
    · simp only [idx', ha, hb, ↓reduceDIte] at hab
      have hsub : (a : ℕ) - k = (b : ℕ) - k := congr_arg Fin.val (e.injective (Subtype.ext hab))
      exact Fin.ext (by omega)
  let s' : Fin n → ℝ := fun m ↦ if hm : (m : ℕ) < k then s ⟨m, hm⟩ else 1
  have hs' : ∀ m, s' m = 1 ∨ s' m = -1 := fun m ↦ by
    by_cases hm : (m : ℕ) < k <;> simp [s', hm, hs]
  have hj' : j ∉ Set.range (⟨idx', hidx'_inj⟩ : Fin n ↪ Fin p) := by
    rintro ⟨m, hm_eq⟩; change idx' m = j at hm_eq
    by_cases hm : (m : ℕ) < k
    · exact hj ⟨⟨m, hm⟩, by simpa [idx', hm] using hm_eq⟩
    · have hnot_u : ((e ⟨(m : ℕ) - k, by omega⟩ : extra) : Fin p) ∉ used :=
        (Finset.mem_sdiff.mp (hextra_sub (e _).2)).2
      simp only [idx', hm, ↓reduceDIte] at hm_eq
      exact hnot_u (by rw [hm_eq]; exact Finset.mem_insert_self j _)
  have hsub_range :
      (Set.range fun m : Fin k ↦ s m • fun r : Fin n ↦ X r (idx m)) ⊆
        Set.range fun m : Fin n ↦ s' m • fun r : Fin n ↦ X r (idx' m) := by
    rintro _ ⟨m, rfl⟩; exact ⟨⟨m.1, lt_of_lt_of_le m.2 hkn⟩, by simp [s', idx', m.2]⟩
  exact h ⟨idx', hidx'_inj⟩ s' hs' j hj' sgn hsgn (affineSpan_mono ℝ hsub_range hmem)

/-- Smooth quadratic trace part `g(Ω) = (1/2) tr(Ωᵀ Ω S)` of the ACCORD splitting. -/
noncomputable def accordSmoothPart (S Ω : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Ωᵀ * Ω * S).trace

theorem accordSmoothPart_def (S Ω : Matrix (Fin p) (Fin p) ℝ) :
    accordSmoothPart S Ω = (1 / 2 : ℝ) * (Ωᵀ * Ω * S).trace := by rfl

/-- Nonsmooth log-barrier plus `ℓ₁` part `h(Ω) = -∑_i log Ω_{ii} + λ ‖Ω‖₁` of ACCORD. -/
noncomputable def accordNonsmoothPart (lam : ℝ) (Ω : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  -(∑ i : Fin p, Real.log (Ω i i)) + lam * Ω.entryL1Norm

theorem accordNonsmoothPart_def (lam : ℝ) (Ω : Matrix (Fin p) (Fin p) ℝ) :
    accordNonsmoothPart lam Ω = -(∑ i : Fin p, Real.log (Ω i i)) + lam * Ω.entryL1Norm := by rfl

@[simp] theorem accordSmoothPart_add_accordNonsmoothPart (S : Matrix (Fin p) (Fin p) ℝ)
    (lam : ℝ) (Ω : Matrix (Fin p) (Fin p) ℝ) :
    accordSmoothPart S Ω + accordNonsmoothPart lam Ω = accordObj S lam Ω := by
  simp only [accordSmoothPart, accordNonsmoothPart, accordObj, accordRisk]; ring

/-- Closed-form scalar proximal operator for the diagonal log-barrier plus `ℓ₁` penalty. -/
noncomputable def accordProxDiag (τ lam y : ℝ) : ℝ :=
  (y - τ * lam + Real.sqrt ((y - τ * lam) ^ 2 + 4 * τ)) / 2

theorem accordProxDiag_def (τ lam y : ℝ) :
    accordProxDiag τ lam y = (y - τ * lam + Real.sqrt ((y - τ * lam) ^ 2 + 4 * τ)) / 2 := by rfl

theorem accordProxDiag_pos {τ : ℝ} (hτ : 0 < τ) (lam y : ℝ) : 0 < accordProxDiag τ lam y := by
  rw [accordProxDiag_def]
  have hlt : |y - τ * lam| < Real.sqrt ((y - τ * lam) ^ 2 + 4 * τ) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  linarith [neg_le_abs (y - τ * lam)]

theorem accordProxDiag_quad_eq {τ : ℝ} (hτ : 0 ≤ τ) (lam y : ℝ) :
    (accordProxDiag τ lam y) ^ 2 - (y - τ * lam) * accordProxDiag τ lam y - τ = 0 := by
  rw [accordProxDiag_def]; set u := y - τ * lam; set r := Real.sqrt (u ^ 2 + 4 * τ)
  have hr : r ^ 2 = u ^ 2 + 4 * τ := Real.sq_sqrt (by positivity)
  calc ((u + r) / 2) ^ 2 - u * ((u + r) / 2) - τ = (r ^ 2 - u ^ 2 - 4 * τ) / 4 := by ring
    _ = 0 := by rw [hr]; ring

/-- Closed-form forward-backward splitting iterate for ACCORD. -/
noncomputable def accordProxStep (S : Matrix (Fin p) (Fin p) ℝ) (lam τ : ℝ)
    (Ω : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j ↦
    if i = j then accordProxDiag τ lam (Ω i i - τ * (Ω * S) i i)
    else Real.softThreshold (τ * lam) (Ω i j - τ * (Ω * S) i j)

theorem accordProxStep_def (S : Matrix (Fin p) (Fin p) ℝ) (lam τ : ℝ)
    (Ω : Matrix (Fin p) (Fin p) ℝ) : accordProxStep S lam τ Ω = fun i j ↦
      if i = j then accordProxDiag τ lam (Ω i i - τ * (Ω * S) i i)
      else Real.softThreshold (τ * lam) (Ω i j - τ * (Ω * S) i j) := by rfl

@[simp] theorem accordProxStep_apply (S : Matrix (Fin p) (Fin p) ℝ) (lam τ : ℝ)
    (Ω : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) : accordProxStep S lam τ Ω i j =
      if i = j then accordProxDiag τ lam (Ω i i - τ * (Ω * S) i i)
      else Real.softThreshold (τ * lam) (Ω i j - τ * (Ω * S) i j) := by rfl

theorem accordProxStep_mem_accordDom {τ : ℝ} (hτ : 0 < τ) (S : Matrix (Fin p) (Fin p) ℝ)
    (lam : ℝ) (Ω : Matrix (Fin p) (Fin p) ℝ) : accordProxStep S lam τ Ω ∈ accordDom p :=
  fun _ ↦ by simp [accordProxDiag_pos hτ]

/-- Extended pseudo-BIC (epBIC) tuning criterion for ACCORD. -/
noncomputable def accordEpBic (n : ℕ) (S : Matrix (Fin p) (Fin p) ℝ) (γ : ℝ)
    (ΩHat : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  (2 * (n : ℝ)) * accordRisk S ΩHat + (offDiagNnz ΩHat : ℝ) * Real.log (n : ℝ) +
    4 * γ * (offDiagNnz ΩHat : ℝ) * Real.log (p : ℝ)

theorem accordEpBic_def (n : ℕ) (S : Matrix (Fin p) (Fin p) ℝ) (γ : ℝ)
    (ΩHat : Matrix (Fin p) (Fin p) ℝ) : accordEpBic n S γ ΩHat =
      (2 * (n : ℝ)) * accordRisk S ΩHat + (offDiagNnz ΩHat : ℝ) * Real.log (n : ℝ) +
        4 * γ * (offDiagNnz ΩHat : ℝ) * Real.log (p : ℝ) := by rfl

/-- Support-constrained ACCORD minimizer over `{Ω ∈ accordDom p | Ω_{suppᶜ} = 0}`. -/
def IsSupportConstrainedAccordEstimator (S : Matrix (Fin p) (Fin p) ℝ)
    (supp : Finset (Fin p × Fin p)) (lam : ℝ) (ΩTilde : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  ΩTilde ∈ accordDom p ∧ (∀ ij, ij ∉ supp → ΩTilde ij.1 ij.2 = 0) ∧
    ∀ Ω ∈ accordDom p, (∀ ij, ij ∉ supp → Ω ij.1 ij.2 = 0) →
      accordObj S lam ΩTilde ≤ accordObj S lam Ω

@[simp] theorem isSupportConstrainedAccordEstimator_iff {S : Matrix (Fin p) (Fin p) ℝ}
    {supp : Finset (Fin p × Fin p)} {lam : ℝ} {ΩTilde : Matrix (Fin p) (Fin p) ℝ} :
    IsSupportConstrainedAccordEstimator S supp lam ΩTilde ↔
      ΩTilde ∈ accordDom p ∧ (∀ ij, ij ∉ supp → ΩTilde ij.1 ij.2 = 0) ∧
        ∀ Ω ∈ accordDom p, (∀ ij, ij ∉ supp → Ω ij.1 ij.2 = 0) →
          accordObj S lam ΩTilde ≤ accordObj S lam Ω := by rfl

/-- Oracle ACCORD estimator constrained to a given true support set `supp`. -/
def IsOracleAccordEstimator (S : Matrix (Fin p) (Fin p) ℝ)
    (supp : Finset (Fin p × Fin p)) (lam : ℝ) (ΩTilde : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  IsSupportConstrainedAccordEstimator S supp lam ΩTilde

@[simp] theorem isOracleAccordEstimator_iff {S : Matrix (Fin p) (Fin p) ℝ}
    {supp : Finset (Fin p × Fin p)} {lam : ℝ} {ΩTilde : Matrix (Fin p) (Fin p) ℝ} :
    IsOracleAccordEstimator S supp lam ΩTilde ↔
      IsSupportConstrainedAccordEstimator S supp lam ΩTilde := by rfl

/-- Second-stage refitted (debiased) ACCORD estimator constrained to `matrixSupport ΩHat`. -/
def IsDebiasedAccordEstimator (S ΩHat : Matrix (Fin p) (Fin p) ℝ) (lam φ : ℝ)
    (ΩBreve : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  IsSupportConstrainedAccordEstimator S (matrixSupport ΩHat) (φ * lam) ΩBreve

@[simp] theorem isDebiasedAccordEstimator_iff {S ΩHat : Matrix (Fin p) (Fin p) ℝ}
    {lam φ : ℝ} {ΩBreve : Matrix (Fin p) (Fin p) ℝ} :
    IsDebiasedAccordEstimator S ΩHat lam φ ΩBreve ↔
      IsSupportConstrainedAccordEstimator S (matrixSupport ΩHat) (φ * lam) ΩBreve := by rfl

end ObjectivesAndAlgorithms

section HessianAndComplexity
variable {p : ℕ}

/-- Diagonal indicator operator `Υ = ∑_{i=1}^p (e_i e_iᵀ) ⊗ (e_i e_iᵀ)` on `ℝ^{p²}`. -/
def upsilonMatrix (p : ℕ) : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ :=
  Matrix.diagonal fun ji : Fin p × Fin p ↦ if ji.1 = ji.2 then 1 else 0

theorem upsilonMatrix_def (p : ℕ) :
    upsilonMatrix p = Matrix.diagonal fun ji : Fin p × Fin p ↦ if ji.1 = ji.2 then 1 else 0 := by
  rfl

@[simp] theorem upsilonMatrix_apply (p : ℕ) (ji kl : Fin p × Fin p) :
    upsilonMatrix p ji kl = if ji = kl ∧ ji.1 = ji.2 then 1 else 0 := by
  by_cases h1 : ji = kl <;> by_cases h2 : ji.1 = ji.2 <;> simp [upsilonMatrix, h1, h2]

theorem upsilonMatrix_eq_sum_kronecker (p : ℕ) :
    upsilonMatrix p = ∑ m : Fin p, Matrix.kroneckerMap (· * ·)
      (Matrix.single m m (1 : ℝ)) (Matrix.single m m (1 : ℝ)) := by
  ext ⟨j, i⟩ ⟨k, l⟩
  simp only [upsilonMatrix_apply, Prod.mk.injEq, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Matrix.single_apply]
  by_cases h : (j = k ∧ i = l) ∧ j = i
  · rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
    rw [ite_eq_left_iff.mpr (by tauto), Finset.sum_eq_single j]
    · simp
    · intro m _ hm; simp [hm]
    · simp
  · rw [ite_eq_right_iff.mpr (by tauto)]
    symm; refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases h1 : m = j ∧ m = k <;> by_cases h2 : m = i ∧ m = l
    · exfalso; exact h ⟨⟨h1.1.symm.trans h1.2, h2.1.symm.trans h2.2⟩, h1.1.symm.trans h2.1⟩
    · simp [h2]
    · simp [h1]
    · simp [h1]

@[simp] theorem upsilonMatrix_mulVec_vecColMajor (M : Matrix (Fin p) (Fin p) ℝ) :
    upsilonMatrix p *ᵥ vecColMajor M = vecColMajor M.diagPart := by
  ext ⟨j, i⟩; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (j, i)]
  · by_cases h : j = i <;> simp [h, eq_comm]
  · intro kl _ hkl; simp [hkl.symm]
  · simp

/-- Population ACCORD Hessian `Γ* = Σ* ⊗ I_p + (Ω*_D⁻¹ ⊗ Ω*_D⁻¹) Υ`. -/
noncomputable def accordPopHessian (SigmaStar ΩStar : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ :=
  Matrix.kroneckerMap (· * ·) SigmaStar 1 +
    Matrix.kroneckerMap (· * ·) ΩStar.diagPart⁻¹ ΩStar.diagPart⁻¹ * upsilonMatrix p

theorem accordPopHessian_def (SigmaStar ΩStar : Matrix (Fin p) (Fin p) ℝ) :
    accordPopHessian SigmaStar ΩStar = Matrix.kroneckerMap (· * ·) SigmaStar 1 +
      Matrix.kroneckerMap (· * ·) ΩStar.diagPart⁻¹ ΩStar.diagPart⁻¹ *
        upsilonMatrix p := by rfl

theorem accordPopHessian_mulVec_vecColMajor {SigmaStar ΩStar : Matrix (Fin p) (Fin p) ℝ}
    (hSymm : SigmaStar.IsSymm) (Δ : Matrix (Fin p) (Fin p) ℝ) :
    accordPopHessian SigmaStar ΩStar *ᵥ vecColMajor Δ =
      vecColMajor (Δ * SigmaStar + ΩStar.diagPart⁻¹ * Δ.diagPart * ΩStar.diagPart⁻¹) := by
  have hD : (ΩStar.diagPart⁻¹)ᵀ = ΩStar.diagPart⁻¹ := by
    rw [Matrix.diagPart_def, Matrix.inv_diagonal, Matrix.diagonal_transpose]
  rw [accordPopHessian_def, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
    upsilonMatrix_mulVec_vecColMajor, ← hSymm.eq, kronecker_mulVec_vecColMajor, hSymm.eq,
    Matrix.one_mul, ← hD, kronecker_mulVec_vecColMajor, hD, vecColMajor_add]

/-- Principal `S × S` submatrix block `Γ_{SS}` of a `p² × p²` operator. -/
def submatrixSS (Γ : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ) (S : Finset (Fin p × Fin p)) :
    Matrix S S ℝ := Γ.submatrix Subtype.val Subtype.val

theorem submatrixSS_def (Γ : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ)
    (S : Finset (Fin p × Fin p)) : submatrixSS Γ S = Γ.submatrix Subtype.val Subtype.val := by rfl
@[simp] theorem submatrixSS_apply (Γ : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ)
    (S : Finset (Fin p × Fin p)) (u v : S) : submatrixSS Γ S u v = Γ u.1 v.1 := by rfl

/-- Off-support `Sᶜ × S` submatrix block `Γ_{Sᶜ S}` of a `p² × p²` operator. -/
def submatrixScS (Γ : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ) (S : Finset (Fin p × Fin p)) :
    Matrix {ij : Fin p × Fin p // ij ∉ S} S ℝ := Γ.submatrix Subtype.val Subtype.val

theorem submatrixScS_def (Γ : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ)
    (S : Finset (Fin p × Fin p)) :
    submatrixScS Γ S = Γ.submatrix Subtype.val Subtype.val := by rfl
@[simp] theorem submatrixScS_apply (Γ : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ)
    (S : Finset (Fin p × Fin p)) (u : {ij : Fin p × Fin p // ij ∉ S}) (v : S) :
    submatrixScS Γ S u v = Γ u.1 v.1 := by rfl

/-- Column-major vectorization restricted to coordinates in `S`. -/
def vecColMajorS (S : Finset (Fin p × Fin p)) (M : Matrix (Fin p) (Fin p) ℝ) : S → ℝ :=
  fun ji ↦ vecColMajor M ji.1

@[simp] theorem vecColMajorS_apply (S : Finset (Fin p × Fin p))
    (M : Matrix (Fin p) (Fin p) ℝ) (ji : S) : vecColMajorS S M ji = M ji.1.2 ji.1.1 := by rfl

/-- Matrix reconstruction on `S` inverse to `vecColMajorS` under symmetric support. -/
def unvecColMajorS (S : Finset (Fin p × Fin p)) (v : S → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j ↦ if h : (j, i) ∈ S then v ⟨(j, i), h⟩ else 0

@[simp] theorem unvecColMajorS_apply (S : Finset (Fin p × Fin p)) (v : S → ℝ) (i j : Fin p) :
    unvecColMajorS S v i j = if h : (j, i) ∈ S then v ⟨(j, i), h⟩ else 0 := by rfl

@[simp] theorem vecColMajorS_unvecColMajorS (S : Finset (Fin p × Fin p)) (v : S → ℝ) :
    vecColMajorS S (unvecColMajorS S v) = v := by ext ⟨⟨j, i⟩, h⟩; simp [h]

theorem unvecColMajorS_vecColMajorS {S : Finset (Fin p × Fin p)}
    (hS : ∀ ij : Fin p × Fin p, ij.swap ∈ S ↔ ij ∈ S) (M : Matrix (Fin p) (Fin p) ℝ) :
    unvecColMajorS S (vecColMajorS S M) = restrictSupport S M := by
  ext i j; by_cases h : (j, i) ∈ S
  · have hij : (i, j) ∈ S := (hS (j, i)).mpr h
    simp [h, hij]
  · have hij : (i, j) ∉ S := fun hs ↦ h ((hS (i, j)).mpr hs)
    simp [h, hij]

@[simp] theorem entryMaxNorm_unvecColMajorS (S : Finset (Fin p × Fin p)) (v : S → ℝ) :
    Matrix.entryMaxNorm (unvecColMajorS S v) = ‖v‖ := by
  apply le_antisymm
  · rw [entryMaxNorm_le_iff_of_nonneg (norm_nonneg v)]; intro i j
    by_cases h : (j, i) ∈ S
    · simpa [Real.norm_eq_abs, h] using norm_le_pi_norm v ⟨(j, i), h⟩
    · simp [h, norm_nonneg v]
  · rw [pi_norm_le_iff_of_nonneg (Matrix.entryMaxNorm_nonneg _)]; rintro ⟨⟨j, i⟩, h⟩
    simpa [Real.norm_eq_abs, h] using Matrix.abs_entry_le_entryMaxNorm (unvecColMajorS S v) i j

theorem norm_vecColMajorS {S : Finset (Fin p × Fin p)}
    (hS : ∀ ij : Fin p × Fin p, ij.swap ∈ S ↔ ij ∈ S) (M : Matrix (Fin p) (Fin p) ℝ) :
    ‖vecColMajorS S M‖ = Matrix.entryMaxNorm (restrictSupport S M) := by
  rw [← entryMaxNorm_unvecColMajorS S (vecColMajorS S M), unvecColMajorS_vecColMajorS hS]

/-- Column-major vectorization restricted to coordinates outside `S`. -/
def vecColMajorSc (S : Finset (Fin p × Fin p)) (M : Matrix (Fin p) (Fin p) ℝ) :
    {ji : Fin p × Fin p // ji ∉ S} → ℝ := fun ji ↦ vecColMajor M ji.1

@[simp] theorem vecColMajorSc_apply (S : Finset (Fin p × Fin p))
    (M : Matrix (Fin p) (Fin p) ℝ) (ji : {ji : Fin p × Fin p // ji ∉ S}) :
    vecColMajorSc S M ji = M ji.1.2 ji.1.1 := by rfl

theorem norm_vecColMajorSc {S : Finset (Fin p × Fin p)}
    (hS : ∀ ij : Fin p × Fin p, ij.swap ∈ S ↔ ij ∈ S) (M : Matrix (Fin p) (Fin p) ℝ) :
    ‖vecColMajorSc S M‖ = Matrix.entryMaxNorm (restrictSupport Sᶜ M) := by
  have hSc : ∀ ij : Fin p × Fin p, ij.swap ∈ Sᶜ ↔ ij ∈ Sᶜ := fun ij ↦ by simp [hS ij]
  rw [← norm_vecColMajorS hSc M, Pi.norm_def, Pi.norm_def]
  simp only [vecColMajorS_apply, vecColMajorSc_apply]
  congr 1; apply le_antisymm
  · exact Finset.sup_le fun ⟨ji, hji⟩ _ ↦
      Finset.le_sup (f := fun u : ↥Sᶜ ↦ ‖M u.1.2 u.1.1‖₊)
        (Finset.mem_univ ⟨ji, Finset.mem_compl.mpr hji⟩)
  · exact Finset.sup_le fun ⟨ji, hji⟩ _ ↦
      Finset.le_sup (f := fun u : {ji // ji ∉ S} ↦ ‖M u.1.2 u.1.1‖₊)
        (Finset.mem_univ ⟨ji, Finset.mem_compl.mp hji⟩)

theorem submatrixSS_mulVec_vecColMajorS (Γ : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ)
    (S : Finset (Fin p × Fin p)) (hS : ∀ ij : Fin p × Fin p, ij.swap ∈ S ↔ ij ∈ S)
    {Δ : Matrix (Fin p) (Fin p) ℝ} (hΔ : ∀ ij, ij ∉ S → Δ ij.1 ij.2 = 0) :
    submatrixSS Γ S *ᵥ vecColMajorS S Δ = fun ji : S ↦ (Γ *ᵥ vecColMajor Δ) ji.1 := by
  ext ji; simp only [Matrix.mulVec, dotProduct, submatrixSS_apply, vecColMajorS_apply]
  rw [Finset.sum_coe_sort S (fun kl ↦ Γ ji.1 kl * Δ kl.2 kl.1)]
  refine Finset.sum_subset (Finset.subset_univ S) fun kl _ hkl ↦ ?_
  exact mul_eq_zero_of_right _ (hΔ kl.swap (fun hs ↦ hkl ((hS kl).mp hs)))

theorem submatrixScS_mulVec_vecColMajorS (Γ : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ)
    (S : Finset (Fin p × Fin p)) (hS : ∀ ij : Fin p × Fin p, ij.swap ∈ S ↔ ij ∈ S)
    {Δ : Matrix (Fin p) (Fin p) ℝ} (hΔ : ∀ ij, ij ∉ S → Δ ij.1 ij.2 = 0) :
    submatrixScS Γ S *ᵥ vecColMajorS S Δ =
      fun ji : {ij : Fin p × Fin p // ij ∉ S} ↦ (Γ *ᵥ vecColMajor Δ) ji.1 := by
  ext ji; simp only [Matrix.mulVec, dotProduct, submatrixScS_apply, vecColMajorS_apply]
  rw [Finset.sum_coe_sort S (fun kl ↦ Γ ji.1 kl * Δ kl.2 kl.1)]
  refine Finset.sum_subset (Finset.subset_univ S) fun kl _ hkl ↦ ?_
  exact mul_eq_zero_of_right _ (hΔ kl.swap (fun hs ↦ hkl ((hS kl).mp hs)))

/-- Irrepresentability condition `|||Γ*_{Sᶜ S} (Γ*_{SS})⁻¹|||_∞ ≤ 1 - α`. -/
def IrrepresentabilityCondition (SigmaStar ΘStar : Matrix (Fin p) (Fin p) ℝ) (α : ℝ) : Prop :=
  Matrix.linftyOpNorm
    (submatrixScS (accordPopHessian SigmaStar (trueAccordParam ΘStar)) (matrixSupport ΘStar) *
      (submatrixSS (accordPopHessian SigmaStar (trueAccordParam ΘStar))
        (matrixSupport ΘStar))⁻¹) ≤ 1 - α

@[simp] theorem irrepresentabilityCondition_iff {SigmaStar ΘStar : Matrix (Fin p) (Fin p) ℝ}
    {α : ℝ} : IrrepresentabilityCondition SigmaStar ΘStar α ↔
      Matrix.linftyOpNorm
        (submatrixScS (accordPopHessian SigmaStar (trueAccordParam ΘStar)) (matrixSupport ΘStar) *
          (submatrixSS (accordPopHessian SigmaStar (trueAccordParam ΘStar))
            (matrixSupport ΘStar))⁻¹) ≤ 1 - α := by rfl

/-- Complexity parameter `κ_{Ω*} = |||Ω*|||_∞`. -/
noncomputable def kappaOmega (ΘStar : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  Matrix.linftyOpNorm (trueAccordParam ΘStar)

theorem kappaOmega_def (ΘStar : Matrix (Fin p) (Fin p) ℝ) :
    kappaOmega ΘStar = Matrix.linftyOpNorm (trueAccordParam ΘStar) := by rfl
theorem kappaOmega_nonneg (ΘStar : Matrix (Fin p) (Fin p) ℝ) : 0 ≤ kappaOmega ΘStar :=
  Matrix.linftyOpNorm_nonneg _

/-- Complexity parameter `κ_{Γ*} = |||(Γ*_{SS})⁻¹|||_∞`. -/
noncomputable def kappaGamma (SigmaStar ΘStar : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  Matrix.linftyOpNorm
    ((submatrixSS (accordPopHessian SigmaStar (trueAccordParam ΘStar)) (matrixSupport ΘStar))⁻¹)

theorem kappaGamma_def (SigmaStar ΘStar : Matrix (Fin p) (Fin p) ℝ) :
    kappaGamma SigmaStar ΘStar = Matrix.linftyOpNorm
      ((submatrixSS (accordPopHessian SigmaStar (trueAccordParam ΘStar))
        (matrixSupport ΘStar))⁻¹) := by rfl
theorem kappaGamma_nonneg (SigmaStar ΘStar : Matrix (Fin p) (Fin p) ℝ) :
    0 ≤ kappaGamma SigmaStar ΘStar := Matrix.linftyOpNorm_nonneg _

/-- Diagonal inverse complexity parameter `γ₁ = |||Ω*_D⁻¹|||_∞`. -/
noncomputable def gammaOne (ΘStar : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  Matrix.linftyOpNorm (trueAccordParam ΘStar).diagPart⁻¹

theorem gammaOne_def (ΘStar : Matrix (Fin p) (Fin p) ℝ) :
    gammaOne ΘStar = Matrix.linftyOpNorm (trueAccordParam ΘStar).diagPart⁻¹ := by rfl
theorem gammaOne_nonneg (ΘStar : Matrix (Fin p) (Fin p) ℝ) : 0 ≤ gammaOne ΘStar :=
  Matrix.linftyOpNorm_nonneg _

theorem inv_trueAccordParam_diag_le_gammaOne {ΘStar : Matrix (Fin p) (Fin p) ℝ}
    (hΘ : ΘStar ∈ accordDom p) (i : Fin p) :
    (trueAccordParam ΘStar i i)⁻¹ ≤ gammaOne ΘStar := by
  rw [gammaOne_def, inv_diagPart_of_mem_accordDom (trueAccordParam_mem_accordDom hΘ),
    linftyOpNorm_diagonal]
  exact (le_abs_self _).trans (norm_le_pi_norm (fun k ↦ (trueAccordParam ΘStar k k)⁻¹) i)

/-- Minimum nonzero magnitude `ω_min = min_{(i,j) ∈ S} |ω*_{ij}|` on the true support. -/
noncomputable def omegaMin (ΘStar : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  if h : (matrixSupport ΘStar).Nonempty then
    (matrixSupport ΘStar).inf' h fun ij ↦ |trueAccordParam ΘStar ij.1 ij.2|
  else 0

theorem omegaMin_def (ΘStar : Matrix (Fin p) (Fin p) ℝ) : omegaMin ΘStar =
    if h : (matrixSupport ΘStar).Nonempty then
      (matrixSupport ΘStar).inf' h fun ij ↦ |trueAccordParam ΘStar ij.1 ij.2| else 0 := by rfl

@[simp] theorem omegaMin_of_nonempty {ΘStar : Matrix (Fin p) (Fin p) ℝ}
    (h : (matrixSupport ΘStar).Nonempty) :
    omegaMin ΘStar = (matrixSupport ΘStar).inf' h fun ij ↦ |trueAccordParam ΘStar ij.1 ij.2| := by
  simp [omegaMin, h]

@[simp] theorem omegaMin_of_empty {ΘStar : Matrix (Fin p) (Fin p) ℝ}
    (h : matrixSupport ΘStar = ∅) : omegaMin ΘStar = 0 := by simp [omegaMin, h]

theorem omegaMin_nonneg (ΘStar : Matrix (Fin p) (Fin p) ℝ) : 0 ≤ omegaMin ΘStar := by
  rw [omegaMin_def]; split_ifs with h
  · exact Finset.le_inf' h _ fun _ _ ↦ abs_nonneg _
  · exact le_rfl

theorem omegaMin_le_abs_of_mem {ΘStar : Matrix (Fin p) (Fin p) ℝ}
    {ij : Fin p × Fin p} (hij : ij ∈ matrixSupport ΘStar) :
    omegaMin ΘStar ≤ |trueAccordParam ΘStar ij.1 ij.2| := by
  rw [omegaMin_of_nonempty ⟨ij, hij⟩]; exact Finset.inf'_le _ hij

theorem omegaMin_pos {ΘStar : Matrix (Fin p) (Fin p) ℝ}
    (hΘ : ΘStar ∈ accordDom p) (hS : (matrixSupport ΘStar).Nonempty) : 0 < omegaMin ΘStar := by
  rw [omegaMin_of_nonempty hS, Finset.lt_inf'_iff]; intro ij hij
  rw [← matrixSupport_trueAccordParam hΘ, mem_matrixSupport_iff] at hij
  exact abs_pos.mpr hij

/-- Empirical ACCORD risk gradient `∇ℓ(Ω) = -Ω_D⁻¹ + Ω S`. -/
noncomputable def accordEmpGrad (S Ω : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  -Ω.diagPart⁻¹ + Ω * S

theorem accordEmpGrad_def (S Ω : Matrix (Fin p) (Fin p) ℝ) :
    accordEmpGrad S Ω = -Ω.diagPart⁻¹ + Ω * S := by rfl

@[simp] theorem accordEmpGrad_trueAccordParam {SigmaStar ΘStar : Matrix (Fin p) (Fin p) ℝ}
    (hΘ : ΘStar ∈ accordDom p) (hInv : ΘStar * SigmaStar = 1) :
    accordEmpGrad SigmaStar (trueAccordParam ΘStar) = 0 := by
  rw [accordEmpGrad_def, trueAccordParam_mul_cov hΘ hInv, neg_add_cancel]

/-- First-order Taylor (Bregman) remainder `ℰ(Δ) = ℓ(Ω* + Δ) - ℓ(Ω*) - ⟨∇ℓ(Ω*), Δ⟩_F`. -/
noncomputable def accordBregmanError (S ΩStar Δ : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  accordRisk S (ΩStar + Δ) - accordRisk S ΩStar - Matrix.frobInner (accordEmpGrad S ΩStar) Δ

theorem accordBregmanError_def (S ΩStar Δ : Matrix (Fin p) (Fin p) ℝ) :
    accordBregmanError S ΩStar Δ =
      accordRisk S (ΩStar + Δ) - accordRisk S ΩStar -
        Matrix.frobInner (accordEmpGrad S ΩStar) Δ := by rfl

@[simp] theorem accordBregmanError_zero_right (S ΩStar : Matrix (Fin p) (Fin p) ℝ) :
    accordBregmanError S ΩStar 0 = 0 := by simp [accordBregmanError]

/-- Restricted cone `ℂ(S) = {Δ | ‖Δ_{Sᶜ}‖₁ ≤ 3 ‖Δ_S‖₁}` for high-dimensional M-estimation. -/
def accordRestrictedCone (S : Finset (Fin p × Fin p)) : Set (Matrix (Fin p) (Fin p) ℝ) :=
  {Δ | entryL1NormOn Sᶜ Δ ≤ 3 * entryL1NormOn S Δ}

theorem accordRestrictedCone_def (S : Finset (Fin p × Fin p)) :
    accordRestrictedCone S = {Δ | entryL1NormOn Sᶜ Δ ≤ 3 * entryL1NormOn S Δ} := by rfl

@[simp] theorem mem_accordRestrictedCone_iff {S : Finset (Fin p × Fin p)}
    {Δ : Matrix (Fin p) (Fin p) ℝ} :
    Δ ∈ accordRestrictedCone S ↔ entryL1NormOn Sᶜ Δ ≤ 3 * entryL1NormOn S Δ := by rfl

theorem zero_mem_accordRestrictedCone (S : Finset (Fin p × Fin p)) :
    (0 : Matrix (Fin p) (Fin p) ℝ) ∈ accordRestrictedCone S := by simp [accordRestrictedCone]

theorem entryL1Norm_le_of_mem_accordRestrictedCone {S : Finset (Fin p × Fin p)}
    {Δ : Matrix (Fin p) (Fin p) ℝ} (hΔ : Δ ∈ accordRestrictedCone S) :
    Δ.entryL1Norm ≤ 4 * entryL1NormOn S Δ := by
  rw [← entryL1NormOn_add_compl S Δ]; have h := mem_accordRestrictedCone_iff.mp hΔ; linarith

theorem entryL1Norm_le_sqrt_of_mem_accordRestrictedCone {S : Finset (Fin p × Fin p)}
    {Δ : Matrix (Fin p) (Fin p) ℝ} (hΔ : Δ ∈ accordRestrictedCone S) :
    Δ.entryL1Norm ≤ 4 * Real.sqrt (S.card : ℝ) * Δ.frobNorm := by
  have h1 := entryL1Norm_le_of_mem_accordRestrictedCone hΔ
  have h2 := entryL1NormOn_le_sqrt_card_mul_frobNorm S Δ
  linarith

end HessianAndComplexity

end Papers.arxiv_2412_11554
