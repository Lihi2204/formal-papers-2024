module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elliz Akindji, Julia Slipantschuk, Oscar F.
   Bandtlow, Wolfram Just, "Convergence properties of dynamic mode decomposition for analytic
   interval maps", arXiv:2404.08512, https://arxiv.org/abs/2404.08512. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Legendre
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gram Operator Bounds, Hilbert Matrix Norm, and Finite-Node Gram Invertibility

Formalizes the finite-section projection and matrix lifting calculus on $\ell^2(\mathbb{N}_0)$,
the boundedness of the infinite Hilbert operator ($\|F\|_{\ell^2} \le \pi$) and monomial
$L^2([-1, 1])$ Gram operator ($\|H_N\|_{\ell^2} \le \|H\|_{\ell^2} \le \pi$), the exact
exponential pseudoinverse norm bound $\|H_N^{\dagger}\|_{\ell^2} \le (1 + \sqrt{2})^{2N}$ via
Legendre polynomial coefficient majorants, and the positive definiteness and invertibility of
empirical finite-node Gram matrices $\hat{H}_N^{(M)}$ for $M \ge N$ distinct real nodes.

## Main declarations

* **Projections and matrix lifting**: `Ell2`, `gammaConst`, `euclidToEll2`, `ell2ToEuclid`,
  `projN`, `liftMatrix`, `norm_liftMatrix`, `finiteDimensional_range_projN`,
  `finiteDimensional_range_liftMatrix`.
* **Hilbert and monomial Gram operators**: `hilbertOp`, `norm_hilbertOp_le_pi`, `signFlipOp`,
  `gramOp`, `norm_gramOp_le_pi`, `gramOpN`, `norm_gramOpN_le`, `norm_gramOpN_le_pi`, `gramMat`,
  `gramMat_eq_integral`, `gramOpN_eq_liftMatrix`.
* **Legendre majorant and Gram pseudoinverse bound**: `legendreCoeffAbsSum`, `legendreMajorant`,
  `sum_sq_coeff_legendre_le`, `isHermitian_gramMat`, `isUnit_gramMat`, `gramOpNPseudoinv`,
  `norm_gramOpNPseudoinv_le`, `exists_norm_gramOpNPseudoinv_le`.
* **Empirical finite-node Gram matrix**: `nodeGramMat`, `inner_nodeGramMat_re`,
  `inner_nodeGramMat_re_pos`, `isUnit_nodeGramMat`, `liftMatrix_nodeGramMat_comp_inv`,
  `liftMatrix_inv_comp_nodeGramMat`.

## Source correspondence

* `ms.tex`:
  - Section 2.3: `projN`, `liftMatrix`, `gramOp`,
    `gramOpN`, `gramOpNPseudoinv` and their algebraic identities.
  - Lemma 2.9: `norm_gramOp_le_pi`, `norm_gramOpN_le`, `norm_gramOpN_le_pi`,
    `norm_gramOpNPseudoinv_le`, `exists_norm_gramOpNPseudoinv_le`.
  - Equation and finite-node Gram lifting: `nodeGramMat`,
    `inner_nodeGramMat_re`, `inner_nodeGramMat_re_pos`, `isUnit_nodeGramMat`,
    `liftMatrix_nodeGramMat_comp_inv`, `liftMatrix_inv_comp_nodeGramMat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_08512

open scoped BigOperators ComplexConjugate

/-- The complex sequence Hilbert space `ℓ²(ℕ₀)`. -/
noncomputable abbrev Ell2 := lp (fun _ : ℕ ↦ ℂ) 2

/-- The exponential growth constant `γ = (1 + √2)²` controlling the condition number of the
monomial Gram matrix on `[-1, 1]`. -/
@[expose] noncomputable def gammaConst : ℝ := (1 + Real.sqrt 2) ^ 2

private lemma gammaConst_pos : 0 < gammaConst := by unfold gammaConst; positivity

/-! ### 1. Orthogonal Projection `projN` and Finite-Section Matrix Lifting `liftMatrix` -/

section ProjectionsAndLifting

private lemma lp_norm_sq_eq_tsum (x : Ell2) : ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) x
private lemma lp_summable_norm_sq (x : Ell2) : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
  simpa using (lp.memℓp x).summable (by norm_num : 0 < (2 : ENNReal).toReal)
private lemma memℓp_two_of_summable {f : ℕ → ℂ} (hf : Summable (fun n : ℕ ↦ ‖f n‖ ^ 2)) :
    Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]; simpa using hf
private lemma sq_le_sq_to_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith
private lemma sq_eq_sq_to_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b := by
  nlinarith

/-- Isometric embedding of `EuclideanSpace ℂ (Fin N)` into the first `N` coordinates of `Ell2`. -/
noncomputable def euclidToEll2 (N : ℕ) : EuclideanSpace ℂ (Fin N) →ₗᵢ[ℂ] Ell2 where
  toFun v := ⟨fun n ↦ if h : n < N then v ⟨n, h⟩ else 0, by
    refine memℓp_two_of_summable (summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ ?_)
    rw [Finset.mem_range, not_lt] at hn; simp [not_lt.mpr hn]⟩
  map_add' u v := by
    ext n; change (if h : n < N then (u + v) ⟨n, h⟩ else 0) =
      (if h : n < N then u ⟨n, h⟩ else 0) + (if h : n < N then v ⟨n, h⟩ else 0)
    split_ifs <;> simp
  map_smul' c v := by
    ext n; change (if h : n < N then (c • v) ⟨n, h⟩ else 0) =
      c * (if h : n < N then v ⟨n, h⟩ else 0)
    split_ifs <;> simp
  norm_map' v := by
    refine sq_eq_sq_to_eq (norm_nonneg _) (norm_nonneg _) ?_
    rw [lp_norm_sq_eq_tsum, EuclideanSpace.norm_sq_eq, tsum_eq_sum (s := Finset.range N)]
    · have hfin : ∑ i : Fin N, ‖v i‖ ^ 2 =
          ∑ n ∈ Finset.range N, if h : n < N then ‖v ⟨n, h⟩‖ ^ 2 else 0 := by
        simpa using Fin.sum_univ_eq_sum_range (fun n ↦ if h : n < N then ‖v ⟨n, h⟩‖ ^ 2 else 0) N
      rw [hfin]; refine Finset.sum_congr rfl fun n hn ↦ ?_
      change ‖if h : n < N then v ⟨n, h⟩ else 0‖ ^ 2 = _
      simp [Finset.mem_range.mp hn]
    · intro n hn; rw [Finset.mem_range, not_lt] at hn
      change ‖if h : n < N then v ⟨n, h⟩ else 0‖ ^ 2 = 0; simp [not_lt.mpr hn]

@[simp]
theorem euclidToEll2_apply (N : ℕ) (v : EuclideanSpace ℂ (Fin N)) (n : ℕ) :
    euclidToEll2 N v n = if h : n < N then v ⟨n, h⟩ else 0 := by rfl

/-- Continuous coordinate restriction from `Ell2` to `EuclideanSpace ℂ (Fin N)`. -/
noncomputable def ell2ToEuclid (N : ℕ) : Ell2 →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin N ↦ x i.val)
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }
    1 fun x ↦ by
      rw [one_mul]; refine sq_le_sq_to_le (norm_nonneg _) ?_
      rw [EuclideanSpace.norm_sq_eq, lp_norm_sq_eq_tsum]
      have h1 : ∑ i : Fin N, ‖x i.val‖ ^ 2 = ∑ n ∈ Finset.range N, ‖x n‖ ^ 2 := by
        simpa using Fin.sum_univ_eq_sum_range (fun n ↦ ‖x n‖ ^ 2) N
      change ∑ i : Fin N, ‖x i.val‖ ^ 2 ≤ _
      rw [h1]
      exact (lp_summable_norm_sq x).sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity)

@[simp]
theorem ell2ToEuclid_apply (N : ℕ) (x : Ell2) (i : Fin N) :
    ell2ToEuclid N x i = x i.val := by rfl

/-- The operator norm of `ell2ToEuclid N` is at most `1`. -/
theorem norm_ell2ToEuclid_le_one (N : ℕ) : ‖ell2ToEuclid N‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The canonical orthogonal projection `P_N` onto the first `N` coordinates of `Ell2`. -/
noncomputable def projN (N : ℕ) : Ell2 →L[ℂ] Ell2 :=
  (euclidToEll2 N).toContinuousLinearMap.comp (ell2ToEuclid N)

/-- Restriction followed by isometric embedding equals `projN N`. -/
theorem euclidToEll2_comp_ell2ToEuclid (N : ℕ) :
    (euclidToEll2 N).toContinuousLinearMap.comp (ell2ToEuclid N) = projN N := by rfl

/-- Isometric embedding followed by restriction is the identity on `EuclideanSpace ℂ (Fin N)`. -/
theorem ell2ToEuclid_comp_euclidToEll2 (N : ℕ) :
    (ell2ToEuclid N).comp (euclidToEll2 N).toContinuousLinearMap = 1 := by
  ext v i; change (if h : i.val < N then v ⟨i.val, h⟩ else 0) = v i; simp [i.isLt]

@[simp]
theorem projN_apply (N : ℕ) (x : Ell2) (n : ℕ) :
    projN N x n = if n < N then x n else 0 := by
  change (if h : n < N then (ell2ToEuclid N x) ⟨n, h⟩ else 0) = _
  split_ifs <;> rfl

/-- `projN N` is idempotent under composition. -/
theorem projN_comp_projN (N : ℕ) : (projN N).comp (projN N) = projN N := by
  ext x n; by_cases h : n < N <;> simp [h]

/-- `projN N` is an idempotent element of the operator algebra on `Ell2`. -/
theorem isIdempotentElem_projN (N : ℕ) : IsIdempotentElem (projN N) := projN_comp_projN N

/-- `projN N` is self-adjoint on `Ell2`. -/
theorem isSelfAdjoint_projN (N : ℕ) : IsSelfAdjoint (projN N) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y; simp only [lp.inner_eq_tsum]; congr 1; ext n
  change inner ℂ (projN N x n) (y n) = inner ℂ (x n) (projN N y n)
  rw [projN_apply, projN_apply]; split_ifs <;> simp

/-- The operator norm of `projN N` is at most `1`. -/
theorem norm_projN_le_one (N : ℕ) : ‖projN N‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]; change ‖euclidToEll2 N (ell2ToEuclid N x)‖ ≤ ‖x‖
  rw [(euclidToEll2 N).norm_map]
  exact le_trans (ContinuousLinearMap.le_opNorm (ell2ToEuclid N) x)
    (by simpa using mul_le_mul_of_nonneg_right (norm_ell2ToEuclid_le_one N) (norm_nonneg x))

/-- For `1 ≤ N`, the operator norm of `projN N` equals `1`. -/
theorem norm_projN_eq_one {N : ℕ} (hN : 1 ≤ N) : ‖projN N‖ = 1 := by
  refine le_antisymm (norm_projN_le_one N) ?_
  let e0 : Ell2 := lp.single 2 0 (1 : ℂ)
  have he0 : ‖e0‖ = 1 := by simp [e0, lp.norm_single]
  have hfix : projN N e0 = e0 := by
    ext n; rw [projN_apply]
    by_cases hn : n = 0
    · subst hn; simp [show 0 < N by omega]
    · simp [e0, lp.single_apply, hn]
  have hle := ContinuousLinearMap.le_opNorm (projN N) e0
  rw [hfix, he0, mul_one] at hle; exact hle

/-- The complementary projection `1 - projN N` has operator norm at most `1`. -/
theorem norm_one_sub_projN_le_one (N : ℕ) : ‖(1 : Ell2 →L[ℂ] Ell2) - projN N‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]; refine sq_le_sq_to_le (norm_nonneg _) ?_
  rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
  refine Summable.tsum_le_tsum (fun n ↦ ?_) (lp_summable_norm_sq _) (lp_summable_norm_sq x)
  change ‖x n - projN N x n‖ ^ 2 ≤ ‖x n‖ ^ 2
  rw [projN_apply]; split_ifs <;> simp

/-- The range of `projN N` is finite-dimensional. -/
theorem finiteDimensional_range_projN (N : ℕ) :
    FiniteDimensional ℂ (LinearMap.range (projN N).toLinearMap) := by
  have hle : LinearMap.range (projN N).toLinearMap ≤
      LinearMap.range (euclidToEll2 N).toLinearMap := by
    rintro y ⟨x, rfl⟩; exact ⟨ell2ToEuclid N x, rfl⟩
  have := LinearMap.finiteDimensional_range (euclidToEll2 N).toLinearMap
  exact Submodule.finiteDimensional_of_le hle

/-- Lift an `N × N` complex matrix to a finite-rank bounded operator on `Ell2` acting on the first
`N` coordinates and vanishing on the orthogonal complement. -/
noncomputable def liftMatrix (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) : Ell2 →L[ℂ] Ell2 :=
  (euclidToEll2 N).toContinuousLinearMap.comp
    ((Matrix.toEuclideanLin A).toContinuousLinearMap.comp (ell2ToEuclid N))

/-- Lifting an `N × N` matrix preserves its Euclidean operator norm. -/
theorem norm_liftMatrix (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    ‖liftMatrix N A‖ = ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    change ‖euclidToEll2 N ((Matrix.toEuclideanLin A).toContinuousLinearMap (ell2ToEuclid N x))‖ ≤ _
    rw [(euclidToEll2 N).norm_map]
    calc
      _ ≤ ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ * ‖ell2ToEuclid N x‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ * ‖x‖ :=
        mul_le_mul_of_nonneg_left (le_trans (ContinuousLinearMap.le_opNorm _ _)
          (by simpa using mul_le_mul_of_nonneg_right (norm_ell2ToEuclid_le_one N) (norm_nonneg x)))
          (norm_nonneg _)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    have hinv : ell2ToEuclid N (euclidToEll2 N v) = v :=
      congrArg (fun T : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) ↦ T v)
        (ell2ToEuclid_comp_euclidToEll2 N)
    have hlift : liftMatrix N A (euclidToEll2 N v) =
        euclidToEll2 N ((Matrix.toEuclideanLin A).toContinuousLinearMap v) := by
      change euclidToEll2 N ((Matrix.toEuclideanLin A).toContinuousLinearMap
        (ell2ToEuclid N (euclidToEll2 N v))) = _; rw [hinv]
    rw [← (euclidToEll2 N).norm_map, ← hlift, ← (euclidToEll2 N).norm_map v]
    exact ContinuousLinearMap.le_opNorm _ _

/-- Matrix lifting is multiplicative. -/
theorem liftMatrix_mul (N : ℕ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    liftMatrix N (A * B) = (liftMatrix N A).comp (liftMatrix N B) := by
  ext x n
  change (if h : n < N then (Matrix.toEuclideanLin (A * B) (ell2ToEuclid N x)) ⟨n, h⟩ else 0) =
    if h : n < N then (Matrix.toEuclideanLin A (ell2ToEuclid N
      (euclidToEll2 N (Matrix.toEuclideanLin B (ell2ToEuclid N x))))) ⟨n, h⟩ else 0
  split_ifs with h
  · have h1 : ell2ToEuclid N (euclidToEll2 N (Matrix.toEuclideanLin B (ell2ToEuclid N x))) =
        Matrix.toEuclideanLin B (ell2ToEuclid N x) :=
      congrArg (fun T : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) ↦ T _)
        (ell2ToEuclid_comp_euclidToEll2 N)
    rw [h1, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  · rfl

/-- Lifting the `N × N` identity matrix yields `projN N`. -/
theorem liftMatrix_one (N : ℕ) : liftMatrix N 1 = projN N := by
  ext x n
  change (if h : n < N then (Matrix.toEuclideanLin (1 : Matrix (Fin N) (Fin N) ℂ)
    (ell2ToEuclid N x)) ⟨n, h⟩ else 0) = if h : n < N then (ell2ToEuclid N x) ⟨n, h⟩ else 0
  split_ifs with h <;> simp [Matrix.toLpLin_one]

/-- Matrix lifting is additive. -/
theorem liftMatrix_add (N : ℕ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    liftMatrix N (A + B) = liftMatrix N A + liftMatrix N B := by
  ext x n
  change (if h : n < N then (Matrix.toEuclideanLin (A + B) (ell2ToEuclid N x)) ⟨n, h⟩ else 0) =
    (if h : n < N then (Matrix.toEuclideanLin A (ell2ToEuclid N x)) ⟨n, h⟩ else 0) +
    (if h : n < N then (Matrix.toEuclideanLin B (ell2ToEuclid N x)) ⟨n, h⟩ else 0)
  split_ifs with h <;> simp [map_add]

/-- Matrix lifting preserves subtraction. -/
theorem liftMatrix_sub (N : ℕ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    liftMatrix N (A - B) = liftMatrix N A - liftMatrix N B := by
  ext x n
  change (if h : n < N then (Matrix.toEuclideanLin (A - B) (ell2ToEuclid N x)) ⟨n, h⟩ else 0) =
    (if h : n < N then (Matrix.toEuclideanLin A (ell2ToEuclid N x)) ⟨n, h⟩ else 0) -
    (if h : n < N then (Matrix.toEuclideanLin B (ell2ToEuclid N x)) ⟨n, h⟩ else 0)
  split_ifs with h <;> simp [map_sub]

/-- Lifting the zero matrix yields the zero operator. -/
theorem liftMatrix_zero (N : ℕ) : liftMatrix N 0 = 0 := by
  ext x n
  change (if h : n < N then
    (Matrix.toEuclideanLin (0 : Matrix (Fin N) (Fin N) ℂ) (ell2ToEuclid N x)) ⟨n, h⟩ else 0) = 0
  split_ifs <;> simp

/-- Composing `projN N` on the left of `liftMatrix N A` leaves it unchanged. -/
theorem projN_comp_liftMatrix (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    (projN N).comp (liftMatrix N A) = liftMatrix N A := by
  rw [← liftMatrix_one, ← liftMatrix_mul, one_mul]

/-- Composing `projN N` on the right of `liftMatrix N A` leaves it unchanged. -/
theorem liftMatrix_comp_projN (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    (liftMatrix N A).comp (projN N) = liftMatrix N A := by
  rw [← liftMatrix_one, ← liftMatrix_mul, mul_one]

/-- Matrix entries of `liftMatrix N A` on standard basis vectors `lp.single 2 ℓ 1`. -/
theorem liftMatrix_apply_single (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) (ℓ k : ℕ) :
    liftMatrix N A (lp.single 2 ℓ (1 : ℂ)) k =
      if hk : k < N then if hℓ : ℓ < N then A ⟨k, hk⟩ ⟨ℓ, hℓ⟩ else 0 else 0 := by
  let eℓ : Ell2 := lp.single 2 ℓ (1 : ℂ)
  change (if hk : k < N then (Matrix.toEuclideanLin A (ell2ToEuclid N eℓ)) ⟨k, hk⟩ else 0) = _
  split_ifs with hk hℓ
  · rw [Matrix.toLpLin_apply]; change Matrix.mulVec A (fun j : Fin N ↦ eℓ j.val) ⟨k, hk⟩ = _
    simp only [Matrix.mulVec, dotProduct, eℓ, lp.single_apply]
    rw [Finset.sum_eq_single ⟨ℓ, hℓ⟩]
    · simp
    · intro j _ hj; simp [show j.val ≠ ℓ from fun h ↦ hj (Fin.ext h)]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [Matrix.toLpLin_apply]; change Matrix.mulVec A (fun j : Fin N ↦ eℓ j.val) ⟨k, hk⟩ = 0
    simp only [Matrix.mulVec, dotProduct, eℓ, lp.single_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [show j.val ≠ ℓ from fun h ↦ hℓ (h ▸ j.isLt)]
  · rfl

/-- The range of `liftMatrix N A` is finite-dimensional. -/
theorem finiteDimensional_range_liftMatrix (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    FiniteDimensional ℂ (LinearMap.range (liftMatrix N A).toLinearMap) := by
  have hle : LinearMap.range (liftMatrix N A).toLinearMap ≤
      LinearMap.range (euclidToEll2 N).toLinearMap := by
    rintro y ⟨x, rfl⟩
    exact ⟨(Matrix.toEuclideanLin A).toContinuousLinearMap (ell2ToEuclid N x), rfl⟩
  have := LinearMap.finiteDimensional_range (euclidToEll2 N).toLinearMap
  exact Submodule.finiteDimensional_of_le hle

end ProjectionsAndLifting

/-! ### 2. Infinite Hilbert Operator (`‖hilbertOp‖ ≤ π`) and Gram Operator (`‖gramOp‖ ≤ π`) -/

section HilbertAndGramOperators

private noncomputable def hilbertKernelFun (c t : ℝ) : ℝ := ((c + t) * Real.sqrt t)⁻¹

private noncomputable def hilbertKernelDeriv (c t : ℝ) : ℝ :=
  -((3 * t + c) / (2 * (c + t) ^ 2 * t * Real.sqrt t))

private noncomputable def hilbertAntideriv (c t : ℝ) : ℝ :=
  (2 / Real.sqrt c) * Real.arctan (Real.sqrt (t / c))

private lemma hasDerivAt_hilbertKernelFun {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    HasDerivAt (hilbertKernelFun c) (hilbertKernelDeriv c t) t := by
  have hct : c + t ≠ 0 := by positivity
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hprod : HasDerivAt (fun s ↦ (c + s) * Real.sqrt s)
      (1 * Real.sqrt t + (c + t) * (1 / (2 * Real.sqrt t))) t :=
    ((hasDerivAt_id t).const_add c).mul (Real.hasDerivAt_sqrt ht.ne')
  have hinv := hprod.inv (mul_ne_zero hct hst)
  have hval : -(1 * Real.sqrt t + (c + t) * (1 / (2 * Real.sqrt t))) / ((c + t) * Real.sqrt t) ^ 2 =
      hilbertKernelDeriv c t := by
    unfold hilbertKernelDeriv
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    field_simp [hct, hst, ht.ne']; nlinarith [hsq]
  rw [← hval]; exact hinv

private lemma hilbertKernelDeriv_mono {c t₁ t₂ : ℝ} (hc : 0 < c) (ht₁ : 0 < t₁) (h : t₁ ≤ t₂) :
    hilbertKernelDeriv c t₁ ≤ hilbertKernelDeriv c t₂ := by
  have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ h
  have hrewrite : ∀ t : ℝ, 0 < t → -hilbertKernelDeriv c t =
      (3 / 2 : ℝ) * ((c + t) ^ 2 * Real.sqrt t)⁻¹ +
        (c / 2) * ((c + t) ^ 2 * t * Real.sqrt t)⁻¹ := fun t ht ↦ by
    unfold hilbertKernelDeriv
    have hct : c + t ≠ 0 := by positivity
    have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    field_simp [hct, hst, ht.ne']
  suffices -hilbertKernelDeriv c t₂ ≤ -hilbertKernelDeriv c t₁ by linarith
  rw [hrewrite t₁ ht₁, hrewrite t₂ ht₂]
  have hs : Real.sqrt t₁ ≤ Real.sqrt t₂ := Real.sqrt_le_sqrt h
  have h1 : (c + t₁) ^ 2 * Real.sqrt t₁ ≤ (c + t₂) ^ 2 * Real.sqrt t₂ :=
    mul_le_mul (by nlinarith) hs (Real.sqrt_nonneg _) (by positivity)
  have h2 : (c + t₁) ^ 2 * t₁ * Real.sqrt t₁ ≤ (c + t₂) ^ 2 * t₂ * Real.sqrt t₂ :=
    mul_le_mul (mul_le_mul (by nlinarith) h ht₁.le (by positivity)) hs (Real.sqrt_nonneg _)
      (by positivity)
  have h1inv := inv_anti₀ (by positivity : 0 < (c + t₁) ^ 2 * Real.sqrt t₁) h1
  have h2inv := inv_anti₀ (by positivity : 0 < (c + t₁) ^ 2 * t₁ * Real.sqrt t₁) h2
  nlinarith

private lemma hilbertKernelFun_tangent_le {c t₀ t : ℝ} (hc : 0 < c) (ht₀ : 0 < t₀) (ht : 0 < t) :
    hilbertKernelFun c t₀ + hilbertKernelDeriv c t₀ * (t - t₀) ≤ hilbertKernelFun c t := by
  let h : ℝ → ℝ := fun s ↦
    hilbertKernelFun c s - hilbertKernelFun c t₀ - hilbertKernelDeriv c t₀ * (s - t₀)
  have hderiv : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt h (hilbertKernelDeriv c s - hilbertKernelDeriv c t₀) s := fun s hs ↦ by
    have h1 := (hasDerivAt_hilbertKernelFun hc hs).sub_const (hilbertKernelFun c t₀)
    have h2 : HasDerivAt (fun u ↦ hilbertKernelDeriv c t₀ * (u - t₀))
        (hilbertKernelDeriv c t₀) s := by
      simpa using ((hasDerivAt_id s).sub_const t₀).const_mul (hilbertKernelDeriv c t₀)
    exact h1.sub h2
  have hh0 : h t₀ = 0 := by simp [h]
  suffices 0 ≤ h t by dsimp [h] at this; linarith
  rcases le_total t₀ t with hle | hle
  · have hmono : MonotoneOn h (Set.Icc t₀ t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc t₀ t) ?_ ?_ ?_
      · exact fun s hs ↦ (hderiv s (lt_of_lt_of_le ht₀ hs.1)).continuousAt.continuousWithinAt
      · intro s hs; rw [interior_Icc] at hs
        exact (hderiv s (lt_trans ht₀ hs.1)).differentiableAt.differentiableWithinAt
      · intro s hs; rw [interior_Icc] at hs
        rw [(hderiv s (lt_trans ht₀ hs.1)).deriv]
        linarith [hilbertKernelDeriv_mono hc ht₀ hs.1.le]
    rw [← hh0]; exact hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  · have hanti : AntitoneOn h (Set.Icc t t₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc t t₀) ?_ ?_ ?_
      · exact fun s hs ↦ (hderiv s (lt_of_lt_of_le ht hs.1)).continuousAt.continuousWithinAt
      · intro s hs; rw [interior_Icc] at hs
        exact (hderiv s (lt_trans ht hs.1)).differentiableAt.differentiableWithinAt
      · intro s hs; rw [interior_Icc] at hs
        rw [(hderiv s (lt_trans ht hs.1)).deriv]
        linarith [hilbertKernelDeriv_mono hc (lt_trans ht hs.1) hs.2.le]
    rw [← hh0]; exact hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle

private lemma hasDerivAt_hilbertAntideriv {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    HasDerivAt (hilbertAntideriv c) (hilbertKernelFun c t) t := by
  have hdiv : HasDerivAt (fun s ↦ s / c) (1 / c) t := (hasDerivAt_id t).div_const c
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (s / c))
      (1 / (2 * Real.sqrt (t / c)) * (1 / c)) t :=
    (Real.hasDerivAt_sqrt (div_pos ht hc).ne').comp t hdiv
  have hatan : HasDerivAt (fun s ↦ Real.arctan (Real.sqrt (s / c)))
      ((1 + Real.sqrt (t / c) ^ 2)⁻¹ * (1 / (2 * Real.sqrt (t / c)) * (1 / c))) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_arctan' (Real.sqrt (t / c))).comp t hsqrt
  have hmul := hatan.const_mul (2 / Real.sqrt c)
  have hval : (2 / Real.sqrt c) *
      ((1 + Real.sqrt (t / c) ^ 2)⁻¹ * (1 / (2 * Real.sqrt (t / c)) * (1 / c))) =
      hilbertKernelFun c t := by
    unfold hilbertKernelFun
    have hsq : Real.sqrt (t / c) ^ 2 = t / c := Real.sq_sqrt (div_pos ht hc).le
    have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have hstc : Real.sqrt (t / c) = Real.sqrt t / Real.sqrt c := Real.sqrt_div ht.le c
    have hct : c + t ≠ 0 := by positivity
    rw [hsq, hstc]; field_simp [hc.ne', hsc, hst, hct]
  rw [← hval]; exact hmul

private lemma hilbertKernelFun_le_antideriv_sub {c a b t₀ : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hab : a ≤ b) (ht₀ : 0 < t₀) :
    hilbertKernelFun c t₀ * (b - a) +
        hilbertKernelDeriv c t₀ * (((b - t₀) ^ 2 - (a - t₀) ^ 2) / 2) ≤
      hilbertAntideriv c b - hilbertAntideriv c a := by
  have hcont_g : ContinuousOn (hilbertKernelFun c) (Set.uIcc a b) := fun s hs ↦ by
    rw [Set.uIcc_of_le hab] at hs
    exact (hasDerivAt_hilbertKernelFun hc (lt_of_lt_of_le ha hs.1)).continuousAt.continuousWithinAt
  have hcont_lin : ContinuousOn
      (fun s ↦ hilbertKernelFun c t₀ + hilbertKernelDeriv c t₀ * (s - t₀)) (Set.uIcc a b) := by
    fun_prop
  have hint_g :
      ∫ s in a..b, hilbertKernelFun c s = hilbertAntideriv c b - hilbertAntideriv c a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ ?_) hcont_g.intervalIntegrable
    rw [Set.uIcc_of_le hab] at hs
    exact hasDerivAt_hilbertAntideriv hc (lt_of_lt_of_le ha hs.1)
  have hint_lin :
      ∫ s in a..b, (hilbertKernelFun c t₀ + hilbertKernelDeriv c t₀ * (s - t₀)) =
        hilbertKernelFun c t₀ * (b - a) +
          hilbertKernelDeriv c t₀ * (((b - t₀) ^ 2 - (a - t₀) ^ 2) / 2) := by
    let F : ℝ → ℝ := fun s ↦
      hilbertKernelFun c t₀ * s + hilbertKernelDeriv c t₀ * ((s - t₀) ^ 2 / 2)
    have hF : ∀ s ∈ Set.uIcc a b,
        HasDerivAt F (hilbertKernelFun c t₀ + hilbertKernelDeriv c t₀ * (s - t₀)) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun u ↦ hilbertKernelFun c t₀ * u) (hilbertKernelFun c t₀ * 1) s :=
        (hasDerivAt_id s).const_mul _
      have h2 : HasDerivAt (fun u ↦ (u - t₀) ^ 2 / 2) ((2 * (s - t₀) ^ (2 - 1) * 1) / 2) s :=
        (((hasDerivAt_id s).sub_const t₀).pow 2).div_const 2
      convert h1.add (h2.const_mul (hilbertKernelDeriv c t₀)) using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont_lin.intervalIntegrable]
    dsimp [F]; ring
  rw [← hint_lin, ← hint_g]
  refine intervalIntegral.integral_mono_on hab hcont_lin.intervalIntegrable
    hcont_g.intervalIntegrable fun s hs ↦ ?_
  exact hilbertKernelFun_tangent_le hc ht₀ (lt_of_lt_of_le ha hs.1)

private lemma sum_Ico_telescope (f : ℕ → ℝ) (m : ℕ) :
    ∑ ℓ ∈ Finset.Ico 1 (m + 1), (f (ℓ + 1) - f ℓ) = f (m + 1) - f 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le m)), ih]; ring

private lemma hilbert_sum_bound_c {c : ℝ} (hc : 0 < c) (M : ℕ) :
    ∑ ℓ ∈ Finset.range M, hilbertKernelFun c ((ℓ : ℝ) + 1 / 2) ≤ Real.pi / Real.sqrt c := by
  rcases M with _ | M
  · simp only [Finset.range_zero, Finset.sum_empty]; positivity
  · have htail : ∑ ℓ ∈ Finset.Ico 1 (M + 1), hilbertKernelFun c ((ℓ : ℝ) + 1 / 2) ≤
        hilbertAntideriv c ((M + 1 : ℕ) : ℝ) - hilbertAntideriv c 1 := by
      have hstep : ∀ ℓ ∈ Finset.Ico 1 (M + 1),
          hilbertKernelFun c ((ℓ : ℝ) + 1 / 2) ≤
            hilbertAntideriv c (((ℓ + 1 : ℕ) : ℝ)) - hilbertAntideriv c (ℓ : ℝ) := by
        intro ℓ hℓ
        have h1 : 1 ≤ ℓ := (Finset.mem_Ico.mp hℓ).1
        have h := hilbertKernelFun_le_antideriv_sub hc (by positivity : (0 : ℝ) < ℓ)
          (by linarith : (ℓ : ℝ) ≤ (ℓ : ℝ) + 1) (by positivity : (0 : ℝ) < (ℓ : ℝ) + 1 / 2)
        have hcast : ((ℓ + 1 : ℕ) : ℝ) = (ℓ : ℝ) + 1 := by push_cast; ring
        rw [hcast]; linarith
      calc
        _ ≤ ∑ ℓ ∈ Finset.Ico 1 (M + 1),
              (hilbertAntideriv c (((ℓ + 1 : ℕ) : ℝ)) - hilbertAntideriv c (ℓ : ℝ)) :=
          Finset.sum_le_sum hstep
        _ = hilbertAntideriv c ((M + 1 : ℕ) : ℝ) - hilbertAntideriv c ((1 : ℕ) : ℝ) :=
          sum_Ico_telescope (fun n ↦ hilbertAntideriv c (n : ℝ)) M
        _ = hilbertAntideriv c ((M + 1 : ℕ) : ℝ) - hilbertAntideriv c 1 := by simp
    have htop : hilbertAntideriv c ((M + 1 : ℕ) : ℝ) ≤ Real.pi / Real.sqrt c := by
      unfold hilbertAntideriv
      have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
      have hmul := mul_le_mul_of_nonneg_left
        (Real.arctan_lt_pi_div_two (Real.sqrt (((M + 1 : ℕ) : ℝ) / c))).le
        (by positivity : 0 ≤ 2 / Real.sqrt c)
      linarith [show (2 / Real.sqrt c) * (Real.pi / 2) = Real.pi / Real.sqrt c by field_simp]
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos M)]
    simp only [Nat.cast_zero, zero_add]
    have hseq : ∀ n : ℕ,
        hilbertKernelFun c (1 / 2) * (1 - ((n : ℝ) + 3)⁻¹) +
          hilbertKernelDeriv c (1 / 2) *
            (((1 - 1 / 2 : ℝ) ^ 2 - (((n : ℝ) + 3)⁻¹ - 1 / 2) ^ 2) / 2) +
          ∑ ℓ ∈ Finset.Ico 1 (M + 1), hilbertKernelFun c ((ℓ : ℝ) + 1 / 2) ≤
        Real.pi / Real.sqrt c := fun n ↦ by
      have hεle : ((n : ℝ) + 3)⁻¹ ≤ 1 := by rw [inv_le_one₀ (by positivity)]; linarith
      have h0 := hilbertKernelFun_le_antideriv_sub (t₀ := 1 / 2) hc (by positivity) hεle
        (by norm_num)
      have hFε : 0 ≤ hilbertAntideriv c (((n : ℝ) + 3)⁻¹) :=
        mul_nonneg (by positivity) (Real.arctan_nonneg.mpr (Real.sqrt_nonneg _))
      linarith
    have htend_inv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 3)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right Filter.atTop 3 tendsto_natCast_atTop_atTop)
    have htend1 : Filter.Tendsto (fun n : ℕ ↦ hilbertKernelFun c (1 / 2) * (1 - ((n : ℝ) + 3)⁻¹))
        Filter.atTop (nhds (hilbertKernelFun c (1 / 2) * (1 - (0 : ℝ)))) :=
      (tendsto_const_nhds.sub htend_inv).const_mul _
    have htend2 : Filter.Tendsto
        (fun n : ℕ ↦ hilbertKernelDeriv c (1 / 2) *
          (((1 - 1 / 2 : ℝ) ^ 2 - (((n : ℝ) + 3)⁻¹ - 1 / 2) ^ 2) / 2))
        Filter.atTop (nhds (hilbertKernelDeriv c (1 / 2) *
          (((1 - 1 / 2 : ℝ) ^ 2 - ((0 : ℝ) - 1 / 2) ^ 2) / 2))) :=
      ((tendsto_const_nhds.sub ((htend_inv.sub tendsto_const_nhds).pow 2)).div_const 2).const_mul _
    have htend := (htend1.add htend2).add
      (tendsto_const_nhds (x := ∑ ℓ ∈ Finset.Ico 1 (M + 1), hilbertKernelFun c ((ℓ : ℝ) + 1 / 2)))
    rw [show hilbertKernelFun c (1 / 2) * (1 - (0 : ℝ)) + hilbertKernelDeriv c (1 / 2) *
        (((1 - 1 / 2 : ℝ) ^ 2 - ((0 : ℝ) - 1 / 2) ^ 2) / 2) +
        ∑ ℓ ∈ Finset.Ico 1 (M + 1), hilbertKernelFun c ((ℓ : ℝ) + 1 / 2) =
      hilbertKernelFun c (1 / 2) +
        ∑ ℓ ∈ Finset.Ico 1 (M + 1), hilbertKernelFun c ((ℓ : ℝ) + 1 / 2) by ring] at htend
    exact le_of_tendsto htend (Filter.Eventually.of_forall hseq)

private lemma hilbert_schur_sum_le_pi (k M : ℕ) :
    ∑ ℓ ∈ Finset.range M,
      ((k + ℓ + 1 : ℝ))⁻¹ * Real.sqrt (((k : ℝ) + 1 / 2) / ((ℓ : ℝ) + 1 / 2)) ≤ Real.pi := by
  have hc : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
  have hsc : 0 < Real.sqrt ((k : ℝ) + 1 / 2) := Real.sqrt_pos.mpr hc
  have hmul := mul_le_mul_of_nonneg_left (hilbert_sum_bound_c hc M) hsc.le
  rw [mul_div_cancel₀ _ hsc.ne', Finset.mul_sum] at hmul
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun ℓ _ ↦ ?_)) hmul
  unfold hilbertKernelFun
  rw [show ((k : ℝ) + 1 / 2) + ((ℓ : ℝ) + 1 / 2) = (k + ℓ + 1 : ℝ) by ring,
    Real.sqrt_div hc.le, mul_inv]; ring

private lemma hilbert_row_cs_bound (k M : ℕ) (x : Ell2) :
    (∑ ℓ ∈ Finset.range M, ((k + ℓ + 1 : ℝ))⁻¹ * ‖x ℓ‖) ^ 2 ≤
      Real.pi * ∑ ℓ ∈ Finset.range M,
        ((k + ℓ + 1 : ℝ))⁻¹ * Real.sqrt (((ℓ : ℝ) + 1 / 2) / ((k : ℝ) + 1 / 2)) * ‖x ℓ‖ ^ 2 := by
  let u : ℕ → ℝ := fun ℓ ↦
    Real.sqrt (((k + ℓ + 1 : ℝ))⁻¹ * Real.sqrt (((k : ℝ) + 1 / 2) / ((ℓ : ℝ) + 1 / 2)))
  let v : ℕ → ℝ := fun ℓ ↦
    Real.sqrt (((k + ℓ + 1 : ℝ))⁻¹ * Real.sqrt (((ℓ : ℝ) + 1 / 2) / ((k : ℝ) + 1 / 2))) * ‖x ℓ‖
  have huv : ∀ ℓ : ℕ, u ℓ * v ℓ = ((k + ℓ + 1 : ℝ))⁻¹ * ‖x ℓ‖ := fun ℓ ↦ by
    dsimp [u, v]
    have hk : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
    have hℓ : (0 : ℝ) < (ℓ : ℝ) + 1 / 2 := by positivity
    have hprod : Real.sqrt (((k : ℝ) + 1 / 2) / ((ℓ : ℝ) + 1 / 2)) *
        Real.sqrt (((ℓ : ℝ) + 1 / 2) / ((k : ℝ) + 1 / 2)) = 1 := by
      rw [← Real.sqrt_mul (by positivity),
        show ((k : ℝ) + 1 / 2) / ((ℓ : ℝ) + 1 / 2) * (((ℓ : ℝ) + 1 / 2) / ((k : ℝ) + 1 / 2)) = 1
          by field_simp [hk.ne', hℓ.ne'], Real.sqrt_one]
    rw [← mul_assoc, ← Real.sqrt_mul (by positivity),
      show ((k + ℓ + 1 : ℝ))⁻¹ * Real.sqrt (((k : ℝ) + 1 / 2) / ((ℓ : ℝ) + 1 / 2)) *
        (((k + ℓ + 1 : ℝ))⁻¹ * Real.sqrt (((ℓ : ℝ) + 1 / 2) / ((k : ℝ) + 1 / 2))) =
        (((k + ℓ + 1 : ℝ))⁻¹) ^ 2 * (Real.sqrt (((k : ℝ) + 1 / 2) / ((ℓ : ℝ) + 1 / 2)) *
          Real.sqrt (((ℓ : ℝ) + 1 / 2) / ((k : ℝ) + 1 / 2))) by ring,
      hprod, mul_one, Real.sqrt_sq (by positivity)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M) u v
  have hU : ∑ ℓ ∈ Finset.range M, u ℓ ^ 2 = ∑ ℓ ∈ Finset.range M,
      ((k + ℓ + 1 : ℝ))⁻¹ * Real.sqrt (((k : ℝ) + 1 / 2) / ((ℓ : ℝ) + 1 / 2)) :=
    Finset.sum_congr rfl fun ℓ _ ↦ Real.sq_sqrt (by positivity)
  have hV : ∑ ℓ ∈ Finset.range M, v ℓ ^ 2 = ∑ ℓ ∈ Finset.range M,
      ((k + ℓ + 1 : ℝ))⁻¹ * Real.sqrt (((ℓ : ℝ) + 1 / 2) / ((k : ℝ) + 1 / 2)) * ‖x ℓ‖ ^ 2 :=
    Finset.sum_congr rfl fun ℓ _ ↦ by dsimp [v]; rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [Finset.sum_congr rfl (fun ℓ _ ↦ huv ℓ), hU, hV] at hcs
  exact le_trans hcs (mul_le_mul_of_nonneg_right (hilbert_schur_sum_le_pi k M)
    (Finset.sum_nonneg fun _ _ ↦ by positivity))

private lemma hilbert_row_summable_norm (k : ℕ) (x : Ell2) :
    Summable (fun ℓ : ℕ ↦ ((k + ℓ + 1 : ℝ))⁻¹ * ‖x ℓ‖) := by
  refine summable_of_sum_range_le (c := Real.pi * ‖x‖) (fun _ ↦ by positivity) fun M ↦ ?_
  have h1 := hilbert_row_cs_bound k M x
  have hterm : ∀ ℓ : ℕ,
      ((k + ℓ + 1 : ℝ))⁻¹ * Real.sqrt (((ℓ : ℝ) + 1 / 2) / ((k : ℝ) + 1 / 2)) ≤ Real.pi := by
    intro ℓ
    have hle := Finset.single_le_sum (s := Finset.range (k + 1)) (f := fun j : ℕ ↦
      ((ℓ + j + 1 : ℝ))⁻¹ * Real.sqrt (((ℓ : ℝ) + 1 / 2) / ((j : ℝ) + 1 / 2)))
      (fun j _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have hcomm : (k + ℓ + 1 : ℝ) = (ℓ + k + 1 : ℝ) := by ring
    rw [hcomm]; exact le_trans hle (hilbert_schur_sum_le_pi ℓ (k + 1))
  have h2 : ∑ ℓ ∈ Finset.range M,
      ((k + ℓ + 1 : ℝ))⁻¹ * Real.sqrt (((ℓ : ℝ) + 1 / 2) / ((k : ℝ) + 1 / 2)) * ‖x ℓ‖ ^ 2 ≤
      Real.pi * ‖x‖ ^ 2 := by
    calc
      _ ≤ ∑ ℓ ∈ Finset.range M, Real.pi * ‖x ℓ‖ ^ 2 :=
        Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_right (hterm ℓ) (by positivity)
      _ = Real.pi * ∑ ℓ ∈ Finset.range M, ‖x ℓ‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ Real.pi * ‖x‖ ^ 2 := by
        rw [lp_norm_sq_eq_tsum]
        exact mul_le_mul_of_nonneg_left
          ((lp_summable_norm_sq x).sum_le_tsum (Finset.range M) fun _ _ ↦ by positivity)
          Real.pi_pos.le
  refine sq_le_sq_to_le (mul_nonneg Real.pi_pos.le (norm_nonneg x)) ?_
  nlinarith [h1, h2, Real.pi_pos]

private lemma norm_nat_add_add_one (k ℓ : ℕ) : ‖(k + ℓ + 1 : ℂ)‖ = (k + ℓ + 1 : ℝ) := by
  have hcast : (k + ℓ + 1 : ℂ) = (((k + ℓ + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; push_cast; ring

/-- For every `x : Ell2` and row index `k`, the Hilbert series `∑' ℓ, (k + ℓ + 1)⁻¹ * x ℓ` is
summable. -/
theorem summable_hilbert_row (k : ℕ) (x : Ell2) :
    Summable (fun ℓ : ℕ ↦ ((k + ℓ + 1 : ℂ))⁻¹ * x ℓ) := by
  refine (hilbert_row_summable_norm k x).of_norm_bounded fun ℓ ↦ ?_
  rw [norm_mul, norm_inv, norm_nat_add_add_one]

private lemma hilbert_sum_sq_range_le (K : ℕ) (x : Ell2) :
    ∑ k ∈ Finset.range K, ‖∑' ℓ : ℕ, ((k + ℓ + 1 : ℂ))⁻¹ * x ℓ‖ ^ 2 ≤
      Real.pi ^ 2 * ‖x‖ ^ 2 := by
  have hfinite : ∀ M : ℕ,
      ∑ k ∈ Finset.range K, (∑ ℓ ∈ Finset.range M, ((k + ℓ + 1 : ℝ))⁻¹ * ‖x ℓ‖) ^ 2 ≤
        Real.pi ^ 2 * ‖x‖ ^ 2 := fun M ↦ by
    calc
      _ ≤ ∑ k ∈ Finset.range K, Real.pi * ∑ ℓ ∈ Finset.range M,
            ((k + ℓ + 1 : ℝ))⁻¹ * Real.sqrt (((ℓ : ℝ) + 1 / 2) / ((k : ℝ) + 1 / 2)) *
              ‖x ℓ‖ ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ hilbert_row_cs_bound k M x
      _ = Real.pi * ∑ ℓ ∈ Finset.range M, ‖x ℓ‖ ^ 2 *
            ∑ k ∈ Finset.range K,
              ((ℓ + k + 1 : ℝ))⁻¹ * Real.sqrt (((ℓ : ℝ) + 1 / 2) / ((k : ℝ) + 1 / 2)) := by
        rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show (k + ℓ + 1 : ℝ) = (ℓ + k + 1 : ℝ) by ring]; ring
      _ ≤ Real.pi * ∑ ℓ ∈ Finset.range M, ‖x ℓ‖ ^ 2 * Real.pi :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ ↦
          mul_le_mul_of_nonneg_left (hilbert_schur_sum_le_pi ℓ K) (by positivity)) Real.pi_pos.le
      _ = Real.pi ^ 2 * ∑ ℓ ∈ Finset.range M, ‖x ℓ‖ ^ 2 := by rw [← Finset.sum_mul]; ring
      _ ≤ Real.pi ^ 2 * ‖x‖ ^ 2 := by
        rw [lp_norm_sq_eq_tsum]
        exact mul_le_mul_of_nonneg_left
          ((lp_summable_norm_sq x).sum_le_tsum (Finset.range M) fun _ _ ↦ by positivity)
          (by positivity)
  have htend : Filter.Tendsto
      (fun M : ℕ ↦ ∑ k ∈ Finset.range K, (∑ ℓ ∈ Finset.range M, ((k + ℓ + 1 : ℝ))⁻¹ * ‖x ℓ‖) ^ 2)
      Filter.atTop
      (nhds (∑ k ∈ Finset.range K, (∑' ℓ : ℕ, ((k + ℓ + 1 : ℝ))⁻¹ * ‖x ℓ‖) ^ 2)) :=
    tendsto_finsetSum (Finset.range K) fun k _ ↦
      ((hilbert_row_summable_norm k x).hasSum.tendsto_sum_nat).pow 2
  refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_)
    (le_of_tendsto htend (Filter.Eventually.of_forall hfinite))
  have hnorm : ‖∑' ℓ : ℕ, ((k + ℓ + 1 : ℂ))⁻¹ * x ℓ‖ ≤
      ∑' ℓ : ℕ, ((k + ℓ + 1 : ℝ))⁻¹ * ‖x ℓ‖ := by
    refine le_trans (norm_tsum_le_tsum_norm (summable_hilbert_row k x).norm)
      (le_of_eq (tsum_congr fun ℓ ↦ ?_))
    rw [norm_mul, norm_inv, norm_nat_add_add_one]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- The infinite Hilbert matrix operator `(F x)_k = ∑' ℓ, (k + ℓ + 1)⁻¹ x_ℓ` on `Ell2`. -/
noncomputable def hilbertOp : Ell2 →L[ℂ] Ell2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun k ↦ ∑' ℓ : ℕ, ((k + ℓ + 1 : ℂ))⁻¹ * x ℓ,
        memℓp_two_of_summable (summable_of_sum_range_le (c := Real.pi ^ 2 * ‖x‖ ^ 2)
          (fun _ ↦ by positivity) (fun K ↦ hilbert_sum_sq_range_le K x))⟩
      map_add' := fun x y ↦ by
        ext k; change (∑' ℓ : ℕ, ((k + ℓ + 1 : ℂ))⁻¹ * (x ℓ + y ℓ)) = _
        simp_rw [mul_add]
        exact (summable_hilbert_row k x).tsum_add (summable_hilbert_row k y)
      map_smul' := fun c x ↦ by
        ext k; change (∑' ℓ : ℕ, ((k + ℓ + 1 : ℂ))⁻¹ * (c * x ℓ)) =
          c * ∑' ℓ : ℕ, ((k + ℓ + 1 : ℂ))⁻¹ * x ℓ
        rw [← tsum_mul_left]; exact tsum_congr fun ℓ ↦ by ring }
    Real.pi fun x ↦ by
      refine sq_le_sq_to_le (mul_nonneg Real.pi_pos.le (norm_nonneg x)) ?_
      rw [lp_norm_sq_eq_tsum, mul_pow]
      exact (lp_summable_norm_sq _).tsum_le_of_sum_range_le fun K ↦ hilbert_sum_sq_range_le K x

@[simp]
theorem hilbertOp_apply (x : Ell2) (k : ℕ) :
    hilbertOp x k = ∑' ℓ : ℕ, ((k + ℓ + 1 : ℂ))⁻¹ * x ℓ := by rfl

/-- Hilbert's inequality: the infinite Hilbert matrix operator has `ℓ²` operator norm at most
`π`. -/
theorem norm_hilbertOp_le_pi : ‖hilbertOp‖ ≤ Real.pi :=
  LinearMap.mkContinuous_norm_le _ Real.pi_pos.le _

/-- The alternating sign-flip involution `(J x)_k = (-1)^k x_k` on `Ell2`. -/
noncomputable def signFlipOp : Ell2 →L[ℂ] Ell2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun k ↦ ((-1 : ℂ) ^ k) * x k, by
        refine memℓp_two_of_summable ?_
        have heq : (fun k : ℕ ↦ ‖((-1 : ℂ) ^ k) * x k‖ ^ 2) = fun k ↦ ‖x k‖ ^ 2 := by
          ext k; simp [norm_pow]
        rw [heq]; exact lp_summable_norm_sq x⟩
      map_add' := fun x y ↦ by
        ext k; change ((-1 : ℂ) ^ k) * (x k + y k) = ((-1 : ℂ) ^ k) * x k + ((-1 : ℂ) ^ k) * y k
        ring
      map_smul' := fun c x ↦ by
        ext k; change ((-1 : ℂ) ^ k) * (c * x k) = c * (((-1 : ℂ) ^ k) * x k); ring }
    1 fun x ↦ by
      rw [one_mul]; refine sq_le_sq_to_le (norm_nonneg x) ?_
      rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
      refine le_of_eq (tsum_congr fun k ↦ ?_)
      change ‖((-1 : ℂ) ^ k) * x k‖ ^ 2 = ‖x k‖ ^ 2; simp [norm_pow]

@[simp]
theorem signFlipOp_apply (x : Ell2) (k : ℕ) :
    signFlipOp x k = ((-1 : ℂ) ^ k) * x k := by rfl

/-- The alternating sign-flip operator has operator norm at most `1`. -/
theorem norm_signFlipOp_le_one : ‖signFlipOp‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The infinite monomial `L²([-1, 1])` Gram operator `H = (1 / 2) (F + J F J)` on `Ell2`. -/
noncomputable def gramOp : Ell2 →L[ℂ] Ell2 :=
  (1 / 2 : ℂ) • (hilbertOp + signFlipOp.comp (hilbertOp.comp signFlipOp))

/-- Coordinate action of the infinite Gram operator `gramOp`. -/
theorem gramOp_apply (x : Ell2) (k : ℕ) :
    gramOp x k =
      ∑' ℓ : ℕ, (if Even (k + ℓ) then ((k + ℓ + 1 : ℂ))⁻¹ else 0) * x ℓ := by
  have hraw : gramOp x k = (1 / 2 : ℂ) *
      ((∑' ℓ : ℕ, ((k + ℓ + 1 : ℂ))⁻¹ * x ℓ) +
        ((-1 : ℂ) ^ k) * (∑' ℓ : ℕ, ((k + ℓ + 1 : ℂ))⁻¹ * (signFlipOp x ℓ))) := rfl
  rw [hraw]
  have hs1 := summable_hilbert_row k x
  have hs2 := (summable_hilbert_row k (signFlipOp x)).mul_left ((-1 : ℂ) ^ k)
  rw [← tsum_mul_left, ← hs1.tsum_add hs2, ← tsum_mul_left]
  refine tsum_congr fun ℓ ↦ ?_
  rw [signFlipOp_apply]
  have hfac : (1 / 2 : ℂ) * (((k + ℓ + 1 : ℂ))⁻¹ * x ℓ +
      (-1 : ℂ) ^ k * (((k + ℓ + 1 : ℂ))⁻¹ * ((-1 : ℂ) ^ ℓ * x ℓ))) =
      (1 / 2 : ℂ) * (1 + (-1 : ℂ) ^ (k + ℓ)) * (((k + ℓ + 1 : ℂ))⁻¹ * x ℓ) := by
    rw [pow_add]; ring
  rw [hfac]
  by_cases h : Even (k + ℓ)
  · simp only [h, ↓reduceIte, h.neg_one_pow]; ring
  · have hodd : Odd (k + ℓ) := Nat.not_even_iff_odd.mp h
    simp only [h, ↓reduceIte, zero_mul, hodd.neg_one_pow]; ring

/-- Matrix entries of `gramOp` on standard basis vectors `lp.single 2 ℓ 1`. -/
theorem gramOp_apply_single (ℓ k : ℕ) :
    gramOp (lp.single 2 ℓ (1 : ℂ)) k = if Even (k + ℓ) then ((k + ℓ + 1 : ℂ))⁻¹ else 0 := by
  rw [gramOp_apply, tsum_eq_single ℓ]
  · simp [lp.single_apply]
  · intro j hj; simp [lp.single_apply, hj]

/-- The infinite monomial Gram operator has `ℓ²` operator norm at most `π`. -/
theorem norm_gramOp_le_pi : ‖gramOp‖ ≤ Real.pi := by
  unfold gramOp; rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have hcomp : ‖signFlipOp.comp (hilbertOp.comp signFlipOp)‖ ≤ Real.pi :=
    calc
      _ ≤ ‖signFlipOp‖ * ‖hilbertOp.comp signFlipOp‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖signFlipOp‖ * (‖hilbertOp‖ * ‖signFlipOp‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ 1 * (Real.pi * 1) := by
        gcongr
        · exact norm_signFlipOp_le_one
        · exact norm_hilbertOp_le_pi
        · exact norm_signFlipOp_le_one
      _ = Real.pi := by ring
  linarith [le_trans (norm_add_le hilbertOp _) (add_le_add norm_hilbertOp_le_pi hcomp)]

/-- The finite-section monomial Gram operator `H_N = P_N H P_N` on `Ell2`. -/
noncomputable def gramOpN (N : ℕ) : Ell2 →L[ℂ] Ell2 :=
  (projN N).comp (gramOp.comp (projN N))

/-- The operator norm of `gramOpN N` is bounded by `‖gramOp‖`. -/
theorem norm_gramOpN_le (N : ℕ) : ‖gramOpN N‖ ≤ ‖gramOp‖ := by
  unfold gramOpN
  calc
    _ ≤ ‖projN N‖ * ‖gramOp.comp (projN N)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖projN N‖ * (‖gramOp‖ * ‖projN N‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ 1 * (‖gramOp‖ * 1) := by
      gcongr
      · exact norm_projN_le_one N
      · exact norm_projN_le_one N
    _ = ‖gramOp‖ := by ring

/-- The finite-section monomial Gram operator has `ℓ²` operator norm at most `π`. -/
theorem norm_gramOpN_le_pi (N : ℕ) : ‖gramOpN N‖ ≤ Real.pi :=
  le_trans (norm_gramOpN_le N) norm_gramOp_le_pi

/-- The `N × N` monomial `L²([-1, 1])` Gram matrix `\hat{H}_N`. -/
@[expose] noncomputable def gramMat (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun k ℓ ↦ if Even (k.val + ℓ.val) then ((k.val + ℓ.val + 1 : ℂ))⁻¹ else 0

private lemma integral_pow_neg_one_one (m : ℕ) :
    (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, x ^ m =
      if Even m then ((m + 1 : ℝ))⁻¹ else 0 := by
  rw [integral_pow]
  by_cases hm : Even m
  · rw [one_pow, hm.add_one.neg_one_pow]; simp only [hm, ↓reduceIte]
    have hpos : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hpos]; ring
  · rw [one_pow, (Nat.not_even_iff_odd.mp hm).add_one.neg_one_pow]; simp [hm]

/-- Each entry of `gramMat N` equals the normalized monomial `L²([-1, 1])` inner product
`(1 / 2) ∫_{-1}^1 x^k x^ℓ dx`. -/
theorem gramMat_eq_integral (N : ℕ) (k ℓ : Fin N) :
    gramMat N k ℓ = (((1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, x ^ k.val * x ^ ℓ.val : ℝ) : ℂ) := by
  rw [show (fun x : ℝ ↦ x ^ k.val * x ^ ℓ.val) = fun x ↦ x ^ (k.val + ℓ.val) by
    ext x; rw [pow_add], integral_pow_neg_one_one]
  unfold gramMat; simp only [Matrix.of_apply]
  split_ifs <;> push_cast <;> rfl

/-- The finite-section operator `gramOpN N` is the lifting of the `N × N` matrix `gramMat N`. -/
theorem gramOpN_eq_liftMatrix (N : ℕ) : gramOpN N = liftMatrix N (gramMat N) := by
  ext x k
  change (if h : k < N then gramOp (projN N x) k else 0) =
    if h : k < N then (Matrix.toEuclideanLin (gramMat N) (ell2ToEuclid N x)) ⟨k, h⟩ else 0
  split_ifs with hk
  · rw [gramOp_apply, Matrix.toLpLin_apply]
    change (∑' ℓ : ℕ, (if Even (k + ℓ) then ((k + ℓ + 1 : ℂ))⁻¹ else 0) * projN N x ℓ) =
      Matrix.mulVec (gramMat N) (fun j : Fin N ↦ x j.val) ⟨k, hk⟩
    simp only [Matrix.mulVec, dotProduct, gramMat, Matrix.of_apply]
    rw [tsum_eq_sum (s := Finset.range N)]
    · rw [Fin.sum_univ_eq_sum_range (fun ℓ ↦
        (if Even (k + ℓ) then ((k + ℓ + 1 : ℂ))⁻¹ else 0) * x ℓ)]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ by simp [projN_apply, Finset.mem_range.mp hℓ]
    · intro ℓ hℓ; rw [Finset.mem_range, not_lt] at hℓ; simp [projN_apply, not_lt.mpr hℓ]
  · rfl

end HilbertAndGramOperators

/-! ### 3. Legendre Coefficient Majorant and Exponential Bound on `‖gramOpNPseudoinv N‖` -/

section LegendreMajorantAndPseudoinverse

/-- Sum of absolute values of the monomial coefficients of the `m`-th classical Legendre
polynomial `P_m`. -/
noncomputable def legendreCoeffAbsSum (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), |((PaperLib.Polynomial.legendre m).coeff k : ℝ)|

/-- Recurrence majorant sequence bounding `legendreCoeffAbsSum m`. -/
noncomputable def legendreMajorant : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | m + 2 =>
      ((2 * (m : ℝ) + 3) / ((m : ℝ) + 2)) * legendreMajorant (m + 1) +
        (((m : ℝ) + 1) / ((m : ℝ) + 2)) * legendreMajorant m

/-- The coefficient `ℓ¹`-norm of `P_m` is bounded by `legendreMajorant m`. -/
theorem legendreCoeffAbsSum_le_legendreMajorant (m : ℕ) :
    legendreCoeffAbsSum m ≤ legendreMajorant m := by
  induction m using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp [legendreCoeffAbsSum, legendreMajorant]
    · simp [legendreCoeffAbsSum, legendreMajorant, Finset.sum_range_succ]
    · have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      unfold legendreCoeffAbsSum
      have hterm : ∀ k : ℕ,
          |((PaperLib.Polynomial.legendre (m + 2)).coeff k : ℝ)| ≤
            ((2 * (m : ℝ) + 3) / ((m : ℝ) + 2)) *
              |((Polynomial.X * PaperLib.Polynomial.legendre (m + 1)).coeff k : ℝ)| +
            (((m : ℝ) + 1) / ((m : ℝ) + 2)) *
              |((PaperLib.Polynomial.legendre m).coeff k : ℝ)| := by
        intro k
        have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff k)
          (PaperLib.Polynomial.legendre_add_two m)
        rw [Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul] at hc
        have hcr : ((PaperLib.Polynomial.legendre (m + 2)).coeff k : ℝ) =
            ((2 * (m : ℝ) + 3) / ((m : ℝ) + 2)) *
              ((Polynomial.X * PaperLib.Polynomial.legendre (m + 1)).coeff k : ℝ) -
            (((m : ℝ) + 1) / ((m : ℝ) + 2)) *
              ((PaperLib.Polynomial.legendre m).coeff k : ℝ) := by
          rw [hc]; push_cast; ring
        rw [hcr]
        have h1 : 0 ≤ (2 * (m : ℝ) + 3) / ((m : ℝ) + 2) := by positivity
        have h2 : 0 ≤ ((m : ℝ) + 1) / ((m : ℝ) + 2) := by positivity
        calc
          _ ≤ |((2 * (m : ℝ) + 3) / ((m : ℝ) + 2)) *
                ((Polynomial.X * PaperLib.Polynomial.legendre (m + 1)).coeff k : ℝ)| +
              |(((m : ℝ) + 1) / ((m : ℝ) + 2)) *
                ((PaperLib.Polynomial.legendre m).coeff k : ℝ)| :=
            abs_sub _ _
          _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
      have hsumX :
          ∑ k ∈ Finset.range (m + 3),
            |((Polynomial.X * PaperLib.Polynomial.legendre (m + 1)).coeff k : ℝ)| =
          legendreCoeffAbsSum (m + 1) := by
        rw [Finset.sum_range_succ']; simp [legendreCoeffAbsSum, Polynomial.coeff_X_mul]
      have hsumM :
          ∑ k ∈ Finset.range (m + 3), |((PaperLib.Polynomial.legendre m).coeff k : ℝ)| =
            legendreCoeffAbsSum m := by
        unfold legendreCoeffAbsSum; rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have h1 : (PaperLib.Polynomial.legendre m).coeff (m + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (by rw [PaperLib.Polynomial.natDegree_legendre]; omega)
        have h2 : (PaperLib.Polynomial.legendre m).coeff (m + 2) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (by rw [PaperLib.Polynomial.natDegree_legendre]; omega)
        simp [h1, h2]
      calc
        ∑ k ∈ Finset.range (m + 2 + 1), |((PaperLib.Polynomial.legendre (m + 2)).coeff k : ℝ)|
            ≤ ∑ k ∈ Finset.range (m + 3),
                (((2 * (m : ℝ) + 3) / ((m : ℝ) + 2)) *
                  |((Polynomial.X * PaperLib.Polynomial.legendre (m + 1)).coeff k : ℝ)| +
                (((m : ℝ) + 1) / ((m : ℝ) + 2)) *
                  |((PaperLib.Polynomial.legendre m).coeff k : ℝ)|) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
        _ = ((2 * (m : ℝ) + 3) / ((m : ℝ) + 2)) * legendreCoeffAbsSum (m + 1) +
            (((m : ℝ) + 1) / ((m : ℝ) + 2)) * legendreCoeffAbsSum m := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsumX, hsumM]
        _ ≤ legendreMajorant (m + 2) := by unfold legendreMajorant; gcongr

private lemma legendreMajorant_step_ineq {x : ℝ} (hx : 3 ≤ x) :
    2 * (1 + Real.sqrt 2) * Real.sqrt x + (x - 1) / Real.sqrt (x - 2) ≤
      (x + 1) * (1 + Real.sqrt 2) ^ 2 / Real.sqrt (x + 2) := by
  set α : ℝ := 1 + Real.sqrt 2
  have hα2 : α ^ 2 = 2 * α + 1 := by
    dsimp [α]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hα_gt2 : 2 < α := by
    dsimp [α]; linarith [show (1 : ℝ) < Real.sqrt 2 by rw [Real.lt_sqrt (by norm_num)]; norm_num]
  have hs_xm2 : 0 < Real.sqrt (x - 2) := Real.sqrt_pos.mpr (by linarith)
  have hs_xp2 : 0 < Real.sqrt (x + 2) := Real.sqrt_pos.mpr (by linarith)
  have hsq_x2 : Real.sqrt (x * (x + 2)) ≤ x + 1 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hterm1 : α / (x + 1) ≤ 2 * α * (x + 1 - Real.sqrt (x * (x + 2))) := by
    have hdiff : (x + 1 - Real.sqrt (x * (x + 2))) * (x + 1 + Real.sqrt (x * (x + 2))) = 1 := by
      nlinarith [Real.sq_sqrt (by nlinarith : 0 ≤ x * (x + 2))]
    have hinv : (2 * (x + 1))⁻¹ ≤ x + 1 - Real.sqrt (x * (x + 2)) := by
      rw [eq_inv_of_mul_eq_one_left hdiff]
      exact inv_anti₀ (by linarith [Real.sqrt_nonneg (x * (x + 2))]) (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hinv (by linarith : 0 ≤ 2 * α)
    linarith [show 2 * α * (2 * (x + 1))⁻¹ = α / (x + 1) by field_simp]
  have hterm2 :
      ((x - 1) * Real.sqrt (x + 2) - (x + 1) * Real.sqrt (x - 2)) / Real.sqrt (x - 2) ≤
        α / (x + 1) := by
    have hsq_xm : Real.sqrt (x - 2) ^ 2 = x - 2 := Real.sq_sqrt (by linarith)
    have hsq_xp : Real.sqrt (x + 2) ^ 2 = x + 2 := Real.sq_sqrt (by linarith)
    have hnum_id :
        ((x - 1) * Real.sqrt (x + 2) - (x + 1) * Real.sqrt (x - 2)) *
          ((x - 1) * Real.sqrt (x + 2) + (x + 1) * Real.sqrt (x - 2)) = 4 := by
      rw [show ((x - 1) * Real.sqrt (x + 2) - (x + 1) * Real.sqrt (x - 2)) *
          ((x - 1) * Real.sqrt (x + 2) + (x + 1) * Real.sqrt (x - 2)) =
          (x - 1) ^ 2 * Real.sqrt (x + 2) ^ 2 - (x + 1) ^ 2 * Real.sqrt (x - 2) ^ 2 by ring,
        hsq_xp, hsq_xm]; ring
    have hsum_pos : 0 < (x - 1) * Real.sqrt (x + 2) + (x + 1) * Real.sqrt (x - 2) := by
      linarith [mul_pos (by linarith : 0 < x - 1) hs_xp2, mul_pos (by linarith : 0 < x + 1) hs_xm2]
    have hprod_ge2 : 2 ≤ Real.sqrt (x - 2) * Real.sqrt (x + 2) := by
      rw [← Real.sqrt_mul (by linarith), Real.le_sqrt (by norm_num) (by nlinarith)]; nlinarith
    have hD_ge : 4 * (x + 1) ≤
        α * (Real.sqrt (x - 2) * ((x - 1) * Real.sqrt (x + 2) + (x + 1) * Real.sqrt (x - 2))) := by
      have hexp :
          Real.sqrt (x - 2) * ((x - 1) * Real.sqrt (x + 2) + (x + 1) * Real.sqrt (x - 2)) =
            (x - 1) * (Real.sqrt (x - 2) * Real.sqrt (x + 2)) + (x + 1) * (x - 2) := by
        rw [show Real.sqrt (x - 2) * ((x - 1) * Real.sqrt (x + 2) + (x + 1) * Real.sqrt (x - 2)) =
          (x - 1) * (Real.sqrt (x - 2) * Real.sqrt (x + 2)) + (x + 1) * Real.sqrt (x - 2) ^ 2 by
          ring, hsq_xm]
      rw [hexp]
      have hge1 : 2 * (x + 1) ≤
          (x - 1) * (Real.sqrt (x - 2) * Real.sqrt (x + 2)) + (x + 1) * (x - 2) := by nlinarith
      nlinarith
    rw [div_le_div_iff₀ hs_xm2 (by linarith)]
    have hLHS : ((x - 1) * Real.sqrt (x + 2) - (x + 1) * Real.sqrt (x - 2)) * (x + 1) *
        ((x - 1) * Real.sqrt (x + 2) + (x + 1) * Real.sqrt (x - 2)) = 4 * (x + 1) := by
      rw [← hnum_id]; ring
    have hRHS : α * Real.sqrt (x - 2) *
        ((x - 1) * Real.sqrt (x + 2) + (x + 1) * Real.sqrt (x - 2)) =
        α * (Real.sqrt (x - 2) *
          ((x - 1) * Real.sqrt (x + 2) + (x + 1) * Real.sqrt (x - 2))) := by ring
    nlinarith
  have hmul_div :
      ((x - 1) * Real.sqrt (x + 2) - (x + 1) * Real.sqrt (x - 2)) /
          (Real.sqrt (x - 2) * Real.sqrt (x + 2)) ≤
        2 * α * (x + 1 - Real.sqrt (x * (x + 2))) / Real.sqrt (x + 2) := by
    rw [← div_div]; exact div_le_div_of_nonneg_right (le_trans hterm2 hterm1) hs_xp2.le
  rw [hα2]
  have h1 : (x - 1) / Real.sqrt (x - 2) - (x + 1) / Real.sqrt (x + 2) =
      ((x - 1) * Real.sqrt (x + 2) - (x + 1) * Real.sqrt (x - 2)) /
        (Real.sqrt (x - 2) * Real.sqrt (x + 2)) := by field_simp [hs_xm2.ne', hs_xp2.ne']
  have h2 : (x + 1) * (2 * α + 1) / Real.sqrt (x + 2) - 2 * α * Real.sqrt x -
      (x + 1) / Real.sqrt (x + 2) =
      2 * α * (x + 1 - Real.sqrt (x * (x + 2))) / Real.sqrt (x + 2) := by
    rw [Real.sqrt_mul (by linarith) (x + 2)]; field_simp [hs_xp2.ne']; ring
  linarith

/-- Sharp exponential upper bound for the Legendre coefficient majorant sequence. -/
theorem legendreMajorant_le (m : ℕ) :
    legendreMajorant m ≤ (1 + Real.sqrt 2) ^ m / Real.sqrt (2 * (m : ℝ) + 1) := by
  induction m using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp [legendreMajorant]
    · simp only [legendreMajorant, Nat.zero_add, pow_one, Nat.cast_one]
      rw [le_div_iff₀ (by positivity), one_mul, Real.sqrt_le_left (by positivity)]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      nlinarith
    · have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      unfold legendreMajorant
      have hle :
          ((2 * (m : ℝ) + 3) / ((m : ℝ) + 2)) * legendreMajorant (m + 1) +
            (((m : ℝ) + 1) / ((m : ℝ) + 2)) * legendreMajorant m ≤
          ((2 * (m : ℝ) + 3) / ((m : ℝ) + 2)) *
            ((1 + Real.sqrt 2) ^ (m + 1) / Real.sqrt (2 * ((m + 1 : ℕ) : ℝ) + 1)) +
          (((m : ℝ) + 1) / ((m : ℝ) + 2)) *
            ((1 + Real.sqrt 2) ^ m / Real.sqrt (2 * (m : ℝ) + 1)) := by gcongr
      refine le_trans hle ?_
      set x : ℝ := 2 * (m : ℝ) + 3
      have hx3 : 3 ≤ x := by dsimp [x]; linarith
      have hmul := mul_le_mul_of_nonneg_left (legendreMajorant_step_ineq hx3)
        (div_nonneg (by positivity : 0 ≤ (1 + Real.sqrt 2) ^ m)
          (by positivity : (0 : ℝ) ≤ 2 * ((m : ℝ) + 2)))
      have hx_eq1 : 2 * ((m + 1 : ℕ) : ℝ) + 1 = x := by dsimp [x]; push_cast; ring
      have hx_eq0 : 2 * (m : ℝ) + 1 = x - 2 := by dsimp [x]; ring
      have hx_eq2 : 2 * ((m + 2 : ℕ) : ℝ) + 1 = x + 2 := by dsimp [x]; push_cast; ring
      have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
      have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
      have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
      have hLHS :
          (1 + Real.sqrt 2) ^ m / (2 * ((m : ℝ) + 2)) *
            (2 * (1 + Real.sqrt 2) * Real.sqrt x + (x - 1) / Real.sqrt (x - 2)) =
          ((2 * (m : ℝ) + 3) / ((m : ℝ) + 2)) *
            ((1 + Real.sqrt 2) ^ (m + 1) / Real.sqrt (2 * ((m + 1 : ℕ) : ℝ) + 1)) +
          (((m : ℝ) + 1) / ((m : ℝ) + 2)) *
            ((1 + Real.sqrt 2) ^ m / Real.sqrt (2 * (m : ℝ) + 1)) := by
        rw [hx_eq1, hx_eq0, pow_succ, show 2 * (m : ℝ) + 3 = x from rfl,
          show (m : ℝ) + 1 = (x - 1) / 2 by dsimp [x]; ring]
        field_simp [hm2, hsx.ne', (Real.sqrt_pos.mpr (by linarith : 0 < x - 2)).ne']
        calc
          Real.sqrt x * ((1 + Real.sqrt 2) * 2 * Real.sqrt x * Real.sqrt (x - 2) + (x - 1))
              = (1 + Real.sqrt 2) * 2 * Real.sqrt x ^ 2 * Real.sqrt (x - 2) +
                Real.sqrt x * (x - 1) := by ring
          _ = (1 + Real.sqrt 2) * 2 * x * Real.sqrt (x - 2) + Real.sqrt x * (x - 1) := by
            rw [hsqx]
      have hRHS :
          (1 + Real.sqrt 2) ^ m / (2 * ((m : ℝ) + 2)) *
            ((x + 1) * (1 + Real.sqrt 2) ^ 2 / Real.sqrt (x + 2)) =
          (1 + Real.sqrt 2) ^ (m + 2) / Real.sqrt (2 * ((m + 2 : ℕ) : ℝ) + 1) := by
        rw [hx_eq2, pow_add, show (m : ℝ) + 2 = (x + 1) / 2 by dsimp [x]; ring]
        field_simp [show x + 1 ≠ 0 by linarith,
          (Real.sqrt_pos.mpr (by linarith : 0 < x + 2)).ne']
      linarith

/-- Weighted `ℓ²` norm bound on the monomial coefficients of the `m`-th Legendre polynomial. -/
theorem sum_sq_coeff_legendre_le (m : ℕ) :
    (2 * (m : ℝ) + 1) *
      ∑ k ∈ Finset.range (m + 1), ((PaperLib.Polynomial.legendre m).coeff k : ℝ) ^ 2 ≤
      gammaConst ^ m := by
  have h1 :
      ∑ k ∈ Finset.range (m + 1), ((PaperLib.Polynomial.legendre m).coeff k : ℝ) ^ 2 ≤
        (legendreCoeffAbsSum m) ^ 2 := by
    unfold legendreCoeffAbsSum
    rw [Finset.sum_congr rfl fun k _ ↦
      (sq_abs ((PaperLib.Polynomial.legendre m).coeff k : ℝ)).symm]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
  have h3 : (legendreCoeffAbsSum m) ^ 2 ≤
      ((1 + Real.sqrt 2) ^ m / Real.sqrt (2 * (m : ℝ) + 1)) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (le_trans (legendreCoeffAbsSum_le_legendreMajorant m) (legendreMajorant_le m)) 2
  have hpos : 0 < 2 * (m : ℝ) + 1 := by positivity
  calc
    _ ≤ (2 * (m : ℝ) + 1) *
          ((1 + Real.sqrt 2) ^ m / Real.sqrt (2 * (m : ℝ) + 1)) ^ 2 :=
      mul_le_mul_of_nonneg_left (le_trans h1 h3) hpos.le
    _ = gammaConst ^ m := by
      unfold gammaConst
      rw [div_pow, Real.sq_sqrt hpos.le, mul_div_cancel₀ _ hpos.ne', ← pow_mul, mul_comm, pow_mul]

private lemma sum_gammaConst_range_le (N : ℕ) :
    ∑ m ∈ Finset.range N, gammaConst ^ m ≤ gammaConst ^ N := by
  have h2 : (2 : ℝ) ≤ gammaConst := by
    unfold gammaConst
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]; nlinarith [pow_nonneg gammaConst_pos.le N]

private lemma exists_legendre_expansion (N : ℕ) (p : Polynomial ℝ)
    (hp : ∀ k ≥ N, p.coeff k = 0) :
    ∃ b : ℕ → ℝ,
      p = ∑ m ∈ Finset.range N,
        Polynomial.C (b m) * (PaperLib.Polynomial.legendre m).map (algebraMap ℚ ℝ) := by
  induction N generalizing p with
  | zero => exact ⟨fun _ ↦ 0, by ext k; simpa using hp k (Nat.zero_le k)⟩
  | succ N ih =>
    let PN : Polynomial ℝ := (PaperLib.Polynomial.legendre N).map (algebraMap ℚ ℝ)
    have hdegN : PN.natDegree = N := PaperLib.Polynomial.natDegree_map_legendre N
    have hlcN : 0 < PN.coeff N := by
      have hc : PN.coeff N = ((PaperLib.Polynomial.legendre N).coeff N : ℝ) := by
        simp [PN]
      rw [hc]
      have hpos := PaperLib.Polynomial.leadingCoeff_legendre_pos N
      rw [← Polynomial.coeff_natDegree, PaperLib.Polynomial.natDegree_legendre] at hpos
      exact_mod_cast hpos
    let bN : ℝ := p.coeff N / PN.coeff N
    obtain ⟨b, hb⟩ := ih (p - Polynomial.C bN * PN) fun k hk ↦ by
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le hk with rfl | hgt
      · dsimp [bN]; field_simp [hlcN.ne']; ring
      · simp [hp k hgt, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : PN.natDegree < k)]
    refine ⟨fun m ↦ if m = N then bN else b m, ?_⟩
    rw [Finset.sum_range_succ]
    have hsum :
        ∑ m ∈ Finset.range N,
          Polynomial.C (if m = N then bN else b m) *
            (PaperLib.Polynomial.legendre m).map (algebraMap ℚ ℝ) =
        ∑ m ∈ Finset.range N,
          Polynomial.C (b m) * (PaperLib.Polynomial.legendre m).map (algebraMap ℚ ℝ) :=
      Finset.sum_congr rfl fun m hm ↦ by simp [(Finset.mem_range.mp hm).ne]
    rw [hsum, ← hb]; simp [PN]

private lemma sum_sq_real_le_gammaConst_mul_integral (N : ℕ) (a : Fin N → ℝ) :
    ∑ k : Fin N, (a k) ^ 2 ≤
      gammaConst ^ N *
        ((1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, (∑ k : Fin N, a k * x ^ k.val) ^ 2) := by
  let p : Polynomial ℝ := ∑ k : Fin N, Polynomial.C (a k) * Polynomial.X ^ k.val
  have hp_coeff : ∀ k : Fin N, p.coeff k.val = a k := fun k ↦ by
    dsimp [p]; rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
    · simp [Polynomial.coeff_C_mul]
    · intro j _ hjk
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        show k.val ≠ j.val from fun h ↦ hjk (Fin.ext h.symm)]
    · intro hmem; exact absurd (Finset.mem_univ k) hmem
  have hp_zero : ∀ k ≥ N, p.coeff k = 0 := fun k hk ↦ by
    dsimp [p]; rw [Polynomial.finsetSum_coeff]
    exact Finset.sum_eq_zero fun j _ ↦ by
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show k ≠ j.val by omega]
  obtain ⟨b, hb⟩ := exists_legendre_expansion N p hp_zero
  have heval_leg : ∀ x : ℝ, ∑ k : Fin N, a k * x ^ k.val =
      ∑ m ∈ Finset.range N,
        b m * Polynomial.aeval x (PaperLib.Polynomial.legendre m) := fun x ↦ by
    have h1 : p.eval x = ∑ k : Fin N, a k * x ^ k.val := by
      dsimp [p]; simp [Polynomial.eval_finsetSum]
    rw [← h1, hb, Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map, Polynomial.aeval_def]
  have hint_eq : (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, (∑ k : Fin N, a k * x ^ k.val) ^ 2 =
      ∑ m ∈ Finset.range N, (b m) ^ 2 / (2 * (m : ℝ) + 1) := by
    have hfun : (fun x : ℝ ↦ (∑ k : Fin N, a k * x ^ k.val) ^ 2) = fun x ↦
        ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, (b m * b n) *
          (Polynomial.aeval x (PaperLib.Polynomial.legendre m) *
            Polynomial.aeval x (PaperLib.Polynomial.legendre n)) := by
      ext x; rw [heval_leg, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hfun, intervalIntegral.integral_finsetSum]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [intervalIntegral.integral_finsetSum]
      · rw [Finset.mul_sum, Finset.sum_eq_single m]
        · rw [intervalIntegral.integral_const_mul, Polynomial.integral_aeval_legendre_mul]
          simp only [↓reduceIte]; ring
        · intro n _ hnm
          rw [intervalIntegral.integral_const_mul, Polynomial.integral_aeval_legendre_mul]
          simp [Ne.symm hnm]
        · intro hmem; exact absurd hm hmem
      · intro n _; exact Continuous.intervalIntegrable (by
          simp only [Polynomial.aeval_def, ← Polynomial.eval_map]; fun_prop) _ _
    · intro m _; exact Continuous.intervalIntegrable (continuous_finsetSum _ fun n _ ↦ by
        simp only [Polynomial.aeval_def, ← Polynomial.eval_map]; fun_prop) _ _
  have hcoeff_cs : ∀ k : Fin N, (a k) ^ 2 ≤
      (∑ m ∈ Finset.range N, (b m) ^ 2 / (2 * (m : ℝ) + 1)) *
        (∑ m ∈ Finset.range N,
          (2 * (m : ℝ) + 1) * ((PaperLib.Polynomial.legendre m).coeff k.val : ℝ) ^ 2) := fun k ↦ by
    have hak : a k = ∑ m ∈ Finset.range N, (b m / Real.sqrt (2 * (m : ℝ) + 1)) *
        (Real.sqrt (2 * (m : ℝ) + 1) *
          ((PaperLib.Polynomial.legendre m).coeff k.val : ℝ)) := by
      rw [← hp_coeff k, hb, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
      have hpos : 0 < Real.sqrt (2 * (m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      change b m * ((PaperLib.Polynomial.legendre m).coeff k.val : ℝ) = _; field_simp [hpos.ne']
    rw [hak]
    refine le_trans (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) _ _) (le_of_eq ?_)
    congr 1
    · exact Finset.sum_congr rfl fun m _ ↦ by rw [div_pow, Real.sq_sqrt (by positivity)]
    · exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hdouble : ∑ k : Fin N, ∑ m ∈ Finset.range N,
      (2 * (m : ℝ) + 1) * ((PaperLib.Polynomial.legendre m).coeff k.val : ℝ) ^ 2 ≤
      gammaConst ^ N := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ m ∈ Finset.range N, (2 * (m : ℝ) + 1) *
            ∑ k ∈ Finset.range (m + 1), ((PaperLib.Polynomial.legendre m).coeff k : ℝ) ^ 2 := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_; rw [← Finset.mul_sum]; congr 1
        rw [Fin.sum_univ_eq_sum_range
          (fun k ↦ ((PaperLib.Polynomial.legendre m).coeff k : ℝ) ^ 2)]
        symm
        refine Finset.sum_subset (Finset.range_mono (Finset.mem_range.mp hm)) fun k _ hkm ↦ ?_
        rw [Finset.mem_range, not_lt] at hkm
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rw [PaperLib.Polynomial.natDegree_legendre]; omega :
            (PaperLib.Polynomial.legendre m).natDegree < k)]
      _ ≤ ∑ m ∈ Finset.range N, gammaConst ^ m :=
        Finset.sum_le_sum fun m _ ↦ sum_sq_coeff_legendre_le m
      _ ≤ gammaConst ^ N := sum_gammaConst_range_le N
  rw [hint_eq]
  calc
    ∑ k : Fin N, (a k) ^ 2
        ≤ (∑ m ∈ Finset.range N, (b m) ^ 2 / (2 * (m : ℝ) + 1)) *
            (∑ k : Fin N, ∑ m ∈ Finset.range N,
              (2 * (m : ℝ) + 1) * ((PaperLib.Polynomial.legendre m).coeff k.val : ℝ) ^ 2) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hcoeff_cs k
    _ ≤ (∑ m ∈ Finset.range N, (b m) ^ 2 / (2 * (m : ℝ) + 1)) * gammaConst ^ N :=
      mul_le_mul_of_nonneg_left hdouble (Finset.sum_nonneg fun _ _ ↦ by positivity)
    _ = gammaConst ^ N * (∑ m ∈ Finset.range N, (b m) ^ 2 / (2 * (m : ℝ) + 1)) := mul_comm _ _

/-- Coefficient `ℓ²` norm of any complex polynomial of degree `< N` is controlled by
`gammaConst ^ N` times its normalized `L²([-1, 1])` squared norm. -/
theorem sum_norm_sq_le_gammaConst_mul_integral (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) :
    ∑ k : Fin N, ‖c k‖ ^ 2 ≤
      gammaConst ^ N *
        ((1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, ‖∑ k : Fin N, c k * (x : ℂ) ^ k.val‖ ^ 2) := by
  have hre := sum_sq_real_le_gammaConst_mul_integral N (fun k ↦ (c k).re)
  have him := sum_sq_real_le_gammaConst_mul_integral N (fun k ↦ (c k).im)
  have hL : ∑ k : Fin N, ‖c k‖ ^ 2 =
      ∑ k : Fin N, (c k).re ^ 2 + ∑ k : Fin N, (c k).im ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hR :
      ∫ x in (-1 : ℝ)..1, ‖∑ k : Fin N, c k * (x : ℂ) ^ k.val‖ ^ 2 =
        (∫ x in (-1 : ℝ)..1, (∑ k : Fin N, (c k).re * x ^ k.val) ^ 2) +
          (∫ x in (-1 : ℝ)..1, (∑ k : Fin N, (c k).im * x ^ k.val) ^ 2) := by
    rw [← intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    have hsum_re : (∑ k : Fin N, c k * (x : ℂ) ^ k.val).re =
        ∑ k : Fin N, (c k).re * x ^ k.val := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    have hsum_im : (∑ k : Fin N, c k * (x : ℂ) ^ k.val).im =
        ∑ k : Fin N, (c k).im * x ^ k.val := by
      rw [Complex.im_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hsum_re, hsum_im]
  rw [hL, hR]; linarith

/-- The quadratic form of `gramMat N` equals the normalized `L²([-1, 1])` squared norm of the
associated polynomial. -/
theorem inner_gramMat_re_eq_integral (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) :
    (inner ℂ c (Matrix.toEuclideanLin (gramMat N) c)).re =
      (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, ‖∑ k : Fin N, c k * (x : ℂ) ^ k.val‖ ^ 2 := by
  have hinner : (inner ℂ c (Matrix.toEuclideanLin (gramMat N) c)).re = ∑ k : Fin N, ∑ ℓ : Fin N,
      (conj (c k) * c ℓ).re * ((1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, x ^ k.val * x ^ ℓ.val) := by
    rw [PiLp.inner_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Matrix.toLpLin_apply]
    change ((Matrix.mulVec (gramMat N) (fun j : Fin N ↦ c j) k) * conj (c k)).re = _
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; rw [gramMat_eq_integral]
    rw [show (((1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, x ^ k.val * x ^ ℓ.val : ℝ) : ℂ) * c ℓ *
        conj (c k) = (conj (c k) * c ℓ) *
        (((1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, x ^ k.val * x ^ ℓ.val : ℝ) : ℂ) by ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hpoint : ∀ x : ℝ, ‖∑ k : Fin N, c k * (x : ℂ) ^ k.val‖ ^ 2 =
      ∑ k : Fin N, ∑ ℓ : Fin N, (conj (c k) * c ℓ).re * (x ^ k.val * x ^ ℓ.val) := fun x ↦ by
    have h1 : ‖∑ k : Fin N, c k * (x : ℂ) ^ k.val‖ ^ 2 =
        (conj (∑ k : Fin N, c k * (x : ℂ) ^ k.val) * (∑ ℓ : Fin N, c ℓ * (x : ℂ) ^ ℓ.val)).re := by
      rw [Complex.conj_mul']; norm_cast
    rw [h1, map_sum, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; rw [map_mul, map_pow, Complex.conj_ofReal]
    rw [show conj (c k) * (x : ℂ) ^ k.val * (c ℓ * (x : ℂ) ^ ℓ.val) =
        (conj (c k) * c ℓ) * ((x ^ k.val * x ^ ℓ.val : ℝ) : ℂ) by push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [hinner]; simp_rw [hpoint]; rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum]
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [intervalIntegral.integral_const_mul]; ring
    · intro ℓ _; exact Continuous.intervalIntegrable (by fun_prop) _ _
  · intro k _; exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- The `N × N` monomial Gram matrix `gramMat N` is Hermitian. -/
theorem isHermitian_gramMat (N : ℕ) : (gramMat N).IsHermitian := by
  ext k ℓ; simp only [Matrix.conjTranspose_apply, gramMat, Matrix.of_apply, add_comm]
  split_ifs <;> simp [star_inv₀]

/-- Coercivity of the quadratic form of `gramMat N`:
`‖c‖² ≤ gammaConst ^ N * Re ⟪c, gramMat N c⟫`. -/
theorem norm_sq_le_gammaConst_mul_inner_gramMat_re (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) :
    ‖c‖ ^ 2 ≤ gammaConst ^ N * (inner ℂ c (Matrix.toEuclideanLin (gramMat N) c)).re := by
  rw [EuclideanSpace.norm_sq_eq, inner_gramMat_re_eq_integral]
  exact sum_norm_sq_le_gammaConst_mul_integral N c

/-- Norm lower bound for `Matrix.toEuclideanLin (gramMat N)`. -/
theorem norm_le_gammaConst_mul_toEuclideanLin_gramMat (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) :
    ‖c‖ ≤ gammaConst ^ N * ‖Matrix.toEuclideanLin (gramMat N) c‖ := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have h1 := norm_sq_le_gammaConst_mul_inner_gramMat_re N c
    have h2 : (inner ℂ c (Matrix.toEuclideanLin (gramMat N) c)).re ≤
        ‖c‖ * ‖Matrix.toEuclideanLin (gramMat N) c‖ :=
      le_trans (Complex.re_le_norm _) (norm_inner_le_norm c _)
    have h3 := le_trans h1 (mul_le_mul_of_nonneg_left h2 (pow_nonneg gammaConst_pos.le N))
    nlinarith

private lemma isUnit_of_toEuclideanLin_injective {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hinj : Function.Injective (Matrix.toEuclideanLin A)) : IsUnit A := by
  refine Matrix.mulVec_injective_iff_isUnit.mp fun u v huv ↦ ?_
  have h1 : Matrix.toEuclideanLin A (WithLp.toLp 2 u) =
      Matrix.toEuclideanLin A (WithLp.toLp 2 v) := by
    ext i; rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply]; exact congrFun huv i
  ext i; exact congrArg (fun w : EuclideanSpace ℂ (Fin N) ↦ w i) (hinj h1)

/-- The `N × N` monomial Gram matrix `gramMat N` is invertible. -/
theorem isUnit_gramMat (N : ℕ) : IsUnit (gramMat N) := by
  refine isUnit_of_toEuclideanLin_injective ((injective_iff_map_eq_zero _).mpr fun c hc ↦ ?_)
  have hle := norm_le_gammaConst_mul_toEuclideanLin_gramMat N c
  rw [hc, norm_zero, mul_zero] at hle
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg c))

/-- The Euclidean operator norm of `(gramMat N)⁻¹` is at most `gammaConst ^ N`. -/
theorem norm_toEuclideanLin_gramMat_inv_le (N : ℕ) :
    ‖(Matrix.toEuclideanLin (gramMat N)⁻¹).toContinuousLinearMap‖ ≤ gammaConst ^ N := by
  refine ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg gammaConst_pos.le N) fun v ↦ ?_
  have hmul : gramMat N * (gramMat N)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (gramMat N) ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gramMat N))
  have h := norm_le_gammaConst_mul_toEuclideanLin_gramMat N (Matrix.toEuclideanLin (gramMat N)⁻¹ v)
  rw [show Matrix.toEuclideanLin (gramMat N) (Matrix.toEuclideanLin (gramMat N)⁻¹ v) = v by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hmul, Matrix.toLpLin_one,
      LinearMap.id_apply]] at h
  exact h

/-- The Moore–Penrose pseudoinverse `H_N†` of the finite-section Gram operator `gramOpN N`,
defined by lifting `(gramMat N)⁻¹` to `Ell2`. -/
noncomputable def gramOpNPseudoinv (N : ℕ) : Ell2 →L[ℂ] Ell2 := liftMatrix N (gramMat N)⁻¹

/-- `H_N ∘ H_N† = P_N`. -/
theorem gramOpN_comp_gramOpNPseudoinv (N : ℕ) :
    (gramOpN N).comp (gramOpNPseudoinv N) = projN N := by
  rw [gramOpN_eq_liftMatrix, gramOpNPseudoinv, ← liftMatrix_mul,
    Matrix.mul_nonsing_inv (gramMat N) ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gramMat N)),
    liftMatrix_one]

/-- `H_N† ∘ H_N = P_N`. -/
theorem gramOpNPseudoinv_comp_gramOpN (N : ℕ) :
    (gramOpNPseudoinv N).comp (gramOpN N) = projN N := by
  rw [gramOpN_eq_liftMatrix, gramOpNPseudoinv, ← liftMatrix_mul,
    Matrix.nonsing_inv_mul (gramMat N) ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gramMat N)),
    liftMatrix_one]

/-- `H_N† ∘ P_N = H_N†`. -/
theorem gramOpNPseudoinv_comp_projN (N : ℕ) :
    (gramOpNPseudoinv N).comp (projN N) = gramOpNPseudoinv N :=
  liftMatrix_comp_projN N (gramMat N)⁻¹

/-- `P_N ∘ H_N† = H_N†`. -/
theorem projN_comp_gramOpNPseudoinv (N : ℕ) :
    (projN N).comp (gramOpNPseudoinv N) = gramOpNPseudoinv N :=
  projN_comp_liftMatrix N (gramMat N)⁻¹

/-- Exact exponential norm bound for `gramOpNPseudoinv N`: `‖H_N†‖ ≤ (1 + √2)^(2N)`. -/
theorem norm_gramOpNPseudoinv_le (N : ℕ) : ‖gramOpNPseudoinv N‖ ≤ gammaConst ^ N := by
  rw [gramOpNPseudoinv, norm_liftMatrix]; exact norm_toEuclideanLin_gramMat_inv_le N

/-- Existential form of the exponential norm bound `‖H_N†‖ ≤ C * (1 + √2)^(2N)`. -/
theorem exists_norm_gramOpNPseudoinv_le :
    ∃ C > 0, ∀ N : ℕ, ‖gramOpNPseudoinv N‖ ≤ C * gammaConst ^ N :=
  ⟨1, zero_lt_one, fun N ↦ by simpa using norm_gramOpNPseudoinv_le N⟩

end LegendreMajorantAndPseudoinverse

/-! ### 4. Positive Definiteness and Invertibility of Finite-Node Gram Matrices -/

section FiniteNodeGramMatrix

/-- The empirical `N × N` monomial Gram matrix `\hat{H}_N^{(M)}` at `M` real nodes `x`. -/
@[expose] noncomputable def nodeGramMat (N M : ℕ) (x : Fin M → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun k ℓ ↦ (M : ℂ)⁻¹ * ∑ m : Fin M, (x m : ℂ) ^ k.val * (x m : ℂ) ^ ℓ.val

/-- Quadratic form identity for the empirical finite-node Gram matrix:
`Re ⟪α, \hat{H}_N^{(M)} α⟫ = M⁻¹ ∑_m |∑_k α_k x_m^k|²`. -/
theorem inner_nodeGramMat_re (N M : ℕ) (x : Fin M → ℝ) (α : EuclideanSpace ℂ (Fin N)) :
    (inner ℂ α (Matrix.toEuclideanLin (nodeGramMat N M x) α)).re =
      (M : ℝ)⁻¹ * ∑ m : Fin M, ‖∑ k : Fin N, α k * (x m : ℂ) ^ k.val‖ ^ 2 := by
  have hinner : inner ℂ α (Matrix.toEuclideanLin (nodeGramMat N M x) α) =
      (M : ℂ)⁻¹ * ∑ m : Fin M, conj (∑ k : Fin N, α k * (x m : ℂ) ^ k.val) *
        (∑ ℓ : Fin N, α ℓ * (x m : ℂ) ^ ℓ.val) := by
    rw [PiLp.inner_apply, Matrix.toLpLin_apply]
    change ∑ k : Fin N, (Matrix.mulVec (nodeGramMat N M x) (fun j : Fin N ↦ α j) k) * conj (α k) = _
    simp only [Matrix.mulVec, dotProduct, nodeGramMat, Matrix.of_apply]
    calc
      _ = ∑ k : Fin N, ∑ ℓ : Fin N, ∑ m : Fin M,
            (M : ℂ)⁻¹ * ((conj (α k) * (x m : ℂ) ^ k.val) * (α ℓ * (x m : ℂ) ^ ℓ.val)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      _ = (M : ℂ)⁻¹ * ∑ m : Fin M, ∑ k : Fin N, ∑ ℓ : Fin N,
            (conj (α k) * (x m : ℂ) ^ k.val) * (α ℓ * (x m : ℂ) ^ ℓ.val) := by
        rw [Finset.mul_sum]; conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum]
      _ = _ := by
        congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum, map_mul, map_pow, Complex.conj_ofReal]
  rw [hinner, show (M : ℂ)⁻¹ * ∑ m : Fin M, conj (∑ k : Fin N, α k * (x m : ℂ) ^ k.val) *
        (∑ ℓ : Fin N, α ℓ * (x m : ℂ) ^ ℓ.val) =
      (((M : ℝ)⁻¹ * ∑ m : Fin M, ‖∑ k : Fin N, α k * (x m : ℂ) ^ k.val‖ ^ 2 : ℝ) : ℂ) by
    push_cast; congr 1; exact Finset.sum_congr rfl fun m _ ↦ by rw [Complex.conj_mul'],
    Complex.ofReal_re]

/-- For `M ≥ N`, `M > 0`, and `M` distinct real nodes `x`, the empirical Gram matrix
`nodeGramMat N M x` is strictly positive definite. -/
theorem inner_nodeGramMat_re_pos {N M : ℕ} (hNM : N ≤ M) (hM : 0 < M)
    {x : Fin M → ℝ} (hx : Function.Injective x) {α : EuclideanSpace ℂ (Fin N)} (hα : α ≠ 0) :
    0 < (inner ℂ α (Matrix.toEuclideanLin (nodeGramMat N M x) α)).re := by
  rw [inner_nodeGramMat_re]
  refine mul_pos (by positivity : (0 : ℝ) < (M : ℝ)⁻¹) ?_
  let p : Polynomial ℂ := ∑ k : Fin N, Polynomial.C (α k) * Polynomial.X ^ k.val
  have hp_ne : p ≠ 0 := by
    have ⟨k, hk⟩ : ∃ k : Fin N, α k ≠ 0 := by
      by_contra hall; push Not at hall; exact hα (by ext k; exact hall k)
    intro hp0
    have hc : p.coeff k.val = α k := by
      dsimp [p]; rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
      · simp [Polynomial.coeff_C_mul]
      · intro j _ hjk
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          show k.val ≠ j.val from fun h ↦ hjk (Fin.ext h.symm)]
      · intro hmem; exact absurd (Finset.mem_univ k) hmem
    rw [hp0, Polynomial.coeff_zero] at hc; exact hk hc.symm
  have hNpos : 0 < N := by
    by_contra hN0; have h0 : N = 0 := by omega
    subst h0; exact hα (Subsingleton.elim _ _)
  have hp_deg : p.natDegree < N := by
    have hle : p.natDegree ≤ N - 1 :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦
        (Polynomial.natDegree_C_mul_X_pow_le (α k) k.val).trans (Nat.le_sub_one_of_lt k.isLt)
    omega
  have hex_nz : ∃ m : Fin M, p.eval (x m : ℂ) ≠ 0 := by
    by_contra hall; push Not at hall
    let f : Fin M → ℂ := fun m ↦ (x m : ℂ)
    have hf : Function.Injective f := Complex.ofReal_injective.comp hx
    have hS_card : (Finset.univ.image f).card = M := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
    have hsub : Finset.univ.image f ⊆ p.roots.toFinset := by
      intro z hz; obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]; exact hall m
    have hcard_le : M ≤ p.natDegree := hS_card.symm.le.trans ((Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p)))
    omega
  obtain ⟨m₀, hm₀⟩ := hex_nz
  rw [show p.eval (x m₀ : ℂ) = ∑ k : Fin N, α k * (x m₀ : ℂ) ^ k.val by
    dsimp [p]; simp [Polynomial.eval_finsetSum]] at hm₀
  exact Finset.sum_pos' (fun _ _ ↦ by positivity)
    ⟨m₀, Finset.mem_univ m₀, pow_pos (norm_pos_iff.mpr hm₀) 2⟩

/-- For `M ≥ N`, `M > 0`, and `M` distinct real nodes `x`, the empirical Gram matrix
`nodeGramMat N M x` is invertible. -/
theorem isUnit_nodeGramMat {N M : ℕ} (hNM : N ≤ M) (hM : 0 < M)
    {x : Fin M → ℝ} (hx : Function.Injective x) : IsUnit (nodeGramMat N M x) := by
  refine isUnit_of_toEuclideanLin_injective ((injective_iff_map_eq_zero _).mpr fun α hα ↦ ?_)
  by_contra hne
  have hpos := inner_nodeGramMat_re_pos hNM hM hx hne
  rw [hα, inner_zero_right, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos

/-- Right inverse identity for the lifted finite-node Gram operator. -/
theorem liftMatrix_nodeGramMat_comp_inv {N M : ℕ} (hNM : N ≤ M) (hM : 0 < M)
    {x : Fin M → ℝ} (hx : Function.Injective x) :
    (liftMatrix N (nodeGramMat N M x)).comp (liftMatrix N (nodeGramMat N M x)⁻¹) = projN N := by
  rw [← liftMatrix_mul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_nodeGramMat hNM hM hx)),
    liftMatrix_one]

/-- Left inverse identity for the lifted finite-node Gram operator. -/
theorem liftMatrix_inv_comp_nodeGramMat {N M : ℕ} (hNM : N ≤ M) (hM : 0 < M)
    {x : Fin M → ℝ} (hx : Function.Injective x) :
    (liftMatrix N (nodeGramMat N M x)⁻¹).comp (liftMatrix N (nodeGramMat N M x)) = projN N := by
  rw [← liftMatrix_mul,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_nodeGramMat hNM hM hx)),
    liftMatrix_one]

end FiniteNodeGramMatrix

end Papers.arxiv_2404_08512
