module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Jain, Puneet Singla, Roshan Eapen,
   "Leveraging Hamiltonian Structure for Accurate Uncertainty Propagation", arXiv:2411.10900,
   https://arxiv.org/abs/2411.10900. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Function.Jacobian
public import Papers.arxiv_2411_10900.FokkerPlanck

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Sparse Collocation, Affine Domain Scaling, and Weighted $l_1$ Optimization

Formalization of the collocation discretization, over-complete monomial and Hamiltonian dictionary
combinatorics, affine domain transformation, weighted least-squares pseudoinverses, convex
weighted $l_1$ optimization, and iterative reweighted $l_1$ / reduced sparse projection from
Section 2 and Section 3 of Jain, Singla, and Eapen (`arXiv:2411.10900`).

## Main declarations

- `MultiIndexLe`, `card_multiIndexLe`, `card_dict_duffing`, `card_dict_twoBody`:
  Multi-index monomial exponent counts up to degree `k` in `d` variables and exact basis counts
  for the Duffing (`136 + 15 = 151`) and two-body (`3003 + 8 = 3011`) examples.
- `affineDomainMap`, `affineDomainEquiv`, `pdf_affine_transform`,
  `fderiv_transformedDrift`, `trace_fderiv_transformedDrift`:
  Invertible affine domain transformation, Lebesgue/Bochner probability-density change of variables,
  transformed drift Jacobian similarity, and divergence invariance.
- `collocationMatrix`, `collocationResidual`, `collocationRhs`, `collocationResidual_zero_iff`,
  `fpkeLogOperator_eq_neg_fpkeSpatialOp`, `collocationResidual_eq_logPdf_fpke_residual`:
  Collocation matrix, discrete-time log-PDF residual system `A *ᵥ c_{k+1} + b = 0`, and exact
  equivalence with the exponential-density FPKE spatial operator `fpkeSpatialOp`.
- `weightedL2NormSq`, `overdetermined_wls_unique_min`, `underdetermined_min_norm_sol`:
  Uniqueness and optimality of over-determined weighted least squares and minimal Euclidean norm of
  the under-determined right pseudoinverse.
- `weightedL1Norm`, `feasibleBall`, `mem_feasibleBall_iff_sqrt_le`, `convex_feasibleBall`,
  `convexOn_weightedL1Norm`, `exists_weightedL1_minimizer`, `irlsWeights`, `reducedSupport`,
  `reducedSparseWls_min`, `collocation_wls_l1_witness`:
  Convexity and existence of an optimal weighted $l_1$ solution on the $l_2$-error ball, IRLS
  positivity, reduced-sparse least-squares projection optimality, and non-vacuity witness.
- `erratum_collocation_quad_mismatch`, `erratum_collocation_b_sign`,
  `erratum_underdetermined_gram_singular`:
  Explicit counterexamples documenting source discrepancies in the quadratic trace term, the
  global-space
  collocation right-hand side sign, and the under-determined Gram matrix inverse.

## Source correspondence

- Over-complete monomial + Hamiltonian dictionary and basis counts: `src/02_prob.tex` (line 134),
  `src/03_numeric.tex` (lines 36, 265).
- Affine domain transformation, Jacobian, and PDF change of variables: `src/02_prob.tex`
  (lines 241–244, 253–285).
- Collocation equations and residual system: `src/02_prob.tex`
  (lines 178–189, 205–207, 219–227, 253–259, 266–272).
- Weighted least squares, pseudoinverse, weighted $l_1$ optimization, IRLS, and reduced sparse
  projection: `src/02_prob.tex` (lines 312–402).

## Formalization notes

- `erratum_collocation_quad_mismatch`: `src/02_prob.tex` (lines 181, 224, 269) writes the
  scalar `(∇β_A)ᵀ ∇β_A` inside `Tr[D (...)]` instead of the rank-1 outer product
  `∇β_A (∇β_A)ᵀ`.
- `erratum_collocation_b_sign`: `src/02_prob.tex` (line 223) reverses the signs of `Φᵀ c_k` and
  the `Δt` bracket relative to the finite-difference residual (`src/02_prob.tex`, line 268).
- `erratum_underdetermined_gram_singular`: `src/02_prob.tex` (line 342) writes
  `Aᵀ W (Aᵀ W A)⁻¹` for the under-determined (`m > N`) pseudoinverse, where `Aᵀ W A` is
  `m × m` singular rather than `N × N` invertible `A Aᵀ`.
-/

@[expose] public section

namespace Papers.arxiv_2411_10900

open scoped Matrix BigOperators NNReal ENNReal
open MeasureTheory

noncomputable section

/-! ### Over-complete Monomial + Hamiltonian Dictionary & Combinatorics -/

/-- Multi-indices `α : Fin d → ℕ` of total degree `∑ i, α i ≤ k`. -/
def MultiIndexLe (d k : ℕ) : Type :=
  {α : Fin d → ℕ // ∑ i, α i ≤ k}

@[ext]
theorem MultiIndexLe.ext {d k : ℕ} {α β : MultiIndexLe d k} (h : ∀ i, α.1 i = β.1 i) :
    α = β :=
  Subtype.ext (funext h)

instance instFintypeMultiIndexLe (d k : ℕ) : Fintype (MultiIndexLe d k) :=
  Fintype.ofEquiv {β : Fin d → Fin (k + 1) // ∑ i, (β i : ℕ) ≤ k}
    { toFun := fun β ↦ ⟨fun i ↦ (β.1 i : ℕ), β.2⟩
      invFun := fun α ↦
        ⟨fun i ↦ ⟨α.1 i, Nat.lt_succ_of_le <|
          (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (α.1 j)) (Finset.mem_univ i)).trans α.2⟩,
          α.2⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ Fin.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl) }

/-- Monomial basis function `∏ i, x_i ^ (α_i)` evaluated at `x : Fin d → ℝ`. -/
def monomialEval {d k : ℕ} (α : MultiIndexLe d k) (x : Fin d → ℝ) : ℝ :=
  ∏ i, x i ^ α.1 i

/-- Hamiltonian power basis functions `[H(x)^1, H(x)^2, ..., H(x)^mh]`. -/
def hamiltonianPowers {n : ℕ} (H : (Fin n → ℝ) → ℝ) (mh : ℕ) (x : Fin n → ℝ) : Fin mh → ℝ :=
  fun j ↦ (H x) ^ (j.1 + 1)

/-- Over-complete dictionary combining monomials up to degree `k` and Hamiltonian powers. -/
def overcompleteDict {n k mh : ℕ} (H : (Fin n → ℝ) → ℝ) :
    (MultiIndexLe n k ⊕ Fin mh) → (Fin n → ℝ) → ℝ
  | Sum.inl α => monomialEval α
  | Sum.inr j => fun x ↦ hamiltonianPowers H mh x j

private def multiIndexLeZeroDegreeEquiv (d : ℕ) : MultiIndexLe d 0 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨fun _ ↦ 0, by simp⟩
  left_inv α := by
    ext i
    have hsum : ∑ j, α.1 j = 0 := Nat.le_zero.mp α.2
    exact (Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i)).symm
  right_inv _ := rfl

private def multiIndexLeZeroDimEquiv (k : ℕ) : MultiIndexLe 0 k ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨Fin.elim0, by simp⟩
  left_inv α := by
    ext i
    exact Fin.elim0 i
  right_inv _ := rfl

private def multiIndexLeSuccSuccEquiv (d k : ℕ) :
    MultiIndexLe (d + 1) (k + 1) ≃ MultiIndexLe d (k + 1) ⊕ MultiIndexLe (d + 1) k where
  toFun α :=
    if h0 : α.1 0 = 0 then
      Sum.inl ⟨Fin.tail α.1, by
        have hsum := α.2
        rw [Fin.sum_univ_succ, h0, zero_add] at hsum
        exact hsum⟩
    else
      Sum.inr ⟨Function.update α.1 0 (α.1 0 - 1), by
        have hsum := α.2
        rw [Fin.sum_univ_succ] at hsum ⊢
        simp only [Function.update_self]
        have hsum' : α.1 0 - 1 + ∑ i : Fin d, Function.update α.1 0 (α.1 0 - 1) i.succ =
            (α.1 0 + ∑ i : Fin d, α.1 i.succ) - 1 := by
          have htail : ∑ i : Fin d, Function.update α.1 0 (α.1 0 - 1) i.succ =
              ∑ i : Fin d, α.1 i.succ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact Function.update_of_ne (Fin.succ_ne_zero i) _ _
          rw [htail]
          have hpos : 1 ≤ α.1 0 := Nat.pos_of_ne_zero h0
          omega
        rw [hsum']
        omega⟩
  invFun
    | Sum.inl β => ⟨Fin.cons 0 β.1, by
        rw [Fin.sum_univ_succ]
        simpa using β.2⟩
    | Sum.inr γ => ⟨Function.update γ.1 0 (γ.1 0 + 1), by
        have hsum := γ.2
        rw [Fin.sum_univ_succ] at hsum ⊢
        simp only [Function.update_self]
        have htail : ∑ i : Fin d, Function.update γ.1 0 (γ.1 0 + 1) i.succ =
            ∑ i : Fin d, γ.1 i.succ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact Function.update_of_ne (Fin.succ_ne_zero i) _ _
        rw [htail]
        omega⟩
  left_inv α := by
    by_cases h0 : α.1 0 = 0
    · dsimp only
      split_ifs
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [h0]
      · rfl
    · dsimp only
      split_ifs
      ext i
      by_cases hi : i = 0
      · subst hi
        simp only [Function.update_self]
        have hpos : 1 ≤ α.1 0 := Nat.pos_of_ne_zero h0
        omega
      · simp [Function.update_of_ne hi]
  right_inv x := by
    rcases x with β | γ
    · dsimp only
      split_ifs with h
      · congr 1
      · exfalso
        simp at h
    · dsimp only
      split_ifs with h
      · exfalso
        simp at h
      · congr 1
        ext i
        by_cases hi : i = 0
        · subst hi
          simp
        · simp [Function.update_of_ne hi]

/-- Number of monomials in `d` variables of total degree at most `k` is `(k + d).choose d`. -/
theorem card_multiIndexLe : ∀ d k : ℕ, Fintype.card (MultiIndexLe d k) = (k + d).choose d
  | 0, k => by
    rw [Fintype.card_congr (multiIndexLeZeroDimEquiv k), Fintype.card_unit, Nat.choose_zero_right]
  | d + 1, 0 => by
    rw [Fintype.card_congr (multiIndexLeZeroDegreeEquiv (d + 1)), Fintype.card_unit,
      zero_add, Nat.choose_self]
  | d + 1, k + 1 => by
    rw [Fintype.card_congr (multiIndexLeSuccSuccEquiv d k), Fintype.card_sum,
      card_multiIndexLe d (k + 1), card_multiIndexLe (d + 1) k]
    have hchoose := Nat.choose_succ_succ' (k + d + 1) d
    have h1 : k + 1 + d = k + d + 1 := by omega
    have h2 : k + (d + 1) = k + d + 1 := by omega
    have h3 : k + 1 + (d + 1) = k + d + 1 + 1 := by omega
    rw [h1, h2, h3]
    exact hchoose.symm

/-- Total basis size for the over-complete monomial plus Hamiltonian dictionary. -/
theorem card_overcompleteDict (n k mh : ℕ) :
    Fintype.card (MultiIndexLe n k ⊕ Fin mh) = (k + n).choose n + mh := by
  rw [Fintype.card_sum, card_multiIndexLe, Fintype.card_fin]

/-- Basis count for the 2-D Duffing oscillator up to degree 15 (`136 + 15 = 151`). -/
theorem card_dict_duffing : Fintype.card (MultiIndexLe 2 15) + 15 = 151 := by
  rw [card_multiIndexLe]
  decide

/-- Basis count for the 6-D two-body problem up to degree 8 (`3003 + 8 = 3011`). -/
theorem card_dict_twoBody : Fintype.card (MultiIndexLe 6 8) + 8 = 3011 := by
  rw [card_multiIndexLe]
  decide

/-! ### Affine Domain Transformation -/

/-- Affine domain transformation `y = T₀ (x + B₀)` mapping global coordinates to local space. -/
def affineDomainMap {n : ℕ} (T₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Fin n → ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  T₀ *ᵥ (x + B₀)

/-- Transformed drift vector field `fBar(y) = T₀ f(T₀⁻¹ y - B₀)` in local coordinates. -/
def transformedDrift {n : ℕ} (T₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Fin n → ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (y : Fin n → ℝ) : Fin n → ℝ :=
  T₀ *ᵥ f (T₀⁻¹ *ᵥ y - B₀)

/-- Linear equivalence induced by an invertible scaling matrix `T₀`. -/
def affineDomainLinearEquiv {n : ℕ} (T₀ : Matrix (Fin n) (Fin n) ℝ) (hT : IsUnit T₀.det) :
    (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  { (Matrix.toLin' T₀).toContinuousLinearMap with
    invFun := fun y ↦ T₀⁻¹ *ᵥ y
    left_inv := fun x ↦ by
      change T₀⁻¹ *ᵥ (T₀ *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul T₀ hT, Matrix.one_mulVec]
    right_inv := fun y ↦ by
      change T₀ *ᵥ (T₀⁻¹ *ᵥ y) = y
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv T₀ hT, Matrix.one_mulVec]
    continuous_toFun := (Matrix.toLin' T₀).toContinuousLinearMap.continuous
    continuous_invFun := (Matrix.toLin' T₀⁻¹).toContinuousLinearMap.continuous }

/-- Affine equivalence `x ↦ T₀ (x + B₀)` when `T₀` is invertible. -/
def affineDomainAffineEquiv {n : ℕ} (T₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Fin n → ℝ)
    (hT : IsUnit T₀.det) : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ) where
  toFun := affineDomainMap T₀ B₀
  invFun := fun y ↦ T₀⁻¹ *ᵥ y - B₀
  left_inv x := by
    simp only [affineDomainMap, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul T₀ hT,
      Matrix.one_mulVec, add_sub_cancel_right]
  right_inv y := by
    simp only [affineDomainMap, sub_add_cancel, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv T₀ hT, Matrix.one_mulVec]
  linear := (affineDomainLinearEquiv T₀ hT).toLinearEquiv
  map_vadd' p v := by
    simp only [vadd_eq_add, affineDomainLinearEquiv]
    change T₀ *ᵥ (v + p + B₀) = T₀ *ᵥ v + T₀ *ᵥ (p + B₀)
    rw [add_assoc, Matrix.mulVec_add]

/-- Homeomorphism induced by the invertible affine domain transformation `y = T₀ (x + B₀)`. -/
def affineDomainEquiv {n : ℕ} (T₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Fin n → ℝ)
    (hT : IsUnit T₀.det) : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
  (affineDomainAffineEquiv T₀ B₀ hT).toContinuousAffineEquiv.toHomeomorph

/-- Measurable equivalence induced by the invertible affine domain transformation. -/
def affineDomainMeasurableEquiv {n : ℕ} (T₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Fin n → ℝ)
    (hT : IsUnit T₀.det) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
  (affineDomainEquiv T₀ B₀ hT).toMeasurableEquiv

@[simp]
theorem affineDomainEquiv_apply {n : ℕ} (T₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Fin n → ℝ)
    (hT : IsUnit T₀.det) (x : Fin n → ℝ) :
    affineDomainEquiv T₀ B₀ hT x = T₀ *ᵥ (x + B₀) :=
  rfl

@[simp]
theorem affineDomainEquiv_symm_apply {n : ℕ} (T₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Fin n → ℝ)
    (hT : IsUnit T₀.det) (y : Fin n → ℝ) :
    (affineDomainEquiv T₀ B₀ hT).symm y = T₀⁻¹ *ᵥ y - B₀ :=
  rfl

/-- The Fréchet derivative of `affineDomainMap T₀ B₀` at any `x` is the linear map `T₀`. -/
theorem hasFDerivAt_affineDomainMap {n : ℕ} (T₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Fin n → ℝ)
    (x : Fin n → ℝ) :
    HasFDerivAt (affineDomainMap T₀ B₀) (Matrix.toLin' T₀).toContinuousLinearMap x := by
  have hlin : HasFDerivAt (fun z : Fin n → ℝ ↦ T₀ *ᵥ z)
      (Matrix.toLin' T₀).toContinuousLinearMap x :=
    (Matrix.toLin' T₀).toContinuousLinearMap.hasFDerivAt
  have heq : affineDomainMap T₀ B₀ = fun z ↦ T₀ *ᵥ z + T₀ *ᵥ B₀ := by
    funext z
    simp [affineDomainMap, Matrix.mulVec_add]
  rw [heq]
  exact hlin.add_const (T₀ *ᵥ B₀)

/-- `fderiv ℝ (affineDomainMap T₀ B₀) x` equals `T₀.toLin'`. -/
theorem fderiv_affineDomainMap {n : ℕ} (T₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Fin n → ℝ)
    (x : Fin n → ℝ) :
    fderiv ℝ (affineDomainMap T₀ B₀) x = (Matrix.toLin' T₀).toContinuousLinearMap :=
  (hasFDerivAt_affineDomainMap T₀ B₀ x).fderiv

/-- Change-of-variables formula for probability density integrals under `y = T₀ (x + B₀)`. -/
theorem pdf_affine_transform {n : ℕ} (T₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Fin n → ℝ)
    (hT : IsUnit T₀.det) (pY f : (Fin n → ℝ) → ℝ≥0∞) :
    ∫⁻ x, pY (T₀ *ᵥ (x + B₀)) * ENNReal.ofReal |T₀.det| * f (T₀ *ᵥ (x + B₀)) =
      ∫⁻ y, pY y * f y := by
  let φ := affineDomainMap T₀ B₀
  let e := affineDomainEquiv T₀ B₀ hT
  have himg : φ '' Set.univ = Set.univ := by
    rw [Set.image_univ]
    exact Set.range_eq_univ.mpr e.surjective
  have hinj : Set.InjOn φ Set.univ := fun x₁ _ x₂ _ h ↦ e.injective h
  have hf' : ∀ x ∈ (Set.univ : Set (Fin n → ℝ)),
      HasFDerivWithinAt φ (Matrix.toLin' T₀).toContinuousLinearMap Set.univ x :=
    fun x _ ↦ (hasFDerivAt_affineDomainMap T₀ B₀ x).hasFDerivWithinAt
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := volume) MeasurableSet.univ hf' hinj (fun y ↦ pY y * f y)
  rw [himg, setLIntegral_univ, setLIntegral_univ] at hcov
  rw [hcov]
  refine lintegral_congr fun x ↦ ?_
  have hdet : LinearMap.det ((Matrix.toLin' T₀).toContinuousLinearMap :
      (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = T₀.det :=
    LinearMap.det_toLin' T₀
  change pY (φ x) * ENNReal.ofReal |T₀.det| * f (φ x) =
    ENNReal.ofReal |LinearMap.det ((Matrix.toLin' T₀).toContinuousLinearMap :
      (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| * (pY (φ x) * f (φ x))
  rw [hdet, mul_comm (pY (φ x)) (ENNReal.ofReal |T₀.det|), mul_assoc]

/-- Bochner-integral change of variables for densities under `y = T₀ (x + B₀)`. -/
theorem pdf_affine_transform_integral {n : ℕ} (T₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Fin n → ℝ)
    (hT : IsUnit T₀.det) (pY f : (Fin n → ℝ) → ℝ) :
    ∫ x, pY (T₀ *ᵥ (x + B₀)) * |T₀.det| * f (T₀ *ᵥ (x + B₀)) =
      ∫ y, pY y * f y := by
  let φ := affineDomainMap T₀ B₀
  let e := affineDomainEquiv T₀ B₀ hT
  have himg : φ '' Set.univ = Set.univ := by
    rw [Set.image_univ]
    exact Set.range_eq_univ.mpr e.surjective
  have hinj : Set.InjOn φ Set.univ := fun x₁ _ x₂ _ h ↦ e.injective h
  have hf' : ∀ x ∈ (Set.univ : Set (Fin n → ℝ)),
      HasFDerivWithinAt φ (Matrix.toLin' T₀).toContinuousLinearMap Set.univ x :=
    fun x _ ↦ (hasFDerivAt_affineDomainMap T₀ B₀ x).hasFDerivWithinAt
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := volume) MeasurableSet.univ hf' hinj (fun y ↦ pY y * f y)
  rw [himg, setIntegral_univ, setIntegral_univ] at hcov
  rw [hcov]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hdet : LinearMap.det ((Matrix.toLin' T₀).toContinuousLinearMap :
      (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = T₀.det :=
    LinearMap.det_toLin' T₀
  change pY (φ x) * |T₀.det| * f (φ x) =
    |LinearMap.det ((Matrix.toLin' T₀).toContinuousLinearMap :
      (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| • (pY (φ x) * f (φ x))
  rw [hdet, smul_eq_mul]
  ring

/-- Jacobian of the transformed drift `fBar(y) = T₀ f(T₀⁻¹ y - B₀)` satisfies the similarity
relation `DfBar(y) = T₀ Df(x) T₀⁻¹` at `x = T₀⁻¹ y - B₀`. -/
theorem fderiv_transformedDrift {n : ℕ} (T₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Fin n → ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (y : Fin n → ℝ)
    (hf : DifferentiableAt ℝ f (T₀⁻¹ *ᵥ y - B₀)) :
    fderiv ℝ (transformedDrift T₀ B₀ f) y =
      (Matrix.toLin' T₀).toContinuousLinearMap.comp
        ((fderiv ℝ f (T₀⁻¹ *ᵥ y - B₀)).comp (Matrix.toLin' T₀⁻¹).toContinuousLinearMap) := by
  have h1 : HasFDerivAt (fun z : Fin n → ℝ ↦ T₀⁻¹ *ᵥ z - B₀)
      (Matrix.toLin' T₀⁻¹).toContinuousLinearMap y := by
    have hlin : HasFDerivAt (fun z : Fin n → ℝ ↦ T₀⁻¹ *ᵥ z)
        (Matrix.toLin' T₀⁻¹).toContinuousLinearMap y :=
      (Matrix.toLin' T₀⁻¹).toContinuousLinearMap.hasFDerivAt
    simpa [sub_eq_add_neg] using hlin.add_const (-B₀)
  have h2 : HasFDerivAt f (fderiv ℝ f (T₀⁻¹ *ᵥ y - B₀)) (T₀⁻¹ *ᵥ y - B₀) := hf.hasFDerivAt
  have h3 : HasFDerivAt (fun v : Fin n → ℝ ↦ T₀ *ᵥ v)
      (Matrix.toLin' T₀).toContinuousLinearMap (f (T₀⁻¹ *ᵥ y - B₀)) :=
    (Matrix.toLin' T₀).toContinuousLinearMap.hasFDerivAt
  have hcomp : HasFDerivAt (transformedDrift T₀ B₀ f)
      ((Matrix.toLin' T₀).toContinuousLinearMap.comp
        ((fderiv ℝ f (T₀⁻¹ *ᵥ y - B₀)).comp (Matrix.toLin' T₀⁻¹).toContinuousLinearMap)) y :=
    h3.comp y (h2.comp y h1)
  exact hcomp.fderiv

/-- Divergence invariance under invertible affine coordinate scaling:
`Tr(DfBar(y)) = Tr(Df(T₀⁻¹ y - B₀))`. -/
theorem trace_fderiv_transformedDrift {n : ℕ} (T₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Fin n → ℝ)
    (hT : IsUnit T₀.det) (f : (Fin n → ℝ) → (Fin n → ℝ)) (y : Fin n → ℝ)
    (hf : DifferentiableAt ℝ f (T₀⁻¹ *ᵥ y - B₀)) :
    LinearMap.trace ℝ (Fin n → ℝ)
        (fderiv ℝ (transformedDrift T₀ B₀ f) y : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) =
      LinearMap.trace ℝ (Fin n → ℝ)
        (fderiv ℝ f (T₀⁻¹ *ᵥ y - B₀) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := by
  rw [fderiv_transformedDrift T₀ B₀ f y hf]
  change LinearMap.trace ℝ (Fin n → ℝ)
    ((Matrix.toLin' T₀).comp
      (((fderiv ℝ f (T₀⁻¹ *ᵥ y - B₀) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))).comp
        (Matrix.toLin' T₀⁻¹))) =
    LinearMap.trace ℝ (Fin n → ℝ)
      (fderiv ℝ f (T₀⁻¹ *ᵥ y - B₀) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
  rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc]
  have hid : (Matrix.toLin' T₀⁻¹).comp (Matrix.toLin' T₀) = LinearMap.id := by
    rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul T₀ hT, Matrix.toLin'_one]
  rw [hid, LinearMap.comp_id]

/-! ### Collocation Linear System -/

/-- Collocation matrix `A_{i, j} = Φ_j(x_i)` evaluating the `m` basis functions at `N` points. -/
def collocationMatrix {n N m : ℕ} (Φ : Fin m → (Fin n → ℝ) → ℝ)
    (pts : Fin N → (Fin n → ℝ)) : Matrix (Fin N) (Fin m) ℝ :=
  fun i j ↦ Φ j (pts i)

/-- Linear expansion `β(x) = ∑ j, c_j Φ_j(x)` of a log-PDF approximation. -/
def logPdfApprox {n m : ℕ} (Φ : Fin m → (Fin n → ℝ) → ℝ) (c : Fin m → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ j, c j * Φ j x

/-- Coordinate gradient vector `(∇g)(x)` formed from directional Fréchet derivatives. -/
def gradVec {n : ℕ} (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun k ↦ fderiv ℝ g x (Pi.single k 1)

/-- Hessian matrix `(∇²g)(x)` formed from second-order directional Fréchet derivatives. -/
def hessMat {n : ℕ} (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l ↦ fderiv ℝ (fun z ↦ fderiv ℝ g z (Pi.single l 1)) x (Pi.single k 1)

/-- Spatial FPKE log-PDF operator evaluated at `x`, using the outer product `(∇β)(∇β)ᵀ`. -/
def fpkeLogOperator {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (D : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (β : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  LinearMap.trace ℝ (Fin n → ℝ) (fderiv ℝ f x : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) +
    dotProduct (f x) (gradVec β x) -
    (1 / 2 : ℝ) * (D x * (Matrix.vecMulVec (gradVec β x) (gradVec β x) + hessMat β x)).trace

/-- Discrete-time collocation residual `e(x_i, t_k)` with constant regularizing coefficients. -/
def collocationResidual {n N m : ℕ} (Φ : Fin m → (Fin n → ℝ) → ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (D : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (pts : Fin N → (Fin n → ℝ)) (cW cPrev cNext : Fin m → ℝ) (Δt : ℝ) (i : Fin N) : ℝ :=
  (∑ j, Φ j (pts i) * ((cNext j - cPrev j) / Δt)) +
    fpkeLogOperator f D (logPdfApprox Φ (cPrev + cW)) (pts i)

/-- Right-hand side vector `b` in the collocation linear system `A c_{k+1} + b = 0`. -/
def collocationRhs {n N m : ℕ} (Φ : Fin m → (Fin n → ℝ) → ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (D : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (pts : Fin N → (Fin n → ℝ)) (cW cPrev : Fin m → ℝ) (Δt : ℝ) (i : Fin N) : ℝ :=
  -(∑ j, Φ j (pts i) * cPrev j) +
    fpkeLogOperator f D (logPdfApprox Φ (cPrev + cW)) (pts i) * Δt

/-- For `Δt ≠ 0`, vanishing collocation residual is equivalent to `A *ᵥ cNext + b = 0`. -/
theorem collocationResidual_zero_iff {n N m : ℕ} (Φ : Fin m → (Fin n → ℝ) → ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (D : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (pts : Fin N → (Fin n → ℝ)) (cW cPrev cNext : Fin m → ℝ) {Δt : ℝ} (hΔt : Δt ≠ 0) :
    (∀ i, collocationResidual Φ f D pts cW cPrev cNext Δt i = 0) ↔
      collocationMatrix Φ pts *ᵥ cNext + collocationRhs Φ f D pts cW cPrev Δt = 0 := by
  have hrel : ∀ i, (collocationMatrix Φ pts *ᵥ cNext + collocationRhs Φ f D pts cW cPrev Δt) i =
      Δt * collocationResidual Φ f D pts cW cPrev cNext Δt i := by
    intro i
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, collocationMatrix, collocationRhs,
      collocationResidual]
    have hsum : Δt * ∑ j, Φ j (pts i) * ((cNext j - cPrev j) / Δt) =
        ∑ j, (Φ j (pts i) * cNext j - Φ j (pts i) * cPrev j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [hΔt]
    rw [mul_add, hsum, Finset.sum_sub_distrib]
    ring
  constructor
  · intro h
    ext i
    rw [hrel i, h i, mul_zero]
    rfl
  · intro h i
    have hi := congr_fun h i
    rw [Pi.zero_apply, hrel i, mul_eq_zero] at hi
    exact hi.resolve_left hΔt

/-- Pointwise identity relating the spatial FPKE operator on `expPdf β` to the log-PDF operator
`fpkeLogOperator` for constant diffusion `D`. -/
theorem fpkeLogOperator_eq_neg_fpkeSpatialOp {n : ℕ} {f : (Fin n → ℝ) → Fin n → ℝ}
    (D : Matrix (Fin n) (Fin n) ℝ) {β : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hβ : ContDiff ℝ 2 β) :
    fpkeSpatialOp f (fun _ ↦ D) (expPdf β) x =
      - (expPdf β x * fpkeLogOperator f (fun _ ↦ D) β x) := by
  have hfi : ∀ i, DifferentiableAt ℝ (fun y ↦ f y i) x := differentiableAt_pi.mp hf
  have hid := logPdf_fpke_identity D hβ hfi
  have htrace :
      LinearMap.trace ℝ (Fin n → ℝ) (fderiv ℝ f x : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) =
        ∑ i : Fin n, partialDeriv i (fun y ↦ f y i) x := by
    let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (fderiv ℝ f x : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    let b := Pi.basisFun ℝ (Fin n)
    rw [LinearMap.trace_eq_matrix_trace ℝ b L]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr,
      Pi.basisFun_apply, b, L]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpi : fderiv ℝ f x = ContinuousLinearMap.pi fun j ↦ fderiv ℝ (fun y ↦ f y j) x :=
      (hasFDerivAt_pi.mpr fun j ↦ (hfi j).hasFDerivAt).fderiv
    change fderiv ℝ f x (Pi.single i (1 : ℝ)) i =
      fderiv ℝ (fun y ↦ f y i) x (Pi.single i (1 : ℝ))
    rw [hpi, ContinuousLinearMap.pi_apply]
  have hgrad (k : Fin n) : gradVec β x k = partialDeriv k β x := rfl
  have hhess (k l : Fin n) : hessMat β x k l = partialDeriv k (partialDeriv l β) x := rfl
  have hquad :
      (D * (Matrix.vecMulVec (gradVec β x) (gradVec β x) + hessMat β x)).trace =
        ∑ i : Fin n, ∑ j : Fin n, D i j *
          (partialDeriv i β x * partialDeriv j β x + partialDeriv i (partialDeriv j β) x) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.add_apply,
      Matrix.vecMulVec_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hgrad j, hgrad i, hhess j i, partialDeriv_comm j i hβ.contDiffAt]
    ring
  have hdot : dotProduct (f x) (gradVec β x) = ∑ i : Fin n, f x i * partialDeriv i β x := by
    simp only [dotProduct, hgrad]
  rw [hid, fpkeLogOperator, htrace, hdot, hquad]
  ring

/-- Pointwise equivalence between the weighted collocation residual and the exponential-density
FPKE spatial operator residual at collocation point `pts i`. -/
theorem collocationResidual_eq_logPdf_fpke_residual {n N m : ℕ}
    (Φ : Fin m → (Fin n → ℝ) → ℝ) (f : (Fin n → ℝ) → Fin n → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (pts : Fin N → (Fin n → ℝ))
    (cW cPrev cNext : Fin m → ℝ) (Δt : ℝ) (i : Fin N)
    (hf : DifferentiableAt ℝ f (pts i)) (hΦ : ∀ j, ContDiff ℝ 2 (Φ j)) :
    expPdf (logPdfApprox Φ (cPrev + cW)) (pts i) *
        collocationResidual Φ f (fun _ ↦ D) pts cW cPrev cNext Δt i =
      expPdf (logPdfApprox Φ (cPrev + cW)) (pts i) *
          (∑ j, Φ j (pts i) * ((cNext j - cPrev j) / Δt)) -
        fpkeSpatialOp f (fun _ ↦ D) (expPdf (logPdfApprox Φ (cPrev + cW))) (pts i) := by
  have hβ : ContDiff ℝ 2 (logPdfApprox Φ (cPrev + cW)) := by
    unfold logPdfApprox
    refine ContDiff.sum fun j _ ↦ ?_
    exact contDiff_const.mul (hΦ j)
  have hop := fpkeLogOperator_eq_neg_fpkeSpatialOp D hf hβ
  rw [collocationResidual, mul_add, sub_eq_add_neg, hop, neg_neg]

/-! ### Weighted Least Squares & Pseudoinverse -/

/-- Squared weighted residual norm `‖W (A c + b)‖₂²`. -/
def weightedL2NormSq {N : ℕ} {ι : Type*} [Fintype ι] (W : Matrix (Fin N) (Fin N) ℝ)
    (A : Matrix (Fin N) ι ℝ) (b : Fin N → ℝ) (c : ι → ℝ) : ℝ :=
  ∑ i, (W *ᵥ (A *ᵥ c + b)) i ^ 2

/-- Over-determined weighted least-squares solution `c* = - (Aᵀ Wᵀ W A)⁻¹ Aᵀ Wᵀ W b`. -/
def overdeterminedWlsSol {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix (Fin N) (Fin N) ℝ) (A : Matrix (Fin N) ι ℝ) (b : Fin N → ℝ) : ι → ℝ :=
  -((Aᵀ * Wᵀ * W * A)⁻¹ *ᵥ ((Aᵀ * Wᵀ * W) *ᵥ b))

/-- Normal equations `(W A)ᵀ W (A c* + b) = 0` for the over-determined WLS solution. -/
theorem overdetermined_wls_normal_eq {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix (Fin N) (Fin N) ℝ) (A : Matrix (Fin N) ι ℝ) (b : Fin N → ℝ)
    (hGram : IsUnit (Aᵀ * Wᵀ * W * A).det) :
    (W * A)ᵀ *ᵥ (W *ᵥ (A *ᵥ overdeterminedWlsSol W A b + b)) = 0 := by
  let M := Aᵀ * Wᵀ * W * A
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hGram
  calc
    (W * A)ᵀ *ᵥ (W *ᵥ (A *ᵥ overdeterminedWlsSol W A b + b))
      = (Aᵀ * Wᵀ) *ᵥ (W *ᵥ (A *ᵥ overdeterminedWlsSol W A b) + W *ᵥ b) := by
          rw [Matrix.transpose_mul, Matrix.mulVec_add]
    _ = (Aᵀ * Wᵀ) *ᵥ (W *ᵥ (A *ᵥ overdeterminedWlsSol W A b)) +
          (Aᵀ * Wᵀ) *ᵥ (W *ᵥ b) := Matrix.mulVec_add _ _ _
    _ = M *ᵥ overdeterminedWlsSol W A b + (Aᵀ * Wᵀ * W) *ᵥ b := by
          simp only [M, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = -(M *ᵥ (M⁻¹ *ᵥ ((Aᵀ * Wᵀ * W) *ᵥ b))) + (Aᵀ * Wᵀ * W) *ᵥ b := by
          simp only [overdeterminedWlsSol, M, Matrix.mulVec_neg]
    _ = -((M * M⁻¹) *ᵥ ((Aᵀ * Wᵀ * W) *ᵥ b)) + (Aᵀ * Wᵀ * W) *ᵥ b := by
          rw [Matrix.mulVec_mulVec]
    _ = -((Aᵀ * Wᵀ * W) *ᵥ b) + (Aᵀ * Wᵀ * W) *ᵥ b := by
          rw [hmul, Matrix.one_mulVec]
    _ = 0 := neg_add_cancel _

/-- Over-determined weighted least squares uniquely minimizes `weightedL2NormSq W A b`. -/
theorem overdetermined_wls_unique_min {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix (Fin N) (Fin N) ℝ) (A : Matrix (Fin N) ι ℝ) (b : Fin N → ℝ)
    (hGram : IsUnit (Aᵀ * Wᵀ * W * A).det) (c : ι → ℝ) :
    weightedL2NormSq W A b (overdeterminedWlsSol W A b) ≤ weightedL2NormSq W A b c ∧
      (weightedL2NormSq W A b c = weightedL2NormSq W A b (overdeterminedWlsSol W A b) ↔
        c = overdeterminedWlsSol W A b) := by
  let cStar := overdeterminedWlsSol W A b
  let rStar := W *ᵥ (A *ᵥ cStar + b)
  let d := (W * A) *ᵥ (c - cStar)
  have hsplit : W *ᵥ (A *ᵥ c + b) = rStar + d := by
    simp only [rStar, d, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_add]
    abel
  have horth : dotProduct rStar d = 0 := by
    change dotProduct rStar ((W * A) *ᵥ (c - cStar)) = 0
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [show (W * A)ᵀ *ᵥ rStar = 0 from overdetermined_wls_normal_eq W A b hGram]
    exact zero_dotProduct _
  have hpyth : weightedL2NormSq W A b c = weightedL2NormSq W A b cStar + ∑ i, d i ^ 2 := by
    simp only [weightedL2NormSq]
    rw [hsplit]
    simp only [Pi.add_apply]
    have hsq : ∑ i, (rStar i + d i) ^ 2 =
        ∑ i, rStar i ^ 2 + 2 * (∑ i, rStar i * d i) + ∑ i, d i ^ 2 := by
      simp_rw [add_sq, mul_assoc]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hdot : ∑ i, rStar i * d i = 0 := by simpa [dotProduct] using horth
    rw [hsq, hdot]
    ring
  have hnonneg : 0 ≤ ∑ i, d i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  refine ⟨by linarith [hpyth, hnonneg], ?_⟩
  constructor
  · intro heq
    have hdz : ∑ i, d i ^ 2 = 0 := by linarith [hpyth]
    have hdi : ∀ i ∈ (Finset.univ : Finset (Fin N)), d i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hdz
    have hd0 : d = 0 := by
      ext i
      exact sq_eq_zero_iff.mp (hdi i (Finset.mem_univ i))
    have hM : (Aᵀ * Wᵀ * W * A) *ᵥ (c - cStar) = 0 := by
      have h1 : (Aᵀ * Wᵀ) *ᵥ d = 0 := by rw [hd0, Matrix.mulVec_zero]
      simpa [d, Matrix.mulVec_mulVec, Matrix.mul_assoc] using h1
    have hc : c - cStar = 0 := by
      calc
        c - cStar = ((Aᵀ * Wᵀ * W * A)⁻¹ * (Aᵀ * Wᵀ * W * A)) *ᵥ (c - cStar) := by
          rw [Matrix.nonsing_inv_mul _ hGram, Matrix.one_mulVec]
        _ = (Aᵀ * Wᵀ * W * A)⁻¹ *ᵥ ((Aᵀ * Wᵀ * W * A) *ᵥ (c - cStar)) := by
          rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hM, Matrix.mulVec_zero]
    exact sub_eq_zero.mp hc
  · intro hc
    rw [hc]

/-- Minimal-norm under-determined solution `c* = - Aᵀ (A Aᵀ)⁻¹ b`. -/
def underdeterminedMinNormSol {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℝ) (b : Fin N → ℝ) :
    Fin m → ℝ :=
  -(Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ b))

/-- When `A Aᵀ` is invertible, `c* = - Aᵀ (A Aᵀ)⁻¹ b` satisfies `A c* + b = 0` and uniquely
minimizes the Euclidean norm among all solutions to `A c + b = 0`. -/
theorem underdetermined_min_norm_sol {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℝ) (b : Fin N → ℝ)
    (hGram : IsUnit (A * Aᵀ).det) :
    A *ᵥ underdeterminedMinNormSol A b + b = 0 ∧
      ∀ c : Fin m → ℝ, A *ᵥ c + b = 0 →
        (∑ j, underdeterminedMinNormSol A b j ^ 2 ≤ ∑ j, c j ^ 2 ∧
          (∑ j, c j ^ 2 = ∑ j, underdeterminedMinNormSol A b j ^ 2 ↔
            c = underdeterminedMinNormSol A b)) := by
  let cStar := underdeterminedMinNormSol A b
  have hfeas : A *ᵥ cStar + b = 0 := by
    calc
      A *ᵥ cStar + b = -(A *ᵥ (Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ b))) + b := by
        simp [cStar, underdeterminedMinNormSol, Matrix.mulVec_neg]
      _ = -((A * Aᵀ) *ᵥ ((A * Aᵀ)⁻¹ *ᵥ b)) + b := by rw [Matrix.mulVec_mulVec]
      _ = -(((A * Aᵀ) * (A * Aᵀ)⁻¹) *ᵥ b) + b := by rw [Matrix.mulVec_mulVec]
      _ = -(1 *ᵥ b) + b := by rw [Matrix.mul_nonsing_inv _ hGram]
      _ = 0 := by rw [Matrix.one_mulVec, neg_add_cancel]
  refine ⟨hfeas, fun c hc ↦ ?_⟩
  have hdiff : A *ᵥ (c - cStar) = 0 := by
    rw [Matrix.mulVec_sub]
    calc
      A *ᵥ c - A *ᵥ cStar = (A *ᵥ c + b) - (A *ᵥ cStar + b) := by ring
      _ = 0 - 0 := by rw [hc, hfeas]
      _ = 0 := sub_zero 0
  have horth : dotProduct cStar (c - cStar) = 0 := by
    have h1 : cStar = Aᵀ *ᵥ (-((A * Aᵀ)⁻¹ *ᵥ b)) := by
      simp [cStar, underdeterminedMinNormSol, Matrix.mulVec_neg]
    conv_lhs => arg 1; rw [h1, Matrix.mulVec_transpose]
    rw [← Matrix.dotProduct_mulVec]
    change dotProduct (-((A * Aᵀ)⁻¹ *ᵥ b)) (A *ᵥ (c - cStar)) = 0
    rw [hdiff, dotProduct_zero]
  have hpyth : ∑ j, c j ^ 2 = ∑ j, cStar j ^ 2 + ∑ j, (c j - cStar j) ^ 2 := by
    have hc_eq : ∀ j, c j = cStar j + (c j - cStar j) := fun j ↦ by ring
    have hsq : ∑ j, c j ^ 2 =
        ∑ j, cStar j ^ 2 + 2 * (∑ j, cStar j * (c j - cStar j)) + ∑ j, (c j - cStar j) ^ 2 := by
      calc
        ∑ j, c j ^ 2 = ∑ j, (cStar j + (c j - cStar j)) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← hc_eq j]
        _ = ∑ j, cStar j ^ 2 + 2 * (∑ j, cStar j * (c j - cStar j)) +
              ∑ j, (c j - cStar j) ^ 2 := by
          simp_rw [add_sq, mul_assoc]
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hdot : ∑ j, cStar j * (c j - cStar j) = 0 := by
      simpa [dotProduct] using horth
    rw [hsq, hdot]
    ring
  have hnonneg : 0 ≤ ∑ j, (c j - cStar j) ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  refine ⟨by linarith [hpyth, hnonneg], ?_⟩
  constructor
  · intro heq
    have hdz : ∑ j, (c j - cStar j) ^ 2 = 0 := by linarith [hpyth]
    have hdj : ∀ j ∈ (Finset.univ : Finset (Fin m)), (c j - cStar j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hdz
    ext j
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hdj j (Finset.mem_univ j)))
  · intro heq
    rw [heq]

/-! ### Iterative Reweighted $l_1$ Optimization & Reduced Sparse Step -/

/-- Weighted $l_1$-norm `∑ j, |K_j * c_j|`. -/
def weightedL1Norm {m : ℕ} (K c : Fin m → ℝ) : ℝ :=
  ∑ j, |K j * c j|

/-- Feasible residual ball `{c | ‖W (A c + b)‖₂² ≤ ε²}`. -/
def feasibleBall {N m : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (A : Matrix (Fin N) (Fin m) ℝ)
    (b : Fin N → ℝ) (ε : ℝ) : Set (Fin m → ℝ) :=
  {c | weightedL2NormSq W A b c ≤ ε ^ 2}

/-- Characterization of membership in `feasibleBall` in terms of the $l_2$-norm square root. -/
theorem mem_feasibleBall_iff_sqrt_le {N m : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (A : Matrix (Fin N) (Fin m) ℝ) (b : Fin N → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (c : Fin m → ℝ) :
    c ∈ feasibleBall W A b ε ↔ Real.sqrt (weightedL2NormSq W A b c) ≤ ε :=
  (Real.sqrt_le_left hε).symm

/-- The feasible $l_2$-residual ball is convex. -/
theorem convex_feasibleBall {N m : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (A : Matrix (Fin N) (Fin m) ℝ) (b : Fin N → ℝ) (ε : ℝ) :
    Convex ℝ (feasibleBall W A b ε) := by
  intro c₁ hc₁ c₂ hc₂ a b₀ ha hb₀ hab
  change weightedL2NormSq W A b c₁ ≤ ε ^ 2 at hc₁
  change weightedL2NormSq W A b c₂ ≤ ε ^ 2 at hc₂
  change weightedL2NormSq W A b (a • c₁ + b₀ • c₂) ≤ ε ^ 2
  have hlin : W *ᵥ (A *ᵥ (a • c₁ + b₀ • c₂) + b) =
      a • (W *ᵥ (A *ᵥ c₁ + b)) + b₀ • (W *ᵥ (A *ᵥ c₂ + b)) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_add, Matrix.mulVec_smul]
    have hb_eq : (W *ᵥ b) i = a * (W *ᵥ b) i + b₀ * (W *ᵥ b) i := by
      calc
        (W *ᵥ b) i = (a + b₀) * (W *ᵥ b) i := by rw [hab, one_mul]
        _ = a * (W *ᵥ b) i + b₀ * (W *ᵥ b) i := add_mul _ _ _
    linarith
  have hsq : ∀ x y : ℝ, (a * x + b₀ * y) ^ 2 ≤ a * x ^ 2 + b₀ * y ^ 2 := by
    intro x y
    have hdiff : a * x ^ 2 + b₀ * y ^ 2 - (a * x + b₀ * y) ^ 2 = a * b₀ * (x - y) ^ 2 := by
      calc
        a * x ^ 2 + b₀ * y ^ 2 - (a * x + b₀ * y) ^ 2
          = a * (a + b₀) * x ^ 2 + b₀ * (a + b₀) * y ^ 2 - (a * x + b₀ * y) ^ 2 := by
              rw [hab, mul_one, mul_one]
        _ = a * b₀ * (x - y) ^ 2 := by ring
    have hnn : 0 ≤ a * b₀ * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb₀) (sq_nonneg _)
    linarith
  calc
    weightedL2NormSq W A b (a • c₁ + b₀ • c₂)
      = ∑ i, (a * (W *ᵥ (A *ᵥ c₁ + b)) i + b₀ * (W *ᵥ (A *ᵥ c₂ + b)) i) ^ 2 := by
          simp only [weightedL2NormSq, hlin, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    _ ≤ ∑ i, (a * (W *ᵥ (A *ᵥ c₁ + b)) i ^ 2 + b₀ * (W *ᵥ (A *ᵥ c₂ + b)) i ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ hsq _ _
    _ = a * weightedL2NormSq W A b c₁ + b₀ * weightedL2NormSq W A b c₂ := by
          simp only [weightedL2NormSq, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ a * ε ^ 2 + b₀ * ε ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hc₁ ha) (mul_le_mul_of_nonneg_left hc₂ hb₀)
    _ = ε ^ 2 := by rw [← add_mul, hab, one_mul]

/-- The weighted $l_1$-norm is convex on `ℝ^m`. -/
theorem convexOn_weightedL1Norm {m : ℕ} (K : Fin m → ℝ) :
    ConvexOn ℝ Set.univ (weightedL1Norm K) := by
  refine ⟨convex_univ, fun c₁ _ c₂ _ a b₀ ha hb₀ _ ↦ ?_⟩
  simp only [weightedL1Norm, smul_eq_mul, Pi.add_apply, Pi.smul_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h1 : K j * (a * c₁ j + b₀ * c₂ j) = a * (K j * c₁ j) + b₀ * (K j * c₂ j) := by ring
  rw [h1]
  calc
    |a * (K j * c₁ j) + b₀ * (K j * c₂ j)|
      ≤ |a * (K j * c₁ j)| + |b₀ * (K j * c₂ j)| := abs_add_le _ _
    _ = a * |K j * c₁ j| + b₀ * |K j * c₂ j| := by
        rw [abs_mul a, abs_mul b₀, abs_of_nonneg ha, abs_of_nonneg hb₀]

/-- Existence of a global minimizer for the weighted $l_1$-norm problem on a nonempty
feasible $l_2$-ball whenever all weights `K_j` are strictly positive. -/
theorem exists_weightedL1_minimizer {N m : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (A : Matrix (Fin N) (Fin m) ℝ) (b : Fin N → ℝ) (ε : ℝ) (K : Fin m → ℝ)
    (hK : ∀ j, 0 < K j) (hne : (feasibleBall W A b ε).Nonempty) :
    ∃ cStar ∈ feasibleBall W A b ε,
      ∀ c ∈ feasibleBall W A b ε, weightedL1Norm K cStar ≤ weightedL1Norm K c := by
  obtain ⟨c₀, hc₀⟩ := hne
  let S : Set (Fin m → ℝ) := feasibleBall W A b ε ∩ {c | weightedL1Norm K c ≤ weightedL1Norm K c₀}
  have hcont_l2 : Continuous (weightedL2NormSq W A b) := by
    unfold weightedL2NormSq
    simp_rw [Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec, dotProduct]
    fun_prop
  have hcont_l1 : Continuous (weightedL1Norm K) := by
    unfold weightedL1Norm
    fun_prop
  have hclosed : IsClosed S :=
    (isClosed_le hcont_l2 continuous_const).inter (isClosed_le hcont_l1 continuous_const)
  let R : ℝ := ∑ j, weightedL1Norm K c₀ / K j
  have hbdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin m → ℝ)]
    refine ⟨R, fun c hc ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg]
    · intro j
      have hterm_le : |K j * c j| ≤ weightedL1Norm K c :=
        Finset.single_le_sum (f := fun i ↦ |K i * c i|)
          (fun i _ ↦ abs_nonneg _) (Finset.mem_univ j)
      have hkc : K j * |c j| ≤ weightedL1Norm K c₀ := by
        rw [← abs_of_pos (hK j), ← abs_mul]
        exact hterm_le.trans hc.2
      have hcj : |c j| ≤ weightedL1Norm K c₀ / K j :=
        (le_div_iff₀' (hK j)).mpr hkc
      have hdiv_le : weightedL1Norm K c₀ / K j ≤ R :=
        Finset.single_le_sum (f := fun i ↦ weightedL1Norm K c₀ / K i)
          (fun i _ ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (hK i).le)
          (Finset.mem_univ j)
      simpa [Real.norm_eq_abs] using hcj.trans hdiv_le
    · exact Finset.sum_nonneg fun i _ ↦
        div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (hK i).le
  have hcompact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hSne : S.Nonempty := ⟨c₀, hc₀, show weightedL1Norm K c₀ ≤ weightedL1Norm K c₀ from le_rfl⟩
  obtain ⟨cStar, hcStarS, hcStarMin⟩ := hcompact.exists_isMinOn hSne hcont_l1.continuousOn
  refine ⟨cStar, hcStarS.1, fun c hc ↦ ?_⟩
  by_cases hle : weightedL1Norm K c ≤ weightedL1Norm K c₀
  · exact hcStarMin ⟨hc, hle⟩
  · have hlt : weightedL1Norm K c₀ < weightedL1Norm K c := lt_of_not_ge hle
    exact hcStarS.2.trans hlt.le

/-- Iterative reweighted $l_1$ weight update `K_j = (|c_j| + η)⁻¹`. -/
def irlsWeights {m : ℕ} (η : ℝ) (c : Fin m → ℝ) : Fin m → ℝ :=
  fun j ↦ (|c j| + η)⁻¹

/-- IRLS weights remain strictly positive whenever `0 < η`. -/
theorem irlsWeights_pos {m : ℕ} {η : ℝ} (hη : 0 < η) (c : Fin m → ℝ) (j : Fin m) :
    0 < irlsWeights η c j :=
  inv_pos.mpr (add_pos_of_nonneg_of_pos (abs_nonneg _) hη)

/-- Dominant coefficient support `S = {j | δ ≤ |c_j|}` selected by threshold `δ`. -/
def reducedSupport {m : ℕ} (δ : ℝ) (c : Fin m → ℝ) : Set (Fin m) :=
  {j | δ ≤ |c j|}

/-- Restriction of a coefficient vector to a subset `S ⊆ Fin m`. -/
def supportRestrict {m : ℕ} (S : Set (Fin m)) (c : Fin m → ℝ) : S → ℝ :=
  fun j ↦ c j.1

/-- Zero-padded extension of a reduced coefficient vector from `S` back to `Fin m`. -/
def supportExtend {m : ℕ} (S : Set (Fin m)) [DecidablePred (· ∈ S)] (cS : S → ℝ) :
    Fin m → ℝ :=
  fun j ↦ if hj : j ∈ S then cS ⟨j, hj⟩ else 0

/-- Column-reduced collocation matrix `A_rs` keeping only columns indexed by `S`. -/
def reducedCols {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℝ) (S : Set (Fin m)) :
    Matrix (Fin N) S ℝ :=
  fun i j ↦ A i j.1

/-- Reduced-sparse weighted least-squares projection onto the dominant support `S`. -/
def reducedSparseWls {N m : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (A : Matrix (Fin N) (Fin m) ℝ)
    (b : Fin N → ℝ) (S : Set (Fin m)) [DecidablePred (· ∈ S)] : Fin m → ℝ :=
  supportExtend S (overdeterminedWlsSol W (reducedCols A S) b)

/-- The reduced-sparse projection vanishes outside `S`. -/
theorem reducedSparseWls_supported {N m : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (A : Matrix (Fin N) (Fin m) ℝ) (b : Fin N → ℝ) (S : Set (Fin m))
    [DecidablePred (· ∈ S)] {j : Fin m} (hj : j ∉ S) :
    reducedSparseWls W A b S j = 0 := by
  simp [reducedSparseWls, supportExtend, hj]

private theorem mulVec_supportExtend {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℝ)
    (S : Set (Fin m)) [DecidablePred (· ∈ S)] (cS : S → ℝ) :
    A *ᵥ supportExtend S cS = reducedCols A S *ᵥ cS := by
  ext i
  simp only [Matrix.mulVec, dotProduct, supportExtend, reducedCols]
  let g : Fin m → ℝ := fun j ↦ if hj : j ∈ S then A i j * cS ⟨j, hj⟩ else 0
  have h1 : ∑ j : Fin m, A i j * (if hj : j ∈ S then cS ⟨j, hj⟩ else 0) = ∑ j : Fin m, g j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ S
    · simp [g, hj]
    · simp [g, hj]
  rw [h1, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m)) (· ∈ S) g]
  have hzero : ∑ j ∈ Finset.univ.filter (fun x ↦ ¬x ∈ S), g j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hnot : j ∉ S := (Finset.mem_filter.mp hj).2
    simp [g, hnot]
  rw [hzero, add_zero]
  symm
  refine Finset.sum_bij (fun (j : S) _ ↦ (j : Fin m))
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
    (fun a _ b _ h ↦ Subtype.ext h)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
    (fun j _ ↦ by simp [g, j.2])

private theorem supportExtend_supportRestrict {m : ℕ} (S : Set (Fin m)) [DecidablePred (· ∈ S)]
    {c : Fin m → ℝ} (hc : ∀ j, j ∉ S → c j = 0) :
    supportExtend S (supportRestrict S c) = c := by
  ext j
  by_cases hj : j ∈ S
  · simp [supportExtend, supportRestrict, hj]
  · simp [supportExtend, hj, hc j hj]

/-- The reduced-sparse WLS projection minimizes `weightedL2NormSq` over all vectors supported on
the active set `S`. -/
theorem reducedSparseWls_min {N m : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (A : Matrix (Fin N) (Fin m) ℝ) (b : Fin N → ℝ) (S : Set (Fin m)) [DecidablePred (· ∈ S)]
    (hGram : IsUnit ((reducedCols A S)ᵀ * Wᵀ * W * reducedCols A S).det)
    {c : Fin m → ℝ} (hsupp : ∀ j, j ∉ S → c j = 0) :
    weightedL2NormSq W A b (reducedSparseWls W A b S) ≤ weightedL2NormSq W A b c ∧
      (weightedL2NormSq W A b c = weightedL2NormSq W A b (reducedSparseWls W A b S) ↔
        c = reducedSparseWls W A b S) := by
  have hc_eq : c = supportExtend S (supportRestrict S c) :=
    (supportExtend_supportRestrict S hsupp).symm
  have hnorm_rs : weightedL2NormSq W A b (reducedSparseWls W A b S) =
      weightedL2NormSq W (reducedCols A S) b (overdeterminedWlsSol W (reducedCols A S) b) := by
    simp only [weightedL2NormSq, reducedSparseWls, mulVec_supportExtend]
  have hnorm_c : weightedL2NormSq W A b c =
      weightedL2NormSq W (reducedCols A S) b (supportRestrict S c) := by
    conv_lhs => rw [hc_eq]
    simp only [weightedL2NormSq, mulVec_supportExtend]
  rw [hnorm_rs, hnorm_c]
  have hwls := overdetermined_wls_unique_min W (reducedCols A S) b hGram (supportRestrict S c)
  refine ⟨hwls.1, hwls.2.trans ?_⟩
  constructor
  · intro h
    rw [hc_eq, h]
    rfl
  · intro h
    ext j
    have hj := congr_fun h j.1
    simpa [supportRestrict, reducedSparseWls, supportExtend, j.2] using hj

/-- Non-vacuity witness for over-determined weighted least squares and weighted $l_1$ minimization
on the feasible $l_2$-ball. -/
theorem collocation_wls_l1_witness :
    let W : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
    let b : Fin 2 → ℝ := ![0, -2]
    let ε : ℝ := 2
    let K : Fin 1 → ℝ := ![1]
    IsUnit (Aᵀ * Wᵀ * W * A).det ∧
      overdeterminedWlsSol W A b = ![1] ∧
      (feasibleBall W A b ε).Nonempty ∧
      ∃ cStar ∈ feasibleBall W A b ε,
        ∀ c ∈ feasibleBall W A b ε, weightedL1Norm K cStar ≤ weightedL1Norm K c := by
  intro W A b ε K
  have hGram : Aᵀ * Wᵀ * W * A = Matrix.of ![![2]] := by
    ext i j
    fin_cases i
    fin_cases j
    simp only [A, W, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hdet : (Aᵀ * Wᵀ * W * A).det = 2 := by
    rw [hGram, Matrix.det_fin_one]
    simp
  have hunit : IsUnit (Aᵀ * Wᵀ * W * A).det := by
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hwls : overdeterminedWlsSol W A b = ![1] := by
    have hsol :
        (Aᵀ * Wᵀ * W * A) *ᵥ overdeterminedWlsSol W A b = -((Aᵀ * Wᵀ * W) *ᵥ b) := by
      rw [overdeterminedWlsSol, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    have h0 := congr_fun hsol 0
    rw [hGram] at h0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Pi.neg_apply, W, Matrix.transpose_one, Matrix.mul_one, A, b,
      Matrix.transpose_apply, Fin.sum_univ_two, Matrix.cons_val_one] at h0
    have hval : overdeterminedWlsSol W A b 0 = 1 := by linarith
    ext j
    fin_cases j
    exact hval
  have hmem : (![1] : Fin 1 → ℝ) ∈ feasibleBall W A b ε := by
    change weightedL2NormSq W A b ![1] ≤ ε ^ 2
    rw [weightedL2NormSq]
    dsimp only [W]
    simp_rw [Matrix.one_mulVec]
    simp only [A, b, ε, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two,
      Pi.add_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    norm_num
  have hne : (feasibleBall W A b ε).Nonempty := ⟨![1], hmem⟩
  have hK : ∀ j : Fin 1, 0 < K j := fun j ↦ by
    fin_cases j
    norm_num [K]
  exact ⟨hunit, hwls, hne, exists_weightedL1_minimizer W A b ε K hK hne⟩

/-! ### Source Discrepancy Counterexamples -/

/-- Counterexample separating the rank-1 outer product `∇β ∇βᵀ` from the scalar `‖∇β‖² • I`:
for `D = diag(1, 0)` and `β(x) = x₀ + x₁` with gradient `∇β = (1, 1)`, one has
`Tr(D (∇β ∇βᵀ)) = 1`, whereas `Tr(D (‖∇β‖² • I)) = 2 ≠ 1`. -/
theorem erratum_collocation_quad_mismatch :
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let β : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 + x 1
    (D * Matrix.vecMulVec (gradVec β 0) (gradVec β 0)).trace = 1 ∧
      (D * ((dotProduct (gradVec β 0) (gradVec β 0)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).trace =
        2 ∧
      (D * Matrix.vecMulVec (gradVec β 0) (gradVec β 0)).trace ≠
        (D * ((dotProduct (gradVec β 0) (gradVec β 0)) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ))).trace := by
  intro D β
  have hgrad : gradVec β 0 = ![1, 1] := by
    let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0
    let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1
    let L : (Fin 2 → ℝ) →L[ℝ] ℝ := p0 + p1
    have hL : HasFDerivAt β L 0 := p0.hasFDerivAt.add p1.hasFDerivAt
    have hfderiv : fderiv ℝ β 0 = L := hL.fderiv
    ext k
    fin_cases k <;> simp [gradVec, hfderiv, L, p0, p1]
  rw [hgrad]
  have h1 : (D * Matrix.vecMulVec (![(1 : ℝ), 1]) (![(1 : ℝ), 1])).trace = 1 := by
    simp [D, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : (D * ((dotProduct (![(1 : ℝ), 1]) (![(1 : ℝ), 1])) •
      (1 : Matrix (Fin 2) (Fin 2) ℝ))).trace = 2 := by
    simp [D, dotProduct, Matrix.trace, Fin.sum_univ_two]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

/-- Sign-reversed global-space collocation right-hand side `+ Φᵀ c_k - [...] Δt`. -/
def collocationRhsPaperEq223 {n N m : ℕ} (Φ : Fin m → (Fin n → ℝ) → ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (D : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (pts : Fin N → (Fin n → ℝ)) (cW cPrev : Fin m → ℝ) (Δt : ℝ) (i : Fin N) : ℝ :=
  (∑ j, Φ j (pts i) * cPrev j) -
    fpkeLogOperator f D (logPdfApprox Φ (cPrev + cW)) (pts i) * Δt

/-- Counterexample showing the sign-reversed collocation right-hand side disagrees with the
discrete-time residual: for `f = 0`, `D = 0`, `A = 1`, `c_k = 1`, and `Δt = 1`, the sign-reversed
system gives `c_{k+1} = -1`, whereas the exact discrete-time residual gives `c_{k+1} = 1`. -/
theorem erratum_collocation_b_sign :
    let Φ : Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ _ ↦ 1
    let pts : Fin 1 → (Fin 1 → ℝ) := fun _ _ ↦ 0
    let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ ↦ 0
    let D : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let cW : Fin 1 → ℝ := 0
    let cPrev : Fin 1 → ℝ := fun _ ↦ 1
    let Δt : ℝ := 1
    collocationMatrix Φ pts = 1 ∧
      (∀ cNext : Fin 1 → ℝ,
        (collocationMatrix Φ pts *ᵥ cNext +
          collocationRhsPaperEq223 Φ f D pts cW cPrev Δt = 0 ↔ cNext = fun _ ↦ -1)) ∧
      (∀ cNext : Fin 1 → ℝ,
        ((∀ i, collocationResidual Φ f D pts cW cPrev cNext Δt i = 0) ↔ cNext = fun _ ↦ 1)) ∧
      (fun _ : Fin 1 ↦ (-1 : ℝ)) ≠ (fun _ ↦ 1) := by
  intro Φ pts f D cW cPrev Δt
  have hfz : fderiv ℝ f 0 = 0 := by
    have hf0 : f = fun _ ↦ (0 : Fin 1 → ℝ) := rfl
    rw [hf0]
    exact (hasFDerivAt_const (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ)).fderiv
  have hop : fpkeLogOperator f D (logPdfApprox Φ (cPrev + cW)) (pts 0) = 0 := by
    have hpts0 : pts 0 = 0 := rfl
    simp [fpkeLogOperator, hpts0, hfz, f, D]
  have hA : collocationMatrix Φ pts = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [collocationMatrix, Φ]
  refine ⟨hA, ?_, ?_, ?_⟩
  · intro cNext
    rw [hA, Matrix.one_mulVec]
    constructor
    · intro h
      have h0 := congr_fun h 0
      simp only [Pi.add_apply, Pi.zero_apply, collocationRhsPaperEq223, Fin.sum_univ_one,
        Fin.isValue] at h0
      have h0' : cNext 0 = -1 := by
        have : cNext 0 + (1 - 0) = 0 := by simpa [Φ, cPrev, Δt, hop] using h0
        linarith
      ext j
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      exact h0'
    · intro h
      subst h
      ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simp [collocationRhsPaperEq223, Φ, cPrev, Δt, hop]
  · intro cNext
    rw [collocationResidual_zero_iff Φ f D pts cW cPrev cNext (by norm_num [Δt]), hA,
      Matrix.one_mulVec]
    constructor
    · intro h
      have h0 := congr_fun h 0
      simp only [Pi.add_apply, Pi.zero_apply, collocationRhs, Fin.sum_univ_one,
        Fin.isValue] at h0
      have h0' : cNext 0 = 1 := by
        have : cNext 0 + (-1 + 0) = 0 := by simpa [Φ, cPrev, Δt, hop] using h0
        linarith
      ext j
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      exact h0'
    · intro h
      subst h
      ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simp [collocationRhs, Φ, cPrev, Δt, hop]
  · intro h
    have h0 := congr_fun h 0
    norm_num at h0

/-- Counterexample showing the under-determined Gram matrix `Aᵀ W A` is singular:
for `N = 1, m = 2` with `A = Matrix.of ![![1, 0]]`, the `2 × 2` matrix `Aᵀ W A` has `det = 0` for
every `W`, whereas `A Aᵀ = 1` is invertible and `underdeterminedMinNormSol A b = ![-1, 0]` solves
`A c + b = 0` for `b = ![1]`. -/
theorem erratum_underdetermined_gram_singular :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let b : Fin 1 → ℝ := ![1]
    (∀ W : Matrix (Fin 1) (Fin 1) ℝ, (Aᵀ * W * A).det = 0 ∧ ¬ IsUnit (Aᵀ * W * A).det) ∧
      (A * Aᵀ = 1 ∧ IsUnit (A * Aᵀ).det) ∧
      underdeterminedMinNormSol A b = ![-1, 0] ∧
      A *ᵥ underdeterminedMinNormSol A b + b = 0 := by
  intro A b
  have hAAT : A * Aᵀ = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hunit : IsUnit (A * Aᵀ).det := by
    rw [hAAT, Matrix.det_one]
    exact isUnit_one
  refine ⟨fun W ↦ ?_, ⟨hAAT, hunit⟩, ?_, ?_⟩
  · have hdet : (Aᵀ * W * A).det = 0 := by
      rw [Matrix.det_fin_two]
      simp [A, Matrix.mul_apply]
    exact ⟨hdet, fun hu ↦ by simp [hdet] at hu⟩
  · have hinv : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 := by
      calc (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹
          = 1 * (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ := (Matrix.one_mul _).symm
        _ = 1 := Matrix.mul_nonsing_inv 1 (by simp)
    ext j
    rw [underdeterminedMinNormSol, hAAT, hinv, Matrix.one_mulVec]
    fin_cases j <;> simp [A, b]
  · exact (underdetermined_min_norm_sol A b hunit).1

end

end Papers.arxiv_2411_10900
