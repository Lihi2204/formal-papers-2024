module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelvin Kiprono, János Tóth, "Symbolic
   Solution of Systems of Polynomial Differential Equations Via The Cauchy-Riemann Equations.
   Applications to Kinetic Differential Equations", arXiv:2402.09842 (v1),
   https://arxiv.org/abs/2402.09842. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.MassAction
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Block

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-!
# Core Definitions, Cauchy--Riemann Matrix Criterion, Kinetic Condition, and Square-Root Formulas

This module provides the foundational definitions and reusable algebraic/analytic lemmas for the
formalization of Kiprono and Tóth, *Symbolic Solution of Systems of Polynomial Differential
Equations Via The Cauchy-Riemann Equations. Applications to Kinetic Differential Equations*
(`arXiv:2402.09842v1`):

1. **Cauchy--Riemann conditions for polynomial systems (Section 2)**: formal partial-derivative
   Cauchy--Riemann conditions in two variables (`SatisfiesCauchyRiemann2`) and `2n` variables
   (`SatisfiesCauchyRiemann`), the complex-derivative bridge (`hasDerivAt_complex_of_real_pair`),
   and the block-matrix commutation characterization `M * J = J * M` (`cauchyRiemannJ2`,
   `cauchyRiemannJ`, `commute_cauchyRiemannJ_iff`).
2. **Kinetic / Hungarian polynomial systems (no negative cross-effect)**: coefficient-level
   characterization `HasNoNegativeCrossEffect` (Hárs--Tóth 1981), connected directly to canonical
   Feinberg--Horn--Jackson mass-action networks (`ODE.MassActionNetwork`) via
   `hasNoNegativeCrossEffect_massActionDriftPoly` and the Kamke inward-pointing condition
   `eval_nonneg_of_hasNoNegativeCrossEffect`.
3. **Complex arithmetic helper and square-root formulas (Appendix Section 6.1)**: explicit real and
   imaginary parts of complex ratios (`complexRatio_eq`, algebraic helper used in Section 3.1 and
   Appendix Section 6.2) and the two equivalent complex square-root forms `complexSqrtForm1` and
   `complexSqrtForm2` for `ξ + i η` (`η ≠ 0`).

## Main declarations

- `Papers.arxiv_2402_09842.SatisfiesCauchyRiemann2`
- `Papers.arxiv_2402_09842.SatisfiesCauchyRiemann`
- `Papers.arxiv_2402_09842.cauchyRiemannJ2`, `Papers.arxiv_2402_09842.cauchyRiemannJ`
- `Papers.arxiv_2402_09842.commute_cauchyRiemannJ2_iff`,
  `Papers.arxiv_2402_09842.commute_cauchyRiemannJ_iff`
- `Papers.arxiv_2402_09842.hasDerivAt_complex_of_real_pair`,
  `Papers.arxiv_2402_09842.hasDerivAt_complex_pi_of_real_pair`
- `Papers.arxiv_2402_09842.HasNoNegativeCrossEffect`,
  `Papers.arxiv_2402_09842.hasNoNegativeCrossEffect_massActionDriftPoly`,
  `Papers.arxiv_2402_09842.eval_nonneg_of_hasNoNegativeCrossEffect`
- `Papers.arxiv_2402_09842.complexRatio_eq`,
  `Papers.arxiv_2402_09842.complexSqrtForm1`, `Papers.arxiv_2402_09842.complexSqrtForm2`,
  `Papers.arxiv_2402_09842.sq_complexSqrtForm1`, `Papers.arxiv_2402_09842.sq_complexSqrtForm2`,
  `Papers.arxiv_2402_09842.sq_eq_iff_complexSqrtForm1`,
  `Papers.arxiv_2402_09842.sq_eq_iff_complexSqrtForm2`

## Source correspondence

- `_main.tex` (`arXiv:2402.09842v1`):
  - Section 2: `SatisfiesCauchyRiemann2`,
    `SatisfiesCauchyRiemann`, `cauchyRiemannJ2`, `cauchyRiemannJ`,
    `commute_cauchyRiemannJ2_iff`, `commute_cauchyRiemannJ_iff`.
  - Section 2 step 5 & Sections 3--4 (no negative cross-effect / kinetic ODEs):
    `HasNoNegativeCrossEffect`, `hasNoNegativeCrossEffect_massActionDriftPoly`,
    `eval_nonneg_of_hasNoNegativeCrossEffect`.
  - Section 3.1 & Appendix Section 6.2 (ratio rule helper): `complexRatio_eq`.
  - Appendix Section 6.1: `complexSqrtForm1`, `complexSqrtForm2`, `sq_complexSqrtForm1`,
    `sq_complexSqrtForm2`, `sq_eq_iff_complexSqrtForm1`, `sq_eq_iff_complexSqrtForm2`.

## Formalization Notes

- Section 2 (L249--280) writes `I₄` (`8×8`) for `n = 2` and `I_{2n}` (`4n×4n`) for general `n` in
  the block matrix `J`; `cauchyRiemannJ n` uses the `2n × 2n` block matrix with `Iₙ` blocks matching
  the `2n × 2n` real Jacobian of `ℂⁿ → ℂⁿ`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2402_09842

open Complex Matrix MvPolynomial

/-! ## Section 2: Cauchy--Riemann Conditions and Matrix Characterization -/

/-- Two-variable polynomial Cauchy--Riemann condition: `∂u/∂x = ∂v/∂y` and `∂u/∂y = -∂v/∂x`
for `u, v ∈ ℝ[X₀, X₁]`, where `X 0` represents `x` and `X 1` represents `y`. -/
def SatisfiesCauchyRiemann2 (u v : MvPolynomial (Fin 2) ℝ) : Prop :=
  pderiv 0 u = pderiv 1 v ∧ pderiv 1 u = -pderiv 0 v

/-- Definitional unfolding of `SatisfiesCauchyRiemann2`. -/
theorem satisfiesCauchyRiemann2_def (u v : MvPolynomial (Fin 2) ℝ) :
    SatisfiesCauchyRiemann2 u v = (pderiv 0 u = pderiv 1 v ∧ pderiv 1 u = -pderiv 0 v) := by rfl

/-- Equational characterization of `SatisfiesCauchyRiemann2`. -/
@[simp]
theorem satisfiesCauchyRiemann2_iff {u v : MvPolynomial (Fin 2) ℝ} :
    SatisfiesCauchyRiemann2 u v ↔ pderiv 0 u = pderiv 1 v ∧ pderiv 1 u = -pderiv 0 v := by rfl

/-- Multivariate (`2n`-variable) polynomial Cauchy--Riemann condition: for `n` real pairs
`(uᵢ, vᵢ)` in coordinates `(x₁, ..., xₙ, y₁, ..., yₙ)` indexed by `Fin n ⊕ Fin n`,
`∂uᵢ/∂xⱼ = ∂vᵢ/∂yⱼ` and `∂uᵢ/∂yⱼ = -∂vᵢ/∂xⱼ` for all `i, j : Fin n`. -/
def SatisfiesCauchyRiemann (n : ℕ) (u v : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ) : Prop :=
  ∀ i j : Fin n,
    pderiv (Sum.inl j) (u i) = pderiv (Sum.inr j) (v i) ∧
    pderiv (Sum.inr j) (u i) = -pderiv (Sum.inl j) (v i)

/-- Definitional unfolding of `SatisfiesCauchyRiemann`. -/
theorem satisfiesCauchyRiemann_def (n : ℕ) (u v : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    SatisfiesCauchyRiemann n u v =
      (∀ i j : Fin n,
        pderiv (Sum.inl j) (u i) = pderiv (Sum.inr j) (v i) ∧
        pderiv (Sum.inr j) (u i) = -pderiv (Sum.inl j) (v i)) := by rfl

/-- Equational characterization of `SatisfiesCauchyRiemann`. -/
@[simp]
theorem satisfiesCauchyRiemann_iff {n : ℕ} {u v : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ} :
    SatisfiesCauchyRiemann n u v ↔
      ∀ i j : Fin n,
        pderiv (Sum.inl j) (u i) = pderiv (Sum.inr j) (v i) ∧
        pderiv (Sum.inr j) (u i) = -pderiv (Sum.inl j) (v i) := by rfl

/-- The `2 × 2` complex-structure matrix `J = [[0, 1], [-1, 0]]` from Section 2. -/
def cauchyRiemannJ2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => -1
    | 1, 1 => 0

/-- Definitional unfolding of `cauchyRiemannJ2`. -/
theorem cauchyRiemannJ2_def :
    cauchyRiemannJ2 = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 0
      | 0, 1 => 1
      | 1, 0 => -1
      | 1, 1 => 0 := by rfl

@[simp] theorem cauchyRiemannJ2_00 : cauchyRiemannJ2 0 0 = 0 := by rfl
@[simp] theorem cauchyRiemannJ2_01 : cauchyRiemannJ2 0 1 = 1 := by rfl
@[simp] theorem cauchyRiemannJ2_10 : cauchyRiemannJ2 1 0 = -1 := by rfl
@[simp] theorem cauchyRiemannJ2_11 : cauchyRiemannJ2 1 1 = 0 := by rfl

/-- `J₂² = -I₂`. -/
theorem cauchyRiemannJ2_sq : cauchyRiemannJ2 * cauchyRiemannJ2 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, cauchyRiemannJ2_def]

/-- A `2 × 2` real Jacobian matrix `M` commutes with `J₂` (`M * J₂ = J₂ * M`) if and only if
its entries satisfy the Cauchy--Riemann relations `M 0 0 = M 1 1` and `M 0 1 = -M 1 0`. -/
theorem commute_cauchyRiemannJ2_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M * cauchyRiemannJ2 = cauchyRiemannJ2 * M ↔ M 0 0 = M 1 1 ∧ M 0 1 = -M 1 0 := by
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, cauchyRiemannJ2_00, cauchyRiemannJ2_01,
      cauchyRiemannJ2_10, cauchyRiemannJ2_11, mul_zero, mul_one, mul_neg, zero_mul, one_mul,
      zero_add, add_zero] at h00 h01
    exact ⟨h01, by linarith⟩
  · rintro ⟨h1, h2⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, cauchyRiemannJ2_def] <;>
      linarith

/-- The `2n × 2n` block matrix `J = [[0, Iₙ], [-Iₙ, 0]]` encoding the multivariate
Cauchy--Riemann equations on `ℝⁿ × ℝⁿ ≃ ℂⁿ`. -/
def cauchyRiemannJ (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0

/-- Definitional unfolding of `cauchyRiemannJ`. -/
theorem cauchyRiemannJ_def (n : ℕ) :
    cauchyRiemannJ n = Matrix.fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0 := by rfl

/-- `J² = -I₂ₙ`. -/
theorem cauchyRiemannJ_sq (n : ℕ) : cauchyRiemannJ n * cauchyRiemannJ n = -1 := by
  rw [cauchyRiemannJ_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.mul_neg, Matrix.mul_one, zero_add, add_zero]
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_neg, neg_zero]

/-- A `2n × 2n` real block matrix `M = [[A, B], [C, D]]` commutes with `cauchyRiemannJ n`
(`M * J = J * M`) if and only if `A = D` and `B = -C`, i.e. the multivariate Cauchy--Riemann
conditions `∂uᵢ/∂xⱼ = ∂vᵢ/∂yⱼ` and `∂uᵢ/∂yⱼ = -∂vᵢ/∂xⱼ`. -/
theorem commute_cauchyRiemannJ_iff {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.fromBlocks A B C D * cauchyRiemannJ n =
        cauchyRiemannJ n * Matrix.fromBlocks A B C D ↔
      A = D ∧ B = -C := by
  rw [cauchyRiemannJ_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg,
    Matrix.neg_mul, zero_add, add_zero, Matrix.fromBlocks_inj]
  constructor
  · rintro ⟨h1, h2, _, _⟩
    exact ⟨h2, by rw [← neg_inj, neg_neg]; exact h1⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨neg_neg C, rfl, rfl, (neg_neg C).symm⟩

/-! ## Complex-Derivative Bridge for Real Differential Systems -/

/-- If `x, y : ℝ → ℝ` have derivatives `x', y'` at `t`, then `z(s) = x(s) + i y(s)` has
derivative `x' + i y'` at `t`, and conversely. -/
theorem hasDerivAt_complex_of_real_pair {x y : ℝ → ℝ} {x' y' t : ℝ} :
    HasDerivAt (fun s : ℝ ↦ (x s : ℂ) + (y s : ℂ) * I) ((x' : ℂ) + (y' : ℂ) * I) t ↔
      HasDerivAt x x' t ∧ HasDerivAt y y' t := by
  constructor
  · intro hz
    have hre : HasDerivAt (fun s : ℝ ↦ ((x s : ℂ) + (y s : ℂ) * I).re)
        (((x' : ℂ) + (y' : ℂ) * I).re) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hz
    have him : HasDerivAt (fun s : ℝ ↦ ((x s : ℂ) + (y s : ℂ) * I).im)
        (((x' : ℂ) + (y' : ℂ) * I).im) t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hz
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add] at hre him
    exact ⟨hre, him⟩
  · rintro ⟨hx, hy⟩
    have hx' : HasDerivAt (fun s : ℝ ↦ (x s : ℂ)) (x' : ℂ) t := hx.ofReal_comp
    have hy' : HasDerivAt (fun s : ℝ ↦ (y s : ℂ) * I) ((y' : ℂ) * I) t :=
      hy.ofReal_comp.mul_const I
    exact hx'.add hy'

/-- Coordinatewise `2n`-variable complex-derivative bridge for `x, y : ℝ → Fin n → ℝ`. -/
theorem hasDerivAt_complex_pi_of_real_pair {n : ℕ} {x y : ℝ → Fin n → ℝ}
    {x' y' : Fin n → ℝ} {t : ℝ} :
    (∀ i : Fin n, HasDerivAt (fun s : ℝ ↦ (x s i : ℂ) + (y s i : ℂ) * I)
        ((x' i : ℂ) + (y' i : ℂ) * I) t) ↔
      (∀ i : Fin n, HasDerivAt (fun s : ℝ ↦ x s i) (x' i) t ∧
        HasDerivAt (fun s : ℝ ↦ y s i) (y' i) t) :=
  forall_congr' fun _ ↦ hasDerivAt_complex_of_real_pair

/-! ## Kinetic (Hungarian) Polynomial Systems: Absence of Negative Cross-Effects -/

/-- A multivariate polynomial vector field `F : σ → MvPolynomial σ ℝ` has **no negative
cross-effect** (is *kinetic* / *Hungarian*, Hárs--Tóth 1981) if for every species `i : σ` and
every monomial `m : σ →₀ ℕ` not containing species `i` (`m i = 0`), the coefficient of `m` in
`F i` is nonnegative. -/
def HasNoNegativeCrossEffect {σ : Type*} (F : σ → MvPolynomial σ ℝ) : Prop :=
  ∀ (i : σ) (m : σ →₀ ℕ), m i = 0 → 0 ≤ (F i).coeff m

/-- Definitional unfolding of `HasNoNegativeCrossEffect`. -/
theorem hasNoNegativeCrossEffect_def {σ : Type*} (F : σ → MvPolynomial σ ℝ) :
    HasNoNegativeCrossEffect F =
      (∀ (i : σ) (m : σ →₀ ℕ), m i = 0 → 0 ≤ (F i).coeff m) := by rfl

/-- Equational characterization of `HasNoNegativeCrossEffect`. -/
@[simp]
theorem hasNoNegativeCrossEffect_iff {σ : Type*} {F : σ → MvPolynomial σ ℝ} :
    HasNoNegativeCrossEffect F ↔
      ∀ (i : σ) (m : σ →₀ ℕ), m i = 0 → 0 ≤ (F i).coeff m := by rfl

/-- Every mass-action chemical reaction network with nonnegative rate constants induces a
polynomial drift vector field with no negative cross-effects. -/
theorem hasNoNegativeCrossEffect_massActionDriftPoly {σ κ ρ : Type*} [Fintype σ] [Fintype ρ]
    (M : ODE.MassActionNetwork σ κ ρ ℝ) (hr : M.HasNonnegRates) :
    HasNoNegativeCrossEffect M.massActionDriftPoly := by
  classical
  intro i m hm
  rw [ODE.MassActionNetwork.massActionDriftPoly_apply, MvPolynomial.coeff_sum]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [ODE.MassActionNetwork.massActionFluxPoly_def, ← mul_assoc, ← map_mul,
    ODE.MassActionNetwork.complexMonomialPoly_def]
  have hprod : (∏ k : σ, (MvPolynomial.X k : MvPolynomial σ ℝ) ^
      M.complexMatrix k (M.sourceComplex j)) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm
        (fun k ↦ M.complexMatrix k (M.sourceComplex j))) 1 := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    rfl
  rw [hprod, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
  split_ifs with heq
  · have hsrc : M.complexMatrix i (M.sourceComplex j) = 0 := by
      have hi := DFunLike.congr_fun heq i
      simpa [hm] using hi
    rw [ODE.MassActionNetwork.stoichiometricMatrixRing_apply, hsrc, Nat.cast_zero, sub_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (hr j)
  · exact le_rfl

/-- A polynomial vector field with no negative cross-effects satisfies the Kamke inward-pointing
condition on the boundary of the nonnegative orthant: if `∀ k, 0 ≤ x k` and `x i = 0`, then
`0 ≤ eval x (F i)`. -/
theorem eval_nonneg_of_hasNoNegativeCrossEffect {σ : Type*} {F : σ → MvPolynomial σ ℝ}
    (hF : HasNoNegativeCrossEffect F) {x : σ → ℝ} (hx : ∀ k, 0 ≤ x k) {i : σ} (hxi : x i = 0) :
    0 ≤ MvPolynomial.eval x (F i) := by
  rw [MvPolynomial.eval_eq]
  refine Finset.sum_nonneg fun m _ ↦ ?_
  by_cases hmi : m i = 0
  · refine mul_nonneg (hF i m hmi) ?_
    exact Finset.prod_nonneg fun k _ ↦ pow_nonneg (hx k) _
  · have hmem : i ∈ m.support := Finsupp.mem_support_iff.mpr hmi
    have hzero : ∏ k ∈ m.support, x k ^ m k = 0 :=
      Finset.prod_eq_zero hmem (by rw [hxi, zero_pow hmi])
    rw [hzero, mul_zero]

/-! ## Complex Ratios and Square-Root Formulas (Appendix Section 6.1) -/

/-- Explicit real and imaginary parts of a quotient of complex numbers with nonzero denominator
`γ² + δ² ≠ 0` (algebraic helper used in Section 3.1 and Appendix Section 6.2). -/
theorem complexRatio_eq (α β γ δ : ℝ) (hγδ : γ ^ 2 + δ ^ 2 ≠ 0) :
    ((α : ℂ) + (β : ℂ) * I) / ((γ : ℂ) + (δ : ℂ) * I) =
      (((α * γ + β * δ) / (γ ^ 2 + δ ^ 2) : ℝ) : ℂ) +
        (((-α * δ + β * γ) / (γ ^ 2 + δ ^ 2) : ℝ) : ℂ) * I := by
  have hden : (γ : ℂ) + (δ : ℂ) * I ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, zero_re, add_im, mul_im, zero_add, zero_im] at hre him
    exact hγδ (by rw [hre, him]; norm_num)
  rw [div_eq_iff hden]
  apply Complex.ext
  · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    field_simp [hγδ]
    ring
  · simp only [add_im, ofReal_im, mul_im, I_im, mul_one, ofReal_re, I_re, mul_zero, add_zero,
      zero_add, add_re, mul_re, sub_self]
    field_simp [hγδ]
    ring

/-- First explicit formula for a square root of `ξ + i η` (`η ≠ 0`):
`√((√(ξ² + η²) + ξ) / 2) + i · η / (√2 · √(√(ξ² + η²) + ξ))`. -/
noncomputable def complexSqrtForm1 (ξ η : ℝ) : ℂ :=
  ((Real.sqrt (Real.sqrt (ξ ^ 2 + η ^ 2) + ξ) / Real.sqrt 2 : ℝ) : ℂ) +
    ((η / (Real.sqrt 2 * Real.sqrt (Real.sqrt (ξ ^ 2 + η ^ 2) + ξ)) : ℝ) : ℂ) * I

/-- Definitional unfolding of `complexSqrtForm1`. -/
theorem complexSqrtForm1_def (ξ η : ℝ) :
    complexSqrtForm1 ξ η =
      ((Real.sqrt (Real.sqrt (ξ ^ 2 + η ^ 2) + ξ) / Real.sqrt 2 : ℝ) : ℂ) +
        ((η / (Real.sqrt 2 * Real.sqrt (Real.sqrt (ξ ^ 2 + η ^ 2) + ξ)) : ℝ) : ℂ) * I := by rfl

@[simp]
theorem complexSqrtForm1_re (ξ η : ℝ) :
    (complexSqrtForm1 ξ η).re = Real.sqrt (Real.sqrt (ξ ^ 2 + η ^ 2) + ξ) / Real.sqrt 2 := by
  simp only [complexSqrtForm1_def, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
    mul_one, sub_self, add_zero]

@[simp]
theorem complexSqrtForm1_im (ξ η : ℝ) :
    (complexSqrtForm1 ξ η).im =
      η / (Real.sqrt 2 * Real.sqrt (Real.sqrt (ξ ^ 2 + η ^ 2) + ξ)) := by
  simp only [complexSqrtForm1_def, add_im, ofReal_im, mul_im, I_im, mul_one, ofReal_re, I_re,
    mul_zero, add_zero, zero_add]

/-- Second explicit formula for a square root of `ξ + i η` (`η ≠ 0`):
`η / (√2 · √(√(ξ² + η²) - ξ)) + i · √((√(ξ² + η²) - ξ) / 2)`. -/
noncomputable def complexSqrtForm2 (ξ η : ℝ) : ℂ :=
  ((η / (Real.sqrt 2 * Real.sqrt (Real.sqrt (ξ ^ 2 + η ^ 2) - ξ)) : ℝ) : ℂ) +
    ((Real.sqrt (Real.sqrt (ξ ^ 2 + η ^ 2) - ξ) / Real.sqrt 2 : ℝ) : ℂ) * I

/-- Definitional unfolding of `complexSqrtForm2`. -/
theorem complexSqrtForm2_def (ξ η : ℝ) :
    complexSqrtForm2 ξ η =
      ((η / (Real.sqrt 2 * Real.sqrt (Real.sqrt (ξ ^ 2 + η ^ 2) - ξ)) : ℝ) : ℂ) +
        ((Real.sqrt (Real.sqrt (ξ ^ 2 + η ^ 2) - ξ) / Real.sqrt 2 : ℝ) : ℂ) * I := by rfl

@[simp]
theorem complexSqrtForm2_re (ξ η : ℝ) :
    (complexSqrtForm2 ξ η).re =
      η / (Real.sqrt 2 * Real.sqrt (Real.sqrt (ξ ^ 2 + η ^ 2) - ξ)) := by
  simp only [complexSqrtForm2_def, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
    mul_one, sub_self, add_zero]

@[simp]
theorem complexSqrtForm2_im (ξ η : ℝ) :
    (complexSqrtForm2 ξ η).im = Real.sqrt (Real.sqrt (ξ ^ 2 + η ^ 2) - ξ) / Real.sqrt 2 := by
  simp only [complexSqrtForm2_def, add_im, ofReal_im, mul_im, I_im, mul_one, ofReal_re, I_re,
    mul_zero, add_zero, zero_add]

private lemma sqrt_sq_add_sq_gt_abs (ξ : ℝ) {η : ℝ} (hη : η ≠ 0) :
    |ξ| < Real.sqrt (ξ ^ 2 + η ^ 2) := by
  have h1 : |ξ| ^ 2 < ξ ^ 2 + η ^ 2 := by
    rw [sq_abs]
    nlinarith [sq_pos_of_ne_zero hη]
  have h2 : Real.sqrt (|ξ| ^ 2) < Real.sqrt (ξ ^ 2 + η ^ 2) :=
    Real.sqrt_lt_sqrt (sq_nonneg _) h1
  rwa [Real.sqrt_sq (abs_nonneg ξ)] at h2

private lemma sqrt_add_pos (ξ : ℝ) {η : ℝ} (hη : η ≠ 0) :
    0 < Real.sqrt (ξ ^ 2 + η ^ 2) + ξ := by
  have h := sqrt_sq_add_sq_gt_abs ξ hη
  linarith [neg_abs_le ξ]

private lemma sqrt_sub_pos (ξ : ℝ) {η : ℝ} (hη : η ≠ 0) :
    0 < Real.sqrt (ξ ^ 2 + η ^ 2) - ξ := by
  have h := sqrt_sq_add_sq_gt_abs ξ hη
  linarith [le_abs_self ξ]

private lemma sqrt_mul_sqrt_diff (ξ : ℝ) {η : ℝ} (hη : η ≠ 0) :
    Real.sqrt (Real.sqrt (ξ ^ 2 + η ^ 2) + ξ) *
      Real.sqrt (Real.sqrt (ξ ^ 2 + η ^ 2) - ξ) = |η| := by
  have hp := sqrt_add_pos ξ hη
  have hm := sqrt_sub_pos ξ hη
  rw [← Real.sqrt_mul hp.le]
  have hdiff : (Real.sqrt (ξ ^ 2 + η ^ 2) + ξ) * (Real.sqrt (ξ ^ 2 + η ^ 2) - ξ) = η ^ 2 := by
    have hsq : Real.sqrt (ξ ^ 2 + η ^ 2) ^ 2 = ξ ^ 2 + η ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith
  rw [hdiff, Real.sqrt_sq_eq_abs]

/-- For real numbers `ξ` and `η ≠ 0`, `complexSqrtForm1 ξ η` squares to `ξ + i η`. -/
theorem sq_complexSqrtForm1 (ξ : ℝ) {η : ℝ} (hη : η ≠ 0) :
    complexSqrtForm1 ξ η ^ 2 = (ξ : ℂ) + (η : ℂ) * I := by
  have hp : 0 < Real.sqrt (ξ ^ 2 + η ^ 2) + ξ := sqrt_add_pos ξ hη
  have hsp : Real.sqrt (Real.sqrt (ξ ^ 2 + η ^ 2) + ξ) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hsqp : Real.sqrt (Real.sqrt (ξ ^ 2 + η ^ 2) + ξ) ^ 2 =
      Real.sqrt (ξ ^ 2 + η ^ 2) + ξ := Real.sq_sqrt hp.le
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqr : Real.sqrt (ξ ^ 2 + η ^ 2) ^ 2 = ξ ^ 2 + η ^ 2 := Real.sq_sqrt (by positivity)
  apply Complex.ext
  · simp only [sq, mul_re, complexSqrtForm1_re, complexSqrtForm1_im, add_re, ofReal_re, I_re,
      mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
    field_simp [hs2, hsp]
    rw [hsqp, hsq2]
    nlinarith
  · simp only [sq, mul_im, complexSqrtForm1_re, complexSqrtForm1_im, add_im, ofReal_im, I_im,
      mul_one, ofReal_re, I_re, mul_zero, add_zero, zero_add]
    field_simp [hs2, hsp]
    rw [hsq2]
    ring

/-- For real numbers `ξ` and `η ≠ 0`, `complexSqrtForm2 ξ η` squares to `ξ + i η`. -/
theorem sq_complexSqrtForm2 (ξ : ℝ) {η : ℝ} (hη : η ≠ 0) :
    complexSqrtForm2 ξ η ^ 2 = (ξ : ℂ) + (η : ℂ) * I := by
  have hm : 0 < Real.sqrt (ξ ^ 2 + η ^ 2) - ξ := sqrt_sub_pos ξ hη
  have hsm : Real.sqrt (Real.sqrt (ξ ^ 2 + η ^ 2) - ξ) ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hsqm : Real.sqrt (Real.sqrt (ξ ^ 2 + η ^ 2) - ξ) ^ 2 =
      Real.sqrt (ξ ^ 2 + η ^ 2) - ξ := Real.sq_sqrt hm.le
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqr : Real.sqrt (ξ ^ 2 + η ^ 2) ^ 2 = ξ ^ 2 + η ^ 2 := Real.sq_sqrt (by positivity)
  apply Complex.ext
  · simp only [sq, mul_re, complexSqrtForm2_re, complexSqrtForm2_im, add_re, ofReal_re, I_re,
      mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
    field_simp [hs2, hsm]
    rw [hsqm, hsq2]
    nlinarith
  · simp only [sq, mul_im, complexSqrtForm2_re, complexSqrtForm2_im, add_im, ofReal_im, I_im,
      mul_one, ofReal_re, I_re, mul_zero, add_zero, zero_add]
    field_simp [hs2, hsm]
    rw [hsq2]
    ring

/-- When `η > 0`, `complexSqrtForm1 ξ η` and `complexSqrtForm2 ξ η` select the exact same root. -/
theorem complexSqrtForm1_eq_complexSqrtForm2_of_pos (ξ : ℝ) {η : ℝ} (hη : 0 < η) :
    complexSqrtForm1 ξ η = complexSqrtForm2 ξ η := by
  have hp := Real.sqrt_pos.mpr (sqrt_add_pos ξ hη.ne')
  have hm := Real.sqrt_pos.mpr (sqrt_sub_pos ξ hη.ne')
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hmul : Real.sqrt (Real.sqrt (ξ ^ 2 + η ^ 2) + ξ) *
      Real.sqrt (Real.sqrt (ξ ^ 2 + η ^ 2) - ξ) = η := by
    rw [sqrt_mul_sqrt_diff ξ hη.ne', abs_of_pos hη]
  apply Complex.ext
  · simp only [complexSqrtForm1_re, complexSqrtForm2_re]
    field_simp [hs2, hm.ne']
    linarith
  · simp only [complexSqrtForm1_im, complexSqrtForm2_im]
    field_simp [hs2, hp.ne']
    linarith

/-- When `η < 0`, `complexSqrtForm1 ξ η` and `complexSqrtForm2 ξ η` are opposite square roots. -/
theorem complexSqrtForm1_eq_neg_complexSqrtForm2_of_neg (ξ : ℝ) {η : ℝ} (hη : η < 0) :
    complexSqrtForm1 ξ η = -complexSqrtForm2 ξ η := by
  have hp := Real.sqrt_pos.mpr (sqrt_add_pos ξ hη.ne)
  have hm := Real.sqrt_pos.mpr (sqrt_sub_pos ξ hη.ne)
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hmul : Real.sqrt (Real.sqrt (ξ ^ 2 + η ^ 2) + ξ) *
      Real.sqrt (Real.sqrt (ξ ^ 2 + η ^ 2) - ξ) = -η := by
    rw [sqrt_mul_sqrt_diff ξ hη.ne, abs_of_neg hη]
  apply Complex.ext
  · simp only [complexSqrtForm1_re, neg_re, complexSqrtForm2_re]
    field_simp [hs2, hm.ne']
    linarith
  · simp only [complexSqrtForm1_im, neg_im, complexSqrtForm2_im]
    field_simp [hs2, hp.ne']
    linarith

/-- For every `ξ ∈ ℝ` and `η ≠ 0`, `complexSqrtForm1 ξ η` and `complexSqrtForm2 ξ η` agree up to
sign, so they determine the same `±` pair of complex square roots of `ξ + i η`. -/
theorem complexSqrtForm1_eq_or_neg_complexSqrtForm2 (ξ : ℝ) {η : ℝ} (hη : η ≠ 0) :
    complexSqrtForm1 ξ η = complexSqrtForm2 ξ η ∨
      complexSqrtForm1 ξ η = -complexSqrtForm2 ξ η := by
  rcases lt_or_gt_of_ne hη with h | h
  · exact Or.inr (complexSqrtForm1_eq_neg_complexSqrtForm2_of_neg ξ h)
  · exact Or.inl (complexSqrtForm1_eq_complexSqrtForm2_of_pos ξ h)

/-- Complete characterization of all complex square roots of `ξ + i η` (`η ≠ 0`) via
`complexSqrtForm1`. -/
theorem sq_eq_iff_complexSqrtForm1 (ξ : ℝ) {η : ℝ} (hη : η ≠ 0) (w : ℂ) :
    w ^ 2 = (ξ : ℂ) + (η : ℂ) * I ↔
      w = complexSqrtForm1 ξ η ∨ w = -complexSqrtForm1 ξ η := by
  rw [← sq_complexSqrtForm1 ξ hη, sq_eq_sq_iff_eq_or_eq_neg]

/-- Complete characterization of all complex square roots of `ξ + i η` (`η ≠ 0`) via
`complexSqrtForm2`. -/
theorem sq_eq_iff_complexSqrtForm2 (ξ : ℝ) {η : ℝ} (hη : η ≠ 0) (w : ℂ) :
    w ^ 2 = (ξ : ℂ) + (η : ℂ) * I ↔
      w = complexSqrtForm2 ξ η ∨ w = -complexSqrtForm2 ξ η := by
  rw [← sq_complexSqrtForm2 ξ hη, sq_eq_sq_iff_eq_or_eq_neg]

end Papers.arxiv_2402_09842
