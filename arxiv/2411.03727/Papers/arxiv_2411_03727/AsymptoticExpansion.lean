module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prabal S. Negi, "Asymptotic
   Center--Manifold for the Navier--Stokes", arXiv:2411.03727 (v1),
   https://arxiv.org/abs/2411.03727v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Finset.Order
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2411_03727.Defs
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Asymptotic Center-Manifold Expansion and Amplitude Equations

This module formalizes Section 3.2 (`Asymptotic Approximation`, Eqs. (22)--(31)) and the
mode-count structure of Appendix Table 1 of Prabal S. Negi,
*Asymptotic Center--Manifold for the Navier--Stokes*, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_03727.imagAxisNonSingular`: non-singularity of the restricted resolvent at
  all non-negative integer combinations $\sum_i \alpha_i \lambda_i$ of purely imaginary critical
  eigenvalues when all poles of the restricted resolvent have strictly negative real part.
- `Papers.arxiv_2411_03727.secondOrderForcing`: the inhomogeneous second-order forcing vector
  $\mathbb{f}_{i,j}$ for $i \le j$ (Eq. (25)).
- `Papers.arxiv_2411_03727.MvPolyVec`, `quadraticGraphAnsatz`, `quadraticGraphLhs`,
  `quadraticGraphRhs`, `secondOrderGraphEq_iff`: multivariate polynomial representation of
  vector-valued asymptotic expansions in `MvPolynomial (Fin m) ℂ` and equivalence of the
  quadratic graph balance equation with the linear restricted-resolvent system (Eqs. (22)--(26)).
- `Papers.arxiv_2411_03727.amplitudePoly`, `amplitudeSecondOrderF2`, `amplitudeThirdOrderF3`,
  `amplitudeEq_second_third_order_decomp`: exact polynomial evaluation and homogeneous degree-2
  and degree-3 decomposition of the center-manifold amplitude equations (Eqs. (29)--(31)).
- `Papers.arxiv_2411_03727.hopfThreeMode_monomial_count`: combinatorial count `3 + 6 + 10 = 19`
  of linear, quadratic, and cubic monomials in the three-mode Hopf normal form (`m = 3`).

## Source correspondence

- Section 3.2 (`Asymptotic Approximation`, Eqs. (22)--(27)): `secondOrderForcing`,
  `quadraticGraphAnsatz`, `quadraticGraphLhs`, `quadraticGraphRhs`, `secondOrderGraphEq_iff`,
  `imagAxisNonSingular`.
- Section 3.2 (`Asymptotic Approximation`, Eqs. (29)--(31)): `amplitudePoly`,
  `amplitudeSecondOrderF2`, `amplitudeThirdOrderF3`, `amplitudeEq_second_third_order_decomp`.
- Section 4.2 & Appendix Table 1: `hopfThreeMode_monomial_count`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_03727

open scoped BigOperators

/-! ### Non-Singularity of the Restricted Resolvent along the Imaginary Axis -/

/-- Any non-negative integer linear combination of purely imaginary critical eigenvalues has
zero real part. -/
theorem imagAxisCombination_re_eq_zero {m : ℕ} (lamCrit : Fin m → ℂ)
    (hcrit : ∀ i : Fin m, (lamCrit i).re = 0) (α : Fin m → ℕ) :
    (∑ i : Fin m, (α i : ℂ) * lamCrit i).re = 0 := by
  rw [Complex.re_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hre : ((α i : ℂ) * lamCrit i).re = (α i : ℝ) * (lamCrit i).re := by
    simp [Complex.mul_re]
  rw [hre, hcrit i, mul_zero]

/-- If every pole of the restricted resolvent lies strictly in the open left half-plane
($\mathrm{Re}(\lambda) < 0$) and every critical eigenvalue lies on the imaginary axis
($\mathrm{Re}(\lambda_i) = 0$), then no combination $\omega = \sum_i \alpha_i \lambda_i$
($\alpha_i \in \mathbb{N}$) can be a pole of the restricted resolvent. -/
theorem imagAxisNonSingular {m : ℕ} (poles : Set ℂ) (lamCrit : Fin m → ℂ)
    (hpoles : ∀ lam ∈ poles, lam.re < 0)
    (hcrit : ∀ i : Fin m, (lamCrit i).re = 0) (α : Fin m → ℕ) :
    (∑ i : Fin m, (α i : ℂ) * lamCrit i).re = 0 ∧
      ∑ i : Fin m, (α i : ℂ) * lamCrit i ∉ poles := by
  have hre := imagAxisCombination_re_eq_zero lamCrit hcrit α
  refine ⟨hre, fun hmem ↦ ?_⟩
  have hlt := hpoles _ hmem
  linarith

/-- Second-order frequency $\omega_{i,j} = \lambda_i + \lambda_j$ avoids all poles of the
restricted resolvent (Eq. (26)). -/
theorem imagAxisNonSingular_pair {m : ℕ} (poles : Set ℂ) (lamCrit : Fin m → ℂ)
    (hpoles : ∀ lam ∈ poles, lam.re < 0)
    (hcrit : ∀ i : Fin m, (lamCrit i).re = 0) (i j : Fin m) :
    lamCrit i + lamCrit j ∉ poles := by
  intro hmem
  have hlt := hpoles _ hmem
  have hre : (lamCrit i + lamCrit j).re = 0 := by
    simp [Complex.add_re, hcrit i, hcrit j]
  linarith

/-- Third-order frequency $\omega_{i,j,k} = \lambda_i + \lambda_j + \lambda_k$ avoids all poles
of the restricted resolvent (Eq. (27)). -/
theorem imagAxisNonSingular_triple {m : ℕ} (poles : Set ℂ) (lamCrit : Fin m → ℂ)
    (hpoles : ∀ lam ∈ poles, lam.re < 0)
    (hcrit : ∀ i : Fin m, (lamCrit i).re = 0) (i j k : Fin m) :
    lamCrit i + lamCrit j + lamCrit k ∉ poles := by
  intro hmem
  have hlt := hpoles _ hmem
  have hre : (lamCrit i + lamCrit j + lamCrit k).re = 0 := by
    simp [Complex.add_re, hcrit i, hcrit j, hcrit k]
  linarith

/-! ### Second-Order Forcing Term (Eq. (25)) -/

/-- Second-order inhomogeneous forcing vector $\mathbb{f}_{i,j}$ for $i \le j$ in Eq. (25):
$$-\mathsf{Q}\lceil (\mathrm{Re}_c^{-1}\nabla^2 \boldsymbol{v}_j)\delta_{i,0}\rceil
  + \mathsf{Q}\lceil (\boldsymbol{v}_i\cdot\nabla\boldsymbol{v}_j)\delta_{i,j}\rceil
  - \mathsf{Q}\lceil \boldsymbol{v}_i\cdot\nabla\boldsymbol{v}_j
    + \boldsymbol{v}_j\cdot\nabla\boldsymbol{v}_i\rceil.$$ -/
def secondOrderForcing {U P : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup P] [Module ℂ P] {m : ℕ}
    (Q : (U × P) →ₗ[ℂ] (U × P)) (adv : U →ₗ[ℂ] U →ₗ[ℂ] U) (visc : U →ₗ[ℂ] U)
    (v : Fin m → U) (i j : Fin m) : U × P :=
  -Q (ceilVel ((if i.1 = 0 then (1 : ℂ) else 0) • visc (v j))) +
    Q (ceilVel ((if i = j then (1 : ℂ) else 0) • adv (v i) (v j))) -
    Q (ceilVel (adv (v i) (v j) + adv (v j) (v i)))

/-- Definitional unfolding of `secondOrderForcing`. -/
lemma secondOrderForcing_def {U P : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup P] [Module ℂ P] {m : ℕ}
    (Q : (U × P) →ₗ[ℂ] (U × P)) (adv : U →ₗ[ℂ] U →ₗ[ℂ] U) (visc : U →ₗ[ℂ] U)
    (v : Fin m → U) (i j : Fin m) :
    secondOrderForcing Q adv visc v i j =
      -Q (ceilVel ((if i.1 = 0 then (1 : ℂ) else 0) • visc (v j))) +
        Q (ceilVel ((if i = j then (1 : ℂ) else 0) • adv (v i) (v j))) -
        Q (ceilVel (adv (v i) (v j) + adv (v j) (v i))) := rfl

/-- Diagonal simplification ($i = j$) of the second-order forcing vector `secondOrderForcing`. -/
lemma secondOrderForcing_diag {U P : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup P] [Module ℂ P] {m : ℕ}
    (Q : (U × P) →ₗ[ℂ] (U × P)) (adv : U →ₗ[ℂ] U →ₗ[ℂ] U) (visc : U →ₗ[ℂ] U)
    (v : Fin m → U) (i : Fin m) :
    secondOrderForcing Q adv visc v i i =
      -Q (ceilVel ((if i.1 = 0 then (1 : ℂ) else 0) • visc (v i))) -
        Q (ceilVel (adv (v i) (v i))) := by
  simp only [secondOrderForcing_def, ↓reduceIte, one_smul, map_add]
  abel

/-- Off-diagonal simplification ($i \ne j$) of the second-order forcing vector
`secondOrderForcing`. -/
lemma secondOrderForcing_offDiag {U P : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup P] [Module ℂ P] {m : ℕ}
    (Q : (U × P) →ₗ[ℂ] (U × P)) (adv : U →ₗ[ℂ] U →ₗ[ℂ] U) (visc : U →ₗ[ℂ] U)
    (v : Fin m → U) {i j : Fin m} (hij : i ≠ j) :
    secondOrderForcing Q adv visc v i j =
      -Q (ceilVel ((if i.1 = 0 then (1 : ℂ) else 0) • visc (v j))) -
        Q (ceilVel (adv (v i) (v j) + adv (v j) (v i))) := by
  simp [secondOrderForcing_def, hij, map_zero]

/-! ### Multivariate Polynomial Calculus on Complex Modules -/

/-- Multivariate polynomials in `m` critical coordinates `x₀, …, x_{m-1}` with coefficients in a
complex vector space `M`. -/
abbrev MvPolyVec (m : ℕ) (M : Type*) [AddCommMonoid M] := (Fin m →₀ ℕ) →₀ M

/-- Tensor-product embedding of a scalar polynomial `p : MvPolynomial (Fin m) ℂ` and a vector
`v : M` into `MvPolyVec m M`. -/
noncomputable def polyVec {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (p : MvPolynomial (Fin m) ℂ) (v : M) : MvPolyVec m M :=
  p.coeff.sum fun α c ↦ Finsupp.single α (c • v)

/-- Definitional unfolding of `polyVec`. -/
lemma polyVec_def {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (p : MvPolynomial (Fin m) ℂ) (v : M) :
    polyVec p v = p.coeff.sum fun α c ↦ Finsupp.single α (c • v) := rfl

/-- Monomial coefficient of `polyVec p v` at exponent `α`. -/
@[simp]
lemma polyVec_apply {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (p : MvPolynomial (Fin m) ℂ) (v : M) (α : Fin m →₀ ℕ) :
    polyVec p v α = p.coeff α • v := by
  simp only [polyVec_def, Finsupp.sum_apply, Finsupp.single_apply]
  rw [Finsupp.sum_eq_single α]
  · simp
  · intro β _ hβα
    simp [hβα]
  · intro hα
    simp

/-- `polyVec 0 v = 0`. -/
@[simp]
lemma polyVec_zero_left {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] (v : M) :
    polyVec (0 : MvPolynomial (Fin m) ℂ) v = 0 := by
  ext α; simp

/-- `polyVec p 0 = 0`. -/
@[simp]
lemma polyVec_zero_right {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (p : MvPolynomial (Fin m) ℂ) :
    polyVec p (0 : M) = 0 := by
  ext α; simp

/-- Left additivity of `polyVec`. -/
lemma polyVec_add_left {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (p q : MvPolynomial (Fin m) ℂ) (v : M) :
    polyVec (p + q) v = polyVec p v + polyVec q v := by
  ext α; simp [add_smul]

/-- Left subtraction compatibility of `polyVec`. -/
lemma polyVec_sub_left {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (p q : MvPolynomial (Fin m) ℂ) (v : M) :
    polyVec (p - q) v = polyVec p v - polyVec q v := by
  ext α; simp [sub_smul]

/-- Left negation compatibility of `polyVec`. -/
lemma polyVec_neg_left {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (p : MvPolynomial (Fin m) ℂ) (v : M) :
    polyVec (-p) v = -polyVec p v := by
  ext α; simp

/-- Right additivity of `polyVec`. -/
lemma polyVec_add_right {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (p : MvPolynomial (Fin m) ℂ) (v₁ v₂ : M) :
    polyVec p (v₁ + v₂) = polyVec p v₁ + polyVec p v₂ := by
  ext α; simp [smul_add]

/-- Moving a constant polynomial factor into scalar multiplication on the vector side. -/
lemma polyVec_C_mul {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (c : ℂ) (p : MvPolynomial (Fin m) ℂ) (v : M) :
    polyVec (MvPolynomial.C c * p) v = polyVec p (c • v) := by
  ext α
  simp only [polyVec_apply, MvPolynomial.coeff_C_mul]
  rw [mul_smul, smul_comm]

private lemma sum_polyVec_left {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial (Fin m) ℂ) (v : M) :
    (∑ i ∈ s, polyVec (p i) v) = polyVec (∑ i ∈ s, p i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, polyVec_add_left, ih]

/-- Coefficientwise application of a `ℂ`-linear operator `T : M₁ →ₗ[ℂ] M₂` to `MvPolyVec m M₁`. -/
noncomputable def polyMap {m : ℕ} {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] (T : M₁ →ₗ[ℂ] M₂) :
    MvPolyVec m M₁ →ₗ[ℂ] MvPolyVec m M₂ :=
  Finsupp.mapRange.linearMap T

/-- Monomial coefficient of `polyMap T P` at exponent `α`. -/
@[simp]
lemma polyMap_apply {m : ℕ} {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] (T : M₁ →ₗ[ℂ] M₂) (P : MvPolyVec m M₁) (α : Fin m →₀ ℕ) :
    polyMap T P α = T (P α) := rfl

/-- Action of `polyMap T` on an elementary tensor `polyVec p v`. -/
@[simp]
lemma polyMap_polyVec {m : ℕ} {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] (T : M₁ →ₗ[ℂ] M₂)
    (p : MvPolynomial (Fin m) ℂ) (v : M₁) :
    polyMap T (polyVec p v) = polyVec p (T v) := by
  ext α; simp

/-- Partial derivative $\partial / \partial x_i$ on `MvPolyVec m M`. -/
noncomputable def polyPDeriv {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (i : Fin m) : MvPolyVec m M →ₗ[ℂ] MvPolyVec m M where
  toFun P := Finsupp.onFinset (P.support.image fun α ↦ α - Finsupp.single i 1)
    (fun β ↦ ((β i + 1 : ℕ) : ℂ) • P (β + Finsupp.single i 1))
    (fun β hβ ↦ by
      simp only [Finset.mem_image, Finsupp.mem_support_iff]
      refine ⟨β + Finsupp.single i 1, ?_, ?_⟩
      · intro hzero
        exact hβ (by simp [hzero])
      · ext j
        by_cases hji : j = i
        · subst hji; simp
        · simp)
  map_add' P Q := by
    ext β
    simp [Finsupp.onFinset_apply, smul_add]
  map_smul' c P := by
    ext β
    simp only [Finsupp.onFinset_apply, Finsupp.smul_apply, RingHom.id_apply]
    rw [smul_comm]

/-- Monomial coefficient of `polyPDeriv i P` at exponent `β`. -/
@[simp]
lemma polyPDeriv_apply {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (i : Fin m) (P : MvPolyVec m M) (β : Fin m →₀ ℕ) :
    polyPDeriv i P β = ((β i + 1 : ℕ) : ℂ) • P (β + Finsupp.single i 1) :=
  rfl

/-- Action of `polyPDeriv i` on an elementary tensor `polyVec p v`. -/
@[simp]
lemma polyPDeriv_polyVec {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (i : Fin m) (p : MvPolynomial (Fin m) ℂ) (v : M) :
    polyPDeriv i (polyVec p v) = polyVec (MvPolynomial.pderiv i p) v := by
  ext β
  simp only [polyPDeriv_apply, polyVec_apply, MvPolynomial.coeff_pderiv, smul_smul]
  rw [mul_comm]
  norm_cast

/-- Multiplication of a vector-valued polynomial `P : MvPolyVec m M` by a scalar polynomial
`q : MvPolynomial (Fin m) ℂ`. -/
noncomputable def polyMulScalar {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (q : MvPolynomial (Fin m) ℂ) : MvPolyVec m M →ₗ[ℂ] MvPolyVec m M where
  toFun P := Finsupp.onFinset
    ((q.support ×ˢ P.support).image fun ab ↦ ab.1 + ab.2)
    (fun γ ↦ ∑ ab ∈ Finset.antidiagonal γ, q.coeff ab.1 • P ab.2)
    (fun γ hγ ↦ by
      by_contra hnot
      apply hγ
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      rw [Finset.mem_antidiagonal] at hab
      by_cases h1 : ab.1 ∈ q.support
      · by_cases h2 : ab.2 ∈ P.support
        · exfalso
          apply hnot
          exact Finset.mem_image.mpr ⟨ab, Finset.mem_product.mpr ⟨h1, h2⟩, hab⟩
        · rw [Finsupp.notMem_support_iff.mp h2, smul_zero]
      · have hq0 : q.coeff ab.1 = 0 := MvPolynomial.notMem_support_iff.mp h1
        rw [hq0, zero_smul])
  map_add' P Q := by
    ext γ
    simp only [Finsupp.onFinset_apply, Finsupp.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' r P := by
    ext γ
    simp only [Finsupp.onFinset_apply, Finsupp.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [smul_comm]

/-- Monomial coefficient of `polyMulScalar q P` at exponent `γ`. -/
@[simp]
lemma polyMulScalar_apply {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (q : MvPolynomial (Fin m) ℂ) (P : MvPolyVec m M) (γ : Fin m →₀ ℕ) :
    polyMulScalar q P γ = ∑ ab ∈ Finset.antidiagonal γ, q.coeff ab.1 • P ab.2 :=
  rfl

/-- Action of `polyMulScalar q` on an elementary tensor `polyVec p v`. -/
@[simp]
lemma polyMulScalar_polyVec {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (q p : MvPolynomial (Fin m) ℂ) (v : M) :
    polyMulScalar q (polyVec p v) = polyVec (q * p) v := by
  ext γ
  simp only [polyMulScalar_apply, polyVec_apply, MvPolynomial.coeff_mul, Finset.sum_smul,
    smul_smul]

/-! ### Quadratic Monomial Normal Form and Second-Order Graph Balance (Eqs. (22)--(26)) -/

private lemma quadratic_monomial_eq_iff {m : ℕ} {i j a b : Fin m} (hij : i ≤ j) (hab : a ≤ b) :
    (Finsupp.single i (1 : ℕ) + Finsupp.single j 1 =
      Finsupp.single a 1 + Finsupp.single b 1) ↔ i = a ∧ j = b := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hi := DFunLike.congr_fun h i
    have hj := DFunLike.congr_fun h j
    by_cases hij_eq : i = j
    · subst hij_eq
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hi
      by_cases hia : i = a
      · subst hia
        simp only [Finsupp.single_eq_same] at hi
        have hib : i = b := by
          by_contra hne
          simp [Finsupp.single_eq_of_ne hne] at hi
        exact ⟨rfl, hib⟩
      · exfalso
        have hib : i = b := by
          by_contra hne
          simp [Finsupp.single_eq_of_ne hia, Finsupp.single_eq_of_ne hne] at hi
        subst hib
        simp [Finsupp.single_eq_of_ne hia] at hi
    · have hij_lt : i < j := lt_of_le_of_ne hij hij_eq
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hij_eq, Finsupp.single_eq_of_ne (Ne.symm hij_eq),
        add_zero, zero_add] at hi hj
      have hi_mem : i = a ∨ i = b := by
        by_contra hnot
        push Not at hnot
        simp [Finsupp.single_eq_of_ne hnot.1, Finsupp.single_eq_of_ne hnot.2] at hi
      have hj_mem : j = a ∨ j = b := by
        by_contra hnot
        push Not at hnot
        simp [Finsupp.single_eq_of_ne hnot.1, Finsupp.single_eq_of_ne hnot.2] at hj
      rcases hi_mem with rfl | rfl <;> rcases hj_mem with hja | hjb
      · exact False.elim (ne_of_lt hij_lt hja.symm)
      · exact ⟨rfl, hjb⟩
      · subst hja
        exact False.elim (not_lt_of_ge hab hij_lt)
      · exact False.elim (ne_of_lt hij_lt hjb.symm)
  · rintro ⟨rfl, rfl⟩; rfl

private lemma coeff_X_mul_X {m : ℕ} (i j : Fin m) (α : Fin m →₀ ℕ) :
    (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin m) ℂ).coeff α =
      if Finsupp.single i 1 + Finsupp.single j 1 = α then 1 else 0 := by
  have h1 : (MvPolynomial.X i : MvPolynomial (Fin m) ℂ) =
      MvPolynomial.monomial (Finsupp.single i 1) 1 := by
    simpa using (MvPolynomial.X_pow_eq_monomial (R := ℂ) (n := i) (e := 1))
  have h2 : (MvPolynomial.X j : MvPolynomial (Fin m) ℂ) =
      MvPolynomial.monomial (Finsupp.single j 1) 1 := by
    simpa using (MvPolynomial.X_pow_eq_monomial (R := ℂ) (n := j) (e := 1))
  rw [h1, h2, MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]

private lemma upperTriangular_quad_coeff {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : Fin m → Fin m → M) {a b : Fin m} (hab : a ≤ b) :
    (∑ i : Fin m, ∑ j ∈ Finset.Ici i,
      polyVec (MvPolynomial.X i * MvPolynomial.X j) (f i j))
      (Finsupp.single a 1 + Finsupp.single b 1) = f a b := by
  simp only [Finsupp.finsetSum_apply, polyVec_apply, coeff_X_mul_X]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j hj hjb
      have hij : a ≤ j := Finset.mem_Ici.mp hj
      have hne : ¬(Finsupp.single a 1 + Finsupp.single j 1 =
          Finsupp.single a 1 + Finsupp.single b 1) := by
        rw [quadratic_monomial_eq_iff hij hab]
        exact fun h ↦ hjb h.2
      simp [hne]
    · intro hb_not
      exact False.elim (hb_not (Finset.mem_Ici.mpr hab))
  · intro i _ hia
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hij : i ≤ j := Finset.mem_Ici.mp hj
    have hne : ¬(Finsupp.single i 1 + Finsupp.single j 1 =
        Finsupp.single a 1 + Finsupp.single b 1) := by
      rw [quadratic_monomial_eq_iff hij hab]
      exact fun h ↦ hia h.1
    simp [hne]
  · intro ha_not
    exact False.elim (ha_not (Finset.mem_univ a))

private lemma euler_quadratic_identity {m : ℕ} (lam : Fin m → ℂ) (i j : Fin m) :
    ∑ r : Fin m, (MvPolynomial.C (lam r) * MvPolynomial.X r) *
      MvPolynomial.pderiv r (MvPolynomial.X i * MvPolynomial.X j) =
      MvPolynomial.C (lam i + lam j) * (MvPolynomial.X i * MvPolynomial.X j) := by
  simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, mul_add, Finset.sum_add_distrib]
  have h₁ : ∑ r : Fin m, (MvPolynomial.C (lam r) * MvPolynomial.X r) *
      (Pi.single (M := fun _ ↦ MvPolynomial (Fin m) ℂ) r 1 i * MvPolynomial.X j) =
      MvPolynomial.C (lam i) * (MvPolynomial.X i * MvPolynomial.X j) := by
    rw [Finset.sum_eq_single i]
    · simp [mul_assoc]
    · intro r _ hri
      simp [Ne.symm hri]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have h₂ : ∑ r : Fin m, (MvPolynomial.C (lam r) * MvPolynomial.X r) *
      (MvPolynomial.X i * Pi.single (M := fun _ ↦ MvPolynomial (Fin m) ℂ) r 1 j) =
      MvPolynomial.C (lam j) * (MvPolynomial.X i * MvPolynomial.X j) := by
    rw [Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same, mul_one]
      ring
    · intro r _ hrj
      simp [Ne.symm hrj]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  rw [h₁, h₂, map_add]
  ring

/-- Quadratic asymptotic graph ansatz $\mathfrak{h}_2(\mathsf{x}) =
\sum_{i=0}^{m-1} \sum_{j=i}^{m-1} x_i x_j \mathbb{y}_{i,j}$ (Eq. (23)). -/
noncomputable def quadraticGraphAnsatz {U P : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup P] [Module ℂ P] {m : ℕ} (y : Fin m → Fin m → U × P) :
    MvPolyVec m (U × P) :=
  ∑ i : Fin m, ∑ j ∈ Finset.Ici i,
    polyVec (MvPolynomial.X i * MvPolynomial.X j) (y i j)

/-- Left-hand side $(\partial(\mathsf{B}\mathfrak{h}_2)/\partial \mathsf{x})
(\widehat{\mathsf{\Lambda}}\mathsf{x}) - \mathcal{L}(\mathfrak{h}_2)$ of the quadratic graph
balance equation (Eq. (22) at second order). -/
noncomputable def quadraticGraphLhs {U P : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup P] [Module ℂ P] {m : ℕ}
    (L : (U × P) →ₗ[ℂ] (U × P)) (lam : Fin m → ℂ)
    (y : Fin m → Fin m → U × P) : MvPolyVec m (U × P) :=
  (∑ r : Fin m,
      polyMulScalar (MvPolynomial.C (lam r) * MvPolynomial.X r)
        (polyPDeriv r (polyMap massOpB (quadraticGraphAnsatz y)))) -
    polyMap L (quadraticGraphAnsatz y)

/-- Quadratic nonlinear velocity term $\mathcal{N}_2(\mathsf{x}, 0)$ represented as a
`U`-valued multivariate polynomial in `MvPolyVec m U`. -/
noncomputable def nonlinearOpNZeroPoly {U : Type*} [AddCommGroup U] [Module ℂ U] {m : ℕ}
    (adv : U →ₗ[ℂ] U →ₗ[ℂ] U) (visc : U →ₗ[ℂ] U) (v : Fin m → U) :
    MvPolyVec m U :=
  -(∑ i : Fin m, ∑ j : Fin m,
      polyVec (MvPolynomial.X i * MvPolynomial.X j) (adv (v i) (v j))) -
    (if h : 0 < m then
      ∑ j : Fin m,
        polyVec (MvPolynomial.X ⟨0, h⟩ * MvPolynomial.X j) (visc (v j))
    else 0)

/-- Right-hand side $\mathsf{Q}\lceil \mathcal{N}_2(\mathsf{x}, 0) \rceil$ of the quadratic
graph balance equation. -/
noncomputable def quadraticGraphRhs {U P : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup P] [Module ℂ P] {m : ℕ}
    (Q : (U × P) →ₗ[ℂ] (U × P)) (adv : U →ₗ[ℂ] U →ₗ[ℂ] U) (visc : U →ₗ[ℂ] U)
    (v : Fin m → U) : MvPolyVec m (U × P) :=
  polyMap (Q.comp ceilVel) (nonlinearOpNZeroPoly adv visc v)

/-- Expansion of the quadratic graph left-hand side into upper-triangular monomials
$x_i x_j [(\lambda_i + \lambda_j)\mathsf{B} - \mathcal{L}]\mathbb{y}_{i,j}$. -/
theorem quadraticGraphLhs_eq_sum {U P : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup P] [Module ℂ P] {m : ℕ}
    (L : (U × P) →ₗ[ℂ] (U × P)) (lam : Fin m → ℂ)
    (y : Fin m → Fin m → U × P) :
    quadraticGraphLhs L lam y =
      ∑ i : Fin m, ∑ j ∈ Finset.Ici i,
        polyVec (MvPolynomial.X i * MvPolynomial.X j)
          (((lam i + lam j) • (massOpB : (U × P) →ₗ[ℂ] (U × P)) - L) (y i j)) := by
  unfold quadraticGraphLhs quadraticGraphAnsatz
  simp only [map_sum, polyMap_polyVec, polyPDeriv_polyVec, polyMulScalar_polyVec]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.Ici _)]
  simp only [sum_polyVec_left, euler_quadratic_identity, polyVec_C_mul]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finsupp.ext fun α ↦ ?_
  simp only [Finsupp.sub_apply, polyVec_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_sub]

/-- Coefficient extraction on the quadratic graph left-hand side at monomial $x_a x_b$
($a \le b$). -/
theorem quadraticGraphLhs_coeff {U P : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup P] [Module ℂ P] {m : ℕ}
    (L : (U × P) →ₗ[ℂ] (U × P)) (lam : Fin m → ℂ)
    (y : Fin m → Fin m → U × P) {a b : Fin m} (hab : a ≤ b) :
    quadraticGraphLhs L lam y (Finsupp.single a 1 + Finsupp.single b 1) =
      ((lam a + lam b) • (massOpB : (U × P) →ₗ[ℂ] (U × P)) - L) (y a b) := by
  rw [quadraticGraphLhs_eq_sum, upperTriangular_quad_coeff _ hab]

/-- Coefficient extraction on the quadratic graph right-hand side $\mathsf{Q}\lceil
\mathcal{N}_2(\mathsf{x}, 0)\rceil$ at monomial $x_a x_b$ ($a \le b$), yielding Eq. (25). -/
theorem quadraticGraphRhs_coeff {U P : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup P] [Module ℂ P] {m : ℕ}
    (Q : (U × P) →ₗ[ℂ] (U × P)) (adv : U →ₗ[ℂ] U →ₗ[ℂ] U) (visc : U →ₗ[ℂ] U)
    (v : Fin m → U) {a b : Fin m} (hab : a ≤ b) :
    quadraticGraphRhs Q adv visc v (Finsupp.single a 1 + Finsupp.single b 1) =
      secondOrderForcing Q adv visc v a b := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le a.1) a.isLt
  have hvisc :
      (∑ j : Fin m,
        polyVec (MvPolynomial.X ⟨0, hm⟩ * MvPolynomial.X j) (visc (v j)))
        (Finsupp.single a 1 + Finsupp.single b 1) =
      (if a.1 = 0 then (1 : ℂ) else 0) • visc (v b) := by
    simp only [Finsupp.finsetSum_apply, polyVec_apply, coeff_X_mul_X]
    by_cases ha0 : a.1 = 0
    · have ha_eq : a = ⟨0, hm⟩ := Fin.ext ha0
      subst ha_eq
      rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hjb
        have hne : ¬(Finsupp.single (⟨0, hm⟩ : Fin m) 1 + Finsupp.single j 1 =
            Finsupp.single (⟨0, hm⟩ : Fin m) 1 + Finsupp.single b 1) := by
          rw [quadratic_monomial_eq_iff (Nat.zero_le j.1) hab]
          exact fun h ↦ hjb h.2
        simp [hne]
      · intro hb; exact False.elim (hb (Finset.mem_univ b))
    · simp only [ha0, ↓reduceIte, zero_smul]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : ¬(Finsupp.single (⟨0, hm⟩ : Fin m) 1 + Finsupp.single j 1 =
          Finsupp.single a 1 + Finsupp.single b 1) := by
        rw [quadratic_monomial_eq_iff (Nat.zero_le j.1) hab]
        rintro ⟨h0a, _⟩
        exact ha0 (congr_arg Fin.val h0a).symm
      simp [hne]
  have hadv :
      (∑ i : Fin m, ∑ j : Fin m,
        polyVec (MvPolynomial.X i * MvPolynomial.X j) (adv (v i) (v j)))
        (Finsupp.single a 1 + Finsupp.single b 1) =
      (adv (v a) (v b) + adv (v b) (v a)) -
        (if a = b then (1 : ℂ) else 0) • adv (v a) (v b) := by
    simp only [Finsupp.finsetSum_apply, polyVec_apply, coeff_X_mul_X]
    by_cases hab_eq : a = b
    · subst hab_eq
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro j _ hja
          have hne : ¬(Finsupp.single a 1 + Finsupp.single j 1 =
              Finsupp.single a 1 + Finsupp.single a 1) := by
            intro h
            have hj := DFunLike.congr_fun h j
            simp [Finsupp.single_eq_of_ne hja] at hj
          simp [hne]
        · intro ha; exact False.elim (ha (Finset.mem_univ a))
      · intro i _ hia
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : ¬(Finsupp.single i 1 + Finsupp.single j 1 =
            Finsupp.single a 1 + Finsupp.single a 1) := by
          intro h
          have hi := DFunLike.congr_fun h i
          simp [Finsupp.single_eq_of_ne hia] at hi
        simp [hne]
      · intro ha; exact False.elim (ha (Finset.mem_univ a))
    · have hrow_a :
          (∑ j : Fin m,
            (if Finsupp.single a 1 + Finsupp.single j 1 =
                Finsupp.single a 1 + Finsupp.single b 1 then (1 : ℂ) else 0) • adv (v a) (v j)) =
          adv (v a) (v b) := by
        rw [Finset.sum_eq_single b]
        · simp
        · intro j _ hjb
          have hne : ¬(Finsupp.single a 1 + Finsupp.single j 1 =
              Finsupp.single a 1 + Finsupp.single b 1) := by
            intro h
            have hj := DFunLike.congr_fun h j
            have hja : j ≠ a := fun h' ↦ by
              subst h'
              have hb := DFunLike.congr_fun h b
              simp [Finsupp.single_eq_of_ne (Ne.symm hab_eq)] at hb
            simp [Finsupp.single_eq_of_ne hja, Finsupp.single_eq_of_ne hjb] at hj
          simp [hne]
        · intro hb; exact False.elim (hb (Finset.mem_univ b))
      have hrow_b :
          (∑ j : Fin m,
            (if Finsupp.single b 1 + Finsupp.single j 1 =
                Finsupp.single a 1 + Finsupp.single b 1 then (1 : ℂ) else 0) • adv (v b) (v j)) =
          adv (v b) (v a) := by
        rw [Finset.sum_eq_single a]
        · simp [add_comm]
        · intro j _ hja
          have hne : ¬(Finsupp.single b 1 + Finsupp.single j 1 =
              Finsupp.single a 1 + Finsupp.single b 1) := by
            intro h
            have hj := DFunLike.congr_fun h j
            have hjb : j ≠ b := fun h' ↦ by
              subst h'
              have ha := DFunLike.congr_fun h a
              simp [Finsupp.single_eq_of_ne hab_eq] at ha
            simp [Finsupp.single_eq_of_ne hja, Finsupp.single_eq_of_ne hjb] at hj
          simp [hne]
        · intro ha; exact False.elim (ha (Finset.mem_univ a))
      have hb_mem : b ∈ Finset.univ.erase a :=
        Finset.mem_erase.mpr ⟨Ne.symm hab_eq, Finset.mem_univ b⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), hrow_a,
        ← Finset.add_sum_erase (Finset.univ.erase a) _ hb_mem, hrow_b]
      have hrest :
          (∑ i ∈ (Finset.univ.erase a).erase b, ∑ j : Fin m,
            (if Finsupp.single i 1 + Finsupp.single j 1 =
                Finsupp.single a 1 + Finsupp.single b 1 then (1 : ℂ) else 0) • adv (v i) (v j)) =
          0 := by
        refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        simp only [Finset.mem_erase] at hi
        have hne : ¬(Finsupp.single i 1 + Finsupp.single j 1 =
            Finsupp.single a 1 + Finsupp.single b 1) := by
          intro h
          have hi_val := DFunLike.congr_fun h i
          simp [Finsupp.single_eq_of_ne hi.2.1, Finsupp.single_eq_of_ne hi.1] at hi_val
        simp [hne]
      rw [hrest, add_zero]
      simp [hab_eq]
  simp only [quadraticGraphRhs, nonlinearOpNZeroPoly, polyMap_apply, LinearMap.comp_apply,
    Finsupp.sub_apply, Finsupp.neg_apply, hm, ↓reduceDIte]
  rw [hadv, hvisc]
  simp only [map_neg, map_sub, map_add, secondOrderForcing_def]
  abel

private lemma non_quad_coeff_zero {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : Fin m → Fin m → M) {α : Fin m →₀ ℕ}
    (hnot : ∀ a b : Fin m, a ≤ b → Finsupp.single a 1 + Finsupp.single b 1 ≠ α) :
    (∑ i : Fin m, ∑ j : Fin m,
      polyVec (MvPolynomial.X i * MvPolynomial.X j) (f i j)) α = 0 := by
  simp only [Finsupp.finsetSum_apply, polyVec_apply, coeff_X_mul_X]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have hne : Finsupp.single i 1 + Finsupp.single j 1 ≠ α := by
    rcases le_total i j with hij | hji
    · exact hnot i j hij
    · rw [add_comm]
      exact hnot j i hji
  simp [hne]

/-- Coefficient-by-coefficient equivalence at each quadratic monomial $x_i x_j$ ($i \le j$)
between the quadratic graph balance equation and the linear system of Eq. (25). -/
theorem quadraticGraph_coeff_eq_iff {U P : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup P] [Module ℂ P] {m : ℕ}
    (L Q : (U × P) →ₗ[ℂ] (U × P)) (adv : U →ₗ[ℂ] U →ₗ[ℂ] U) (visc : U →ₗ[ℂ] U)
    (lam : Fin m → ℂ) (v : Fin m → U) (y : Fin m → Fin m → U × P)
    {i j : Fin m} (hij : i ≤ j) :
    quadraticGraphLhs L lam y (Finsupp.single i 1 + Finsupp.single j 1) =
      quadraticGraphRhs Q adv visc v (Finsupp.single i 1 + Finsupp.single j 1) ↔
      ((lam i + lam j) • (massOpB : (U × P) →ₗ[ℂ] (U × P)) - L) (y i j) =
        secondOrderForcing Q adv visc v i j := by
  rw [quadraticGraphLhs_coeff L lam y hij, quadraticGraphRhs_coeff Q adv visc v hij]

/-- Full equivalence in `MvPolyVec m (U × P)` between the quadratic graph balance equation
$(\partial(\mathsf{B}\mathfrak{h}_2)/\partial\mathsf{x})(\widehat{\mathsf{\Lambda}}\mathsf{x}) -
\mathcal{L}(\mathfrak{h}_2) = \mathsf{Q}\lceil \mathcal{N}_2(\mathsf{x}, 0) \rceil$ and the
decoupled system of linear restricted-resolvent equations (Eqs. (22)--(26)). -/
theorem secondOrderGraphEq_iff {U P : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup P] [Module ℂ P] {m : ℕ}
    (L Q : (U × P) →ₗ[ℂ] (U × P)) (adv : U →ₗ[ℂ] U →ₗ[ℂ] U) (visc : U →ₗ[ℂ] U)
    (lam : Fin m → ℂ) (v : Fin m → U) (y : Fin m → Fin m → U × P) :
    quadraticGraphLhs L lam y = quadraticGraphRhs Q adv visc v ↔
      ∀ (i j : Fin m), i ≤ j →
        ((lam i + lam j) • (massOpB : (U × P) →ₗ[ℂ] (U × P)) - L) (y i j) =
          secondOrderForcing Q adv visc v i j := by
  refine ⟨fun heq i j hij ↦ ?_, fun hcoeff ↦ ?_⟩
  · have hα := DFunLike.congr_fun heq (Finsupp.single i 1 + Finsupp.single j 1)
    rwa [quadraticGraph_coeff_eq_iff L Q adv visc lam v y hij] at hα
  · refine Finsupp.ext fun α ↦ ?_
    by_cases hquad : ∃ a b : Fin m, a ≤ b ∧ Finsupp.single a 1 + Finsupp.single b 1 = α
    · rcases hquad with ⟨a, b, hab, rfl⟩
      rw [quadraticGraph_coeff_eq_iff L Q adv visc lam v y hab]
      exact hcoeff a b hab
    · push Not at hquad
      have hlhs0 : quadraticGraphLhs L lam y α = 0 := by
        rw [quadraticGraphLhs_eq_sum]
        simp only [Finsupp.finsetSum_apply, polyVec_apply, coeff_X_mul_X]
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
        simp [hquad i j (Finset.mem_Ici.mp hj)]
      have hrhs0 : quadraticGraphRhs Q adv visc v α = 0 := by
        simp only [quadraticGraphRhs, nonlinearOpNZeroPoly, polyMap_apply,
          LinearMap.comp_apply, Finsupp.sub_apply, Finsupp.neg_apply]
        have h1 : (∑ i : Fin m, ∑ j : Fin m,
            polyVec (MvPolynomial.X i * MvPolynomial.X j) (adv (v i) (v j))) α = 0 :=
          non_quad_coeff_zero (fun i j ↦ adv (v i) (v j)) hquad
        have h2 : (if h : 0 < m then
            ∑ j : Fin m, polyVec (MvPolynomial.X ⟨0, h⟩ * MvPolynomial.X j) (visc (v j))
          else 0) α = 0 := by
          split_ifs with hm
          · simp only [Finsupp.finsetSum_apply, polyVec_apply, coeff_X_mul_X]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            simp [hquad ⟨0, hm⟩ j (Nat.zero_le j.1)]
          · simp
        rw [h1, h2, neg_zero, sub_zero]
        exact map_zero (Q.comp ceilVel)
      rw [hlhs0, hrhs0]

/-! ### Second- and Third-Order Center-Manifold Amplitude Equations (Eqs. (29)--(31)) -/

private lemma stdInner_add_right {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup P] [InnerProductSpace ℂ P] (u w₁ w₂ : U × P) :
    stdInner u (w₁ + w₂) = stdInner u w₁ + stdInner u w₂ := by
  simp only [stdInner_def, Prod.fst_add, Prod.snd_add, inner_add_right]
  ring

private lemma stdInner_sub_right {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup P] [InnerProductSpace ℂ P] (u w₁ w₂ : U × P) :
    stdInner u (w₁ - w₂) = stdInner u w₁ - stdInner u w₂ := by
  simp only [stdInner_def, Prod.fst_sub, Prod.snd_sub, inner_sub_right]
  ring

private lemma stdInner_neg_right {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup P] [InnerProductSpace ℂ P] (u w : U × P) :
    stdInner u (-w) = -stdInner u w := by
  simp only [stdInner_def, Prod.fst_neg, Prod.snd_neg, inner_neg_right]
  ring

private lemma stdInner_sum_right {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup P] [InnerProductSpace ℂ P] {ι : Type*} (s : Finset ι)
    (u : U × P) (f : ι → U × P) :
    stdInner u (∑ i ∈ s, f i) = ∑ i ∈ s, stdInner u (f i) := by
  simp only [stdInner_def, Prod.fst_sum, Prod.snd_sum, inner_sum, Finset.sum_add_distrib]

/-- Second-order nonlinear term $\widehat{\mathcal{F}}_k^{(2)}$ of the $k$-th center-manifold
amplitude equation (Eq. (30)):
$$-\sum_{i=0}^{m-1}\sum_{j=i}^{m-1} x_i x_j \mathrm{Re}_c^{-1}\langle \boldsymbol{v}_k^{\dagger},
  \nabla^2 \boldsymbol{v}_j\rangle \delta_{i,0}
  - \sum_{i=0}^{m-1}\sum_{j=0}^{m-1} x_i x_j \langle \boldsymbol{v}_k^{\dagger},
  \boldsymbol{v}_i\cdot\nabla\boldsymbol{v}_j\rangle.$$ -/
noncomputable def amplitudeSecondOrderF2 {U P : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [NormedAddCommGroup P] [InnerProductSpace ℂ P] {m : ℕ}
    (adv : U →ₗ[ℂ] U →ₗ[ℂ] U) (visc : U →ₗ[ℂ] U) (v : Fin m → U)
    (w : Fin m → U × P) (k : Fin m) : MvPolynomial (Fin m) ℂ :=
  -(∑ i : Fin m, ∑ j ∈ Finset.Ici i,
      MvPolynomial.C ((if i.1 = 0 then (1 : ℂ) else 0) *
        stdInner (w k) (ceilVel (visc (v j)))) *
        (MvPolynomial.X i * MvPolynomial.X j)) -
    (∑ i : Fin m, ∑ j : Fin m,
      MvPolynomial.C (stdInner (w k) (ceilVel (adv (v i) (v j)))) *
        (MvPolynomial.X i * MvPolynomial.X j))

/-- Third-order nonlinear term $\widehat{\mathcal{F}}_k^{(3)}$ of the $k$-th center-manifold
amplitude equation (Eq. (31)):
$$-\sum_{i=0}^{m-1}\sum_{a=0}^{m-1}\sum_{b=a}^{m-1} x_i x_a x_b \mathrm{Re}_c^{-1}
  \langle \boldsymbol{v}_k^{\dagger}, \nabla^2 \boldsymbol{y}_{a,b}\rangle \delta_{i,0}
  - \sum_{i=0}^{m-1}\sum_{a=0}^{m-1}\sum_{b=a}^{m-1} x_i x_a x_b
  \langle \boldsymbol{v}_k^{\dagger}, \boldsymbol{v}_i\cdot\nabla\boldsymbol{y}_{a,b}\rangle
  - \sum_{i=0}^{m-1}\sum_{a=0}^{m-1}\sum_{b=a}^{m-1} x_a x_b x_i
  \langle \boldsymbol{v}_k^{\dagger}, \boldsymbol{y}_{a,b}\cdot\nabla\boldsymbol{v}_i\rangle.$$ -/
noncomputable def amplitudeThirdOrderF3 {U P : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [NormedAddCommGroup P] [InnerProductSpace ℂ P] {m : ℕ}
    (adv : U →ₗ[ℂ] U →ₗ[ℂ] U) (visc : U →ₗ[ℂ] U) (v : Fin m → U)
    (w : Fin m → U × P) (y : Fin m → Fin m → U × P) (k : Fin m) :
    MvPolynomial (Fin m) ℂ :=
  -(∑ i : Fin m, ∑ a : Fin m, ∑ b ∈ Finset.Ici a,
      MvPolynomial.C ((if i.1 = 0 then (1 : ℂ) else 0) *
        stdInner (w k) (ceilVel (visc (y a b).1))) *
        (MvPolynomial.X i * MvPolynomial.X a * MvPolynomial.X b)) -
    (∑ i : Fin m, ∑ a : Fin m, ∑ b ∈ Finset.Ici a,
      MvPolynomial.C (stdInner (w k) (ceilVel (adv (v i) (y a b).1))) *
        (MvPolynomial.X i * MvPolynomial.X a * MvPolynomial.X b)) -
    (∑ i : Fin m, ∑ a : Fin m, ∑ b ∈ Finset.Ici a,
      MvPolynomial.C (stdInner (w k) (ceilVel (adv (y a b).1 (v i)))) *
        (MvPolynomial.X a * MvPolynomial.X b * MvPolynomial.X i))

/-- Fourth-order remainder $\widehat{\mathcal{F}}_k^{(4)} = \mathcal{O}(\mathsf{x}^4)$
arising from $-\langle \boldsymbol{v}_k^{\dagger}, \boldsymbol{u}_s\cdot\nabla\boldsymbol{u}_s
\rangle$ when $\boldsymbol{u}_s$ is approximated at second order (Eq. (29)). -/
noncomputable def amplitudeFourthOrderF4 {U P : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [NormedAddCommGroup P] [InnerProductSpace ℂ P] {m : ℕ}
    (adv : U →ₗ[ℂ] U →ₗ[ℂ] U) (w : Fin m → U × P)
    (y : Fin m → Fin m → U × P) (k : Fin m) : MvPolynomial (Fin m) ℂ :=
  -(∑ a : Fin m, ∑ b ∈ Finset.Ici a, ∑ c : Fin m, ∑ d ∈ Finset.Ici c,
      MvPolynomial.C (stdInner (w k) (ceilVel (adv (y a b).1 (y c d).1))) *
        (MvPolynomial.X a * MvPolynomial.X b * MvPolynomial.X c * MvPolynomial.X d))

/-- Full multivariate polynomial representation of
$\widehat{\mathcal{F}}_k(\mathsf{x}, \boldsymbol{u}_s(\mathsf{x})) =
\langle \mathbb{w}_k, \lceil \mathcal{N}(\mathsf{x}, \boldsymbol{u}_s(\mathsf{x})) \rceil \rangle$
upon substituting the quadratic graph approximation
$\boldsymbol{u}_s(\mathsf{x}) = \sum_{a=0}^{m-1}\sum_{b=a}^{m-1} x_a x_b \boldsymbol{y}_{a,b}$. -/
noncomputable def amplitudePoly {U P : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [NormedAddCommGroup P] [InnerProductSpace ℂ P] {m : ℕ}
    (adv : U →ₗ[ℂ] U →ₗ[ℂ] U) (visc : U →ₗ[ℂ] U) (v : Fin m → U)
    (w : Fin m → U × P) (y : Fin m → Fin m → U × P) (k : Fin m) :
    MvPolynomial (Fin m) ℂ :=
  amplitudeSecondOrderF2 adv visc v w k +
    amplitudeThirdOrderF3 adv visc v w y k +
    amplitudeFourthOrderF4 adv w y k

/-- Definitional unfolding of `amplitudePoly` into quadratic, cubic, and quartic components. -/
theorem amplitudePoly_def {U P : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [NormedAddCommGroup P] [InnerProductSpace ℂ P] {m : ℕ}
    (adv : U →ₗ[ℂ] U →ₗ[ℂ] U) (visc : U →ₗ[ℂ] U) (v : Fin m → U)
    (w : Fin m → U × P) (y : Fin m → Fin m → U × P) (k : Fin m) :
    amplitudePoly adv visc v w y k =
      amplitudeSecondOrderF2 adv visc v w k +
        amplitudeThirdOrderF3 adv visc v w y k +
        amplitudeFourthOrderF4 adv w y k := rfl

/-- Evaluating `amplitudePoly` at any critical amplitude vector `x : Fin m → ℂ` recovers
$\langle \mathbb{w}_k, \lceil \mathcal{N}(\mathsf{x}, \boldsymbol{u}_s(\mathsf{x})) \rceil \rangle$
verbatim. -/
theorem eval_amplitudePoly {U P : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [NormedAddCommGroup P] [InnerProductSpace ℂ P] {m : ℕ}
    (adv : U →ₗ[ℂ] U →ₗ[ℂ] U) (visc : U →ₗ[ℂ] U) (v : Fin m → U)
    (w : Fin m → U × P) (y : Fin m → Fin m → U × P) (k : Fin m) (x : Fin m → ℂ) :
    MvPolynomial.eval x (amplitudePoly adv visc v w y k) =
      stdInner (w k) (ceilVel (nonlinearOpN adv visc v x
        (∑ a : Fin m, ∑ b ∈ Finset.Ici a, (x a * x b) • (y a b).1))) := by
  set uc : U := ∑ i : Fin m, x i • v i
  set us : U := ∑ a : Fin m, ∑ b ∈ Finset.Ici a, (x a * x b) • (y a b).1
  have hN : nonlinearOpN adv visc v x us =
      -(adv uc uc + adv uc us + adv us uc + adv us us) -
        ((if h : 0 < m then x ⟨0, h⟩ else 0) • visc uc +
          (if h : 0 < m then x ⟨0, h⟩ else 0) • visc us) := by
    simp only [nonlinearOpN_def, map_add, LinearMap.add_apply, smul_add]
    abel
  rw [hN, map_sub, map_neg, map_add, map_add, map_add, map_add,
    stdInner_sub_right, stdInner_neg_right, stdInner_add_right, stdInner_add_right,
    stdInner_add_right, stdInner_add_right]
  have h_uc_uc : stdInner (w k) (ceilVel (adv uc uc)) =
      ∑ i : Fin m, ∑ j : Fin m,
        stdInner (w k) (ceilVel (adv (v i) (v j))) * (x i * x j) := by
    have hadv_uc : adv uc uc = ∑ i : Fin m, ∑ j : Fin m, (x i * x j) • adv (v i) (v j) := by
      have h1 : ∀ u : U, adv uc u = ∑ i : Fin m, x i • adv (v i) u := fun u ↦ by
        simp [uc, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
      rw [h1 uc]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show uc = ∑ j : Fin m, x j • v j from rfl, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_smul]
    rw [hadv_uc, map_sum, stdInner_sum_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, stdInner_sum_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, stdInner_smul_right]
    ring
  have h_uc_us : stdInner (w k) (ceilVel (adv uc us)) =
      ∑ i : Fin m, ∑ a : Fin m, ∑ b ∈ Finset.Ici a,
        stdInner (w k) (ceilVel (adv (v i) (y a b).1)) * (x i * x a * x b) := by
    have hadv_uc_us : adv uc us =
        ∑ i : Fin m, ∑ a : Fin m, ∑ b ∈ Finset.Ici a,
          (x i * x a * x b) • adv (v i) (y a b).1 := by
      have h1 : ∀ u : U, adv uc u = ∑ i : Fin m, x i • adv (v i) u := fun u ↦ by
        simp [uc, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
      rw [h1 us]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show us = ∑ a : Fin m, ∑ b ∈ Finset.Ici a, (x a * x b) • (y a b).1 from rfl,
        map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_smul, smul_smul, mul_assoc]
    rw [hadv_uc_us, map_sum, stdInner_sum_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, stdInner_sum_right]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sum, stdInner_sum_right]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, stdInner_smul_right]
    ring
  have h_us_uc : stdInner (w k) (ceilVel (adv us uc)) =
      ∑ i : Fin m, ∑ a : Fin m, ∑ b ∈ Finset.Ici a,
        stdInner (w k) (ceilVel (adv (y a b).1 (v i))) * (x a * x b * x i) := by
    have hadv_us_uc : adv us uc =
        ∑ i : Fin m, ∑ a : Fin m, ∑ b ∈ Finset.Ici a,
          (x a * x b * x i) • adv (y a b).1 (v i) := by
      rw [show uc = ∑ i : Fin m, x i • v i from rfl, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, show us = ∑ a : Fin m, ∑ b ∈ Finset.Ici a, (x a * x b) • (y a b).1 from rfl,
        map_sum, LinearMap.sum_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_sum, LinearMap.sum_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, smul_smul, mul_comm (x i)]
    rw [hadv_us_uc, map_sum, stdInner_sum_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, stdInner_sum_right]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sum, stdInner_sum_right]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, stdInner_smul_right]
    ring
  have h_us_us : stdInner (w k) (ceilVel (adv us us)) =
      ∑ a : Fin m, ∑ b ∈ Finset.Ici a, ∑ c : Fin m, ∑ d ∈ Finset.Ici c,
        stdInner (w k) (ceilVel (adv (y a b).1 (y c d).1)) * (x a * x b * x c * x d) := by
    have hadv_us_us : adv us us =
        ∑ a : Fin m, ∑ b ∈ Finset.Ici a, ∑ c : Fin m, ∑ d ∈ Finset.Ici c,
          (x a * x b * x c * x d) • adv (y a b).1 (y c d).1 := by
      have h1 : ∀ u : U, adv us u =
          ∑ a : Fin m, ∑ b ∈ Finset.Ici a, (x a * x b) • adv (y a b).1 u := fun u ↦ by
        simp [us, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
      rw [h1 us]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [show us = ∑ c : Fin m, ∑ d ∈ Finset.Ici c, (x c * x d) • (y c d).1 from rfl,
        map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [map_smul, smul_smul]
      ring_nf
    rw [hadv_us_us, map_sum, stdInner_sum_right]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sum, stdInner_sum_right]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_sum, stdInner_sum_right]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [map_sum, stdInner_sum_right]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [map_smul, stdInner_smul_right]
    ring
  have h_visc_uc : stdInner (w k) (ceilVel ((if h : 0 < m then x ⟨0, h⟩ else 0) • visc uc)) =
      ∑ i : Fin m, ∑ j ∈ Finset.Ici i,
        ((if i.1 = 0 then (1 : ℂ) else 0) * stdInner (w k) (ceilVel (visc (v j)))) *
          (x i * x j) := by
    split_ifs with hm
    · rw [Finset.sum_eq_single ⟨0, hm⟩]
      · simp only [uc, map_sum, map_smul, stdInner_sum_right, stdInner_smul_right, Finset.mul_sum,
          ↓reduceIte, one_mul]
        have hIci : Finset.Ici (⟨0, hm⟩ : Fin m) = Finset.univ := by
          ext j
          simp only [Finset.mem_Ici, Finset.mem_univ, iff_true]
          exact Nat.zero_le j.1
        rw [hIci]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      · intro i _ hi0
        have hi0' : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        simp [hi0']
      · intro h0; exact False.elim (h0 (Finset.mem_univ _))
    · have hemp : IsEmpty (Fin m) := ⟨fun i ↦ hm (lt_of_le_of_lt (Nat.zero_le i.1) i.isLt)⟩
      simp [Finset.univ_eq_empty]
  have h_visc_us : stdInner (w k) (ceilVel ((if h : 0 < m then x ⟨0, h⟩ else 0) • visc us)) =
      ∑ i : Fin m, ∑ a : Fin m, ∑ b ∈ Finset.Ici a,
        ((if i.1 = 0 then (1 : ℂ) else 0) * stdInner (w k) (ceilVel (visc (y a b).1))) *
          (x i * x a * x b) := by
    split_ifs with hm
    · rw [Finset.sum_eq_single ⟨0, hm⟩]
      · simp only [us, map_sum, map_smul, stdInner_sum_right, stdInner_smul_right, Finset.mul_sum,
          ↓reduceIte, one_mul]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      · intro i _ hi0
        have hi0' : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        simp [hi0']
      · intro h0; exact False.elim (h0 (Finset.mem_univ _))
    · have hemp : IsEmpty (Fin m) := ⟨fun i ↦ hm (lt_of_le_of_lt (Nat.zero_le i.1) i.isLt)⟩
      simp [Finset.univ_eq_empty]
  simp only [amplitudePoly, amplitudeSecondOrderF2, amplitudeThirdOrderF3,
    amplitudeFourthOrderF4, MvPolynomial.eval_add, MvPolynomial.eval_sub, MvPolynomial.eval_neg,
    MvPolynomial.eval_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  rw [h_uc_uc, h_uc_us, h_us_uc, h_us_us, h_visc_uc, h_visc_us]
  ring

private lemma isHomogeneous_C_mul_XX {m : ℕ} (c : ℂ) (i j : Fin m) :
    (MvPolynomial.C c * (MvPolynomial.X i * MvPolynomial.X j)).IsHomogeneous 2 := by
  have hi := MvPolynomial.isHomogeneous_X (R := ℂ) i
  have hj := MvPolynomial.isHomogeneous_X (R := ℂ) j
  simpa using (hi.mul hj).C_mul c

private lemma isHomogeneous_C_mul_XXX {m : ℕ} (c : ℂ) (i a b : Fin m) :
    (MvPolynomial.C c * (MvPolynomial.X i * MvPolynomial.X a * MvPolynomial.X b)).IsHomogeneous
      3 := by
  have hi := MvPolynomial.isHomogeneous_X (R := ℂ) i
  have ha := MvPolynomial.isHomogeneous_X (R := ℂ) a
  have hb := MvPolynomial.isHomogeneous_X (R := ℂ) b
  simpa using ((hi.mul ha).mul hb).C_mul c

private lemma isHomogeneous_C_mul_XXXX {m : ℕ} (c : ℂ) (a b c' d : Fin m) :
    (MvPolynomial.C c *
      (MvPolynomial.X a * MvPolynomial.X b * MvPolynomial.X c' * MvPolynomial.X d)).IsHomogeneous
      4 := by
  have ha := MvPolynomial.isHomogeneous_X (R := ℂ) a
  have hb := MvPolynomial.isHomogeneous_X (R := ℂ) b
  have hc := MvPolynomial.isHomogeneous_X (R := ℂ) c'
  have hd := MvPolynomial.isHomogeneous_X (R := ℂ) d
  simpa using (((ha.mul hb).mul hc).mul hd).C_mul c

/-- `amplitudeSecondOrderF2` is homogeneous of degree 2. -/
theorem amplitudeSecondOrderF2_isHomogeneous {U P : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [NormedAddCommGroup P] [InnerProductSpace ℂ P] {m : ℕ}
    (adv : U →ₗ[ℂ] U →ₗ[ℂ] U) (visc : U →ₗ[ℂ] U) (v : Fin m → U)
    (w : Fin m → U × P) (k : Fin m) :
    (amplitudeSecondOrderF2 adv visc v w k).IsHomogeneous 2 := by
  unfold amplitudeSecondOrderF2
  refine MvPolynomial.IsHomogeneous.sub ?_ ?_
  · refine MvPolynomial.IsHomogeneous.neg (MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ ?_)
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_C_mul_XX _ i j
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_C_mul_XX _ i j

/-- `amplitudeThirdOrderF3` is homogeneous of degree 3. -/
theorem amplitudeThirdOrderF3_isHomogeneous {U P : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [NormedAddCommGroup P] [InnerProductSpace ℂ P] {m : ℕ}
    (adv : U →ₗ[ℂ] U →ₗ[ℂ] U) (visc : U →ₗ[ℂ] U) (v : Fin m → U)
    (w : Fin m → U × P) (y : Fin m → Fin m → U × P) (k : Fin m) :
    (amplitudeThirdOrderF3 adv visc v w y k).IsHomogeneous 3 := by
  unfold amplitudeThirdOrderF3
  refine MvPolynomial.IsHomogeneous.sub (MvPolynomial.IsHomogeneous.sub ?_ ?_) ?_
  · refine MvPolynomial.IsHomogeneous.neg (MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ ?_)
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ ↦ ?_
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun b _ ↦ isHomogeneous_C_mul_XXX _ i a b
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ ↦ ?_
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun b _ ↦ isHomogeneous_C_mul_XXX _ i a b
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ ↦ ?_
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun b _ ↦ isHomogeneous_C_mul_XXX _ a b i

/-- `amplitudeFourthOrderF4` is homogeneous of degree 4. -/
theorem amplitudeFourthOrderF4_isHomogeneous {U P : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [NormedAddCommGroup P] [InnerProductSpace ℂ P] {m : ℕ}
    (adv : U →ₗ[ℂ] U →ₗ[ℂ] U) (w : Fin m → U × P)
    (y : Fin m → Fin m → U × P) (k : Fin m) :
    (amplitudeFourthOrderF4 adv w y k).IsHomogeneous 4 := by
  unfold amplitudeFourthOrderF4
  refine MvPolynomial.IsHomogeneous.neg (MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ ↦ ?_)
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun b _ ↦ ?_
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun c _ ↦ ?_
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun d _ ↦ isHomogeneous_C_mul_XXXX _ a b c d

/-- Homogeneous degree-2 and degree-3 projection theorem for the center-manifold amplitude
equations (Eqs. (29)--(31)): projecting `amplitudePoly` onto degree 2 yields
`amplitudeSecondOrderF2`, projecting onto degree 3 yields `amplitudeThirdOrderF3`, and
projecting onto degree 4 yields the $\mathcal{O}(\mathsf{x}^4)$ remainder. -/
theorem amplitudeEq_second_third_order_decomp {U P : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [NormedAddCommGroup P] [InnerProductSpace ℂ P] {m : ℕ}
    (adv : U →ₗ[ℂ] U →ₗ[ℂ] U) (visc : U →ₗ[ℂ] U) (v : Fin m → U)
    (w : Fin m → U × P) (y : Fin m → Fin m → U × P) (k : Fin m) :
    MvPolynomial.homogeneousComponent 2 (amplitudePoly adv visc v w y k) =
        amplitudeSecondOrderF2 adv visc v w k ∧
      MvPolynomial.homogeneousComponent 3 (amplitudePoly adv visc v w y k) =
        amplitudeThirdOrderF3 adv visc v w y k ∧
      MvPolynomial.homogeneousComponent 4 (amplitudePoly adv visc v w y k) =
        amplitudeFourthOrderF4 adv w y k := by
  have h2 := (MvPolynomial.mem_homogeneousSubmodule 2 _).mpr
    (amplitudeSecondOrderF2_isHomogeneous adv visc v w k)
  have h3 := (MvPolynomial.mem_homogeneousSubmodule 3 _).mpr
    (amplitudeThirdOrderF3_isHomogeneous adv visc v w y k)
  have h4 := (MvPolynomial.mem_homogeneousSubmodule 4 _).mpr
    (amplitudeFourthOrderF4_isHomogeneous adv w y k)
  simp only [amplitudePoly, map_add,
    MvPolynomial.homogeneousComponent_of_mem h2,
    MvPolynomial.homogeneousComponent_of_mem h3,
    MvPolynomial.homogeneousComponent_of_mem h4]
  refine ⟨?_, ?_, ?_⟩ <;> simp

/-- For *any* multivariate polynomial `F : MvPolynomial (Fin m) ℂ` representing the nonlinear
projection $\langle \mathbb{w}_k, \lceil \mathcal{N}(\mathsf{x}, \boldsymbol{u}_s(\mathsf{x}))
\rceil \rangle$ on $\mathbb{C}^m$ (Eq. (29)), `F` is uniquely equal to `amplitudePoly` and its
homogeneous degree-2, degree-3, and degree-4 parts equal `amplitudeSecondOrderF2` (Eq. (30)),
`amplitudeThirdOrderF3` (Eq. (31)), and `amplitudeFourthOrderF4`, with zero constant/linear
parts. -/
theorem amplitudeEq_unique_decomp {U P : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [NormedAddCommGroup P] [InnerProductSpace ℂ P] {m : ℕ}
    (adv : U →ₗ[ℂ] U →ₗ[ℂ] U) (visc : U →ₗ[ℂ] U) (v : Fin m → U)
    (w : Fin m → U × P) (y : Fin m → Fin m → U × P) (k : Fin m)
    (F : MvPolynomial (Fin m) ℂ)
    (hF : ∀ x : Fin m → ℂ, MvPolynomial.eval x F =
      stdInner (w k) (ceilVel (nonlinearOpN adv visc v x
        (∑ a : Fin m, ∑ b ∈ Finset.Ici a, (x a * x b) • (y a b).1)))) :
    F = amplitudePoly adv visc v w y k ∧
      MvPolynomial.homogeneousComponent 0 F = 0 ∧
      MvPolynomial.homogeneousComponent 1 F = 0 ∧
      MvPolynomial.homogeneousComponent 2 F = amplitudeSecondOrderF2 adv visc v w k ∧
      MvPolynomial.homogeneousComponent 3 F = amplitudeThirdOrderF3 adv visc v w y k ∧
      MvPolynomial.homogeneousComponent 4 F = amplitudeFourthOrderF4 adv w y k := by
  have hFeq : F = amplitudePoly adv visc v w y k := by
    refine MvPolynomial.funext fun x ↦ ?_
    rw [hF x, eval_amplitudePoly]
  have h2 := (MvPolynomial.mem_homogeneousSubmodule 2 _).mpr
    (amplitudeSecondOrderF2_isHomogeneous adv visc v w k)
  have h3 := (MvPolynomial.mem_homogeneousSubmodule 3 _).mpr
    (amplitudeThirdOrderF3_isHomogeneous adv visc v w y k)
  have h4 := (MvPolynomial.mem_homogeneousSubmodule 4 _).mpr
    (amplitudeFourthOrderF4_isHomogeneous adv w y k)
  refine ⟨hFeq, ?_, ?_, ?_⟩
  · rw [hFeq]
    simp only [amplitudePoly, map_add,
      MvPolynomial.homogeneousComponent_of_mem h2,
      MvPolynomial.homogeneousComponent_of_mem h3,
      MvPolynomial.homogeneousComponent_of_mem h4]
    simp
  · rw [hFeq]
    simp only [amplitudePoly, map_add,
      MvPolynomial.homogeneousComponent_of_mem h2,
      MvPolynomial.homogeneousComponent_of_mem h3,
      MvPolynomial.homogeneousComponent_of_mem h4]
    simp
  · rw [hFeq]
    exact amplitudeEq_second_third_order_decomp adv visc v w y k

/-! ### Three-Mode Hopf Normal-Form Monomial Count (`m = 3`, Appendix Table 1) -/

/-- For the three-mode Hopf system ($m = 3$, with coordinates $x_0 = \eta$, $x_1 = x$,
$x_2 = x^*$), the ordered index sets $i$, $(i \le j)$, and $(i \le j \le k)$ have cardinalities
$3$, $6$, and $10$, yielding $3 + 6 + 10 = 19$ polynomial terms in each amplitude equation
(Section 4.2 and Appendix Table 1). -/
theorem hopfThreeMode_monomial_count :
    (Finset.univ : Finset (Fin 3)).card = 3 ∧
      (∑ i : Fin 3, (Finset.Ici i).card) = 6 ∧
      (∑ i : Fin 3, ∑ j ∈ Finset.Ici i, (Finset.Ici j).card) = 10 ∧
      (Finset.univ : Finset (Fin 3)).card +
        (∑ i : Fin 3, (Finset.Ici i).card) +
        (∑ i : Fin 3, ∑ j ∈ Finset.Ici i, (Finset.Ici j).card) = 19 := by
  decide

end Papers.arxiv_2411_03727
