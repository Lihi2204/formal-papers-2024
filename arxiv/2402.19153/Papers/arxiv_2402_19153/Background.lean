module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. M. Aldaz, H. Render, "Asympotic bounds
   for Bombieri's inequality on products of homogeneous polynomials", arXiv:2402.19153 (v1),
   https://arxiv.org/abs/2402.19153. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.FischerInner.Basic
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.Analysis.MvPolynomial.ComplexSphericalHarmonic.Basic
import PaperLib.Analysis.MvPolynomial.FischerInner.BargmannFock
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# Background Definitions, Newman–Shapiro Identity, and Bargmann–Segal Realization

This module formalizes the foundational definitions and background identities from Sections 1 and 2
of J. M. Aldaz and H. Render, *Asympotic bounds for Bombieri's inequality on products of
homogeneous polynomials* (`arXiv:2402.19153v1`), proved under standard Lean axioms:

1. **Conjugation**: polynomial coefficient conjugation `conjCoeff` ($P^*$) and Euclidean vector
   coordinate conjugation `conjVec` ($\overline{c}$), with degree, norm, and evaluation lemmas.
2. **Multi-index partial differentiation**: `partialDeriv`
   ($\partial^\alpha P = (X^\alpha)(D) P = \alpha! \cdot \partial_{\mathrm{Hasse}}^\alpha P$),
   specialization to `MvPolynomial.pderiv`, additivity, homogeneity, and top-degree rules.
3. **Apolar inner product, Fischer adjointness, and Bombieri norm**: `apolarInner`
   ($\langle P, Q \rangle_a$), reuse of `MvPolynomial.fischerNorm` as $\|f\|_a$, Fischer
   adjointness $\langle Q^*(D) f, g \rangle_a = \langle f, Q \cdot g \rangle_a$, and `bombieriNorm`
   ($[f_m]_B = (m!)^{-1/2} \|f_m\|_a$).
4. **Newman–Shapiro identity and Bombieri's inequality**: operator Leibniz expansion for
   `MvPolynomial.diffOp`, Newman–Shapiro identity, and Bombieri's inequality in both norms.
5. **Bargmann–Segal Gaussian integral**: Bochner integrability and integral formulas for
   $\langle P, Q \rangle_a$ and $\|P\|_a^2$ against $\pi^{-d} e^{-\|z\|^2} \, dz$ on `ℂ^d`.
6. **Extremal product norms and $l(P)$**: `apolarInfProduct` ($I_m^a(P)$), `apolarSupProduct`
   ($S_m^a(P)$), Beauzamy's $O(m^{k/2})$ upper bound, Reznick's monomial formula, and the
   Khavinson–Shapiro exponent `IsKhavinsonShapiroExponent` / `khavinsonShapiroExponent` ($l(P)$).

## Main declarations

- `Papers.«arxiv-2402.19153».conjCoeff`, `Papers.«arxiv-2402.19153».conjVec`,
  `Papers.«arxiv-2402.19153».partialDeriv`,
  `Papers.«arxiv-2402.19153».partialDeriv_eq_multiFactorial_smul_hasseDeriv`,
  `Papers.«arxiv-2402.19153».IsHomogeneous.partialDeriv`,
  `Papers.«arxiv-2402.19153».partialDeriv_eq_C_of_isHomogeneous_of_degree_eq`
- `Papers.«arxiv-2402.19153».apolarInner`, `Papers.«arxiv-2402.19153».bombieriNorm`,
  `Papers.«arxiv-2402.19153».apolarInner_diffOp_conjCoeff_left`,
  `Papers.«arxiv-2402.19153».fischerInner_mul_left'`
- `Papers.«arxiv-2402.19153».diffOp_mul_eq_sum_of_support`,
  `Papers.«arxiv-2402.19153».fischerNorm_mul_sq_eq_sum_of_support`,
  `Papers.«arxiv-2402.19153».fischerNorm_mul_sq_eq_sum_antidiag`,
  `Papers.«arxiv-2402.19153».fischerNorm_mul_ge_of_isHomogeneous`,
  `Papers.«arxiv-2402.19153».bombieriNorm_mul_ge_of_isHomogeneous`
- `Papers.«arxiv-2402.19153».apolarInner_eq_bargmannIntegral`,
  `Papers.«arxiv-2402.19153».fischerNorm_sq_eq_bargmannIntegral`
- `Papers.«arxiv-2402.19153».apolarInfProduct`, `Papers.«arxiv-2402.19153».apolarSupProduct`,
  `Papers.«arxiv-2402.19153».apolarSupProduct_le_mul_sqrt_pow`,
  `Papers.«arxiv-2402.19153».apolarInfProduct_normalized_monomial`,
  `Papers.«arxiv-2402.19153».IsKhavinsonShapiroExponent`,
  `Papers.«arxiv-2402.19153».khavinsonShapiroExponent`,
  `Papers.«arxiv-2402.19153».le_khavinsonShapiroExponent_iff`

## Source correspondence

- `main.tex`, Section 1 (lines 87–293): Bombieri's inequality
  (`fischerNorm_mul_ge_of_isHomogeneous`), `\label{eqmain}` (`IsKhavinsonShapiroExponent`,
  `khavinsonShapiroExponent`), $P^*$ (`conjCoeff`), `\label{LowerAsymB}` / `\label{upperAsymB}`
  (`apolarInfProduct`, `apolarSupProduct`), Reznick's monomial calculation
  (`apolarInfProduct_normalized_monomial`), `\label{supBB}` (`apolarSupProduct_le_mul_sqrt_pow`).
- `main.tex`, Section 2 (lines 296–396) and Section 4 (line 567):
  `bombieriNorm`, `\label{ineqBombieri}` (`bombieriNorm_mul_ge_of_isHomogeneous`), `\label{eqQPD}`
  (`apolarInner`), `\label{eqFischeradjoint}` (`apolarInner_diffOp_conjCoeff_left`),
  `\label{eqBD2}` (`fischerNorm_mul_sq_eq_sum_of_support`, `fischerNorm_mul_sq_eq_sum_antidiag`),
  `\label{Bargman}` (`apolarInner_eq_bargmannIntegral`, `fischerNorm_sq_eq_bargmannIntegral`).
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal ComplexOrder Matrix

namespace Papers.arxiv_2402_19153

/-! ### 1. Coefficient Conjugation and Vector Conjugation -/

section ConjCoeff
variable {σ 𝕜 : Type*} [RCLike 𝕜]

/-- Coefficientwise complex/star conjugation $P^*$ of a multivariate polynomial $P$. -/
noncomputable def conjCoeff (P : MvPolynomial σ 𝕜) : MvPolynomial σ 𝕜 :=
  MvPolynomial.map (starRingEnd 𝕜) P

/-- Definitional expansion of `conjCoeff` via `MvPolynomial.map (starRingEnd 𝕜)`. -/
theorem conjCoeff_def (P : MvPolynomial σ 𝕜) :
    conjCoeff P = MvPolynomial.map (starRingEnd 𝕜) P := rfl

/-- `conjCoeff` maps `0` to `0`. -/
@[simp, grind =] theorem conjCoeff_zero : conjCoeff (0 : MvPolynomial σ 𝕜) = 0 :=
  map_zero (MvPolynomial.map (starRingEnd 𝕜))

/-- `conjCoeff` maps `1` to `1`. -/
@[simp, grind =] theorem conjCoeff_one : conjCoeff (1 : MvPolynomial σ 𝕜) = 1 :=
  map_one (MvPolynomial.map (starRingEnd 𝕜))

/-- `conjCoeff` conjugates constant polynomials `C a` to `C (star a)`. -/
@[simp, grind =] theorem conjCoeff_C (a : 𝕜) :
    conjCoeff (MvPolynomial.C a : MvPolynomial σ 𝕜) = MvPolynomial.C (star a) := by
  rw [conjCoeff_def, MvPolynomial.map_C, RCLike.star_def]

/-- `conjCoeff` fixes coordinate variables `X i`. -/
@[simp, grind =] theorem conjCoeff_X (i : σ) :
    conjCoeff (MvPolynomial.X i : MvPolynomial σ 𝕜) = MvPolynomial.X i := MvPolynomial.map_X _ i

/-- `conjCoeff` preserves addition. -/
@[simp, grind =] theorem conjCoeff_add (P Q : MvPolynomial σ 𝕜) :
    conjCoeff (P + Q) = conjCoeff P + conjCoeff Q := map_add (MvPolynomial.map (starRingEnd 𝕜)) P Q

/-- `conjCoeff` preserves subtraction. -/
@[simp, grind =] theorem conjCoeff_sub (P Q : MvPolynomial σ 𝕜) :
    conjCoeff (P - Q) = conjCoeff P - conjCoeff Q := map_sub (MvPolynomial.map (starRingEnd 𝕜)) P Q

/-- `conjCoeff` preserves negation. -/
@[simp, grind =] theorem conjCoeff_neg (P : MvPolynomial σ 𝕜) :
    conjCoeff (-P) = -conjCoeff P := map_neg (MvPolynomial.map (starRingEnd 𝕜)) P

/-- `conjCoeff` preserves multiplication. -/
@[simp, grind =] theorem conjCoeff_mul (P Q : MvPolynomial σ 𝕜) :
    conjCoeff (P * Q) = conjCoeff P * conjCoeff Q := map_mul (MvPolynomial.map (starRingEnd 𝕜)) P Q

/-- `conjCoeff` commutes with natural powers. -/
@[simp, grind =] theorem conjCoeff_pow (P : MvPolynomial σ 𝕜) (n : ℕ) :
    conjCoeff (P ^ n) = conjCoeff P ^ n := map_pow (MvPolynomial.map (starRingEnd 𝕜)) P n

/-- `conjCoeff` is conjugate-linear with respect to scalar multiplication. -/
theorem conjCoeff_smul (c : 𝕜) (P : MvPolynomial σ 𝕜) :
    conjCoeff (c • P) = star c • conjCoeff P := by
  rw [MvPolynomial.smul_eq_C_mul, conjCoeff_mul, conjCoeff_C, MvPolynomial.smul_eq_C_mul]

/-- `conjCoeff` conjugates monomial coefficients. -/
@[simp, grind =] theorem conjCoeff_monomial (α : σ →₀ ℕ) (a : 𝕜) :
    conjCoeff (MvPolynomial.monomial α a) = MvPolynomial.monomial α (star a) := by
  rw [conjCoeff_def, MvPolynomial.map_monomial, RCLike.star_def]

/-- The `α`-th coefficient of `conjCoeff P` is `star (P.coeff α)`. -/
@[simp, grind =] theorem coeff_conjCoeff (α : σ →₀ ℕ) (P : MvPolynomial σ 𝕜) :
    (conjCoeff P).coeff α = star (P.coeff α) := by
  rw [conjCoeff_def, MvPolynomial.coeff_map, RCLike.star_def]

/-- `conjCoeff` preserves the monomial support. -/
@[simp, grind =] theorem support_conjCoeff (P : MvPolynomial σ 𝕜) :
    (conjCoeff P).support = P.support :=
  MvPolynomial.support_map_of_injective P (RingHom.injective (starRingEnd 𝕜))

/-- `conjCoeff` is an involution. -/
@[simp, grind =] theorem conjCoeff_conjCoeff (P : MvPolynomial σ 𝕜) :
    conjCoeff (conjCoeff P) = P := by ext α; simp

/-- `conjCoeff P` vanishes if and only if `P` vanishes. -/
@[simp, grind =] theorem conjCoeff_eq_zero_iff {P : MvPolynomial σ 𝕜} : conjCoeff P = 0 ↔ P = 0 :=
  ⟨fun h ↦ by simpa using congrArg conjCoeff h, fun h ↦ by simp [h]⟩

/-- `conjCoeff P` is homogeneous of degree `k` if and only if `P` is homogeneous of degree `k`. -/
@[simp, grind =] theorem isHomogeneous_conjCoeff_iff {P : MvPolynomial σ 𝕜} {k : ℕ} :
    (conjCoeff P).IsHomogeneous k ↔ P.IsHomogeneous k :=
  ⟨fun h ↦ by simpa only [← conjCoeff_def, conjCoeff_conjCoeff] using h.map (starRingEnd 𝕜),
    fun h ↦ h.map (starRingEnd 𝕜)⟩

/-- `conjCoeff` preserves total degree. -/
@[simp, grind =] theorem totalDegree_conjCoeff (P : MvPolynomial σ 𝕜) :
    (conjCoeff P).totalDegree = P.totalDegree := by
  simp only [MvPolynomial.totalDegree, support_conjCoeff]

/-- `conjCoeff` preserves individual variable degrees `degreeOf`. -/
@[simp, grind =] theorem degreeOf_conjCoeff (j : σ) (P : MvPolynomial σ 𝕜) :
    (conjCoeff P).degreeOf j = P.degreeOf j :=
  le_antisymm
    (MvPolynomial.degreeOf_le_iff.mpr fun _ hm ↦
      MvPolynomial.monomial_le_degreeOf j ((support_conjCoeff P) ▸ hm))
    (MvPolynomial.degreeOf_le_iff.mpr fun _ hm ↦
      MvPolynomial.monomial_le_degreeOf j ((support_conjCoeff P).symm ▸ hm))

/-- `conjCoeff` is an isometry for `MvPolynomial.fischerNorm`. -/
@[simp, grind =] theorem fischerNorm_conjCoeff (P : MvPolynomial σ 𝕜) :
    MvPolynomial.fischerNorm (conjCoeff P) = MvPolynomial.fischerNorm P := by
  rw [MvPolynomial.fischerNorm_def, MvPolynomial.fischerNorm_def, support_conjCoeff]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun α _ ↦ by rw [coeff_conjCoeff, norm_star])

/-- Evaluating `conjCoeff P` at `star c` conjugates `eval c P`. -/
theorem eval_star_conjCoeff (c : σ → 𝕜) (P : MvPolynomial σ 𝕜) :
    MvPolynomial.eval (star c) (conjCoeff P) = star (MvPolynomial.eval c P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, star_mul', mul_comm]

/-- Evaluating `conjCoeff P` at `c` conjugates `eval (star c) P`. -/
theorem eval_conjCoeff_star (c : σ → 𝕜) (P : MvPolynomial σ 𝕜) :
    MvPolynomial.eval c (conjCoeff P) = star (MvPolynomial.eval (star c) P) := by
  simpa only [star_star] using eval_star_conjCoeff (star c) P

end ConjCoeff

section ConjVec
variable {d : ℕ}

/-- Coordinatewise complex conjugation $\overline{c}$ on `EuclideanSpace ℂ (Fin d)`. -/
noncomputable def conjVec (c : EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (star c.ofLp)

/-- Definitional expansion of `conjVec` via `WithLp.toLp 2 (star c.ofLp)`. -/
theorem conjVec_def (c : EuclideanSpace ℂ (Fin d)) :
    conjVec c = WithLp.toLp 2 (star c.ofLp) := rfl

/-- The `j`-th coordinate of `conjVec c` is `star (c j)`. -/
@[simp, grind =] theorem conjVec_apply (c : EuclideanSpace ℂ (Fin d)) (j : Fin d) :
    conjVec c j = star (c j) := rfl

/-- Unwrapping `ofLp` on `conjVec c` yields `star c.ofLp`. -/
theorem ofLp_conjVec (c : EuclideanSpace ℂ (Fin d)) : (conjVec c).ofLp = star c.ofLp := rfl

/-- `conjVec` is an involution on `EuclideanSpace ℂ (Fin d)`. -/
@[simp, grind =] theorem conjVec_conjVec (c : EuclideanSpace ℂ (Fin d)) :
    conjVec (conjVec c) = c := by ext j; simp

/-- `conjVec` maps `0` to `0`. -/
@[simp, grind =] theorem conjVec_zero : conjVec (0 : EuclideanSpace ℂ (Fin d)) = 0 := by ext j; simp

/-- `conjVec` preserves the Euclidean norm. -/
@[simp, grind =] theorem norm_conjVec (c : EuclideanSpace ℂ (Fin d)) : ‖conjVec c‖ = ‖c‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]; simp

/-- `conjVec c = 0` if and only if `c = 0`. -/
@[simp, grind =] theorem conjVec_eq_zero_iff {c : EuclideanSpace ℂ (Fin d)} :
    conjVec c = 0 ↔ c = 0 := by rw [← norm_eq_zero, norm_conjVec, norm_eq_zero]

end ConjVec

/-! ### 2. Multi-Index Partial Derivative -/

section PartialDeriv
variable {σ R : Type*} [CommSemiring R]

/-- Multi-index partial derivative $\partial^\alpha P = (X^\alpha)(D) P$ on `MvPolynomial σ R`. -/
noncomputable def partialDeriv (α : σ →₀ ℕ) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  MvPolynomial.diffOp (MvPolynomial.monomial α 1) P

/-- Definitional expansion of `partialDeriv` via `MvPolynomial.diffOp`. -/
theorem partialDeriv_def (α : σ →₀ ℕ) (P : MvPolynomial σ R) :
    partialDeriv α P = MvPolynomial.diffOp (MvPolynomial.monomial α 1) P := rfl

/-- Relation to Hasse derivatives:
$\partial^\alpha P = \alpha! \cdot \partial_{\mathrm{Hasse}}^\alpha P$. -/
theorem partialDeriv_eq_multiFactorial_smul_hasseDeriv (α : σ →₀ ℕ) (P : MvPolynomial σ R) :
    partialDeriv α P = MvPolynomial.multiFactorial α • MvPolynomial.hasseDeriv α P := by
  rw [partialDeriv_def, MvPolynomial.diffOp_monomial, one_smul, LinearMap.smul_apply]

/-- The zero-order partial derivative is the identity. -/
@[simp, grind =] theorem partialDeriv_zero (P : MvPolynomial σ R) : partialDeriv 0 P = P := by
  rw [partialDeriv_eq_multiFactorial_smul_hasseDeriv, MvPolynomial.multiFactorial_zero, one_smul,
    MvPolynomial.hasseDeriv_zero, LinearMap.id_apply]

/-- Every multi-index partial derivative maps `0` to `0`. -/
@[simp, grind =] theorem partialDeriv_zero_right (α : σ →₀ ℕ) :
    partialDeriv α (0 : MvPolynomial σ R) = 0 :=
  map_zero (MvPolynomial.diffOp (MvPolynomial.monomial α 1))

/-- `partialDeriv α` is additive in the polynomial argument. -/
theorem partialDeriv_add (α : σ →₀ ℕ) (P Q : MvPolynomial σ R) :
    partialDeriv α (P + Q) = partialDeriv α P + partialDeriv α Q :=
  map_add (MvPolynomial.diffOp (MvPolynomial.monomial α 1)) P Q

/-- `partialDeriv α` commutes with scalar multiplication. -/
theorem partialDeriv_smul (α : σ →₀ ℕ) (c : R) (P : MvPolynomial σ R) :
    partialDeriv α (c • P) = c • partialDeriv α P :=
  map_smul (MvPolynomial.diffOp (MvPolynomial.monomial α 1)) c P

/-- Single-coordinate order-`1` partial derivative agrees with `MvPolynomial.pderiv`. -/
@[simp, grind =] theorem partialDeriv_single_one (j : σ) (P : MvPolynomial σ R) :
    partialDeriv (Finsupp.single j 1) P = MvPolynomial.pderiv j P := by
  rw [partialDeriv_def, ← MvPolynomial.X, MvPolynomial.diffOp_X]; rfl

/-- Composition of multi-index partial derivatives:
$\partial^{\alpha + \beta} P = \partial^\alpha (\partial^\beta P)$. -/
theorem partialDeriv_add_index (α β : σ →₀ ℕ) (P : MvPolynomial σ R) :
    partialDeriv (α + β) P = partialDeriv α (partialDeriv β P) := by
  rw [partialDeriv_def, ← one_mul (1 : R), ← MvPolynomial.monomial_mul_monomial,
    MvPolynomial.diffOp_mul, mul_apply_eq_comp]; rfl

/-- `partialDeriv α` commutes with ring homomorphisms applied to coefficients. -/
theorem partialDeriv_map {S : Type*} [CommSemiring S] (f : R →+* S) (α : σ →₀ ℕ)
    (P : MvPolynomial σ R) :
    partialDeriv α (MvPolynomial.map f P) = MvPolynomial.map f (partialDeriv α P) := by
  rw [partialDeriv_eq_multiFactorial_smul_hasseDeriv,
    partialDeriv_eq_multiFactorial_smul_hasseDeriv, map_nsmul, MvPolynomial.hasseDeriv_map]

/-- If `P` is homogeneous of degree `k`, then `partialDeriv α P` is homogeneous of degree
`k - α.degree`. -/
theorem IsHomogeneous.partialDeriv {P : MvPolynomial σ R} {k : ℕ} (hP : P.IsHomogeneous k)
    (α : σ →₀ ℕ) : (partialDeriv α P).IsHomogeneous (k - α.degree) := by
  intro β hβ
  rw [partialDeriv_eq_multiFactorial_smul_hasseDeriv, ← Nat.cast_smul_eq_nsmul R,
    MvPolynomial.coeff_smul, MvPolynomial.hasseDeriv_coeff, smul_eq_mul] at hβ
  have hdeg : (β + α).degree = k := by
    rw [Finsupp.degree_eq_weight_one]
    exact hP (right_ne_zero_of_mul (right_ne_zero_of_mul hβ))
  rw [map_add] at hdeg
  have hβ1 : (Finsupp.weight 1) β = β.degree :=
    (DFunLike.congr_fun Finsupp.degree_eq_weight_one β).symm
  exact hβ1.trans (by omega)

/-- If `P.totalDegree < α.degree`, then `partialDeriv α P = 0`. -/
theorem partialDeriv_eq_zero_of_totalDegree_lt {α : σ →₀ ℕ} {P : MvPolynomial σ R}
    (h : P.totalDegree < α.degree) : partialDeriv α P = 0 := by
  rw [partialDeriv_eq_multiFactorial_smul_hasseDeriv]
  suffices MvPolynomial.hasseDeriv α P = 0 by rw [this, smul_zero]
  refine MvPolynomial.ext _ _ fun β ↦ ?_
  have hc : P.coeff (β + α) = 0 := by
    by_contra hne
    have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
    change (β + α).degree ≤ P.totalDegree at hle
    rw [map_add] at hle; omega
  simp [MvPolynomial.hasseDeriv_coeff, hc]

/-- If `P` is homogeneous of degree `k` and `k < α.degree`, then `partialDeriv α P = 0`. -/
theorem partialDeriv_eq_zero_of_isHomogeneous_of_lt {P : MvPolynomial σ R} {k : ℕ} {α : σ →₀ ℕ}
    (hP : P.IsHomogeneous k) (hk : k < α.degree) : partialDeriv α P = 0 :=
  partialDeriv_eq_zero_of_totalDegree_lt (hP.totalDegree_le.trans_lt hk)

/-- If the partial degree of `P` in variable `j` is strictly less than `α j`, then
`partialDeriv α P = 0`. -/
theorem partialDeriv_eq_zero_of_degreeOf_lt {α : σ →₀ ℕ} {P : MvPolynomial σ R} {j : σ}
    (h : P.degreeOf j < α j) : partialDeriv α P = 0 := by
  rw [partialDeriv_eq_multiFactorial_smul_hasseDeriv,
    MvPolynomial.hasseDeriv_eq_zero_of_degreeOf_lt h, smul_zero]

/-- Top-degree multi-index derivative of a degree-`k` homogeneous polynomial: when `α.degree = k`,
`partialDeriv α P = C (α! * P.coeff α)`. -/
theorem partialDeriv_eq_C_of_isHomogeneous_of_degree_eq {P : MvPolynomial σ R} {k : ℕ}
    {α : σ →₀ ℕ} (hP : P.IsHomogeneous k) (hα : α.degree = k) :
    partialDeriv α P = MvPolynomial.C ((MvPolynomial.multiFactorial α : R) * P.coeff α) := by
  classical
  refine MvPolynomial.ext _ _ fun β ↦ ?_
  rw [partialDeriv_eq_multiFactorial_smul_hasseDeriv, ← Nat.cast_smul_eq_nsmul R,
    MvPolynomial.coeff_smul, MvPolynomial.hasseDeriv_coeff, smul_eq_mul, MvPolynomial.coeff_C]
  by_cases hβ : β = 0
  · subst hβ; simp
  · rw [ite_eq_right (Ne.symm hβ)]
    obtain ⟨j, hj⟩ : ∃ j, β j ≠ 0 := by by_contra! h; exact hβ (Finsupp.ext h)
    have hpos : 0 < β.degree := by
      rw [Finsupp.degree_apply]
      exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨j, Finsupp.mem_support_iff.mpr hj, by omega⟩
    have hc : P.coeff (β + α) = 0 := by
      by_contra hc
      have hd : (β + α).degree = k := by rw [Finsupp.degree_eq_weight_one]; exact hP hc
      rw [map_add] at hd; omega
    rw [hc, mul_zero, mul_zero]

end PartialDeriv

/-- `partialDeriv α` commutes with `conjCoeff`. -/
theorem partialDeriv_conjCoeff {σ 𝕜 : Type*} [RCLike 𝕜] (α : σ →₀ ℕ) (P : MvPolynomial σ 𝕜) :
    partialDeriv α (conjCoeff P) = conjCoeff (partialDeriv α P) :=
  partialDeriv_map (starRingEnd 𝕜) α P

/-! ### 3. Apolar Inner Product, Fischer Adjointness, and Bombieri Norm -/

section ApolarAndBombieri
variable {σ 𝕜 : Type*} [RCLike 𝕜]

/-- Apolar inner product
$\langle P, Q \rangle_a = \sum_\alpha \alpha! c_\alpha(P) \overline{c_\alpha(Q)}$, linear in `P`
and conjugate-linear in `Q`. -/
noncomputable def apolarInner (P Q : MvPolynomial σ 𝕜) : 𝕜 := MvPolynomial.fischerInner Q P

/-- Definitional relation `apolarInner P Q = MvPolynomial.fischerInner Q P`. -/
theorem apolarInner_def (P Q : MvPolynomial σ 𝕜) :
    apolarInner P Q = MvPolynomial.fischerInner Q P := rfl

/-- Explicit monomial-sum expansion of `apolarInner P Q` over `P.support`. -/
theorem apolarInner_eq_sum (P Q : MvPolynomial σ 𝕜) :
    apolarInner P Q =
      ∑ α ∈ P.support, (MvPolynomial.multiFactorial α : 𝕜) * P.coeff α * star (Q.coeff α) := by
  classical
  let s := P.support ∪ Q.support
  rw [apolarInner_def, MvPolynomial.fischerInner_def,
    Finset.sum_subset (Finset.subset_union_right : Q.support ⊆ s)
      (fun α _ hα ↦ by rw [MvPolynomial.notMem_support_iff.mp hα, star_zero, mul_zero, zero_mul]),
    Finset.sum_subset (Finset.subset_union_left : P.support ⊆ s)
      (fun α _ hα ↦ by rw [MvPolynomial.notMem_support_iff.mp hα, mul_zero, zero_mul])]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `apolarInner` vanishes when its first argument is `0`. -/
@[simp, grind =] theorem apolarInner_zero_left (Q : MvPolynomial σ 𝕜) : apolarInner 0 Q = 0 :=
  MvPolynomial.fischerInner_zero_right Q

/-- `apolarInner` vanishes when its second argument is `0`. -/
@[simp, grind =] theorem apolarInner_zero_right (P : MvPolynomial σ 𝕜) : apolarInner P 0 = 0 :=
  MvPolynomial.fischerInner_zero_left P

/-- Additivity of `apolarInner` in its first argument. -/
theorem apolarInner_add_left (P₁ P₂ Q : MvPolynomial σ 𝕜) :
    apolarInner (P₁ + P₂) Q = apolarInner P₁ Q + apolarInner P₂ Q :=
  MvPolynomial.fischerInner_add_right Q P₁ P₂

/-- Additivity of `apolarInner` in its second argument. -/
theorem apolarInner_add_right (P Q₁ Q₂ : MvPolynomial σ 𝕜) :
    apolarInner P (Q₁ + Q₂) = apolarInner P Q₁ + apolarInner P Q₂ :=
  MvPolynomial.fischerInner_add_left Q₁ Q₂ P

/-- Linearity of `apolarInner` in its first argument. -/
theorem apolarInner_smul_left (c : 𝕜) (P Q : MvPolynomial σ 𝕜) :
    apolarInner (c • P) Q = c * apolarInner P Q :=
  MvPolynomial.fischerInner_smul_right c Q P

/-- Conjugate-linearity of `apolarInner` in its second argument. -/
theorem apolarInner_smul_right (c : 𝕜) (P Q : MvPolynomial σ 𝕜) :
    apolarInner P (c • Q) = star c * apolarInner P Q :=
  MvPolynomial.fischerInner_smul_left c Q P

/-- Conjugate symmetry of `apolarInner`. -/
theorem apolarInner_conj_symm (P Q : MvPolynomial σ 𝕜) :
    star (apolarInner Q P) = apolarInner P Q :=
  MvPolynomial.fischerInner_conj_symm Q P

/-- Self-pairing under `apolarInner` equals the squared Fischer/apolar norm coerced to `𝕜`. -/
theorem apolarInner_self_eq_fischerNorm_sq (P : MvPolynomial σ 𝕜) :
    apolarInner P P = ((MvPolynomial.fischerNorm P ^ 2 : ℝ) : 𝕜) :=
  MvPolynomial.fischerInner_self_eq_fischerNorm_sq P

/-- Fischer multiplication-differentiation adjointness for `MvPolynomial.fischerInner`:
$\langle p \cdot f, g \rangle_F = \langle f, p^*(D) g \rangle_F$. -/
theorem fischerInner_mul_left' (p f g : MvPolynomial σ 𝕜) :
    MvPolynomial.fischerInner (p * f) g =
      MvPolynomial.fischerInner f (MvPolynomial.diffOp (conjCoeff p) g) := by
  have hbilin (a b c : MvPolynomial σ 𝕜) :
      MvPolynomial.fischerBilin σ 𝕜 (a * b) c =
        MvPolynomial.fischerBilin σ 𝕜 b (MvPolynomial.diffOp a c) := by
    rw [← MvPolynomial.constantCoeff_diffOp_eq_fischerBilin,
      ← MvPolynomial.constantCoeff_diffOp_eq_fischerBilin, mul_comm a b,
      MvPolynomial.diffOp_mul, mul_apply_eq_comp]
  rw [MvPolynomial.fischerInner_eq_fischerBilin_map_conj, map_mul, ← conjCoeff_def, hbilin,
    ← MvPolynomial.fischerInner_eq_fischerBilin_map_conj]

/-- Fischer adjointness for the apolar inner product:
$\langle Q^*(D) f, g \rangle_a = \langle f, Q \cdot g \rangle_a$. -/
theorem apolarInner_diffOp_conjCoeff_left (Q f g : MvPolynomial σ 𝕜) :
    apolarInner (MvPolynomial.diffOp (conjCoeff Q) f) g = apolarInner f (Q * g) :=
  (fischerInner_mul_left' Q g f).symm

/-- Dual Fischer adjointness $\langle Q(D) f, g \rangle_a = \langle f, Q^* \cdot g \rangle_a$. -/
theorem apolarInner_diffOp_left (Q f g : MvPolynomial σ 𝕜) :
    apolarInner (MvPolynomial.diffOp Q f) g = apolarInner f (conjCoeff Q * g) := by
  simpa only [conjCoeff_conjCoeff] using apolarInner_diffOp_conjCoeff_left (conjCoeff Q) f g

/-- Bombieri norm $[f]_B = (m!)^{-1/2} \|f\|_a$ at degree parameter `m`. -/
noncomputable def bombieriNorm (m : ℕ) (f : MvPolynomial σ 𝕜) : ℝ :=
  (Real.sqrt (m.factorial : ℝ))⁻¹ * MvPolynomial.fischerNorm f

/-- Definitional expansion of `bombieriNorm`. -/
theorem bombieriNorm_def (m : ℕ) (f : MvPolynomial σ 𝕜) :
    bombieriNorm m f = (Real.sqrt (m.factorial : ℝ))⁻¹ * MvPolynomial.fischerNorm f := rfl

/-- `bombieriNorm` is nonnegative. -/
theorem bombieriNorm_nonneg (m : ℕ) (f : MvPolynomial σ 𝕜) : 0 ≤ bombieriNorm m f := by
  rw [bombieriNorm_def]; positivity [MvPolynomial.fischerNorm_nonneg f]

/-- `bombieriNorm` of `0` is `0`. -/
@[simp, grind =] theorem bombieriNorm_zero_right (m : ℕ) :
    bombieriNorm m (0 : MvPolynomial σ 𝕜) = 0 := by simp [bombieriNorm_def]

/-- Squared Bombieri norm identity: $[f]_B^2 = (m!)^{-1} \|f\|_a^2$. -/
theorem bombieriNorm_sq (m : ℕ) (f : MvPolynomial σ 𝕜) :
    bombieriNorm m f ^ 2 = (m.factorial : ℝ)⁻¹ * MvPolynomial.fischerNorm f ^ 2 := by
  rw [bombieriNorm_def, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

end ApolarAndBombieri

/-! ### 4. Newman–Shapiro Identity and Bombieri's Inequality -/

section NewmanShapiro

private lemma diffOp_mul_X {σ R : Type*} [CommSemiring R] (S Q : MvPolynomial σ R) (i : σ) :
    MvPolynomial.diffOp S (MvPolynomial.X i * Q) =
      MvPolynomial.X i * MvPolynomial.diffOp S Q +
        MvPolynomial.diffOp (MvPolynomial.pderiv i S) Q := by
  induction S using MvPolynomial.induction_on generalizing Q with
  | C a =>
    rw [MvPolynomial.diffOp_C, LinearMap.smul_apply, LinearMap.smul_apply,
      show (1 : Module.End R (MvPolynomial σ R)) = LinearMap.id from rfl,
      LinearMap.id_apply, LinearMap.id_apply, MvPolynomial.pderiv_C, map_zero,
      LinearMap.zero_apply, add_zero, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
    ring
  | add S₁ S₂ ih₁ ih₂ =>
    simp only [map_add, LinearMap.add_apply, ih₁, ih₂, mul_add]; abel
  | mul_X S j ih =>
    have hcomm_X : MvPolynomial.diffOp (MvPolynomial.pderiv i (MvPolynomial.X j)) Q =
        Q * MvPolynomial.pderiv j (MvPolynomial.X i) := by
      classical
      rw [MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
      rcases eq_or_ne j i with rfl | hij
      · simp
      · simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne (Ne.symm hij)]
    have hcomm_op : MvPolynomial.diffOp (MvPolynomial.pderiv i S)
          (MvPolynomial.diffOp (MvPolynomial.X j) Q) =
        MvPolynomial.diffOp (MvPolynomial.X j)
          (MvPolynomial.diffOp (MvPolynomial.pderiv i S) Q) := by
      have hop := congrArg (fun L : Module.End R (MvPolynomial σ R) ↦ L Q)
        (show MvPolynomial.diffOp (MvPolynomial.pderiv i S * MvPolynomial.X j) =
          MvPolynomial.diffOp (MvPolynomial.X j * MvPolynomial.pderiv i S) by
            rw [mul_comm])
      simpa only [MvPolynomial.diffOp_mul, mul_apply_eq_comp] using hop
    calc MvPolynomial.diffOp (S * MvPolynomial.X j) (MvPolynomial.X i * Q)
        = MvPolynomial.diffOp S (MvPolynomial.pderiv j (MvPolynomial.X i * Q)) := by
          rw [MvPolynomial.diffOp_mul, mul_apply_eq_comp, MvPolynomial.diffOp_X]; rfl
      _ = MvPolynomial.diffOp S (MvPolynomial.X i * MvPolynomial.diffOp (MvPolynomial.X j) Q +
            MvPolynomial.diffOp (MvPolynomial.pderiv i (MvPolynomial.X j)) Q) := by
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ← hcomm_X, MvPolynomial.diffOp_X]; rfl
      _ = MvPolynomial.X i * MvPolynomial.diffOp (S * MvPolynomial.X j) Q +
            MvPolynomial.diffOp (MvPolynomial.pderiv i (S * MvPolynomial.X j)) Q := by
          rw [map_add, ih, hcomm_op, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add,
            LinearMap.add_apply, MvPolynomial.diffOp_mul, MvPolynomial.diffOp_mul,
            MvPolynomial.diffOp_mul, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp]
          abel_nf

private lemma partialDeriv_X_mul {σ R : Type*} [CommSemiring R] (δ : σ →₀ ℕ) (i : σ)
    (P : MvPolynomial σ R) :
    partialDeriv δ (MvPolynomial.X i * P) =
      MvPolynomial.X i * partialDeriv δ P +
        (δ i : R) • partialDeriv (δ - Finsupp.single i 1) P := by
  rw [partialDeriv_def, diffOp_mul_X, ← partialDeriv_def, MvPolynomial.pderiv_monomial, one_mul,
    show MvPolynomial.monomial (δ - Finsupp.single i 1) (δ i : R) =
      (δ i : R) • MvPolynomial.monomial (δ - Finsupp.single i 1) 1 by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one],
    map_smul, LinearMap.smul_apply, ← partialDeriv_def]

private lemma partialDeriv_eq_zero_of_notMem_biUnion_Iic {σ R : Type*} [CommSemiring R]
    [DecidableEq σ] {R_poly : MvPolynomial σ R} {γ : σ →₀ ℕ}
    (hγ : γ ∉ R_poly.support.biUnion Finset.Iic) : partialDeriv γ R_poly = 0 := by
  rw [partialDeriv_eq_multiFactorial_smul_hasseDeriv]
  suffices MvPolynomial.hasseDeriv γ R_poly = 0 by rw [this, smul_zero]
  refine MvPolynomial.ext _ _ fun β ↦ ?_
  have hc : R_poly.coeff (β + γ) = 0 := by
    by_contra hne
    exact hγ (Finset.mem_biUnion.mpr ⟨β + γ, MvPolynomial.mem_support_iff.mpr hne,
      Finset.mem_Iic.mpr le_add_self⟩)
  simp [MvPolynomial.hasseDeriv_coeff, hc]

/-- Operator Leibniz rule for `MvPolynomial.diffOp R (P * Q)` over any finite multi-index set `s`
outside which all partial derivatives of `R` vanish. -/
theorem diffOp_mul_eq_sum_of_support {σ 𝕜 : Type*} [RCLike 𝕜] (R P Q : MvPolynomial σ 𝕜)
    {s : Finset (σ →₀ ℕ)} (hs : ∀ γ, γ ∉ s → partialDeriv γ R = 0) :
    MvPolynomial.diffOp R (P * Q) =
      ∑ γ ∈ s, ((MvPolynomial.multiFactorial γ : 𝕜)⁻¹) •
        (partialDeriv γ P * MvPolynomial.diffOp (partialDeriv γ R) Q) := by
  classical
  let I_R : Finset (σ →₀ ℕ) := R.support.biUnion Finset.Iic
  have hsum_eq : (∑ γ ∈ s, ((MvPolynomial.multiFactorial γ : 𝕜)⁻¹) •
        (partialDeriv γ P * MvPolynomial.diffOp (partialDeriv γ R) Q)) =
      ∑ γ ∈ I_R, ((MvPolynomial.multiFactorial γ : 𝕜)⁻¹) •
        (partialDeriv γ P * MvPolynomial.diffOp (partialDeriv γ R) Q) := by
    rw [Finset.sum_subset (Finset.subset_union_left : s ⊆ s ∪ I_R)
        (fun γ _ hγ ↦ by rw [hs γ hγ, map_zero, LinearMap.zero_apply, mul_zero, smul_zero]),
      Finset.sum_subset (Finset.subset_union_right : I_R ⊆ s ∪ I_R)
        (fun γ _ hγ ↦ by
          rw [partialDeriv_eq_zero_of_notMem_biUnion_Iic hγ, map_zero, LinearMap.zero_apply,
            mul_zero, smul_zero])]
  rw [hsum_eq]
  clear hs hsum_eq s
  induction P using MvPolynomial.induction_on generalizing Q with
  | C a =>
    rw [MvPolynomial.C_mul', map_smul]
    by_cases hR0 : 0 ∈ I_R
    · rw [← Finset.add_sum_erase _ _ hR0, partialDeriv_zero, partialDeriv_zero,
        MvPolynomial.multiFactorial_zero, Nat.cast_one, inv_one, one_smul, MvPolynomial.C_mul']
      suffices ∑ γ ∈ I_R.erase 0, ((MvPolynomial.multiFactorial γ : 𝕜)⁻¹) •
          (partialDeriv γ (MvPolynomial.C a) * MvPolynomial.diffOp (partialDeriv γ R) Q) = 0 by
        rw [this, add_zero]
      refine Finset.sum_eq_zero fun γ hγ ↦ ?_
      rw [partialDeriv_eq_multiFactorial_smul_hasseDeriv,
        MvPolynomial.hasseDeriv_C (Finset.ne_of_mem_erase hγ), smul_zero, zero_mul, smul_zero]
    · have hR : R = 0 := by
        simpa only [partialDeriv_zero] using partialDeriv_eq_zero_of_notMem_biUnion_Iic hR0
      simp [I_R, hR]
  | add P₁ P₂ ih₁ ih₂ =>
    rw [add_mul, map_add, ih₁, ih₂, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun γ _ ↦ by rw [partialDeriv_add, add_mul, smul_add]
  | mul_X P i ih =>
    rw [mul_assoc, ih (MvPolynomial.X i * Q)]
    simp_rw [diffOp_mul_X, ← partialDeriv_single_one, ← partialDeriv_add_index,
      add_comm (Finsupp.single i 1), mul_add, smul_add, Finset.sum_add_distrib]
    have hfirst : (∑ γ ∈ I_R, ((MvPolynomial.multiFactorial γ : 𝕜)⁻¹) •
          (partialDeriv γ P * (MvPolynomial.X i * MvPolynomial.diffOp (partialDeriv γ R) Q))) =
        ∑ δ ∈ I_R, ((MvPolynomial.multiFactorial δ : 𝕜)⁻¹) •
          ((MvPolynomial.X i * partialDeriv δ P) * MvPolynomial.diffOp (partialDeriv δ R) Q) :=
      Finset.sum_congr rfl fun δ _ ↦ by congr 1; ring
    have hsecond : (∑ γ ∈ I_R, ((MvPolynomial.multiFactorial γ : 𝕜)⁻¹) •
          (partialDeriv γ P * MvPolynomial.diffOp (partialDeriv (γ + Finsupp.single i 1) R) Q)) =
        ∑ δ ∈ I_R, ((MvPolynomial.multiFactorial δ : 𝕜)⁻¹) •
          (((δ i : 𝕜) • partialDeriv (δ - Finsupp.single i 1) P) *
            MvPolynomial.diffOp (partialDeriv δ R) Q) := by
      let S₁ := I_R.filter (fun γ ↦ γ + Finsupp.single i 1 ∈ I_R)
      let S₂ := I_R.filter (fun δ ↦ δ i ≠ 0)
      have h1 : (∑ γ ∈ I_R, ((MvPolynomial.multiFactorial γ : 𝕜)⁻¹) •
            (partialDeriv γ P * MvPolynomial.diffOp (partialDeriv (γ + Finsupp.single i 1) R) Q)) =
          ∑ γ ∈ S₁, ((MvPolynomial.multiFactorial γ : 𝕜)⁻¹) •
            (partialDeriv γ P * MvPolynomial.diffOp (partialDeriv (γ + Finsupp.single i 1) R) Q) :=
        (Finset.sum_subset (Finset.filter_subset _ _) fun γ hγ hnot ↦ by
          have hout : γ + Finsupp.single i 1 ∉ I_R := fun hm ↦
            hnot (Finset.mem_filter.mpr ⟨hγ, hm⟩)
          rw [partialDeriv_eq_zero_of_notMem_biUnion_Iic hout, map_zero, LinearMap.zero_apply,
            mul_zero, smul_zero]).symm
      have h2 : (∑ δ ∈ I_R, ((MvPolynomial.multiFactorial δ : 𝕜)⁻¹) •
            (((δ i : 𝕜) • partialDeriv (δ - Finsupp.single i 1) P) *
              MvPolynomial.diffOp (partialDeriv δ R) Q)) =
          ∑ δ ∈ S₂, ((MvPolynomial.multiFactorial δ : 𝕜)⁻¹) •
            (((δ i : 𝕜) • partialDeriv (δ - Finsupp.single i 1) P) *
              MvPolynomial.diffOp (partialDeriv δ R) Q) :=
        (Finset.sum_subset (Finset.filter_subset _ _) fun δ hδ hnot ↦ by
          have h0 : δ i = 0 := by
            by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hδ, hne⟩)
          simp [h0]).symm
      rw [h1, h2]
      refine Finset.sum_nbij' (fun γ ↦ γ + Finsupp.single i 1) (fun δ ↦ δ - Finsupp.single i 1)
        (fun γ hγ ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hγ).2, by simp⟩)
        (fun δ hδ ↦ ?_) (fun γ _ ↦ add_tsub_cancel_right γ (Finsupp.single i 1))
        (fun δ hδ ↦ tsub_add_cancel_of_le
          (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finset.mem_filter.mp hδ).2)))
        (fun γ _ ↦ ?_)
      · rcases Finset.mem_filter.mp hδ with ⟨hδ_mem, hδi⟩
        have hle : Finsupp.single i 1 ≤ δ := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hδi)
        rcases Finset.mem_biUnion.mp hδ_mem with ⟨μ, hμ, hδμ⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨μ, hμ,
            Finset.mem_Iic.mpr (tsub_le_self.trans (Finset.mem_Iic.mp hδμ))⟩,
          by rwa [tsub_add_cancel_of_le hle]⟩
      · rw [add_tsub_cancel_right, MvPolynomial.multiFactorial_add_single,
          Finsupp.add_apply, Finsupp.single_eq_same, smul_mul_assoc, smul_smul]
        congr 1
        have hpos : ((γ i + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        rw [Nat.cast_mul, mul_inv, mul_comm (((γ i + 1 : ℕ) : 𝕜)⁻¹), mul_assoc,
          inv_mul_cancel₀ hpos, mul_one]
    rw [hfirst, hsecond, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [← smul_add, ← add_mul, ← partialDeriv_X_mul, mul_comm P (MvPolynomial.X i)]

/-- **Newman–Shapiro identity** (general finite support form): for any finite set `s` containing all
`γ` with `partialDeriv γ (conjCoeff P) ≠ 0`,
$\|P \cdot Q\|_a^2 = \sum_{\gamma \in s} (\gamma!)^{-1} \|(\partial^\gamma P^*)(D) Q\|_a^2$. -/
theorem fischerNorm_mul_sq_eq_sum_of_support {σ 𝕜 : Type*} [RCLike 𝕜]
    (P Q : MvPolynomial σ 𝕜) {s : Finset (σ →₀ ℕ)}
    (hs : ∀ γ, γ ∉ s → partialDeriv γ (conjCoeff P) = 0) :
    MvPolynomial.fischerNorm (P * Q) ^ 2 =
      ∑ γ ∈ s, ((MvPolynomial.multiFactorial γ : ℝ)⁻¹) *
        MvPolynomial.fischerNorm (MvPolynomial.diffOp (partialDeriv γ (conjCoeff P)) Q) ^ 2 := by
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [← apolarInner_self_eq_fischerNorm_sq, ← apolarInner_diffOp_conjCoeff_left P (P * Q) Q,
    diffOp_mul_eq_sum_of_support (conjCoeff P) P Q hs]
  have hsum_left (t : Finset (σ →₀ ℕ)) (f : (σ →₀ ℕ) → MvPolynomial σ 𝕜)
      (g : MvPolynomial σ 𝕜) :
      apolarInner (∑ x ∈ t, f x) g = ∑ x ∈ t, apolarInner (f x) g := by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.sum_insert ha, apolarInner_add_left, ih, Finset.sum_insert ha]
  rw [hsum_left s, RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  set S := MvPolynomial.diffOp (partialDeriv γ (conjCoeff P)) Q
  have hadj : apolarInner (partialDeriv γ P * S) Q =
      ((MvPolynomial.fischerNorm S ^ 2 : ℝ) : 𝕜) := by
    rw [← apolarInner_conj_symm, ← apolarInner_diffOp_conjCoeff_left, ← partialDeriv_conjCoeff,
      show MvPolynomial.diffOp (partialDeriv γ (conjCoeff P)) Q = S from rfl,
      apolarInner_self_eq_fischerNorm_sq, RCLike.star_def, RCLike.conj_ofReal]
  rw [apolarInner_smul_left, hadj, RCLike.ofReal_mul, RCLike.ofReal_inv, RCLike.ofReal_natCast]

/-- **Newman–Shapiro identity** (bounded-degree `Fin d` antidiagonal form): when
`P.totalDegree ≤ k`, summing over all multi-indices `γ : Fin d →₀ ℕ` of degree `≤ k` yields
$\|P \cdot Q\|_a^2 = \sum_{|\gamma| \le k} (\gamma!)^{-1} \|(\partial^\gamma P^*)(D) Q\|_a^2$. -/
theorem fischerNorm_mul_sq_eq_sum_antidiag {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {P : MvPolynomial (Fin d) 𝕜} (Q : MvPolynomial (Fin d) 𝕜) {k : ℕ} (hP : P.totalDegree ≤ k) :
    MvPolynomial.fischerNorm (P * Q) ^ 2 =
      ∑ γ ∈ (Finset.range (k + 1)).biUnion ((Finset.univ : Finset (Fin d)).finsuppAntidiag ·),
        ((MvPolynomial.multiFactorial γ : ℝ)⁻¹) *
          MvPolynomial.fischerNorm (MvPolynomial.diffOp (partialDeriv γ (conjCoeff P)) Q) ^ 2 := by
  refine fischerNorm_mul_sq_eq_sum_of_support P Q fun γ hγ ↦ ?_
  apply partialDeriv_eq_zero_of_totalDegree_lt
  rw [totalDegree_conjCoeff]
  have hnot : γ.degree ∉ Finset.range (k + 1) := fun hmem ↦
    hγ (Finset.mem_biUnion.mpr ⟨γ.degree, hmem,
      Finset.mem_finsuppAntidiag.mpr ⟨(Finsupp.degree_eq_sum γ).symm, Finset.subset_univ _⟩⟩)
  rw [Finset.mem_range] at hnot
  omega

/-- **Bombieri's inequality** in apolar/Fischer norm: if `P` is homogeneous of degree `k`, then
`‖P‖_a * ‖Q‖_a ≤ ‖P * Q‖_a` for every polynomial `Q`. -/
theorem fischerNorm_mul_ge_of_isHomogeneous {σ 𝕜 : Type*} [RCLike 𝕜] {P : MvPolynomial σ 𝕜}
    {k : ℕ} (hP : P.IsHomogeneous k) (Q : MvPolynomial σ 𝕜) :
    MvPolynomial.fischerNorm P * MvPolynomial.fischerNorm Q ≤ MvPolynomial.fischerNorm (P * Q) := by
  classical
  let s : Finset (σ →₀ ℕ) := (conjCoeff P).support.biUnion Finset.Iic
  have hsub : P.support ⊆ s := fun γ hγ ↦
    Finset.mem_biUnion.mpr ⟨γ, by rwa [support_conjCoeff], Finset.mem_Iic.mpr le_rfl⟩
  have hsq : (MvPolynomial.fischerNorm P * MvPolynomial.fischerNorm Q) ^ 2 ≤
      MvPolynomial.fischerNorm (P * Q) ^ 2 := by
    rw [fischerNorm_mul_sq_eq_sum_of_support P Q
      (fun _ hγ ↦ partialDeriv_eq_zero_of_notMem_biUnion_Iic hγ)]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
    have hPstar : (conjCoeff P).IsHomogeneous k := isHomogeneous_conjCoeff_iff.mpr hP
    have hterm : ∀ γ ∈ P.support,
        ((MvPolynomial.multiFactorial γ : ℝ)⁻¹) *
          MvPolynomial.fischerNorm (MvPolynomial.diffOp (partialDeriv γ (conjCoeff P)) Q) ^ 2 =
        ((MvPolynomial.multiFactorial γ : ℝ) * ‖P.coeff γ‖ ^ 2) *
          MvPolynomial.fischerNorm Q ^ 2 := by
      intro γ hγ
      have hdeg : γ.degree = k := by
        rw [Finsupp.degree_eq_weight_one]; exact hP (MvPolynomial.mem_support_iff.mp hγ)
      rw [partialDeriv_eq_C_of_isHomogeneous_of_degree_eq hPstar hdeg, MvPolynomial.diffOp_C,
        LinearMap.smul_apply,
        show (1 : Module.End 𝕜 (MvPolynomial σ 𝕜)) Q = Q from rfl,
        MvPolynomial.fischerNorm_smul, coeff_conjCoeff, norm_mul, RCLike.norm_natCast, norm_star,
        mul_pow, mul_pow]
      have hfac : (MvPolynomial.multiFactorial γ : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (MvPolynomial.multiFactorial_ne_zero γ)
      field_simp [hfac]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, mul_pow, MvPolynomial.fischerNorm_def,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  exact (abs_le_of_sq_le_sq' hsq (MvPolynomial.fischerNorm_nonneg (P * Q))).2

/-- **Bombieri's inequality** in Bombieri norm: for `P` homogeneous of degree `k`,
$\frac{\sqrt{k! \, m!}}{\sqrt{(k + m)!}} [P]_B [f]_B \le [P \cdot f]_B$. -/
theorem bombieriNorm_mul_ge_of_isHomogeneous {σ 𝕜 : Type*} [RCLike 𝕜] {P : MvPolynomial σ 𝕜}
    {k : ℕ} (hP : P.IsHomogeneous k) (m : ℕ) (f : MvPolynomial σ 𝕜) :
    (Real.sqrt ((k.factorial * m.factorial : ℕ) : ℝ) /
      Real.sqrt ((k + m).factorial : ℝ)) * bombieriNorm k P * bombieriNorm m f ≤
      bombieriNorm (k + m) (P * f) := by
  have hk_ne : Real.sqrt (k.factorial : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))
  have hm_ne : Real.sqrt (m.factorial : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos m))
  rw [bombieriNorm_def, bombieriNorm_def, bombieriNorm_def, Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), div_eq_mul_inv]
  have hsimp : Real.sqrt (k.factorial : ℝ) * Real.sqrt (m.factorial : ℝ) *
      (Real.sqrt ((k + m).factorial : ℝ))⁻¹ *
      ((Real.sqrt (k.factorial : ℝ))⁻¹ * MvPolynomial.fischerNorm P) *
      ((Real.sqrt (m.factorial : ℝ))⁻¹ * MvPolynomial.fischerNorm f) =
      (Real.sqrt ((k + m).factorial : ℝ))⁻¹ *
        (MvPolynomial.fischerNorm P * MvPolynomial.fischerNorm f) := by
    field_simp [hk_ne, hm_ne]
  rw [hsimp]
  exact mul_le_mul_of_nonneg_left (fischerNorm_mul_ge_of_isHomogeneous hP f) (by positivity)

end NewmanShapiro

/-! ### 5. Bargmann–Segal Integral Identity -/

section BargmannSegal

private lemma volume_preserving_ofLp_complex (d : ℕ) :
    MeasurePreserving (@WithLp.ofLp 2 (Fin d → ℂ))
      (volume : Measure (EuclideanSpace ℂ (Fin d))) (volume : Measure (Fin d → ℂ)) := by
  let e₂ := (TauCeti.complexToRealEuclidean (Fin d)).toHomeomorph.toMeasurableEquiv
  have h₁ := (MvPolynomial.complexToRealEuclidean d).measurePreserving
  have h₂ := (TauCeti.volume_preserving_complexToRealEuclidean (ι := Fin d)).symm e₂
  refine (h₂.comp h₁).congr (MeasurableEquiv.toLp 2 (Fin d → ℂ)).symm.measurable
    (Filter.Eventually.of_forall fun z ↦ ?_)
  ext r; simp [e₂, TauCeti.complexToRealEuclidean_symm_apply, Complex.re_add_im]

private lemma properComplexGaussianPDFReal_zero_one_ofLp {d : ℕ} (z : EuclideanSpace ℂ (Fin d)) :
    TauCeti.Probability.properComplexGaussianPDFReal (0 : Fin d → ℂ) 1 z.ofLp =
      (Real.pi ^ d)⁻¹ * Real.exp (-‖z‖ ^ 2) := by
  rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef 0 z.ofLp Matrix.PosDef.one]
  have hquad : (star (z.ofLp - 0) ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℂ)⁻¹ *ᵥ (z.ofLp - 0)).re =
      ‖z‖ ^ 2 := by
    rw [sub_zero, inv_one, Matrix.one_mulVec, EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.re_sum,
      Complex.ofReal_re, ← Complex.ofReal_pow]
  rw [hquad, Fintype.card_fin, Matrix.det_one, Complex.one_re, mul_one, div_eq_inv_mul]

/-- Bochner integrability of $z \mapsto P(z) \overline{Q(z)} e^{-\|z\|^2}$ against Lebesgue volume
on `EuclideanSpace ℂ (Fin d)`. -/
theorem integrable_eval_mul_conj_eval_exp_neg_norm_sq {d : ℕ} (P Q : MvPolynomial (Fin d) ℂ) :
    Integrable (fun z : EuclideanSpace ℂ (Fin d) ↦
      MvPolynomial.eval (z : Fin d → ℂ) P * star (MvPolynomial.eval (z : Fin d → ℂ) Q) *
        Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ))) volume := by
  have hint_gauss : Integrable (fun w : Fin d → ℂ ↦ star (MvPolynomial.eval w Q) *
      MvPolynomial.eval w P) (TauCeti.Probability.properComplexGaussianMeasure 0 1) := by
    rw [← MvPolynomial.bargmannFockMeasure_eq_properComplexGaussianMeasure]
    exact MvPolynomial.integrable_star_eval_mul_eval_bargmannFockMeasure Q P
  rw [TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0 Matrix.PosDef.one,
    integrable_withDensity_iff_integrable_smul'
      (TauCeti.Probability.measurable_properComplexGaussianPDF 0 1)
      (Filter.Eventually.of_forall fun w ↦
        (TauCeti.Probability.properComplexGaussianPDF_ne_top 0 1 w).lt_top)] at hint_gauss
  have hint_euc := ((volume_preserving_ofLp_complex d).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℂ)).symm.measurableEmbedding).mpr hint_gauss
  refine (hint_euc.const_mul ((Real.pi : ℂ) ^ d)).congr (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only [Function.comp_def]
  rw [TauCeti.Probability.toReal_properComplexGaussianPDF,
    properComplexGaussianPDFReal_zero_one_ofLp, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_exp, Complex.ofReal_neg]
  have hpi : ((Real.pi : ℂ) ^ d) ≠ 0 := pow_ne_zero d (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  field_simp [hpi]

/-- Bochner integrability of $z \mapsto \|P(z)\|^2 e^{-\|z\|^2}$ against Lebesgue volume on
`EuclideanSpace ℂ (Fin d)`. -/
theorem integrable_norm_eval_sq_exp_neg_norm_sq {d : ℕ} (P : MvPolynomial (Fin d) ℂ) :
    Integrable (fun z : EuclideanSpace ℂ (Fin d) ↦
      ‖MvPolynomial.eval (z : Fin d → ℂ) P‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) volume := by
  refine (Complex.reCLM.integrable_comp
    (integrable_eval_mul_conj_eval_exp_neg_norm_sq P P)).congr
    (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only [Function.comp_def, Complex.reCLM_apply]
  rw [Complex.star_def, mul_comm (MvPolynomial.eval _ P), Complex.conj_mul', ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **Bargmann–Segal integral identity** for the apolar inner product:
$\langle P, Q \rangle_a = \pi^{-d} \int_{\mathbb{C}^d} P(z) \overline{Q(z)} e^{-\|z\|^2} \, dz$. -/
theorem apolarInner_eq_bargmannIntegral {d : ℕ} (P Q : MvPolynomial (Fin d) ℂ) :
    apolarInner P Q =
      ((Real.pi : ℂ) ^ d)⁻¹ * ∫ z : EuclideanSpace ℂ (Fin d),
        MvPolynomial.eval (z : Fin d → ℂ) P * star (MvPolynomial.eval (z : Fin d → ℂ) Q) *
          Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ)) := by
  rw [apolarInner_def, ← MvPolynomial.integral_star_eval_mul_eval_properComplexGaussianMeasure,
    TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0 Matrix.PosDef.one,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_properComplexGaussianPDF 0 1)
      (Filter.Eventually.of_forall fun w ↦
        (TauCeti.Probability.properComplexGaussianPDF_ne_top 0 1 w).lt_top),
    ← (volume_preserving_ofLp_complex d).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℂ)).symm.measurableEmbedding,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [TauCeti.Probability.toReal_properComplexGaussianPDF,
    properComplexGaussianPDFReal_zero_one_ofLp, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_exp, Complex.ofReal_neg]
  ring

/-- **Bargmann–Segal norm identity** for the apolar/Fischer norm:
$\|P\|_a^2 = \pi^{-d} \int_{\mathbb{C}^d} |P(z)|^2 e^{-\|z\|^2} \, dz$. -/
theorem fischerNorm_sq_eq_bargmannIntegral {d : ℕ} (P : MvPolynomial (Fin d) ℂ) :
    MvPolynomial.fischerNorm P ^ 2 =
      (Real.pi ^ d)⁻¹ * ∫ z : EuclideanSpace ℂ (Fin d),
        ‖MvPolynomial.eval (z : Fin d → ℂ) P‖ ^ 2 * Real.exp (-‖z‖ ^ 2) := by
  apply RCLike.ofReal_injective (K := ℂ)
  rw [← apolarInner_self_eq_fischerNorm_sq, apolarInner_eq_bargmannIntegral P P,
    RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
    ← integral_complex_ofReal]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_); dsimp only
  rw [Complex.star_def, mul_comm (MvPolynomial.eval _ P), Complex.conj_mul']
  push_cast; rfl

end BargmannSegal

/-! ### 6. Extremal Quantities, Reznick's Identity, Beauzamy's Bound, and $l(P)$ -/

section ExtremalAndKS

private lemma isHomogeneous_smul_poly {σ R : Type*} [CommSemiring R] {n : ℕ} (c : R)
    {f : MvPolynomial σ R} (hf : f.IsHomogeneous n) : (c • f).IsHomogeneous n :=
  (MvPolynomial.mem_homogeneousSubmodule n _).mp
    (Submodule.smul_mem _ c ((MvPolynomial.mem_homogeneousSubmodule n _).mpr hf))

private lemma smul_monomial_one_eq {σ R : Type*} [CommSemiring R] (c : R) (α : σ →₀ ℕ) :
    c • (MvPolynomial.monomial α 1 : MvPolynomial σ R) = MvPolynomial.monomial α c := by
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul_monomial, mul_one]

/-- Fischer norm of a single monomial: `‖monomial α c‖_a = √(α!) * ‖c‖`. -/
theorem fischerNorm_monomial {σ 𝕜 : Type*} [RCLike 𝕜] (α : σ →₀ ℕ) (c : 𝕜) :
    MvPolynomial.fischerNorm (MvPolynomial.monomial α c) =
      Real.sqrt (MvPolynomial.multiFactorial α : ℝ) * ‖c‖ := by
  classical
  have hsq : MvPolynomial.fischerNorm (MvPolynomial.monomial α c) ^ 2 =
      (MvPolynomial.multiFactorial α : ℝ) * ‖c‖ ^ 2 := by
    rw [MvPolynomial.fischerNorm_sq_eq_re_fischerInner, MvPolynomial.fischerInner_monomial,
      ite_eq_left rfl, mul_assoc, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_natCast,
      ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]
  rw [← Real.sqrt_sq (MvPolynomial.fischerNorm_nonneg _), hsq,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg c)]

private lemma fischerNorm_monomial_mul_sq {σ 𝕜 : Type*} [RCLike 𝕜] (α : σ →₀ ℕ) (c : 𝕜)
    (f : MvPolynomial σ 𝕜) :
    MvPolynomial.fischerNorm (MvPolynomial.monomial α c * f) ^ 2 =
      ‖c‖ ^ 2 * ∑ δ ∈ f.support, (MvPolynomial.multiFactorial (α + δ) : ℝ) * ‖f.coeff δ‖ ^ 2 := by
  classical
  rw [MvPolynomial.fischerNorm_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  let emb : (σ →₀ ℕ) ↪ (σ →₀ ℕ) := ⟨fun δ ↦ α + δ, add_right_injective α⟩
  have hsub : (MvPolynomial.monomial α c * f).support ⊆ f.support.map emb := by
    intro γ hγ
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial_mul'] at hγ
    split_ifs at hγ with hle
    · exact Finset.mem_map.mpr ⟨γ - α, MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hγ),
        add_tsub_cancel_of_le hle⟩
    · exact False.elim (hγ rfl)
  rw [Finset.sum_subset hsub (fun γ _ hγ ↦ by rw [MvPolynomial.notMem_support_iff.mp hγ]; simp),
    Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  dsimp only [emb, Function.Embedding.coeFn_mk]
  rw [MvPolynomial.coeff_monomial_mul, norm_mul, mul_pow]; ring

private lemma factorial_add_le_pow_mul_factorial (a b M : ℕ) (hM : a + b ≤ M) :
    (a + b).factorial ≤ M ^ a * b.factorial := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, Nat.factorial_succ, pow_succ', mul_assoc]
    exact Nat.mul_le_mul (by omega) (ih (by omega))

private lemma multiFactorial_add_le_pow_mul_multiFactorial {σ : Type*} (α δ : σ →₀ ℕ) (M : ℕ)
    (hM : ∀ i, α i + δ i ≤ M) :
    MvPolynomial.multiFactorial (α + δ) ≤ M ^ α.degree * MvPolynomial.multiFactorial δ := by
  classical
  let u := α.support ∪ δ.support
  rw [MvPolynomial.multiFactorial_def, MvPolynomial.multiFactorial_def,
    Finsupp.prod_of_support_subset (α + δ) Finsupp.support_add _ (fun _ _ ↦ Nat.factorial_zero),
    Finsupp.prod_of_support_subset δ (Finset.subset_union_right : δ.support ⊆ u) _
      (fun _ _ ↦ Nat.factorial_zero),
    Finsupp.degree_apply,
    Finset.sum_subset (Finset.subset_union_left : α.support ⊆ u)
      (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi),
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod fun i _ ↦ factorial_add_le_pow_mul_factorial (α i) (δ i) M (hM i)

private lemma fischerNorm_monomial_mul_le_of_totalDegree_le {σ 𝕜 : Type*} [RCLike 𝕜]
    (α : σ →₀ ℕ) (c : 𝕜) {f : MvPolynomial σ 𝕜} {m : ℕ} (hf : f.totalDegree ≤ m) :
    MvPolynomial.fischerNorm (MvPolynomial.monomial α c * f) ≤
      ‖c‖ * Real.sqrt (((α.degree + m : ℕ) : ℝ) ^ α.degree) * MvPolynomial.fischerNorm f := by
  have hrhs_nn : 0 ≤
      ‖c‖ * Real.sqrt (((α.degree + m : ℕ) : ℝ) ^ α.degree) * MvPolynomial.fischerNorm f :=
    mul_nonneg (mul_nonneg (norm_nonneg c) (Real.sqrt_nonneg _)) (MvPolynomial.fischerNorm_nonneg f)
  have hsq : MvPolynomial.fischerNorm (MvPolynomial.monomial α c * f) ^ 2 ≤
      (‖c‖ * Real.sqrt (((α.degree + m : ℕ) : ℝ) ^ α.degree) * MvPolynomial.fischerNorm f) ^ 2 := by
    rw [fischerNorm_monomial_mul_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      MvPolynomial.fischerNorm_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity),
      mul_assoc, Finset.mul_sum f.support _ (((α.degree + m : ℕ) : ℝ) ^ α.degree)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (N := ℝ) fun δ hδ ↦ ?_) (sq_nonneg _)
    have hM : ∀ i, α i + δ i ≤ α.degree + m := fun i ↦ by
      have hαi : α i ≤ α.degree := by
        by_cases hi : i ∈ α.support
        · rw [Finsupp.degree_apply]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
        · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
      have hδi : δ i ≤ m := (MvPolynomial.monomial_le_degreeOf i hδ).trans
        ((MvPolynomial.degreeOf_le_totalDegree f i).trans hf)
      omega
    have hfac : (MvPolynomial.multiFactorial (α + δ) : ℝ) ≤
        (((α.degree + m : ℕ) : ℝ) ^ α.degree) * (MvPolynomial.multiFactorial δ : ℝ) := by
      exact_mod_cast multiFactorial_add_le_pow_mul_multiFactorial α δ (α.degree + m) hM
    calc (MvPolynomial.multiFactorial (α + δ) : ℝ) * ‖f.coeff δ‖ ^ 2
        ≤ ((((α.degree + m : ℕ) : ℝ) ^ α.degree) * (MvPolynomial.multiFactorial δ : ℝ)) *
            ‖f.coeff δ‖ ^ 2 := mul_le_mul_of_nonneg_right hfac (sq_nonneg _)
      _ = (((α.degree + m : ℕ) : ℝ) ^ α.degree) *
            ((MvPolynomial.multiFactorial δ : ℝ) * ‖f.coeff δ‖ ^ 2) := by ring
  exact (abs_le_of_sq_le_sq' hsq hrhs_nn).2

private lemma fischerNorm_sum_le {σ 𝕜 ι : Type*} [RCLike 𝕜] (s : Finset ι)
    (g : ι → MvPolynomial σ 𝕜) :
    MvPolynomial.fischerNorm (∑ x ∈ s, g x) ≤ ∑ x ∈ s, MvPolynomial.fischerNorm (g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [MvPolynomial.fischerNorm_add_le (g a) (∑ x ∈ s, g x), ih]

private lemma fischerNorm_mul_le_of_totalDegree_le {σ 𝕜 : Type*} [RCLike 𝕜]
    (P : MvPolynomial σ 𝕜) {f : MvPolynomial σ 𝕜} {m : ℕ} (hf : f.totalDegree ≤ m) :
    MvPolynomial.fischerNorm (P * f) ≤
      (∑ α ∈ P.support, ‖P.coeff α‖ * Real.sqrt (((α.degree + m : ℕ) : ℝ) ^ α.degree)) *
        MvPolynomial.fischerNorm f := by
  conv_lhs => rw [P.as_sum, Finset.sum_mul]
  refine (fischerNorm_sum_le P.support _).trans ?_; rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun α _ ↦ fischerNorm_monomial_mul_le_of_totalDegree_le α _ hf

/-- Set of apolar norms `‖P * f‖_a` for homogeneous `f` of degree `m` with `‖f‖_a = 1`. -/
def apolarProductSet {d : ℕ} (m : ℕ) (P : MvPolynomial (Fin d) ℂ) : Set ℝ :=
  { r : ℝ | ∃ f : MvPolynomial (Fin d) ℂ,
    f.IsHomogeneous m ∧ MvPolynomial.fischerNorm f = 1 ∧ r = MvPolynomial.fischerNorm (P * f) }

/-- Extremal lower product $I_m^a(P) = \inf \{ \|P f\|_a : f \in \mathcal{P}_m, \|f\|_a = 1 \}$. -/
noncomputable def apolarInfProduct {d : ℕ} (m : ℕ) (P : MvPolynomial (Fin d) ℂ) : ℝ :=
  sInf (apolarProductSet m P)

/-- Definitional expansion of `apolarInfProduct`. -/
theorem apolarInfProduct_def {d : ℕ} (m : ℕ) (P : MvPolynomial (Fin d) ℂ) :
    apolarInfProduct m P = sInf { r : ℝ | ∃ f : MvPolynomial (Fin d) ℂ,
      f.IsHomogeneous m ∧ MvPolynomial.fischerNorm f = 1 ∧
        r = MvPolynomial.fischerNorm (P * f) } := rfl

/-- Extremal upper product $S_m^a(P) = \sup \{ \|P f\|_a : f \in \mathcal{P}_m, \|f\|_a = 1 \}$. -/
noncomputable def apolarSupProduct {d : ℕ} (m : ℕ) (P : MvPolynomial (Fin d) ℂ) : ℝ :=
  sSup (apolarProductSet m P)

/-- Definitional expansion of `apolarSupProduct`. -/
theorem apolarSupProduct_def {d : ℕ} (m : ℕ) (P : MvPolynomial (Fin d) ℂ) :
    apolarSupProduct m P = sSup { r : ℝ | ∃ f : MvPolynomial (Fin d) ℂ,
      f.IsHomogeneous m ∧ MvPolynomial.fischerNorm f = 1 ∧
        r = MvPolynomial.fischerNorm (P * f) } := rfl

/-- When `1 ≤ d`, `apolarProductSet m P` is nonempty, witnessed by `(√(m!))⁻¹ • X_0^m`. -/
theorem apolarProductSet_nonempty {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (P : MvPolynomial (Fin d) ℂ) :
    (apolarProductSet m P).Nonempty := by
  let j₀ : Fin d := ⟨0, hd⟩
  let c : ℂ := ((Real.sqrt (m.factorial : ℝ))⁻¹ : ℝ)
  let f : MvPolynomial (Fin d) ℂ := c • (MvPolynomial.X j₀ ^ m)
  have hf_hom : f.IsHomogeneous m := isHomogeneous_smul_poly c
    (by simpa only [one_mul] using (MvPolynomial.isHomogeneous_X ℂ j₀).pow m)
  have hf_norm : MvPolynomial.fischerNorm f = 1 := by
    have hpos : 0 < Real.sqrt (m.factorial : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos m))
    have hfeq : f = MvPolynomial.monomial (Finsupp.single j₀ m) c := by
      dsimp only [f]; rw [MvPolynomial.X_pow_eq_monomial, smul_monomial_one_eq]
    rw [hfeq, fischerNorm_monomial, MvPolynomial.multiFactorial_single,
      show ‖c‖ = (Real.sqrt (m.factorial : ℝ))⁻¹ by simp [c, Complex.norm_real],
      mul_inv_cancel₀ hpos.ne']
  exact ⟨MvPolynomial.fischerNorm (P * f), f, hf_hom, hf_norm, rfl⟩

/-- `apolarProductSet m P` is bounded below by `0`. -/
theorem bddBelow_apolarProductSet {d : ℕ} (m : ℕ) (P : MvPolynomial (Fin d) ℂ) :
    BddBelow (apolarProductSet m P) :=
  ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ MvPolynomial.fischerNorm_nonneg _⟩

/-- `apolarProductSet m P` is bounded above. -/
theorem bddAbove_apolarProductSet {d : ℕ} (m : ℕ) (P : MvPolynomial (Fin d) ℂ) :
    BddAbove (apolarProductSet m P) := by
  refine ⟨∑ α ∈ P.support, ‖P.coeff α‖ * Real.sqrt (((α.degree + m : ℕ) : ℝ) ^ α.degree), ?_⟩
  rintro _ ⟨f, hf, hnorm, rfl⟩
  simpa only [hnorm, mul_one] using fischerNorm_mul_le_of_totalDegree_le P hf.totalDegree_le

/-- `apolarInfProduct` is bounded below by `B` iff every unit-norm homogeneous degree-`m`
polynomial `f` satisfies `B ≤ ‖P * f‖_a`. -/
theorem le_apolarInfProduct_iff {d : ℕ} (hd : 1 ≤ d) {m : ℕ} {P : MvPolynomial (Fin d) ℂ}
    {B : ℝ} : B ≤ apolarInfProduct m P ↔ ∀ f : MvPolynomial (Fin d) ℂ,
      f.IsHomogeneous m → MvPolynomial.fischerNorm f = 1 →
        B ≤ MvPolynomial.fischerNorm (P * f) := by
  rw [apolarInfProduct, le_csInf_iff (bddBelow_apolarProductSet m P)
    (apolarProductSet_nonempty hd m P)]
  exact ⟨fun h f hf hn ↦ h _ ⟨f, hf, hn, rfl⟩, fun h _ ⟨f, hf, hn, hr⟩ ↦ hr ▸ h f hf hn⟩

/-- Every unit-norm homogeneous degree-`m` polynomial bounds `apolarInfProduct m P` from above. -/
theorem apolarInfProduct_le_of_fischerNorm_eq_one {d : ℕ} {m : ℕ} (P : MvPolynomial (Fin d) ℂ)
    {f : MvPolynomial (Fin d) ℂ} (hf : f.IsHomogeneous m) (hnorm : MvPolynomial.fischerNorm f = 1) :
    apolarInfProduct m P ≤ MvPolynomial.fischerNorm (P * f) :=
  csInf_le (bddBelow_apolarProductSet m P) ⟨f, hf, hnorm, rfl⟩

/-- `apolarSupProduct` is bounded above by `B` iff every unit-norm homogeneous degree-`m`
polynomial `f` satisfies `‖P * f‖_a ≤ B`. -/
theorem apolarSupProduct_le_iff {d : ℕ} (hd : 1 ≤ d) {m : ℕ} {P : MvPolynomial (Fin d) ℂ}
    {B : ℝ} : apolarSupProduct m P ≤ B ↔ ∀ f : MvPolynomial (Fin d) ℂ,
      f.IsHomogeneous m → MvPolynomial.fischerNorm f = 1 →
        MvPolynomial.fischerNorm (P * f) ≤ B := by
  rw [apolarSupProduct, csSup_le_iff (bddAbove_apolarProductSet m P)
    (apolarProductSet_nonempty hd m P)]
  exact ⟨fun h f hf hn ↦ h _ ⟨f, hf, hn, rfl⟩, fun h _ ⟨f, hf, hn, hr⟩ ↦ hr ▸ h f hf hn⟩

/-- Every unit-norm homogeneous degree-`m` polynomial bounds `apolarSupProduct m P` from below. -/
theorem le_apolarSupProduct_of_fischerNorm_eq_one {d : ℕ} {m : ℕ} (P : MvPolynomial (Fin d) ℂ)
    {f : MvPolynomial (Fin d) ℂ} (hf : f.IsHomogeneous m) (hnorm : MvPolynomial.fischerNorm f = 1) :
    MvPolynomial.fischerNorm (P * f) ≤ apolarSupProduct m P :=
  le_csSup (bddAbove_apolarProductSet m P) ⟨f, hf, hnorm, rfl⟩

/-- Scaling lower bound: `apolarInfProduct m P * ‖f‖_a ≤ ‖P * f‖_a` for every degree-`m`
homogeneous polynomial `f`. -/
theorem apolarInfProduct_mul_fischerNorm_le {d : ℕ} {m : ℕ} (P : MvPolynomial (Fin d) ℂ)
    {f : MvPolynomial (Fin d) ℂ} (hf : f.IsHomogeneous m) :
    apolarInfProduct m P * MvPolynomial.fischerNorm f ≤ MvPolynomial.fischerNorm (P * f) := by
  by_cases hf0 : f = 0
  · simp [hf0]
  · have hpos : 0 < MvPolynomial.fischerNorm f :=
      (MvPolynomial.fischerNorm_nonneg f).lt_of_ne'
        (mt MvPolynomial.fischerNorm_eq_zero_iff.mp hf0)
    let g := (((MvPolynomial.fischerNorm f)⁻¹ : ℝ) : ℂ) • f
    have hg_norm : MvPolynomial.fischerNorm g = 1 := by
      rw [MvPolynomial.fischerNorm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hle := apolarInfProduct_le_of_fischerNorm_eq_one P (isHomogeneous_smul_poly _ hf) hg_norm
    rw [mul_smul_comm, MvPolynomial.fischerNorm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)] at hle
    exact (le_inv_mul_iff₀' hpos).mp hle

/-- Scaling upper bound: `‖P * f‖_a ≤ apolarSupProduct m P * ‖f‖_a` for every degree-`m`
homogeneous polynomial `f`. -/
theorem fischerNorm_le_apolarSupProduct_mul_fischerNorm {d : ℕ} {m : ℕ} (P : MvPolynomial (Fin d) ℂ)
    {f : MvPolynomial (Fin d) ℂ} (hf : f.IsHomogeneous m) :
    MvPolynomial.fischerNorm (P * f) ≤ apolarSupProduct m P * MvPolynomial.fischerNorm f := by
  by_cases hf0 : f = 0
  · simp [hf0]
  · have hpos : 0 < MvPolynomial.fischerNorm f :=
      (MvPolynomial.fischerNorm_nonneg f).lt_of_ne'
        (mt MvPolynomial.fischerNorm_eq_zero_iff.mp hf0)
    let g := (((MvPolynomial.fischerNorm f)⁻¹ : ℝ) : ℂ) • f
    have hg_norm : MvPolynomial.fischerNorm g = 1 := by
      rw [MvPolynomial.fischerNorm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hle := le_apolarSupProduct_of_fischerNorm_eq_one P (isHomogeneous_smul_poly _ hf) hg_norm
    rw [mul_smul_comm, MvPolynomial.fischerNorm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)] at hle
    exact (inv_mul_le_iff₀' hpos).mp hle

/-- **Beauzamy's universal upper bound**: for any homogeneous polynomial `P` of degree `k` in
`d ≥ 1` variables, there exists `C > 0` such that `apolarSupProduct m P ≤ C * √(m^k)` for all
`m ≥ 1`. -/
theorem apolarSupProduct_le_mul_sqrt_pow {d k : ℕ} {P : MvPolynomial (Fin d) ℂ} (hd : 1 ≤ d)
    (hP : P.IsHomogeneous k) :
    ∃ C > 0, ∀ m ≥ 1, apolarSupProduct m P ≤ C * Real.sqrt ((m : ℝ) ^ k) := by
  let C : ℝ := (∑ α ∈ P.support, ‖P.coeff α‖) * Real.sqrt (((k + 1 : ℕ) : ℝ) ^ k) + 1
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ (∑ α ∈ P.support, ‖P.coeff α‖) * Real.sqrt (((k + 1 : ℕ) : ℝ) ^ k) :=
      mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Real.sqrt_nonneg _)
    linarith
  refine ⟨C, hC_pos, fun m hm ↦ (apolarSupProduct_le_iff hd).mpr fun f hf hnorm ↦ ?_⟩
  have hbound := fischerNorm_mul_le_of_totalDegree_le P hf.totalDegree_le
  rw [hnorm, mul_one] at hbound
  refine hbound.trans ?_
  have hterm : ∀ α ∈ P.support,
      ‖P.coeff α‖ * Real.sqrt (((α.degree + m : ℕ) : ℝ) ^ α.degree) ≤
        ‖P.coeff α‖ * (Real.sqrt (((k + 1 : ℕ) : ℝ) ^ k) * Real.sqrt ((m : ℝ) ^ k)) := by
    intro α hα
    have hdeg : α.degree = k := by
      rw [Finsupp.degree_eq_weight_one]; exact hP (MvPolynomial.mem_support_iff.mp hα)
    rw [hdeg, ← Real.sqrt_mul (by positivity), ← mul_pow]
    gcongr; exact_mod_cast (show k + m ≤ (k + 1) * m by nlinarith)
  calc ∑ α ∈ P.support, ‖P.coeff α‖ * Real.sqrt (((α.degree + m : ℕ) : ℝ) ^ α.degree)
      ≤ ∑ α ∈ P.support,
          ‖P.coeff α‖ * (Real.sqrt (((k + 1 : ℕ) : ℝ) ^ k) * Real.sqrt ((m : ℝ) ^ k)) :=
        Finset.sum_le_sum hterm
    _ = ((∑ α ∈ P.support, ‖P.coeff α‖) * Real.sqrt (((k + 1 : ℕ) : ℝ) ^ k)) *
          Real.sqrt ((m : ℝ) ^ k) := by rw [← Finset.sum_mul, mul_assoc]
    _ ≤ C * Real.sqrt ((m : ℝ) ^ k) := by gcongr; dsimp [C]; linarith

private lemma choose_add_le_choose_mul_choose (b x y : ℕ) :
    (b + x + y).choose (x + y) ≤ (b + x).choose x * (b + y).choose y := by
  induction y with
  | zero => simp
  | succ y ih =>
    have h1 : (b + x + y + 1).choose (x + y + 1) * (x + y + 1) =
        (b + x + y + 1) * (b + x + y).choose (x + y) := by
      simpa [Nat.add_assoc, mul_comm] using (Nat.add_one_mul_choose_eq (b + x + y) (x + y)).symm
    have h2 : (b + y + 1).choose (y + 1) * (y + 1) = (b + y + 1) * (b + y).choose y := by
      simpa [Nat.add_assoc, mul_comm] using (Nat.add_one_mul_choose_eq (b + y) y).symm
    have hmul : (b + x + y + 1).choose (x + y + 1) * ((x + y + 1) * (y + 1)) ≤
        ((b + x).choose x * (b + y + 1).choose (y + 1)) * ((x + y + 1) * (y + 1)) := by
      have hl : (b + x + y + 1).choose (x + y + 1) * ((x + y + 1) * (y + 1)) =
          ((y + 1) * (b + x + y + 1)) * (b + x + y).choose (x + y) := by
        rw [← mul_assoc, h1]; ring
      have hr : ((x + y + 1) * (b + y + 1)) * ((b + x).choose x * (b + y).choose y) =
          ((b + x).choose x * (b + y + 1).choose (y + 1)) * ((x + y + 1) * (y + 1)) := by
        symm
        calc ((b + x).choose x * (b + y + 1).choose (y + 1)) * ((x + y + 1) * (y + 1))
            = (b + x).choose x * ((b + y + 1).choose (y + 1) * (y + 1)) * (x + y + 1) := by ring
          _ = ((x + y + 1) * (b + y + 1)) * ((b + x).choose x * (b + y).choose y) := by
              rw [h2]; ring
      rw [hl, ← hr]
      exact Nat.mul_le_mul (by nlinarith) ih
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)

private lemma choose_add_sum_le_prod_choose {ι : Type*} (s : Finset ι) (b : ℕ) (δ : ι → ℕ) :
    (b + ∑ j ∈ s, δ j).choose (∑ j ∈ s, δ j) ≤ ∏ j ∈ s, (b + δ j).choose (δ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hstep : (b + (δ a + ∑ j ∈ s, δ j)).choose (δ a + ∑ j ∈ s, δ j) ≤
        (b + δ a).choose (δ a) * (b + ∑ j ∈ s, δ j).choose (∑ j ∈ s, δ j) := by
      rw [mul_comm]
      simpa [add_comm (δ a), add_assoc] using
        choose_add_le_choose_mul_choose b (∑ j ∈ s, δ j) (δ a)
    exact hstep.trans (Nat.mul_le_mul_left _ ih)

/-- **Reznick's monomial identity**: if `1 ≤ d` and `β : Fin d →₀ ℕ` attains its minimum at the
last coordinate `⟨d - 1, _⟩`, then
$I_m^a(z^\beta / \sqrt{\beta!}) = \sqrt{(\beta_{d-1} + m)! / (\beta_{d-1}! \, m!)}$. -/
theorem apolarInfProduct_normalized_monomial {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (β : Fin d →₀ ℕ)
    (hβ : ∀ j : Fin d, β ⟨d - 1, by omega⟩ ≤ β j) :
    apolarInfProduct m
        ((((Real.sqrt (MvPolynomial.multiFactorial β : ℝ))⁻¹ : ℝ) : ℂ) •
          MvPolynomial.monomial β 1) =
      Real.sqrt (((β ⟨d - 1, by omega⟩ + m).factorial : ℝ) /
        ((β ⟨d - 1, by omega⟩).factorial * m.factorial : ℝ)) := by
  let j_min : Fin d := ⟨d - 1, by omega⟩
  set b := β j_min
  let c_β : ℂ := ((Real.sqrt (MvPolynomial.multiFactorial β : ℝ))⁻¹ : ℝ)
  let P_β : MvPolynomial (Fin d) ℂ := c_β • MvPolynomial.monomial β 1
  have hP_eq : P_β = MvPolynomial.monomial β c_β := smul_monomial_one_eq c_β β
  have hβ_pos : 0 < (MvPolynomial.multiFactorial β : ℝ) :=
    Nat.cast_pos.mpr (MvPolynomial.multiFactorial_pos β)
  apply le_antisymm
  · let c_m : ℂ := ((Real.sqrt (m.factorial : ℝ))⁻¹ : ℝ)
    let f₀ : MvPolynomial (Fin d) ℂ := c_m • (MvPolynomial.X j_min ^ m)
    have hf₀_hom : f₀.IsHomogeneous m := isHomogeneous_smul_poly c_m
      (by simpa only [one_mul] using (MvPolynomial.isHomogeneous_X ℂ j_min).pow m)
    have hm_pos : 0 < Real.sqrt (m.factorial : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos m))
    have hf₀_eq : f₀ = MvPolynomial.monomial (Finsupp.single j_min m) c_m := by
      dsimp only [f₀]; rw [MvPolynomial.X_pow_eq_monomial, smul_monomial_one_eq]
    have hnorm_cm : ‖c_m‖ = (Real.sqrt (m.factorial : ℝ))⁻¹ := by simp [c_m, Complex.norm_real]
    have hnorm_cβ : ‖c_β‖ = (Real.sqrt (MvPolynomial.multiFactorial β : ℝ))⁻¹ := by
      simp [c_β, Complex.norm_real]
    have hf₀_norm : MvPolynomial.fischerNorm f₀ = 1 := by
      rw [hf₀_eq, fischerNorm_monomial, MvPolynomial.multiFactorial_single, hnorm_cm,
        mul_inv_cancel₀ hm_pos.ne']
    refine (apolarInfProduct_le_of_fischerNorm_eq_one P_β hf₀_hom hf₀_norm).trans_eq ?_
    rw [hP_eq, hf₀_eq, MvPolynomial.monomial_mul_monomial, fischerNorm_monomial, norm_mul,
      hnorm_cβ, hnorm_cm]
    have hfac_split : MvPolynomial.multiFactorial (β + Finsupp.single j_min m) * b.factorial =
        (b + m).factorial * MvPolynomial.multiFactorial β := by
      rw [MvPolynomial.multiFactorial_def, MvPolynomial.multiFactorial_def,
        Finsupp.prod_fintype _ _ (fun _ ↦ Nat.factorial_zero),
        Finsupp.prod_fintype _ _ (fun _ ↦ Nat.factorial_zero),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j_min),
        ← Finset.mul_prod_erase Finset.univ (fun j ↦ (β j).factorial) (Finset.mem_univ j_min)]
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, b]
      have herase : (∏ j ∈ Finset.univ.erase j_min, (β j + Finsupp.single j_min m j).factorial) =
          ∏ j ∈ Finset.univ.erase j_min, (β j).factorial :=
        Finset.prod_congr rfl fun j hj ↦ by
          rw [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero]
      rw [herase]; ring
    set lhs := Real.sqrt (MvPolynomial.multiFactorial (β + Finsupp.single j_min m) : ℝ) *
      ((Real.sqrt (MvPolynomial.multiFactorial β : ℝ))⁻¹ * (Real.sqrt (m.factorial : ℝ))⁻¹)
    have hsq_eq : lhs ^ 2 = ((b + m).factorial : ℝ) / ((b.factorial : ℝ) * (m.factorial : ℝ)) := by
      have hb_ne : (b.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
      have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hcast : (MvPolynomial.multiFactorial (β + Finsupp.single j_min m) : ℝ) *
          (b.factorial : ℝ) = ((b + m).factorial : ℝ) * (MvPolynomial.multiFactorial β : ℝ) := by
        exact_mod_cast hfac_split
      dsimp only [lhs]
      rw [mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt hβ_pos.le, Real.sq_sqrt (Nat.cast_nonneg _)]
      field_simp [hb_ne, hm_ne, hβ_pos.ne']; linarith
    rw [← Real.sqrt_sq (by positivity : 0 ≤ lhs), hsq_eq]
  · refine (le_apolarInfProduct_iff hd).mpr fun f hf hnorm ↦ ?_
    have hsq : ((b + m).factorial : ℝ) / ((b.factorial : ℝ) * (m.factorial : ℝ)) ≤
        MvPolynomial.fischerNorm (P_β * f) ^ 2 := by
      rw [hP_eq, fischerNorm_monomial_mul_sq,
        show ‖c_β‖ = (Real.sqrt (MvPolynomial.multiFactorial β : ℝ))⁻¹ by
          simp [c_β, Complex.norm_real],
        inv_pow, Real.sq_sqrt hβ_pos.le]
      have hnorm_sq : (∑ δ ∈ f.support, (MvPolynomial.multiFactorial δ : ℝ) * ‖f.coeff δ‖ ^ 2) =
          1 := by
        have h1 := congrArg (· ^ 2) hnorm
        rwa [MvPolynomial.fischerNorm_def,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity), one_pow] at h1
      have hterm : ∀ δ ∈ f.support,
          (((b + m).factorial : ℝ) / ((b.factorial : ℝ) * (m.factorial : ℝ))) *
            ((MvPolynomial.multiFactorial δ : ℝ) * ‖f.coeff δ‖ ^ 2) ≤
          (MvPolynomial.multiFactorial β : ℝ)⁻¹ *
            ((MvPolynomial.multiFactorial (β + δ) : ℝ) * ‖f.coeff δ‖ ^ 2) := by
        intro δ hδ
        have hsum_δ : (∑ j : Fin d, δ j) = m := by
          rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
          exact hf (MvPolynomial.mem_support_iff.mp hδ)
        have hcomb_nat : (b + m).factorial * MvPolynomial.multiFactorial β *
            MvPolynomial.multiFactorial δ ≤
            MvPolynomial.multiFactorial (β + δ) * (b.factorial * m.factorial) := by
          have hch_prod : (b + m).choose m ≤ ∏ j : Fin d, (β j + δ j).choose (δ j) := by
            rw [← hsum_δ]
            exact (choose_add_sum_le_prod_choose Finset.univ b δ).trans
              (Finset.prod_le_prod fun j _ ↦
                Nat.choose_le_choose (δ j) (Nat.add_le_add_right (hβ j) (δ j)))
          have hprod_id : (∏ j : Fin d, (β j + δ j).choose (δ j)) *
              (MvPolynomial.multiFactorial β * MvPolynomial.multiFactorial δ) =
              MvPolynomial.multiFactorial (β + δ) := by
            rw [MvPolynomial.multiFactorial_def, MvPolynomial.multiFactorial_def,
              MvPolynomial.multiFactorial_def,
              Finsupp.prod_fintype _ _ (fun _ ↦ Nat.factorial_zero),
              Finsupp.prod_fintype _ _ (fun _ ↦ Nat.factorial_zero),
              Finsupp.prod_fintype _ _ (fun _ ↦ Nat.factorial_zero),
              ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [Finsupp.add_apply, ← mul_assoc, Nat.add_choose_mul_factorial_mul_factorial]
          have hbm_id : (b + m).factorial = (b + m).choose m * (b.factorial * m.factorial) := by
            rw [← mul_assoc, Nat.add_choose_mul_factorial_mul_factorial]
          calc (b + m).factorial * MvPolynomial.multiFactorial β * MvPolynomial.multiFactorial δ
              = ((b + m).choose m * (MvPolynomial.multiFactorial β *
                  MvPolynomial.multiFactorial δ)) * (b.factorial * m.factorial) := by
                  rw [hbm_id]; ring
            _ ≤ ((∏ j : Fin d, (β j + δ j).choose (δ j)) *
                  (MvPolynomial.multiFactorial β * MvPolynomial.multiFactorial δ)) *
                  (b.factorial * m.factorial) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hch_prod)
            _ = MvPolynomial.multiFactorial (β + δ) * (b.factorial * m.factorial) := by
                rw [hprod_id]
        have hcomb_real : (((b + m).factorial : ℝ) / ((b.factorial : ℝ) * (m.factorial : ℝ))) *
            (MvPolynomial.multiFactorial δ : ℝ) ≤
            (MvPolynomial.multiFactorial β : ℝ)⁻¹ *
              (MvPolynomial.multiFactorial (β + δ) : ℝ) := by
          have hbm_pos : 0 < (b.factorial : ℝ) * (m.factorial : ℝ) := by positivity
          rw [div_mul_eq_mul_div, div_le_iff₀ hbm_pos, mul_assoc, le_inv_mul_iff₀ hβ_pos]
          have hcast : ((b + m).factorial : ℝ) * (MvPolynomial.multiFactorial β : ℝ) *
              (MvPolynomial.multiFactorial δ : ℝ) ≤
              (MvPolynomial.multiFactorial (β + δ) : ℝ) *
                ((b.factorial : ℝ) * (m.factorial : ℝ)) := by
            exact_mod_cast hcomb_nat
          linarith
        calc (((b + m).factorial : ℝ) / ((b.factorial : ℝ) * (m.factorial : ℝ))) *
              ((MvPolynomial.multiFactorial δ : ℝ) * ‖f.coeff δ‖ ^ 2)
            = ((((b + m).factorial : ℝ) / ((b.factorial : ℝ) * (m.factorial : ℝ))) *
                (MvPolynomial.multiFactorial δ : ℝ)) * ‖f.coeff δ‖ ^ 2 := by ring
          _ ≤ ((MvPolynomial.multiFactorial β : ℝ)⁻¹ *
                (MvPolynomial.multiFactorial (β + δ) : ℝ)) * ‖f.coeff δ‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hcomb_real (sq_nonneg _)
          _ = (MvPolynomial.multiFactorial β : ℝ)⁻¹ *
                ((MvPolynomial.multiFactorial (β + δ) : ℝ) * ‖f.coeff δ‖ ^ 2) := by ring
      calc ((b + m).factorial : ℝ) / ((b.factorial : ℝ) * (m.factorial : ℝ))
          = (((b + m).factorial : ℝ) / ((b.factorial : ℝ) * (m.factorial : ℝ))) *
              ∑ δ ∈ f.support, (MvPolynomial.multiFactorial δ : ℝ) * ‖f.coeff δ‖ ^ 2 := by
              rw [hnorm_sq, mul_one]
        _ = ∑ δ ∈ f.support,
              (((b + m).factorial : ℝ) / ((b.factorial : ℝ) * (m.factorial : ℝ))) *
                ((MvPolynomial.multiFactorial δ : ℝ) * ‖f.coeff δ‖ ^ 2) := Finset.mul_sum _ _ _
        _ ≤ ∑ δ ∈ f.support, (MvPolynomial.multiFactorial β : ℝ)⁻¹ *
              ((MvPolynomial.multiFactorial (β + δ) : ℝ) * ‖f.coeff δ‖ ^ 2) :=
            Finset.sum_le_sum hterm
        _ = (MvPolynomial.multiFactorial β : ℝ)⁻¹ *
              ∑ δ ∈ f.support, (MvPolynomial.multiFactorial (β + δ) : ℝ) * ‖f.coeff δ‖ ^ 2 := by
            rw [← Finset.mul_sum]
    rw [← Real.sqrt_sq (MvPolynomial.fischerNorm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq

/-- Predicate asserting that `P` satisfies the Khavinson–Shapiro lower bound with natural-number
exponent `l`: there exists `C > 0` such that `C * m^(l/2) * ‖q‖_a ≤ ‖P * q‖_a` for all `m` and all
degree-`m` homogeneous polynomials `q`. -/
def IsKhavinsonShapiroExponent {d : ℕ} (P : MvPolynomial (Fin d) ℂ) (l : ℕ) : Prop :=
  ∃ C > 0, ∀ (m : ℕ) (q : MvPolynomial (Fin d) ℂ),
    q.IsHomogeneous m →
      C * (m : ℝ) ^ ((l : ℝ) / 2) * MvPolynomial.fischerNorm q ≤ MvPolynomial.fischerNorm (P * q)

/-- Definitional expansion of `IsKhavinsonShapiroExponent`. -/
theorem isKhavinsonShapiroExponent_def {d : ℕ} (P : MvPolynomial (Fin d) ℂ) (l : ℕ) :
    IsKhavinsonShapiroExponent P l ↔
      ∃ C > 0, ∀ (m : ℕ) (q : MvPolynomial (Fin d) ℂ),
        q.IsHomogeneous m →
          C * (m : ℝ) ^ ((l : ℝ) / 2) * MvPolynomial.fischerNorm q ≤
            MvPolynomial.fischerNorm (P * q) := Iff.rfl

/-- The Khavinson–Shapiro exponent
$l(P) = \sup \{ l \in \mathbb{N} \mid \mathrm{IsKhavinsonShapiroExponent}\; P\; l \}$. -/
noncomputable def khavinsonShapiroExponent {d : ℕ} (P : MvPolynomial (Fin d) ℂ) : ℕ :=
  sSup { l : ℕ | IsKhavinsonShapiroExponent P l }

/-- Definitional expansion of `khavinsonShapiroExponent`. -/
theorem khavinsonShapiroExponent_def {d : ℕ} (P : MvPolynomial (Fin d) ℂ) :
    khavinsonShapiroExponent P = sSup { l : ℕ | IsKhavinsonShapiroExponent P l } := rfl

/-- Every nonzero homogeneous polynomial `P` satisfies `IsKhavinsonShapiroExponent P 0`, witnessed
by Bombieri's inequality with `C = ‖P‖_a`. -/
theorem isKhavinsonShapiroExponent_zero_of_ne_zero {d k : ℕ} {P : MvPolynomial (Fin d) ℂ}
    (hP : P.IsHomogeneous k) (hP0 : P ≠ 0) : IsKhavinsonShapiroExponent P 0 := by
  have hpos : 0 < MvPolynomial.fischerNorm P :=
    (MvPolynomial.fischerNorm_nonneg P).lt_of_ne'
      (mt MvPolynomial.fischerNorm_eq_zero_iff.mp hP0)
  refine ⟨MvPolynomial.fischerNorm P, hpos, fun m q _ ↦ ?_⟩
  simp only [Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]
  exact fischerNorm_mul_ge_of_isHomogeneous hP q

/-- Downward monotonicity of `IsKhavinsonShapiroExponent` for nonzero homogeneous polynomials. -/
theorem IsKhavinsonShapiroExponent.mono {d k l₁ l₂ : ℕ} {P : MvPolynomial (Fin d) ℂ}
    (hP : P.IsHomogeneous k) (hP0 : P ≠ 0) (hl : l₁ ≤ l₂)
    (h₂ : IsKhavinsonShapiroExponent P l₂) : IsKhavinsonShapiroExponent P l₁ := by
  obtain ⟨C₂, hC₂, hbound⟩ := h₂
  have hPpos : 0 < MvPolynomial.fischerNorm P :=
    (MvPolynomial.fischerNorm_nonneg P).lt_of_ne'
      (mt MvPolynomial.fischerNorm_eq_zero_iff.mp hP0)
  let C := min C₂ (MvPolynomial.fischerNorm P)
  refine ⟨C, lt_min hC₂ hPpos, fun m q hq ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · have hrpow : ((0 : ℕ) : ℝ) ^ ((l₁ : ℝ) / 2) ≤ 1 := by
      rcases eq_or_ne l₁ 0 with rfl | hl₁
      · simp
      · rw [Nat.cast_zero, Real.zero_rpow (by positivity)]; exact zero_le_one
    have hnn_rpow : 0 ≤ ((0 : ℕ) : ℝ) ^ ((l₁ : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg 0) _
    calc C * ((0 : ℕ) : ℝ) ^ ((l₁ : ℝ) / 2) * MvPolynomial.fischerNorm q
        ≤ (MvPolynomial.fischerNorm P * 1) * MvPolynomial.fischerNorm q :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (min_le_right _ _) hrpow hnn_rpow hPpos.le)
            (MvPolynomial.fischerNorm_nonneg q)
      _ = MvPolynomial.fischerNorm P * MvPolynomial.fischerNorm q := by ring
      _ ≤ MvPolynomial.fischerNorm (P * q) := fischerNorm_mul_ge_of_isHomogeneous hP q
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    have hexp : (l₁ : ℝ) / 2 ≤ (l₂ : ℝ) / 2 := by gcongr
    calc C * (m : ℝ) ^ ((l₁ : ℝ) / 2) * MvPolynomial.fischerNorm q
        ≤ (C₂ * (m : ℝ) ^ ((l₂ : ℝ) / 2)) * MvPolynomial.fischerNorm q :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (min_le_left _ _) (Real.rpow_le_rpow_of_exponent_le hm1 hexp)
              (Real.rpow_nonneg (Nat.cast_nonneg m) _) hC₂.le)
            (MvPolynomial.fischerNorm_nonneg q)
      _ ≤ MvPolynomial.fischerNorm (P * q) := hbound m q hq

/-- Every valid Khavinson–Shapiro exponent of a degree-`k` homogeneous polynomial on `ℂ^d`
(`1 ≤ d`) satisfies `l ≤ k`. -/
theorem IsKhavinsonShapiroExponent.le_deg {d k l : ℕ} {P : MvPolynomial (Fin d) ℂ} (hd : 1 ≤ d)
    (hP : P.IsHomogeneous k) (hl : IsKhavinsonShapiroExponent P l) : l ≤ k := by
  by_contra hlt
  have hkl : (k : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast (show k + 1 ≤ l by omega)
  obtain ⟨C₁, hC₁, hlow⟩ := hl
  obtain ⟨C₂, hC₂, hupp⟩ := apolarSupProduct_le_mul_sqrt_pow hd hP
  let m : ℕ := Nat.ceil ((C₂ / C₁ + 1) ^ 2) + 1
  have hm1 : 1 ≤ m := by omega
  obtain ⟨_, q, hq_hom, hq_norm, rfl⟩ := apolarProductSet_nonempty hd m P
  have hlow_m := hlow m q hq_hom; rw [hq_norm, mul_one] at hlow_m
  have hupp_m := (le_apolarSupProduct_of_fischerNorm_eq_one P hq_hom hq_norm).trans (hupp m hm1)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hsqrt_k : Real.sqrt ((m : ℝ) ^ k) = (m : ℝ) ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le, mul_one_div]
  have hrpow_le : (m : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (m : ℝ) ≤ (m : ℝ) ^ ((l : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hm_pos]
    exact Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
  have hineq := (mul_le_mul_of_nonneg_left hrpow_le hC₁.le).trans (hlow_m.trans (hsqrt_k ▸ hupp_m))
  have hsqrt_le : Real.sqrt (m : ℝ) ≤ C₂ / C₁ := (le_div_iff₀' hC₁).mpr
    (le_of_mul_le_mul_right (by linarith) (Real.rpow_pos_of_pos hm_pos _))
  have hceil : (C₂ / C₁ + 1) ^ 2 < (m : ℝ) := by
    have hc : (C₂ / C₁ + 1) ^ 2 ≤ (Nat.ceil ((C₂ / C₁ + 1) ^ 2) : ℝ) := Nat.le_ceil _
    have hm_cast : (m : ℝ) = (Nat.ceil ((C₂ / C₁ + 1) ^ 2) : ℝ) + 1 := by simp [m]
    linarith
  linarith [show C₂ / C₁ + 1 < Real.sqrt (m : ℝ) by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ C₂ / C₁ + 1)]
    exact Real.sqrt_lt_sqrt (by positivity) hceil]

/-- The set of valid Khavinson–Shapiro exponents of a degree-`k` homogeneous polynomial (`1 ≤ d`)
is bounded above. -/
theorem bddAbove_khavinsonShapiroSet {d k : ℕ} {P : MvPolynomial (Fin d) ℂ} (hd : 1 ≤ d)
    (hP : P.IsHomogeneous k) : BddAbove { l : ℕ | IsKhavinsonShapiroExponent P l } :=
  ⟨k, fun _ hl ↦ hl.le_deg hd hP⟩

/-- For any nonzero homogeneous polynomial `P` (`1 ≤ d`), `khavinsonShapiroExponent P` itself
satisfies the Khavinson–Shapiro bound. -/
theorem isKhavinsonShapiroExponent_khavinsonShapiroExponent {d k : ℕ} {P : MvPolynomial (Fin d) ℂ}
    (hd : 1 ≤ d) (hP : P.IsHomogeneous k) (hP0 : P ≠ 0) :
    IsKhavinsonShapiroExponent P (khavinsonShapiroExponent P) :=
  Nat.sSup_mem ⟨0, isKhavinsonShapiroExponent_zero_of_ne_zero hP hP0⟩
    (bddAbove_khavinsonShapiroSet hd hP)

/-- Complete characterization of `khavinsonShapiroExponent P` for nonzero homogeneous `P`
(`1 ≤ d`): `l ≤ khavinsonShapiroExponent P ↔ IsKhavinsonShapiroExponent P l`. -/
theorem le_khavinsonShapiroExponent_iff {d k l : ℕ} {P : MvPolynomial (Fin d) ℂ} (hd : 1 ≤ d)
    (hP : P.IsHomogeneous k) (hP0 : P ≠ 0) :
    l ≤ khavinsonShapiroExponent P ↔ IsKhavinsonShapiroExponent P l :=
  ⟨fun hl ↦ (isKhavinsonShapiroExponent_khavinsonShapiroExponent hd hP hP0).mono hP hP0 hl,
    fun hl ↦ le_csSup (bddAbove_khavinsonShapiroSet hd hP) hl⟩

/-- For `1 ≤ d`, the zero polynomial admits no valid Khavinson–Shapiro exponent. -/
theorem not_isKhavinsonShapiroExponent_zero_poly {d : ℕ} (hd : 1 ≤ d) (l : ℕ) :
    ¬ IsKhavinsonShapiroExponent (0 : MvPolynomial (Fin d) ℂ) l := by
  rintro ⟨C, hC, hbound⟩
  obtain ⟨_, q, hq_hom, hq_norm, rfl⟩ := apolarProductSet_nonempty hd 1 0
  have h1 := hbound 1 q hq_hom
  simp only [Nat.cast_one, Real.one_rpow, mul_one, hq_norm, zero_mul,
    MvPolynomial.fischerNorm_zero] at h1
  linarith

/-- For `1 ≤ d`, the Khavinson–Shapiro exponent of the zero polynomial is `0`. -/
@[simp, grind =] theorem khavinsonShapiroExponent_zero {d : ℕ} (hd : 1 ≤ d) :
    khavinsonShapiroExponent (0 : MvPolynomial (Fin d) ℂ) = 0 := by
  rw [khavinsonShapiroExponent_def,
    show { l : ℕ | IsKhavinsonShapiroExponent (0 : MvPolynomial (Fin d) ℂ) l } = ∅ from
      Set.eq_empty_of_forall_notMem (not_isKhavinsonShapiroExponent_zero_poly hd),
    csSup_empty, bot_eq_zero]

/-- Any nonzero homogeneous polynomial `P` on `Fin d` of degree `k ≥ 1` forces `1 ≤ d`. -/
theorem nonempty_fin_of_isHomogeneous_ne_zero {d k : ℕ} {R : Type*} [CommSemiring R]
    {P : MvPolynomial (Fin d) R} (hP : P.IsHomogeneous k) (hP0 : P ≠ 0) (hk : 1 ≤ k) :
    1 ≤ d := by
  obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.mpr hP0
  have hdeg : α.degree = k := by
    rw [Finsupp.degree_eq_weight_one]; exact hP (MvPolynomial.mem_support_iff.mp hα)
  have hα_ne : α ≠ 0 := by rintro rfl; simp at hdeg; omega
  obtain ⟨j, _⟩ : ∃ j : Fin d, α j ≠ 0 := by by_contra! h; exact hα_ne (Finsupp.ext h)
  exact Nat.one_le_of_lt j.isLt

end ExtremalAndKS

end Papers.arxiv_2402_19153
