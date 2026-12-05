module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Feigin, Leo Kaminski, Ian A. B.
   Strachan, "Legendre transforms for type $A_{n}$ and $B_{n}$ $\vee$-systems",
   arXiv:2407.20349v1, https://arxiv.org/abs/2407.20349, DOI:
   https://doi.org/10.1088/1751-8121/ad8cb3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2407_20349.PartialCalculus

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# WDVV Equations, Dubrovin's Legendre Transformations, and Polynomial Building Blocks

Formalization of Section 1 of Feigin--Kaminski--Strachan
(`arXiv:2407.20349v1`): the univariate $z^2 \log z$, quadratic, and cubic polynomial calculus,
generalized WDVV equations (`SatisfiesWDVVAt` and `SatisfiesWDVVOn`), invariance under quadratic
additions, scalar rescalings, and invertible affine coordinate changes, and Dubrovin's Legendre
transformations (`IsLegendreTransformOn` and `IsLegendreTransformModQuadOn`).

## Main declarations

* Univariate & polynomial helpers: `Papers.arxiv_2407_20349.sqMulLog`,
  `Papers.arxiv_2407_20349.quadPoly`, `Papers.arxiv_2407_20349.thirdDerivMatrix_add_quadPoly`,
  `Papers.arxiv_2407_20349.secondPartial_cubic_term`,
  `Papers.arxiv_2407_20349.thirdPartial_cubic_term`
* WDVV predicates & invariance: `Papers.arxiv_2407_20349.SatisfiesWDVVAt`,
  `Papers.arxiv_2407_20349.SatisfiesWDVVOn`,
  `Papers.arxiv_2407_20349.satisfiesWDVVAt_add_quadPoly`,
  `Papers.arxiv_2407_20349.satisfiesWDVVOn_add_quadPoly`,
  `Papers.arxiv_2407_20349.satisfiesWDVVAt_smul`,
  `Papers.arxiv_2407_20349.satisfiesWDVVOn_smul`,
  `Papers.arxiv_2407_20349.satisfiesWDVVAt_smul_metric`,
  `Papers.arxiv_2407_20349.satisfiesWDVVOn_smul_metric`,
  `Papers.arxiv_2407_20349.satisfiesWDVVAt_comp_linearEquiv`,
  `Papers.arxiv_2407_20349.satisfiesWDVVOn_comp_linearEquiv`
* Dubrovin's Legendre transformations: `Papers.arxiv_2407_20349.IsLegendreTransformOn`,
  `Papers.arxiv_2407_20349.IsLegendreTransformModQuadOn`,
  `Papers.arxiv_2407_20349.hatEta_eq_sum_hatQ_mul_thirdDerivMatrix`,
  `Papers.arxiv_2407_20349.satisfiesWDVVAt_of_isLegendreTransformOn`,
  `Papers.arxiv_2407_20349.satisfiesWDVVAt_of_isLegendreTransformModQuadOn`,
  `Papers.arxiv_2407_20349.satisfiesWDVVOn_of_isLegendreTransformOn`,
  `Papers.arxiv_2407_20349.satisfiesWDVVOn_of_isLegendreTransformModQuadOn`

## Source correspondence

Corresponds to `main.tex` Section 1:
`\eqref{eqn.intro.WDVV}`, `\eqref{eqn.intro.WDVVtransformed}`, `\label{dfn.lt}`
(`\eqref{eqn.intro.hatx(x)}`), metric identity `\sum_l \hat{q}_l \widehat{F}_{\alpha\beta l}`,
and Proposition 1.2 (lines 120–122).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_20349

open Filter Matrix Set TauCeti
open scoped ContDiff Topology

/-! ### Univariate $z^2 \log z$, Quadratic, and Cubic Polynomial Helpers -/

section PolynomialHelpers

variable {n : ℕ}

/-- The univariate WDVV building block $z^2 \log z$. -/
noncomputable def sqMulLog (z : ℂ) : ℂ := z ^ 2 * Complex.log z

/-- Definitional unfolding of `sqMulLog`. -/
theorem sqMulLog_def (z : ℂ) : sqMulLog z = z ^ 2 * Complex.log z := by
  rfl

/-- Regularity of `sqMulLog` on the slit plane. -/
theorem contDiffAt_sqMulLog {z : ℂ} (hz : z ∈ Complex.slitPlane) {m : ℕ∞ω} :
    ContDiffAt ℂ m sqMulLog z := by
  rw [show sqMulLog = fun w : ℂ ↦ w ^ 2 * Complex.log w from funext sqMulLog_def]
  exact (contDiffAt_id.pow 2).mul (Complex.contDiffAt_log hz)

/-- First derivative of `sqMulLog` on the slit plane: $(z^2 \log z)' = 2 z \log z + z$. -/
theorem hasDerivAt_sqMulLog {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt sqMulLog (2 * z * Complex.log z + z) z := by
  rw [show sqMulLog = fun w : ℂ ↦ w ^ 2 * Complex.log w from funext sqMulLog_def]
  refine ((by simpa using hasDerivAt_pow 2 z : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z).mul
    (Complex.hasStrictDerivAt_log hz).hasDerivAt).congr_deriv ?_
  field_simp [Complex.slitPlane_ne_zero hz]

/-- Second derivative of `sqMulLog` on the slit plane: $(z^2 \log z)'' = 2 \log z + 3$. -/
theorem hasDerivAt_sqMulLog_deriv {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (deriv sqMulLog) (2 * Complex.log z + 3) z := by
  have hev : deriv sqMulLog =ᶠ[𝓝 z] fun w : ℂ ↦ 2 * w * Complex.log w + w :=
    Filter.Eventually.mono (Complex.isOpen_slitPlane.mem_nhds hz) fun _ hw ↦
      (hasDerivAt_sqMulLog hw).deriv
  have h1 : HasDerivAt (fun w : ℂ ↦ 2 * w) 2 z := by
    simpa using (hasDerivAt_id z).const_mul (2 : ℂ)
  refine (((h1.mul (Complex.hasStrictDerivAt_log hz).hasDerivAt).add
    (hasDerivAt_id z)).congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp [Complex.slitPlane_ne_zero hz]; ring

/-- Third derivative of `sqMulLog` in `HasDerivAt` form on the slit plane. -/
theorem hasDerivAt_sqMulLog_deriv_deriv {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (deriv (deriv sqMulLog)) (2 / z) z := by
  have hev : deriv (deriv sqMulLog) =ᶠ[𝓝 z] fun w : ℂ ↦ 2 * Complex.log w + 3 :=
    Filter.Eventually.mono (Complex.isOpen_slitPlane.mem_nhds hz) fun _ hw ↦
      (hasDerivAt_sqMulLog_deriv hw).deriv
  exact (((((Complex.hasStrictDerivAt_log hz).hasDerivAt).const_mul 2).add_const 3)
    |>.congr_of_eventuallyEq hev).congr_deriv (by ring)

/-- Third iterated derivative of `sqMulLog` on the slit plane: $(z^2 \log z)''' = 2 / z$. -/
theorem iteratedDeriv_three_sqMulLog {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    iteratedDeriv 3 sqMulLog z = 2 / z := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_sqMulLog_deriv_deriv hz).deriv

/-- General complex quadratic polynomial
$c_0 + \sum_i c_1(i) x_i + \sum_{i,j} q_2(i, j) x_i x_j$. -/
def quadPoly (c0 : ℂ) (c1 : Fin n → ℂ) (q2 : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) : ℂ :=
  c0 + ∑ i, c1 i * x i + ∑ i, ∑ j, q2 i j * x i * x j

/-- Definitional unfolding of `quadPoly`. -/
theorem quadPoly_def (c0 : ℂ) (c1 : Fin n → ℂ) (q2 : Matrix (Fin n) (Fin n) ℂ)
    (x : Fin n → ℂ) :
    quadPoly c0 c1 q2 x = c0 + ∑ i, c1 i * x i + ∑ i, ∑ j, q2 i j * x i * x j := by
  rfl

/-- Every quadratic polynomial is $C^m$ everywhere on `Fin n → ℂ`. -/
theorem contDiff_quadPoly (c0 : ℂ) (c1 : Fin n → ℂ) (q2 : Matrix (Fin n) (Fin n) ℂ) {m : ℕ∞ω} :
    ContDiff ℂ m (quadPoly c0 c1 q2) := by
  rw [show quadPoly c0 c1 q2 = fun x ↦ c0 + ∑ i, c1 i * x i + ∑ i, ∑ j, q2 i j * x i * x j
    from funext (quadPoly_def c0 c1 q2)]
  exact (contDiff_const.add (ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_apply ℂ _ i))).add
    (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      (contDiff_const.mul (contDiff_apply ℂ _ i)).mul (contDiff_apply ℂ _ j))

/-- First partial derivative of `quadPoly`. -/
theorem partialDeriv_quadPoly (c0 : ℂ) (c1 : Fin n → ℂ) (q2 : Matrix (Fin n) (Fin n) ℂ)
    (b : Fin n) (y : Fin n → ℂ) :
    partialDeriv b (quadPoly c0 c1 q2) y = c1 b + ∑ i, (q2 i b + q2 b i) * y i := by
  let p : Fin n → (Fin n → ℂ) →L[ℂ] ℂ := fun k ↦ ContinuousLinearMap.proj k
  have hf : HasFDerivAt (quadPoly c0 c1 q2) (∑ i : Fin n, c1 i • p i + ∑ i : Fin n, ∑ j : Fin n,
      ((q2 i j * y j) • p i + (q2 i j * y i) • p j)) y := by
    rw [show quadPoly c0 c1 q2 = fun z ↦ c0 + ∑ i, c1 i * z i + ∑ i, ∑ j, q2 i j * z i * z j
      from funext (quadPoly_def c0 c1 q2)]
    exact ((HasFDerivAt.fun_sum fun i _ ↦ ((p i).hasFDerivAt (x := y)).const_mul (c1 i)).const_add
      c0).add (HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
        ((((p i).hasFDerivAt (x := y)).const_mul (q2 i j)).mul
          ((p j).hasFDerivAt (x := y))).congr_fderiv (by ext v; simp [p]; ring))
  rw [hasFDerivAt_partialDeriv_eq hf]
  simp only [p, add_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [show (∑ i : Fin n, ∑ j : Fin n, if i = b then q2 i j * y j else 0) =
      ∑ j : Fin n, q2 b j * y j by simp, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Second partial derivatives of `quadPoly`: $\partial_a \partial_b Q = q_2(a, b) + q_2(b, a)$. -/
theorem secondPartial_quadPoly (c0 : ℂ) (c1 : Fin n → ℂ) (q2 : Matrix (Fin n) (Fin n) ℂ)
    (a b : Fin n) (x : Fin n → ℂ) :
    secondPartial a b (quadPoly c0 c1 q2) x = q2 a b + q2 b a := by
  let p : Fin n → (Fin n → ℂ) →L[ℂ] ℂ := fun k ↦ ContinuousLinearMap.proj k
  have hf : HasFDerivAt (fun y : Fin n → ℂ ↦ c1 b + ∑ i, (q2 i b + q2 b i) * y i)
      (∑ i : Fin n, (q2 i b + q2 b i) • p i) x :=
    (HasFDerivAt.fun_sum fun i _ ↦ ((p i).hasFDerivAt (x := x)).const_mul _).const_add (c1 b)
  rw [secondPartial_def, funext (partialDeriv_quadPoly c0 c1 q2 b), hasFDerivAt_partialDeriv_eq hf]
  simp [p, Pi.single_apply, add_comm]

/-- All third partial derivatives of `quadPoly` vanish. -/
theorem thirdPartial_quadPoly (c0 : ℂ) (c1 : Fin n → ℂ) (q2 : Matrix (Fin n) (Fin n) ℂ)
    (k r s : Fin n) (x : Fin n → ℂ) : thirdPartial k r s (quadPoly c0 c1 q2) x = 0 := by
  rw [thirdPartial_def, show secondPartial r s (quadPoly c0 c1 q2) = fun _ ↦ q2 r s + q2 s r from
    funext (secondPartial_quadPoly c0 c1 q2 r s), partialDeriv_const]

/-- Adding a quadratic polynomial does not change `thirdDerivMatrix` at a $C^3$ point. -/
theorem thirdDerivMatrix_add_quadPoly {F : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (hF : ContDiffAt ℂ 3 F x) (c0 : ℂ) (c1 : Fin n → ℂ) (q2 : Matrix (Fin n) (Fin n) ℂ)
    (k : Fin n) :
    thirdDerivMatrix (fun y ↦ F y + quadPoly c0 c1 q2 y) k x = thirdDerivMatrix F k x := by
  ext r s; rw [thirdDerivMatrix_apply, thirdPartial_add hF (contDiff_quadPoly c0 c1 q2).contDiffAt,
    thirdPartial_quadPoly, add_zero, thirdDerivMatrix_apply]

private lemma boole_mul_boole (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (1 : ℂ) else 0) * (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
  by_cases hP : P <;> simp [hP]

private lemma boole_mul_mid (P Q : Prop) [Decidable P] [Decidable Q] (a : ℂ) :
    (if P then (1 : ℂ) else 0) * a * (if Q then 1 else 0) = (if P ∧ Q then 1 else 0) * a := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-- Second partial derivative of a cubic monomial $x_i x_j x_l$. -/
theorem secondPartial_cubic_term (r s i j l : Fin n) (x : Fin n → ℂ) :
    secondPartial r s (fun y : Fin n → ℂ ↦ y i * y j * y l) x =
      ((if i = s ∧ j = r then 1 else 0) + (if i = r ∧ j = s then 1 else 0)) * x l +
        ((if i = s ∧ l = r then 1 else 0) + (if i = r ∧ l = s then 1 else 0)) * x j +
        ((if j = s ∧ l = r then 1 else 0) + (if j = r ∧ l = s then 1 else 0)) * x i := by
  let p : Fin n → (Fin n → ℂ) →L[ℂ] ℂ := fun k ↦ ContinuousLinearMap.proj k
  have h1 : ∀ y : Fin n → ℂ, partialDeriv s (fun z : Fin n → ℂ ↦ z i * z j * z l) y =
      (if i = s then 1 else 0) * (y j * y l) + (if j = s then 1 else 0) * (y i * y l) +
        (if l = s then 1 else 0) * (y i * y j) := fun y ↦ by
    have hfd := (((p i).hasFDerivAt (x := y)).mul ((p j).hasFDerivAt (x := y))).mul
      ((p l).hasFDerivAt (x := y))
    change HasFDerivAt (fun z : Fin n → ℂ ↦ z i * z j * z l) _ y at hfd
    rw [hasFDerivAt_partialDeriv_eq hfd]; simp only [p, add_apply, smul_apply, Pi.mul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply]; ring
  have h2 := (((((p j).hasFDerivAt (x := x)).mul ((p l).hasFDerivAt (x := x))).const_mul
        (if i = s then (1 : ℂ) else 0)).add ((((p i).hasFDerivAt (x := x)).mul
        ((p l).hasFDerivAt (x := x))).const_mul (if j = s then (1 : ℂ) else 0))).add
      ((((p i).hasFDerivAt (x := x)).mul ((p j).hasFDerivAt (x := x))).const_mul
        (if l = s then (1 : ℂ) else 0))
  change HasFDerivAt (fun y : Fin n → ℂ ↦ (if i = s then 1 else 0) * (y j * y l) +
    (if j = s then 1 else 0) * (y i * y l) + (if l = s then 1 else 0) * (y i * y j)) _ x at h2
  rw [secondPartial_def, funext h1, hasFDerivAt_partialDeriv_eq h2]
  simp only [p, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply,
    mul_add, ← mul_assoc, boole_mul_mid]
  rw [show (if j = s ∧ i = r then (1 : ℂ) else 0) = if i = r ∧ j = s then 1 else 0 by
      simp [and_comm],
    show (if l = s ∧ i = r then (1 : ℂ) else 0) = if i = r ∧ l = s then 1 else 0 by
      simp [and_comm],
    show (if l = s ∧ j = r then (1 : ℂ) else 0) = if j = r ∧ l = s then 1 else 0 by
      simp [and_comm]]
  ring

/-- Third partial derivative of a cubic monomial $x_i x_j x_l$. -/
theorem thirdPartial_cubic_term (k r s i j l : Fin n) (x : Fin n → ℂ) :
    thirdPartial k r s (fun y : Fin n → ℂ ↦ y i * y j * y l) x =
      (if i = k ∧ j = r ∧ l = s then 1 else 0) + (if i = k ∧ j = s ∧ l = r then 1 else 0) +
        (if i = r ∧ j = k ∧ l = s then 1 else 0) + (if i = r ∧ j = s ∧ l = k then 1 else 0) +
        (if i = s ∧ j = k ∧ l = r then 1 else 0) + (if i = s ∧ j = r ∧ l = k then 1 else 0) := by
  let p : Fin n → (Fin n → ℂ) →L[ℂ] ℂ := fun t ↦ ContinuousLinearMap.proj t
  have hf := ((((p l).hasFDerivAt (x := x)).const_mul
        ((if i = s ∧ j = r then (1 : ℂ) else 0) + (if i = r ∧ j = s then 1 else 0))).add
      (((p j).hasFDerivAt (x := x)).const_mul
        ((if i = s ∧ l = r then (1 : ℂ) else 0) + (if i = r ∧ l = s then 1 else 0)))).add
      (((p i).hasFDerivAt (x := x)).const_mul
        ((if j = s ∧ l = r then (1 : ℂ) else 0) + (if j = r ∧ l = s then 1 else 0)))
  change HasFDerivAt (fun y : Fin n → ℂ ↦
      ((if i = s ∧ j = r then 1 else 0) + (if i = r ∧ j = s then 1 else 0)) * y l +
        ((if i = s ∧ l = r then 1 else 0) + (if i = r ∧ l = s then 1 else 0)) * y j +
        ((if j = s ∧ l = r then 1 else 0) + (if j = r ∧ l = s then 1 else 0)) * y i) _ x at hf
  rw [thirdPartial_def, funext (secondPartial_cubic_term r s i j l),
    hasFDerivAt_partialDeriv_eq hf]
  simp only [p, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply,
    add_mul, boole_mul_boole]
  rw [if_congr (by tauto : (i = s ∧ j = r) ∧ l = k ↔ i = s ∧ j = r ∧ l = k) rfl rfl,
    if_congr (by tauto : (i = r ∧ j = s) ∧ l = k ↔ i = r ∧ j = s ∧ l = k) rfl rfl,
    if_congr (by tauto : (i = s ∧ l = r) ∧ j = k ↔ i = s ∧ j = k ∧ l = r) rfl rfl,
    if_congr (by tauto : (i = r ∧ l = s) ∧ j = k ↔ i = r ∧ j = k ∧ l = s) rfl rfl,
    if_congr (by tauto : (j = s ∧ l = r) ∧ i = k ↔ i = k ∧ j = s ∧ l = r) rfl rfl,
    if_congr (by tauto : (j = r ∧ l = s) ∧ i = k ↔ i = k ∧ j = r ∧ l = s) rfl rfl]
  ring

end PolynomialHelpers

/-! ### WDVV Equations and Dubrovin's Legendre Transformations -/

section WDVVAndLegendre

variable {n : ℕ}

/-- Generalized WDVV equations at $x$ with respect to $\eta$: $\det\eta$ is a unit and
$F_i(x)\,\eta^{-1}\,F_j(x) = F_j(x)\,\eta^{-1}\,F_i(x)$ for all $i, j$. -/
def SatisfiesWDVVAt (F : (Fin n → ℂ) → ℂ) (η : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) : Prop :=
  IsUnit η.det ∧ ∀ i j : Fin n,
    thirdDerivMatrix F i x * η⁻¹ * thirdDerivMatrix F j x =
      thirdDerivMatrix F j x * η⁻¹ * thirdDerivMatrix F i x

/-- Generalized WDVV equations on $U$ with respect to $\eta$. -/
def SatisfiesWDVVOn (F : (Fin n → ℂ) → ℂ) (η : Matrix (Fin n) (Fin n) ℂ)
    (U : Set (Fin n → ℂ)) : Prop :=
  ∀ x ∈ U, SatisfiesWDVVAt F η x

/-- Definitional characterization of `SatisfiesWDVVAt`. -/
theorem satisfiesWDVVAt_def (F : (Fin n → ℂ) → ℂ) (η : Matrix (Fin n) (Fin n) ℂ)
    (x : Fin n → ℂ) :
    SatisfiesWDVVAt F η x ↔ IsUnit η.det ∧ ∀ i j : Fin n,
      thirdDerivMatrix F i x * η⁻¹ * thirdDerivMatrix F j x =
        thirdDerivMatrix F j x * η⁻¹ * thirdDerivMatrix F i x := by
  rfl

/-- Definitional characterization of `SatisfiesWDVVOn`. -/
theorem satisfiesWDVVOn_def (F : (Fin n → ℂ) → ℂ) (η : Matrix (Fin n) (Fin n) ℂ)
    (U : Set (Fin n → ℂ)) : SatisfiesWDVVOn F η U ↔ ∀ x ∈ U, SatisfiesWDVVAt F η x := by
  rfl

/-- Adding a quadratic polynomial preserves `SatisfiesWDVVAt` at a $C^3$ point. -/
theorem satisfiesWDVVAt_add_quadPoly {F : (Fin n → ℂ) → ℂ} {η : Matrix (Fin n) (Fin n) ℂ}
    {x : Fin n → ℂ} (hF : ContDiffAt ℂ 3 F x) (c0 : ℂ) (c1 : Fin n → ℂ)
    (q2 : Matrix (Fin n) (Fin n) ℂ) :
    SatisfiesWDVVAt (fun y ↦ F y + quadPoly c0 c1 q2 y) η x ↔ SatisfiesWDVVAt F η x := by
  simp only [satisfiesWDVVAt_def, thirdDerivMatrix_add_quadPoly hF]

/-- Adding a quadratic polynomial preserves `SatisfiesWDVVOn` on an open $C^3$ domain. -/
theorem satisfiesWDVVOn_add_quadPoly {F : (Fin n → ℂ) → ℂ} {η : Matrix (Fin n) (Fin n) ℂ}
    {U : Set (Fin n → ℂ)} (hF : ContDiffOn ℂ 3 F U) (hU : IsOpen U) (c0 : ℂ) (c1 : Fin n → ℂ)
    (q2 : Matrix (Fin n) (Fin n) ℂ) :
    SatisfiesWDVVOn (fun y ↦ F y + quadPoly c0 c1 q2 y) η U ↔ SatisfiesWDVVOn F η U :=
  ⟨fun h x hx ↦ (satisfiesWDVVAt_add_quadPoly (hF.contDiffAt (hU.mem_nhds hx)) c0 c1 q2).mp
      (h x hx),
    fun h x hx ↦ (satisfiesWDVVAt_add_quadPoly (hF.contDiffAt (hU.mem_nhds hx)) c0 c1 q2).mpr
      (h x hx)⟩

/-- Nonzero scalar multiplication of the prepotential preserves `SatisfiesWDVVAt`. -/
theorem satisfiesWDVVAt_smul {F : (Fin n → ℂ) → ℂ} {η : Matrix (Fin n) (Fin n) ℂ}
    {x : Fin n → ℂ} {c : ℂ} (hc : c ≠ 0) :
    SatisfiesWDVVAt (fun y ↦ c * F y) η x ↔ SatisfiesWDVVAt F η x := by
  simp only [satisfiesWDVVAt_def, thirdDerivMatrix_const_mul, smul_mul_assoc, mul_smul_comm,
    smul_smul]
  refine and_congr_right fun _ ↦ forall₂_congr fun i j ↦ ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ (c * c)⁻¹ • M) h
  rwa [smul_smul, smul_smul, inv_mul_cancel₀ (mul_ne_zero hc hc), one_smul, one_smul] at h1

/-- Nonzero scalar multiplication of the prepotential preserves `SatisfiesWDVVOn`. -/
theorem satisfiesWDVVOn_smul {F : (Fin n → ℂ) → ℂ} {η : Matrix (Fin n) (Fin n) ℂ}
    {U : Set (Fin n → ℂ)} {c : ℂ} (hc : c ≠ 0) :
    SatisfiesWDVVOn (fun y ↦ c * F y) η U ↔ SatisfiesWDVVOn F η U := by
  simp only [satisfiesWDVVOn_def, satisfiesWDVVAt_smul hc]

/-- Joint nonzero scalar rescaling of prepotential and metric preserves `SatisfiesWDVVAt`. -/
theorem satisfiesWDVVAt_smul_metric {F : (Fin n → ℂ) → ℂ} {η : Matrix (Fin n) (Fin n) ℂ}
    {x : Fin n → ℂ} {c : ℂ} (hc : c ≠ 0) :
    SatisfiesWDVVAt (fun y ↦ c * F y) (c • η) x ↔ SatisfiesWDVVAt F η x := by
  have hdet : IsUnit (c • η).det ↔ IsUnit η.det := by
    rw [Matrix.det_smul, isUnit_iff_ne_zero, isUnit_iff_ne_zero, mul_ne_zero_iff,
      and_iff_right (pow_ne_zero _ hc)]
  have hinv : IsUnit η.det → (c • η)⁻¹ = c⁻¹ • η⁻¹ := fun hη ↦ Matrix.inv_eq_right_inv (by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, Matrix.mul_nonsing_inv _ hη])
  simp only [satisfiesWDVVAt_def, thirdDerivMatrix_const_mul]
  refine ⟨fun ⟨hηc, hwdvv⟩ ↦ ⟨hdet.mp hηc, fun i j ↦ ?_⟩,
    fun ⟨hη, hwdvv⟩ ↦ ⟨hdet.mpr hη, fun i j ↦ ?_⟩⟩
  · have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ c⁻¹ • M) (hwdvv i j)
    rw [hinv (hdet.mp hηc)] at h1; simp only [smul_mul_assoc, mul_smul_comm, smul_smul] at h1
    have hcc : c⁻¹ * (c * (c⁻¹ * c)) = 1 := by field_simp [hc]
    simpa [hcc] using h1
  · rw [hinv hη]; simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hwdvv i j]

/-- Joint nonzero scalar rescaling of prepotential and metric preserves `SatisfiesWDVVOn`. -/
theorem satisfiesWDVVOn_smul_metric {F : (Fin n → ℂ) → ℂ} {η : Matrix (Fin n) (Fin n) ℂ}
    {U : Set (Fin n → ℂ)} {c : ℂ} (hc : c ≠ 0) :
    SatisfiesWDVVOn (fun y ↦ c * F y) (c • η) U ↔ SatisfiesWDVVOn F η U := by
  simp only [satisfiesWDVVOn_def, satisfiesWDVVAt_smul_metric hc]

private lemma linearEquiv_toMatrix_mul_symm (A : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) :
    LinearMap.toMatrix' (A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) *
      LinearMap.toMatrix' (A.symm : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) = 1 := by
  rw [← LinearMap.toMatrix'_mul]; ext i j
  simp [Matrix.one_apply, LinearMap.toMatrix'_apply, Pi.single_apply]

private lemma linearEquiv_toMatrix_isUnit (A : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) :
    IsUnit (LinearMap.toMatrix' (A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))).det :=
  isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have := congrArg Matrix.det (linearEquiv_toMatrix_mul_symm A)
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this; exact zero_ne_one this

private lemma inv_conj_transpose_eq {M η : Matrix (Fin n) (Fin n) ℂ}
    (hM : IsUnit M.det) (hη : IsUnit η.det) : (Mᵀ * η * M)⁻¹ = M⁻¹ * η⁻¹ * (Mᵀ)⁻¹ := by
  have hMT : IsUnit (Mᵀ).det := by simpa [Matrix.det_transpose] using hM
  apply Matrix.inv_eq_right_inv
  calc (Mᵀ * η * M) * (M⁻¹ * η⁻¹ * (Mᵀ)⁻¹)
      = Mᵀ * η * (M * M⁻¹) * η⁻¹ * (Mᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = Mᵀ * (η * η⁻¹) * (Mᵀ)⁻¹ := by
        rw [Matrix.mul_nonsing_inv _ hM, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_nonsing_inv _ hη, Matrix.mul_one, Matrix.mul_nonsing_inv _ hMT]

private lemma satisfiesWDVVAt_comp_linearEquiv_of (A : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))
    (v : Fin n → ℂ) {F : (Fin n → ℂ) → ℂ} {η : Matrix (Fin n) (Fin n) ℂ} {x : Fin n → ℂ}
    (hF : ContDiffAt ℂ 3 F (A x + v)) (lam : ℂ) :
    let M : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' (A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    SatisfiesWDVVAt F η (A x + v) →
      SatisfiesWDVVAt (fun y ↦ lam * F (A y + v)) (Mᵀ * η * M) x := by
  intro M ⟨hη, hwdvv⟩
  have hM : IsUnit M.det := linearEquiv_toMatrix_isUnit A
  have hM0 : M.det ≠ 0 := hM.ne_zero
  have hMT : IsUnit (Mᵀ).det := by simpa [Matrix.det_transpose] using hM
  have hdet' : IsUnit (Mᵀ * η * M).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, isUnit_iff_ne_zero]
    exact mul_ne_zero (mul_ne_zero hM0 hη.ne_zero) hM0
  refine ⟨hdet', fun i j ↦ ?_⟩
  have hG : ∀ k : Fin n, thirdDerivMatrix (fun y ↦ lam * F (A y + v)) k x =
      lam • ∑ a : Fin n, M a k • (Mᵀ * thirdDerivMatrix F a (A x + v) * M) := fun k ↦ by
    rw [thirdDerivMatrix_const_mul]; congr 1
    exact thirdDerivMatrix_comp_affine A.toLinearMap v hF k
  have hconj : ∀ a b : Fin n, (Mᵀ * thirdDerivMatrix F a (A x + v) * M) * (Mᵀ * η * M)⁻¹ *
      (Mᵀ * thirdDerivMatrix F b (A x + v) * M) =
      Mᵀ * (thirdDerivMatrix F a (A x + v) * η⁻¹ * thirdDerivMatrix F b (A x + v)) * M := by
    intro a b; rw [inv_conj_transpose_eq hM hη]
    calc (Mᵀ * thirdDerivMatrix F a (A x + v) * M) * (M⁻¹ * η⁻¹ * (Mᵀ)⁻¹) *
          (Mᵀ * thirdDerivMatrix F b (A x + v) * M)
        = Mᵀ * thirdDerivMatrix F a (A x + v) * (M * M⁻¹) * η⁻¹ * ((Mᵀ)⁻¹ * Mᵀ) *
            thirdDerivMatrix F b (A x + v) * M := by simp only [Matrix.mul_assoc]
      _ = Mᵀ * (thirdDerivMatrix F a (A x + v) * η⁻¹ * thirdDerivMatrix F b (A x + v)) * M := by
          rw [Matrix.mul_nonsing_inv _ hM, Matrix.mul_one, Matrix.nonsing_inv_mul _ hMT,
            Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hG i, hG j]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Finset.sum_mul, Finset.mul_sum, hconj,
    Finset.smul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hwdvv b a]; congr 1; ring

/-- Invertible affine change of coordinates equivalence for `SatisfiesWDVVAt`. -/
theorem satisfiesWDVVAt_comp_linearEquiv (A : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) (v : Fin n → ℂ)
    {F : (Fin n → ℂ) → ℂ} {η : Matrix (Fin n) (Fin n) ℂ} {x : Fin n → ℂ}
    (hF : ContDiffAt ℂ 3 F (A x + v)) {lam : ℂ} (hlam : lam ≠ 0) :
    let M : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' (A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    SatisfiesWDVVAt (fun y ↦ lam * F (A y + v)) (Mᵀ * η * M) x ↔
      SatisfiesWDVVAt F η (A x + v) := by
  intro M; refine ⟨fun hG ↦ ?_, satisfiesWDVVAt_comp_linearEquiv_of A v hF lam⟩
  set Minv : Matrix (Fin n) (Fin n) ℂ :=
    LinearMap.toMatrix' (A.symm : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))
  have hxy : A.symm (A x + v) + (-A.symm v) = x := by simp
  have hAff : ContDiffAt ℂ 3 (fun y ↦ lam * F (A y + v)) (A.symm (A x + v) + (-A.symm v)) := by
    rw [hxy]; exact (hF.comp x (A.toLinearMap.toContinuousLinearMap.contDiff.contDiffAt.add
      contDiffAt_const)).const_smul lam
  have hG' : SatisfiesWDVVAt (fun y ↦ lam * F (A y + v)) (Mᵀ * η * M)
      (A.symm (A x + v) + (-A.symm v)) := by rwa [hxy]
  have hback := satisfiesWDVVAt_comp_linearEquiv_of A.symm (-A.symm v) hAff lam⁻¹ hG'
  have hF_eq : (fun y ↦ lam⁻¹ * (lam * F (A (A.symm y + (-A.symm v)) + v))) = F := by
    funext y; simp [inv_mul_cancel_left₀ hlam]
  have hη_eq : Minvᵀ * (Mᵀ * η * M) * Minv = η := by
    have hMM := linearEquiv_toMatrix_mul_symm A
    have hMT : Minvᵀ * Mᵀ = 1 := by rw [← Matrix.transpose_mul, hMM, Matrix.transpose_one]
    calc Minvᵀ * (Mᵀ * η * M) * Minv = (Minvᵀ * Mᵀ) * η * (M * Minv) := by
          simp only [Matrix.mul_assoc]
      _ = η := by rw [hMT, hMM, Matrix.one_mul, Matrix.mul_one]
  change SatisfiesWDVVAt (fun y ↦ lam⁻¹ * (lam * F (A (A.symm y + (-A.symm v)) + v)))
    (Minvᵀ * (Mᵀ * η * M) * Minv) (A x + v) at hback
  rwa [hF_eq, hη_eq] at hback

/-- Domain-level invertible affine change of coordinates for `SatisfiesWDVVOn`. -/
theorem satisfiesWDVVOn_comp_linearEquiv (A : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) (v : Fin n → ℂ)
    {F : (Fin n → ℂ) → ℂ} {η : Matrix (Fin n) (Fin n) ℂ} {U V : Set (Fin n → ℂ)}
    (hF : ∀ y ∈ V, ContDiffAt ℂ 3 F y) (hmaps : ∀ x ∈ U, A x + v ∈ V)
    {lam : ℂ} (hlam : lam ≠ 0) (hWDVV : SatisfiesWDVVOn F η V) :
    let M : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' (A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    SatisfiesWDVVOn (fun y ↦ lam * F (A y + v)) (Mᵀ * η * M) U := fun x hx ↦
  (satisfiesWDVVAt_comp_linearEquiv A v (hF (A x + v) (hmaps x hx)) hlam).mpr
    (hWDVV (A x + v) (hmaps x hx))

/-- Dubrovin's Legendre transformation $S_\gamma$. -/
def IsLegendreTransformOn (γ : Fin n) (η : Matrix (Fin n) (Fin n) ℂ)
    (F Fhat : (Fin n → ℂ) → ℂ) (T : (Fin n → ℂ) → (Fin n → ℂ))
    (U V : Set (Fin n → ℂ)) : Prop :=
  IsOpen U ∧ IsOpen V ∧ ContDiffOn ℂ 3 F U ∧ ContDiffOn ℂ 3 Fhat V ∧ IsUnit η.det ∧
    Set.MapsTo T U V ∧ DifferentiableOn ℂ T U ∧
    (∀ x ∈ U, IsUnit (LinearMap.toMatrix' (fderiv ℂ T x).toLinearMap).det) ∧
    (∀ x ∈ U, ∀ α : Fin n, (η *ᵥ T x) α = secondPartial α γ F x) ∧
    (∀ x ∈ U, ∀ α β : Fin n, secondPartial α β Fhat (T x) = secondPartial α β F x)

/-- Legendre transformation up to constant coordinate shifts and quadratic terms. -/
def IsLegendreTransformModQuadOn (γ : Fin n) (η : Matrix (Fin n) (Fin n) ℂ)
    (F Fhat : (Fin n → ℂ) → ℂ) (T : (Fin n → ℂ) → (Fin n → ℂ))
    (U V : Set (Fin n → ℂ)) : Prop :=
  IsOpen U ∧ IsOpen V ∧ ContDiffOn ℂ 3 F U ∧ ContDiffOn ℂ 3 Fhat V ∧ IsUnit η.det ∧
    Set.MapsTo T U V ∧ DifferentiableOn ℂ T U ∧
    (∀ x ∈ U, IsUnit (LinearMap.toMatrix' (fderiv ℂ T x).toLinearMap).det) ∧
    ∃ (c : Fin n → ℂ) (C : Matrix (Fin n) (Fin n) ℂ),
      (∀ x ∈ U, ∀ α : Fin n, (η *ᵥ T x) α = secondPartial α γ F x + c α) ∧
      (∀ x ∈ U, ∀ α β : Fin n, secondPartial α β Fhat (T x) = secondPartial α β F x + C α β)

/-- Definitional characterization of `IsLegendreTransformOn`. -/
theorem isLegendreTransformOn_def (γ : Fin n) (η : Matrix (Fin n) (Fin n) ℂ)
    (F Fhat : (Fin n → ℂ) → ℂ) (T : (Fin n → ℂ) → (Fin n → ℂ)) (U V : Set (Fin n → ℂ)) :
    IsLegendreTransformOn γ η F Fhat T U V ↔
      IsOpen U ∧ IsOpen V ∧ ContDiffOn ℂ 3 F U ∧ ContDiffOn ℂ 3 Fhat V ∧ IsUnit η.det ∧
        Set.MapsTo T U V ∧ DifferentiableOn ℂ T U ∧
        (∀ x ∈ U, IsUnit (LinearMap.toMatrix' (fderiv ℂ T x).toLinearMap).det) ∧
        (∀ x ∈ U, ∀ α : Fin n, (η *ᵥ T x) α = secondPartial α γ F x) ∧
        (∀ x ∈ U, ∀ α β : Fin n, secondPartial α β Fhat (T x) = secondPartial α β F x) := by
  rfl

/-- Definitional characterization of `IsLegendreTransformModQuadOn`. -/
theorem isLegendreTransformModQuadOn_def (γ : Fin n) (η : Matrix (Fin n) (Fin n) ℂ)
    (F Fhat : (Fin n → ℂ) → ℂ) (T : (Fin n → ℂ) → (Fin n → ℂ)) (U V : Set (Fin n → ℂ)) :
    IsLegendreTransformModQuadOn γ η F Fhat T U V ↔
      IsOpen U ∧ IsOpen V ∧ ContDiffOn ℂ 3 F U ∧ ContDiffOn ℂ 3 Fhat V ∧ IsUnit η.det ∧
        Set.MapsTo T U V ∧ DifferentiableOn ℂ T U ∧
        (∀ x ∈ U, IsUnit (LinearMap.toMatrix' (fderiv ℂ T x).toLinearMap).det) ∧
        ∃ (c : Fin n → ℂ) (C : Matrix (Fin n) (Fin n) ℂ),
          (∀ x ∈ U, ∀ α : Fin n, (η *ᵥ T x) α = secondPartial α γ F x + c α) ∧
          (∀ x ∈ U, ∀ α β : Fin n,
            secondPartial α β Fhat (T x) = secondPartial α β F x + C α β) := by
  rfl

/-- Every exact Legendre transformation satisfies `IsLegendreTransformModQuadOn`. -/
theorem IsLegendreTransformOn.toModQuadOn {γ : Fin n} {η : Matrix (Fin n) (Fin n) ℂ}
    {F Fhat : (Fin n → ℂ) → ℂ} {T : (Fin n → ℂ) → (Fin n → ℂ)} {U V : Set (Fin n → ℂ)}
    (h : IsLegendreTransformOn γ η F Fhat T U V) :
    IsLegendreTransformModQuadOn γ η F Fhat T U V := by
  rcases (isLegendreTransformOn_def _ _ _ _ _ _ _).mp h with
    ⟨hU, hV, hF, hFhat, hη, hmaps, hT, hJ, hcoord, hsec⟩
  exact (isLegendreTransformModQuadOn_def _ _ _ _ _ _ _).mpr
    ⟨hU, hV, hF, hFhat, hη, hmaps, hT, hJ, 0, 0,
      fun x hx α ↦ by simpa using hcoord x hx α, fun x hx α β ↦ by simpa using hsec x hx α β⟩

/-- Chain rule for third-derivative matrices under a Legendre transformation. -/
theorem thirdDerivMatrix_eq_sum_jacobian_smul_thirdDerivMatrix {γ : Fin n}
    {η : Matrix (Fin n) (Fin n) ℂ} {F Fhat : (Fin n → ℂ) → ℂ} {T : (Fin n → ℂ) → (Fin n → ℂ)}
    {U V : Set (Fin n → ℂ)} (hLT : IsLegendreTransformModQuadOn γ η F Fhat T U V)
    {x : Fin n → ℂ} (hx : x ∈ U) (k : Fin n) :
    thirdDerivMatrix F k x =
      ∑ l : Fin n, LinearMap.toMatrix' (fderiv ℂ T x).toLinearMap l k •
        thirdDerivMatrix Fhat l (T x) := by
  rcases (isLegendreTransformModQuadOn_def _ _ _ _ _ _ _).mp hLT with
    ⟨hU, hV, hF, hFhat, -, hmaps, hT, -, c, C, -, hsec⟩
  ext r s
  have hev : (fun y ↦ secondPartial r s Fhat (T y)) =ᶠ[𝓝 x] fun y ↦ secondPartial r s F y + C r s :=
    Filter.Eventually.mono (hU.mem_nhds hx) fun y hy ↦ hsec y hy r s
  have hg := ((contDiffOn_secondPartial hFhat hV (m := 1) (by norm_num) r s).differentiableOn
    one_ne_zero (T x) (hmaps hx)).differentiableAt (hV.mem_nhds (hmaps hx))
  have hFrs := ((contDiffOn_secondPartial hF hU (m := 1) (by norm_num) r s).differentiableOn
    one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)
  have hdiff := eventuallyEq_partialDeriv_eq hev k
  rw [partialDeriv_comp_map ((hT x hx).differentiableAt (hU.mem_nhds hx)) hg k,
    partialDeriv_add hFrs (differentiableAt_const _), partialDeriv_const, add_zero] at hdiff
  simp_rw [← thirdPartial_def] at hdiff
  simp only [thirdDerivMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
  exact hdiff.symm

/-- Transformed metric identity: if $\eta = \sum_k q_k F_k(x)$, then
$\eta = \sum_l \hat{q}_l \widehat{F}_l(T(x))$ with
$\hat{q}_l = \sum_k q_k \frac{\partial \hat{x}^l}{\partial x^k}$. -/
theorem hatEta_eq_sum_hatQ_mul_thirdDerivMatrix {γ : Fin n}
    {η : Matrix (Fin n) (Fin n) ℂ} {F Fhat : (Fin n → ℂ) → ℂ} {T : (Fin n → ℂ) → (Fin n → ℂ)}
    {U V : Set (Fin n → ℂ)} (hLT : IsLegendreTransformModQuadOn γ η F Fhat T U V)
    {x : Fin n → ℂ} (hx : x ∈ U) (q : Fin n → ℂ)
    (hη : η = ∑ k : Fin n, q k • thirdDerivMatrix F k x) :
    let hatQ : Fin n → ℂ :=
      fun l ↦ ∑ k : Fin n, q k * LinearMap.toMatrix' (fderiv ℂ T x).toLinearMap l k
    η = ∑ l : Fin n, hatQ l • thirdDerivMatrix Fhat l (T x) := by
  intro hatQ
  calc η = ∑ k : Fin n, q k • ∑ l : Fin n, LinearMap.toMatrix' (fderiv ℂ T x).toLinearMap l k •
          thirdDerivMatrix Fhat l (T x) := by
        rw [hη]; exact Finset.sum_congr rfl fun k _ ↦ by
          rw [thirdDerivMatrix_eq_sum_jacobian_smul_thirdDerivMatrix hLT hx k]
    _ = ∑ l : Fin n, hatQ l • thirdDerivMatrix Fhat l (T x) := by
        simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ ↦ by simp only [hatQ, Finset.sum_smul]

/-- Pointwise WDVV invariance under a Legendre transformation modulo quadratic shifts. -/
theorem satisfiesWDVVAt_of_isLegendreTransformModQuadOn {γ : Fin n}
    {η : Matrix (Fin n) (Fin n) ℂ} {F Fhat : (Fin n → ℂ) → ℂ} {T : (Fin n → ℂ) → (Fin n → ℂ)}
    {U V : Set (Fin n → ℂ)} (hLT : IsLegendreTransformModQuadOn γ η F Fhat T U V)
    {x : Fin n → ℂ} (hx : x ∈ U) (hWDVV : SatisfiesWDVVAt F η x) :
    SatisfiesWDVVAt Fhat η (T x) := by
  rcases (isLegendreTransformModQuadOn_def _ _ _ _ _ _ _).mp hLT with
    ⟨-, -, -, -, hη, -, -, hJ_all, -⟩
  have hJ := hJ_all x hx
  set J : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' (fderiv ℂ T x).toLinearMap
  have hFhat_eq : ∀ i : Fin n, thirdDerivMatrix Fhat i (T x) =
      ∑ k : Fin n, J⁻¹ k i • thirdDerivMatrix F k x := fun i ↦ by
    calc thirdDerivMatrix Fhat i (T x)
        = ∑ l : Fin n, (J * J⁻¹) l i • thirdDerivMatrix Fhat l (T x) := by
            rw [Matrix.mul_nonsing_inv _ hJ]; simp [Matrix.one_apply]
      _ = ∑ k : Fin n, J⁻¹ k i • ∑ l : Fin n, J l k • thirdDerivMatrix Fhat l (T x) := by
            simp_rw [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦
              Finset.sum_congr rfl fun l _ ↦ by rw [mul_comm (J⁻¹ k i) (J l k)]
      _ = ∑ k : Fin n, J⁻¹ k i • thirdDerivMatrix F k x := Finset.sum_congr rfl fun k _ ↦ by
            rw [← thirdDerivMatrix_eq_sum_jacobian_smul_thirdDerivMatrix hLT hx k]
  rw [satisfiesWDVVAt_def]; refine ⟨hη, fun i j ↦ ?_⟩
  rw [hFhat_eq i, hFhat_eq j]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul,
    Finset.smul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [((satisfiesWDVVAt_def _ _ _).mp hWDVV).2 k m, mul_comm (J⁻¹ k i) (J⁻¹ m j)]

/-- Pointwise WDVV invariance under an exact Legendre transformation. -/
theorem satisfiesWDVVAt_of_isLegendreTransformOn {γ : Fin n}
    {η : Matrix (Fin n) (Fin n) ℂ} {F Fhat : (Fin n → ℂ) → ℂ} {T : (Fin n → ℂ) → (Fin n → ℂ)}
    {U V : Set (Fin n → ℂ)} (hLT : IsLegendreTransformOn γ η F Fhat T U V)
    {x : Fin n → ℂ} (hx : x ∈ U) (hWDVV : SatisfiesWDVVAt F η x) :
    SatisfiesWDVVAt Fhat η (T x) :=
  satisfiesWDVVAt_of_isLegendreTransformModQuadOn hLT.toModQuadOn hx hWDVV

/-- Domain-level WDVV invariance under a Legendre transformation modulo quadratic shifts. -/
theorem satisfiesWDVVOn_of_isLegendreTransformModQuadOn {γ : Fin n}
    {η : Matrix (Fin n) (Fin n) ℂ} {F Fhat : (Fin n → ℂ) → ℂ} {T : (Fin n → ℂ) → (Fin n → ℂ)}
    {U V W : Set (Fin n → ℂ)} (hLT : IsLegendreTransformModQuadOn γ η F Fhat T U V)
    (hsurj : Set.SurjOn T U W) (hWDVV : SatisfiesWDVVOn F η U) :
    SatisfiesWDVVOn Fhat η W := fun _ hy ↦ by
  obtain ⟨x, hx, rfl⟩ := hsurj hy
  exact satisfiesWDVVAt_of_isLegendreTransformModQuadOn hLT hx (hWDVV x hx)

/-- Domain-level WDVV invariance under an exact Legendre transformation. -/
theorem satisfiesWDVVOn_of_isLegendreTransformOn {γ : Fin n}
    {η : Matrix (Fin n) (Fin n) ℂ} {F Fhat : (Fin n → ℂ) → ℂ} {T : (Fin n → ℂ) → (Fin n → ℂ)}
    {U V W : Set (Fin n → ℂ)} (hLT : IsLegendreTransformOn γ η F Fhat T U V)
    (hsurj : Set.SurjOn T U W) (hWDVV : SatisfiesWDVVOn F η U) :
    SatisfiesWDVVOn Fhat η W :=
  satisfiesWDVVOn_of_isLegendreTransformModQuadOn hLT.toModQuadOn hsurj hWDVV

end WDVVAndLegendre

end Papers.arxiv_2407_20349
