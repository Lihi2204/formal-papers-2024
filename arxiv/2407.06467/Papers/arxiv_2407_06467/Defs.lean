module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningchen Ying, Kwunlun Chu, Shingyu Leung,
   "A Constrained Least-Squares Ghost Sample Points (CLS-GSP) Method for Differential Operators
   on Point Clouds", arXiv:2407.06467, https://arxiv.org/abs/2407.06467. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Cardinal
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# CLS-GSP Method: Non-Constant Monomials, Radial Profiles, and Basis Regularity

Non-constant multivariate monomial indexing, the four smooth radial basis profiles from Section 3.2
(Inverse Quadratic, Multiquadric, Gaussian, and Inverse Multiquadric), the center-constrained
modified `CLS-GSP` radial basis functions, global $C^2$ regularity, and closed-form origin Laplacian
identities for Ying, Chu, and Leung (`arXiv:2407.06467`).

## Main declarations

* `NonconstMonomial`, `card_nonconstMonomial`, `card_nonconstMonomial_two`,
  `card_nonconstMonomial_three`: non-constant multivariate monomials up to degree `k` and exact
  dimension counts in general, 2D, and 3D settings.
* `iqProfile`, `mqProfile`, `gaProfile`, `imqProfile`, `contDiffOn_iqProfile`,
  `contDiffOn_mqProfile`, `contDiffOn_gaProfile`, `contDiffOn_imqProfile`: the four classical
  radial profiles $f(r)$ and their $C^2[0, \infty)$ regularity and within-derivatives.
* `radialSqKernel`, `clsGspBasis`, `clsGspBasisAt`, `contDiff_radialSqKernel`,
  `contDiff_clsGspBasis`: radial kernels $\phi(\|\mathbf{z} - \hat{\mathbf{x}}\|; c) =
  f(c \|\mathbf{z} - \hat{\mathbf{x}}\|^2)$ and modified center-vanishing `CLS-GSP` basis
  functions $\psi_{\hat{\mathbf{x}}}(\mathbf{z})$.
* `laplacian_finset_sum`, `laplacian_clsGspBasis_zero`, `laplacian_clsGspBasis_zero_radial_deriv`:
  closed-form origin Laplacian formulas for `clsGspBasis`.

## Source correspondence

`yinchuleu24_NoFormat.tex`:
*  (lines 344–345): `NonconstMonomial`, `card_nonconstMonomial`,
  `card_nonconstMonomial_two`, `card_nonconstMonomial_three`.
*  (lines 389–403): `radialSqKernel`, `clsGspBasis`, `clsGspBasis_zero`,
  `clsGspBasisAt`, `clsGspBasisAt_self`, `clsGspBasisAt_eq_shift`.
*  (lines 666, 722–733): `iqProfile`, `mqProfile`, `gaProfile`,
  `imqProfile`, `contDiffOn_*`, `laplacian_clsGspBasis_zero`,
  `laplacian_clsGspBasis_zero_radial_deriv`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Section 3.2 asymptotic scaling.
-/

public section

open Function Set Filter Topology InnerProductSpace Laplacian
open scoped InnerProductSpace

namespace Papers.arxiv_2407_06467

/-! ### 1. Non-Constant Multivariate Monomials -/

section NonconstMonomial

/-- A non-constant multi-index of total degree at most `k` in `D` variables, obtained by
excluding the zero multi-index from `MvPolynomial.PrincipalLattice D k`. -/
@[expose] def NonconstMonomial (D k : ℕ) : Type :=
  { α : MvPolynomial.PrincipalLattice D k // α.1 ≠ 0 }

instance (D k : ℕ) : DecidableEq (NonconstMonomial D k) :=
  inferInstanceAs (DecidableEq { α : MvPolynomial.PrincipalLattice D k // α.1 ≠ 0 })

instance (D k : ℕ) : Fintype (NonconstMonomial D k) :=
  inferInstanceAs (Fintype { α : MvPolynomial.PrincipalLattice D k // α.1 ≠ 0 })

/-- Extensionality for `NonconstMonomial D k`. -/
@[ext] theorem NonconstMonomial.ext {D k : ℕ} {α β : NonconstMonomial D k}
    (h : α.1.1 = β.1.1) : α = β := Subtype.ext (Subtype.ext h)

/-- Every non-constant Euclidean monomial vanishes at the origin `0`. -/
@[simp, grind =] theorem euclideanMonomial_nonconst_zero {D k : ℕ} (α : NonconstMonomial D k) :
    RadialBasis.euclideanMonomial D α.1.1 0 = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp α.2
  rw [RadialBasis.euclideanMonomial_def]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [zero_pow hj])

/-- Exact cardinality of `NonconstMonomial D k`: $\binom{D + k}{k} - 1$. -/
theorem card_nonconstMonomial (D k : ℕ) :
    Fintype.card (NonconstMonomial D k) = (D + k).choose k - 1 := by
  classical
  let α₀ : MvPolynomial.PrincipalLattice D k := ⟨0, by simp⟩
  let e : NonconstMonomial D k ≃ { α : MvPolynomial.PrincipalLattice D k // α ≠ α₀ } :=
    { toFun := fun α ↦ ⟨α.1, fun h ↦ α.2 (congrArg Subtype.val h)⟩
      invFun := fun α ↦ ⟨α.1, fun h ↦ α.2 (Subtype.ext h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    MvPolynomial.card_principalLattice]

private lemma two_mul_choose_two (n : ℕ) : 2 * (n + 2).choose 2 = (n + 1) * (n + 2) := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; linarith

/-- Dimension count for 2D polynomials up to degree `k`: $l + 1 = \frac{1}{2}(k + 1)(k + 2)$. -/
theorem card_nonconstMonomial_two (k : ℕ) :
    Fintype.card (NonconstMonomial 2 k) + 1 = (k + 1) * (k + 2) / 2 := by
  rw [card_nonconstMonomial, Nat.sub_add_cancel (Nat.choose_pos (by omega)),
    ← Nat.choose_symm_add, add_comm 2 k, ← two_mul_choose_two k,
    Nat.mul_div_cancel_left _ (by omega)]

private lemma six_mul_choose_three (k : ℕ) :
    6 * (k + 3).choose 3 = k ^ 3 + 11 * k + 6 * k ^ 2 + 6 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep := Nat.choose_succ_succ (k + 3) 2
    have h2 : 2 * (k + 3).choose 2 = (k + 2) * (k + 3) := two_mul_choose_two (k + 1)
    have h6 : 6 * (k + 4).choose 3 = 6 * (k + 3).choose 3 + 3 * (2 * (k + 3).choose 2) := by
      rw [hstep]; ring
    rw [h6, ih, h2]; ring

/-- Dimension count for 3D polynomials up to degree `k`:
$l + 1 = \frac{1}{6}(k^3 + 11k) + k^2 + 1$. -/
theorem card_nonconstMonomial_three (k : ℕ) :
    6 * (Fintype.card (NonconstMonomial 3 k) + 1) = k ^ 3 + 11 * k + 6 * k ^ 2 + 6 := by
  rw [card_nonconstMonomial, Nat.sub_add_cancel (Nat.choose_pos (by omega)), add_comm 3 k,
    ← Nat.choose_symm (by omega), show k + 3 - k = 3 by omega]
  exact six_mul_choose_three k

/-- In 2D with linear polynomials (`k = 1`), there are `2` non-constant basis monomials. -/
theorem card_nonconstMonomial_two_one : Fintype.card (NonconstMonomial 2 1) = 2 := by
  rw [card_nonconstMonomial]; decide

/-- In 2D with quadratic polynomials (`k = 2`), there are `5` non-constant basis monomials. -/
theorem card_nonconstMonomial_two_two : Fintype.card (NonconstMonomial 2 2) = 5 := by
  rw [card_nonconstMonomial]; decide

end NonconstMonomial

/-! ### 2. Radial Basis Profiles, Regularity on `[0, ∞)`, and Modified CLS-GSP Basis -/

section RadialProfiles

/-- Inverse Quadratic (IQ) radial profile $f(r) = (1 + r)^{-1}$. -/
noncomputable def iqProfile (r : ℝ) : ℝ := (1 + r)⁻¹

/-- Definitional formula for `iqProfile`. -/
@[simp, grind =] theorem iqProfile_def (r : ℝ) : iqProfile r = (1 + r)⁻¹ := by rfl

/-- Multiquadric (MQ) radial profile $f(r) = \sqrt{1 + r}$. -/
noncomputable def mqProfile (r : ℝ) : ℝ := Real.sqrt (1 + r)

/-- Definitional formula for `mqProfile`. -/
@[simp, grind =] theorem mqProfile_def (r : ℝ) : mqProfile r = Real.sqrt (1 + r) := by rfl

/-- Gaussian (GA) radial profile $f(r) = \exp(-r)$. -/
noncomputable def gaProfile (r : ℝ) : ℝ := Real.exp (-r)

/-- Definitional formula for `gaProfile`. -/
@[simp, grind =] theorem gaProfile_def (r : ℝ) : gaProfile r = Real.exp (-r) := by rfl

/-- Inverse Multiquadric (IMQ) radial profile $f(r) = (1 + r)^{-1/2}$. -/
noncomputable def imqProfile (r : ℝ) : ℝ := (1 + r) ^ (-(1 / 2 : ℝ))

/-- Definitional formula for `imqProfile`. -/
@[simp, grind =] theorem imqProfile_def (r : ℝ) : imqProfile r = (1 + r) ^ (-(1 / 2 : ℝ)) := by rfl

/-- The Inverse Quadratic profile `iqProfile` is $C^2$ on $[0, \infty)$. -/
theorem contDiffOn_iqProfile : ContDiffOn ℝ 2 iqProfile (Set.Ici 0) :=
  (contDiffOn_const.add contDiffOn_id).inv fun _ hr ↦ by dsimp; linarith [Set.mem_Ici.mp hr]

/-- The Multiquadric profile `mqProfile` is $C^2$ on $[0, \infty)$. -/
theorem contDiffOn_mqProfile : ContDiffOn ℝ 2 mqProfile (Set.Ici 0) :=
  (contDiffOn_const.add contDiffOn_id).sqrt fun _ hr ↦ by dsimp; linarith [Set.mem_Ici.mp hr]

/-- The Gaussian profile `gaProfile` is $C^2$ on $[0, \infty)$. -/
theorem contDiffOn_gaProfile : ContDiffOn ℝ 2 gaProfile (Set.Ici 0) :=
  contDiff_id.neg.exp.contDiffOn

/-- The Inverse Multiquadric profile `imqProfile` is $C^2$ on $[0, \infty)$. -/
theorem contDiffOn_imqProfile : ContDiffOn ℝ 2 imqProfile (Set.Ici 0) :=
  (contDiffOn_const.add contDiffOn_id).rpow_const_of_ne fun _ hr ↦ by
    dsimp; linarith [Set.mem_Ici.mp hr]

private lemma derivWithin_Ici_of_hasDerivAt {g : ℝ → ℝ} {g' r : ℝ} (hr : 0 ≤ r)
    (hg : HasDerivAt g g' r) : derivWithin g (Set.Ici 0) r = g' :=
  hg.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 r hr)

private lemma derivWithin_derivWithin_Ici_of_hasDerivAt {g g' : ℝ → ℝ} {g'' r : ℝ} (hr : 0 ≤ r)
    (hg' : ∀ y, 0 ≤ y → derivWithin g (Set.Ici 0) y = g' y) (hg'' : HasDerivAt g' g'' r) :
    derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) r = g'' := by
  rw [derivWithin_congr (fun y hy ↦ hg' y hy) (hg' r hr)]
  exact hg''.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 r hr)

/-- First within-derivative of `iqProfile` on $[0, \infty)$. -/
theorem derivWithin_iqProfile {r : ℝ} (hr : 0 ≤ r) :
    derivWithin iqProfile (Set.Ici 0) r = -((1 + r) ^ 2)⁻¹ := by
  rw [show iqProfile = fun t : ℝ ↦ (1 + t)⁻¹ from funext iqProfile_def]
  refine derivWithin_Ici_of_hasDerivAt hr ?_
  have h : HasDerivAt (fun t : ℝ ↦ (1 + t)⁻¹) (-1 / (1 + r) ^ 2) r :=
    ((hasDerivAt_id r).const_add 1).inv (by dsimp; linarith)
  convert h using 1; ring

/-- Second within-derivative of `iqProfile` on $[0, \infty)$. -/
theorem derivWithin_derivWithin_iqProfile {r : ℝ} (hr : 0 ≤ r) :
    derivWithin (derivWithin iqProfile (Set.Ici 0)) (Set.Ici 0) r = 2 / (1 + r) ^ 3 := by
  refine derivWithin_derivWithin_Ici_of_hasDerivAt hr (fun _ hy ↦ derivWithin_iqProfile hy) ?_
  have h1 : 1 + r ≠ 0 := by linarith
  have h : HasDerivAt (fun t : ℝ ↦ -((1 + t) ^ 2)⁻¹)
      (-(-(2 * (1 + r) ^ (2 - 1) * 1) / ((1 + r) ^ 2) ^ 2)) r :=
    (((hasDerivAt_id r).const_add 1).pow 2).inv (by dsimp; exact pow_ne_zero 2 h1) |>.neg
  convert h using 1; field_simp [h1]; ring

/-- First within-derivative of `mqProfile` on $[0, \infty)$. -/
theorem derivWithin_mqProfile {r : ℝ} (hr : 0 ≤ r) :
    derivWithin mqProfile (Set.Ici 0) r = (2 * Real.sqrt (1 + r))⁻¹ := by
  rw [show mqProfile = fun t : ℝ ↦ Real.sqrt (1 + t) from funext mqProfile_def]
  refine derivWithin_Ici_of_hasDerivAt hr ?_
  have h : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t)) (1 / (2 * Real.sqrt (1 + r))) r :=
    ((hasDerivAt_id r).const_add 1).sqrt (by dsimp; linarith)
  convert h using 1; rw [one_div]

/-- Second within-derivative of `mqProfile` on $[0, \infty)$. -/
theorem derivWithin_derivWithin_mqProfile {r : ℝ} (hr : 0 ≤ r) :
    derivWithin (derivWithin mqProfile (Set.Ici 0)) (Set.Ici 0) r =
      -(4 * (1 + r) * Real.sqrt (1 + r))⁻¹ := by
  refine derivWithin_derivWithin_Ici_of_hasDerivAt hr (fun _ hy ↦ derivWithin_mqProfile hy) ?_
  have h1 : 0 < 1 + r := by linarith
  have hsq : Real.sqrt (1 + r) ^ 2 = 1 + r := Real.sq_sqrt h1.le
  have h2 : 2 * Real.sqrt (1 + r) ≠ 0 := mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.mpr h1)
  have h : HasDerivAt (fun t : ℝ ↦ (2 * Real.sqrt (1 + t))⁻¹)
      (-(2 * (1 / (2 * Real.sqrt (1 + r)))) / (2 * Real.sqrt (1 + r)) ^ 2) r :=
    ((((hasDerivAt_id r).const_add 1).sqrt (by dsimp; exact h1.ne')).const_mul 2).inv
      (by dsimp; exact h2)
  convert h using 1; field_simp [h1.ne', Real.sqrt_ne_zero'.mpr h1]; rw [hsq]; ring

/-- First within-derivative of `gaProfile` on $[0, \infty)$. -/
theorem derivWithin_gaProfile {r : ℝ} (hr : 0 ≤ r) :
    derivWithin gaProfile (Set.Ici 0) r = -Real.exp (-r) := by
  rw [show gaProfile = fun t : ℝ ↦ Real.exp (-t) from funext gaProfile_def]
  refine derivWithin_Ici_of_hasDerivAt hr ?_
  have h : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-r) * -1) r :=
    (hasDerivAt_id r).neg.exp
  convert h using 1; ring

/-- Second within-derivative of `gaProfile` on $[0, \infty)$. -/
theorem derivWithin_derivWithin_gaProfile {r : ℝ} (hr : 0 ≤ r) :
    derivWithin (derivWithin gaProfile (Set.Ici 0)) (Set.Ici 0) r = Real.exp (-r) := by
  refine derivWithin_derivWithin_Ici_of_hasDerivAt hr (fun _ hy ↦ derivWithin_gaProfile hy) ?_
  have h : HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) (-(Real.exp (-r) * -1)) r :=
    (hasDerivAt_id r).neg.exp.neg
  convert h using 1; ring

/-- First within-derivative of `imqProfile` on $[0, \infty)$. -/
theorem derivWithin_imqProfile {r : ℝ} (hr : 0 ≤ r) :
    derivWithin imqProfile (Set.Ici 0) r = -(1 / 2 : ℝ) * (1 + r) ^ (-(3 / 2 : ℝ)) := by
  rw [show imqProfile = fun t : ℝ ↦ (1 + t) ^ (-(1 / 2 : ℝ)) from funext imqProfile_def]
  refine derivWithin_Ici_of_hasDerivAt hr ?_
  have h : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (-(1 / 2 : ℝ)))
      (1 * -(1 / 2 : ℝ) * (1 + r) ^ (-(1 / 2 : ℝ) - 1)) r :=
    ((hasDerivAt_id r).const_add 1).rpow_const (Or.inl (by dsimp; linarith))
  convert h using 1; norm_num

/-- Second within-derivative of `imqProfile` on $[0, \infty)$. -/
theorem derivWithin_derivWithin_imqProfile {r : ℝ} (hr : 0 ≤ r) :
    derivWithin (derivWithin imqProfile (Set.Ici 0)) (Set.Ici 0) r =
      (3 / 4 : ℝ) * (1 + r) ^ (-(5 / 2 : ℝ)) := by
  refine derivWithin_derivWithin_Ici_of_hasDerivAt hr
    (fun _ hy ↦ derivWithin_imqProfile hy) ?_
  have h : HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * (1 + t) ^ (-(3 / 2 : ℝ)))
      (-(1 / 2 : ℝ) * (1 * -(3 / 2 : ℝ) * (1 + r) ^ (-(3 / 2 : ℝ) - 1))) r :=
    (((hasDerivAt_id r).const_add 1).rpow_const (Or.inl (by dsimp; linarith))).const_mul
      (-(1 / 2 : ℝ))
  convert h using 1; rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]; ring

/-- The radial basis kernel $\phi(\|\mathbf{z} - \hat{\mathbf{x}}\|; c) =
f(c \|\mathbf{z} - \hat{\mathbf{x}}\|^2)$. -/
noncomputable def radialSqKernel {D : ℕ} (f : ℝ → ℝ) (c : ℝ)
    (z xHat : EuclideanSpace ℝ (Fin D)) : ℝ := f (c * ‖z - xHat‖ ^ 2)

/-- Definitional formula for `radialSqKernel`. -/
theorem radialSqKernel_def {D : ℕ} (f : ℝ → ℝ) (c : ℝ) (z xHat : EuclideanSpace ℝ (Fin D)) :
    radialSqKernel f c z xHat = f (c * ‖z - xHat‖ ^ 2) := by rfl

/-- The origin-centered modified CLS-GSP basis function
$\psi(\mathbf{z}) = \phi(\|\mathbf{z} - \hat{\mathbf{x}}\|; c) - \phi(\|\hat{\mathbf{x}}\|; c)$. -/
noncomputable def clsGspBasis {D : ℕ} (f : ℝ → ℝ) (c : ℝ)
    (xHat z : EuclideanSpace ℝ (Fin D)) : ℝ :=
  radialSqKernel f c z xHat - radialSqKernel f c 0 xHat

/-- Definitional formula for `clsGspBasis`. -/
theorem clsGspBasis_def {D : ℕ} (f : ℝ → ℝ) (c : ℝ) (xHat z : EuclideanSpace ℝ (Fin D)) :
    clsGspBasis f c xHat z = radialSqKernel f c z xHat - radialSqKernel f c 0 xHat := by rfl

/-- The modified CLS-GSP basis function vanishes at the origin `0`. -/
@[simp] theorem clsGspBasis_zero {D : ℕ} (f : ℝ → ℝ) (c : ℝ) (xHat : EuclideanSpace ℝ (Fin D)) :
    clsGspBasis f c xHat 0 = 0 := by simp [clsGspBasis_def]

/-- The general-center modified CLS-GSP basis function centered at `x₀`. -/
noncomputable def clsGspBasisAt {D : ℕ} (f : ℝ → ℝ) (c : ℝ)
    (x₀ xHat z : EuclideanSpace ℝ (Fin D)) : ℝ :=
  radialSqKernel f c z xHat - radialSqKernel f c x₀ xHat

/-- Definitional formula for `clsGspBasisAt`. -/
theorem clsGspBasisAt_def {D : ℕ} (f : ℝ → ℝ) (c : ℝ) (x₀ xHat z : EuclideanSpace ℝ (Fin D)) :
    clsGspBasisAt f c x₀ xHat z = radialSqKernel f c z xHat - radialSqKernel f c x₀ xHat := by rfl

/-- At `x₀ = 0`, `clsGspBasisAt` specializes to `clsGspBasis`. -/
@[simp] theorem clsGspBasisAt_zero {D : ℕ} (f : ℝ → ℝ) (c : ℝ)
    (xHat z : EuclideanSpace ℝ (Fin D)) :
    clsGspBasisAt f c 0 xHat z = clsGspBasis f c xHat z := by rfl

/-- Every general-center CLS-GSP basis function vanishes at its center `x₀`. -/
@[simp] theorem clsGspBasisAt_self {D : ℕ} (f : ℝ → ℝ) (c : ℝ)
    (x₀ xHat : EuclideanSpace ℝ (Fin D)) :
    clsGspBasisAt f c x₀ xHat x₀ = 0 := by simp [clsGspBasisAt_def]

/-- Translation reduction of `clsGspBasisAt` to `clsGspBasis`. -/
theorem clsGspBasisAt_eq_shift {D : ℕ} (f : ℝ → ℝ) (c : ℝ)
    (x₀ xHat z : EuclideanSpace ℝ (Fin D)) :
    clsGspBasisAt f c x₀ xHat z = clsGspBasis f c (xHat - x₀) (z - x₀) := by
  simp [clsGspBasisAt_def, clsGspBasis_def, radialSqKernel_def, sub_sub_sub_cancel_right]

/-- Global $C^2(\mathbb{R}^D)$ regularity of `z ↦ radialSqKernel f c z xHat`. -/
theorem contDiff_radialSqKernel {D : ℕ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Ici 0))
    {c : ℝ} (hc : 0 ≤ c) (xHat : EuclideanSpace ℝ (Fin D)) :
    ContDiff ℝ 2 (fun z ↦ radialSqKernel f c z xHat) :=
  contDiffOn_univ.mp <| hf.comp
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).contDiffOn
    fun _ _ ↦ Set.mem_Ici.mpr (mul_nonneg hc (sq_nonneg _))

/-- Global $C^2(\mathbb{R}^D)$ regularity of `clsGspBasis f c xHat`. -/
theorem contDiff_clsGspBasis {D : ℕ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Ici 0))
    {c : ℝ} (hc : 0 ≤ c) (xHat : EuclideanSpace ℝ (Fin D)) :
    ContDiff ℝ 2 (clsGspBasis f c xHat) :=
  (contDiff_radialSqKernel hf hc xHat).sub contDiff_const

/-- Global $C^2(\mathbb{R}^D)$ regularity of `clsGspBasisAt f c x₀ xHat`. -/
theorem contDiff_clsGspBasisAt {D : ℕ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Ici 0))
    {c : ℝ} (hc : 0 ≤ c) (x₀ xHat : EuclideanSpace ℝ (Fin D)) :
    ContDiff ℝ 2 (clsGspBasisAt f c x₀ xHat) :=
  (contDiff_radialSqKernel hf hc xHat).sub contDiff_const

/-- Linearity of the Euclidean Laplacian over finite sums of $C^2$ functions. -/
theorem laplacian_finset_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {σ : Type*} (s : Finset σ) (g : σ → E → ℝ) (z : E)
    (hg : ∀ a ∈ s, ContDiffAt ℝ 2 (g a) z) :
    ContDiffAt ℝ 2 (∑ a ∈ s, g a) z ∧ Δ (∑ a ∈ s, g a) z = ∑ a ∈ s, Δ (g a) z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨contDiffAt_const, by simp [show (0 : E → ℝ) = fun _ ↦ 0 from rfl]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_cd := hg a (Finset.mem_insert_self a s)
    obtain ⟨hs_cd, hs_lap⟩ := ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
    exact ⟨ha_cd.add hs_cd, (ha_cd.laplacian_add hs_cd).trans (congrArg _ hs_lap)⟩

private noncomputable def iciQuadExtend (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then f t else
    f 0 + derivWithin f (Set.Ici 0) 0 * t +
      (derivWithin (derivWithin f (Set.Ici 0)) (Set.Ici 0) 0 / 2) * t ^ 2

private lemma iciQuadExtend_of_nonneg (f : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    iciQuadExtend f t = f t := ite_eq_left_iff.mpr fun h ↦ absurd ht h

private lemma hasDerivAt_piecewise_Ici {u v u' v' : ℝ → ℝ} {a : ℝ}
    (hu0 : HasDerivWithinAt u a (Set.Ici 0) 0) (hv0 : HasDerivWithinAt v a (Set.Iic 0) 0)
    (h0 : v 0 = u 0) (ha : a = u' 0)
    (hu : ∀ t, 0 < t → HasDerivAt u (u' t) t) (hv : ∀ t, t < 0 → HasDerivAt v (v' t) t) (t : ℝ) :
    HasDerivAt (fun s ↦ if 0 ≤ s then u s else v s) (if 0 ≤ t then u' t else v' t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hnhd : (fun s ↦ if 0 ≤ s then u s else v s) =ᶠ[𝓝 t] v := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      exact ite_eq_right_iff.mpr fun h ↦ absurd (mem_Iio.mp hs) (not_lt.mpr h)
    simpa [not_le.mpr ht] using (hv t ht).congr_of_eventuallyEq hnhd
  · have hIci : HasDerivWithinAt (fun s ↦ if 0 ≤ s then u s else v s) a (Set.Ici 0) 0 :=
      hu0.congr (fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs h)
        (ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h)
    have hIic : HasDerivWithinAt (fun s ↦ if 0 ≤ s then u s else v s) a (Set.Iic 0) 0 := by
      refine hv0.congr (fun s hs ↦ ?_) (by simp [h0])
      rcases eq_or_lt_of_le (Set.mem_Iic.mp hs) with rfl | hs0
      · simp [h0]
      · exact ite_eq_right_iff.mpr fun h ↦ absurd hs0 (not_lt.mpr h)
    have hunion := hIci.union hIic
    rw [Set.Ici_union_Iic, hasDerivWithinAt_univ] at hunion; simpa [← ha] using hunion
  · have hnhd : (fun s ↦ if 0 ≤ s then u s else v s) =ᶠ[𝓝 t] u := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt (mem_Ioi.mp hs)) h
    simpa [ht.le] using (hu t ht).congr_of_eventuallyEq hnhd

private lemma contDiff_iciQuadExtend {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Ici 0)) :
    ContDiff ℝ 2 (iciQuadExtend f) := by
  classical
  set a₀ := f 0; set a₁ := derivWithin f (Set.Ici 0) 0
  set a₂ := derivWithin (derivWithin f (Set.Ici 0)) (Set.Ici 0) 0
  let g₁ : ℝ → ℝ := derivWithin f (Set.Ici 0); let g₂ : ℝ → ℝ := derivWithin g₁ (Set.Ici 0)
  have hf1 : ContDiffOn ℝ 1 g₁ (Set.Ici 0) :=
    ((contDiffOn_succ_iff_derivWithin (n := 1) (uniqueDiffOn_Ici 0)).mp hf).2.2
  have hf_diff := hf.differentiableOn (by norm_num)
  have hg₁_diff := hf1.differentiableOn (by norm_num)
  have hg₂_cont : ContinuousOn g₂ (Set.Ici 0) :=
    ((contDiffOn_succ_iff_derivWithin (n := 0) (uniqueDiffOn_Ici 0)).mp hf1).2.2.continuousOn
  let q : ℝ → ℝ := fun s ↦ a₀ + a₁ * s + (a₂ / 2) * s ^ 2
  let l : ℝ → ℝ := fun s ↦ a₁ + a₂ * s
  have hq_deriv : ∀ s, HasDerivAt q (l s) s := fun s ↦ by
    have h := (((hasDerivAt_const s a₀).add ((hasDerivAt_id s).const_mul a₁)).add
      (((hasDerivAt_id s).pow 2).const_mul (a₂ / 2)))
    change HasDerivAt q (0 + a₁ * 1 + (a₂ / 2) * (↑2 * s ^ (2 - 1) * 1)) s at h
    convert h using 1; dsimp [l]; ring
  have hl_deriv : ∀ s, HasDerivAt l a₂ s := fun s ↦ by
    simpa [l] using (hasDerivAt_id s).const_mul a₂ |>.const_add a₁
  have hq0 : HasDerivWithinAt q a₁ (Set.Iic 0) 0 := by
    have h := (hq_deriv 0).hasDerivWithinAt (s := Set.Iic 0)
    rwa [show l 0 = a₁ by simp [l]] at h
  have hd_pos : ∀ {h : ℝ → ℝ} (hh : ContDiffOn ℝ 1 h (Set.Ici 0)) {t : ℝ}, 0 < t →
      HasDerivAt h (derivWithin h (Set.Ici 0) t) t := fun hh t ht ↦ by
    have hd := (hh.differentiableOn one_ne_zero |>.differentiableAt (Ici_mem_nhds ht)).hasDerivAt
    rwa [← hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht.le)] at hd
  let d1 : ℝ → ℝ := fun t ↦ if 0 ≤ t then g₁ t else l t
  let d2 : ℝ → ℝ := fun t ↦ if 0 ≤ t then g₂ t else a₂
  have hd1 : ∀ t, HasDerivAt (iciQuadExtend f) (d1 t) t :=
    hasDerivAt_piecewise_Ici (hf_diff 0 (by simp)).hasDerivWithinAt hq0 (by simp) rfl
      (fun t ht ↦ hd_pos (hf.of_le one_le_two) ht) (fun t _ ↦ hq_deriv t)
  have hd2 : ∀ t, HasDerivAt d1 (d2 t) t :=
    hasDerivAt_piecewise_Ici (hg₁_diff 0 (by simp)).hasDerivWithinAt
      (hl_deriv 0).hasDerivWithinAt (by dsimp [l]; ring) rfl
      (fun t ht ↦ hd_pos hf1 ht) (fun t _ ↦ hl_deriv t)
  have hd2_cont : Continuous d2 := by
    rw [← continuousOn_univ, ← Set.Ici_union_Iic]
    exact ContinuousOn.union_of_isClosed
      (hg₂_cont.congr fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs h)
      (continuousOn_const.congr fun s hs ↦ by
        rcases eq_or_lt_of_le (Set.mem_Iic.mp hs) with rfl | hs0
        · exact ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h
        · exact ite_eq_right_iff.mpr fun h ↦ absurd hs0 (not_lt.mpr h))
      isClosed_Ici isClosed_Iic
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hd1 t).differentiableAt, fun h ↦ absurd h (by decide), ?_⟩
  rw [show deriv (iciQuadExtend f) = d1 from funext fun t ↦ (hd1 t).deriv,
    show ((1 : ℕ) : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hd2 t).differentiableAt, fun h ↦ absurd h (by decide), ?_⟩
  rw [show deriv d1 = d2 from funext fun t ↦ (hd2 t).deriv,
    show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiff_zero]; exact hd2_cont

private lemma deriv_iciQuadExtend_of_nonneg {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Ici 0))
    {r : ℝ} (hr : 0 ≤ r) :
    deriv (iciQuadExtend f) r = derivWithin f (Set.Ici 0) r ∧
      deriv (deriv (iciQuadExtend f)) r =
        derivWithin (derivWithin f (Set.Ici 0)) (Set.Ici 0) r := by
  have hfExt := contDiff_iciQuadExtend hf
  have hd1 : ∀ y, 0 ≤ y → deriv (iciQuadExtend f) y = derivWithin f (Set.Ici 0) y := fun y hy ↦ by
    rw [← (hfExt.differentiable (by norm_num) y).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ici 0 y hy)]
    exact derivWithin_congr (fun s hs ↦ iciQuadExtend_of_nonneg f hs) (iciQuadExtend_of_nonneg f hy)
  refine ⟨hd1 r hr, ?_⟩
  rw [← (hfExt.deriv'.differentiable one_ne_zero r).hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ici 0 r hr)]
  exact derivWithin_congr (fun s hs ↦ hd1 s hs) (hd1 r hr)

/-- Closed-form Euclidean Laplacian of the modified CLS-GSP basis function at the origin `0`:
$$\Delta \psi_{\hat{\mathbf{x}}}(\mathbf{0}) =
4 c^2 \|\hat{\mathbf{x}}\|^2 f''(c\|\hat{\mathbf{x}}\|^2) + 2 D c f'(c\|\hat{\mathbf{x}}\|^2).$$ -/
theorem laplacian_clsGspBasis_zero {D : ℕ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Ici 0))
    {c : ℝ} (hc : 0 ≤ c) (xHat : EuclideanSpace ℝ (Fin D)) :
    Δ (clsGspBasis f c xHat) 0 =
      4 * c ^ 2 * ‖xHat‖ ^ 2 *
        derivWithin (derivWithin f (Set.Ici 0)) (Set.Ici 0) (c * ‖xHat‖ ^ 2) +
      2 * (D : ℝ) * c * derivWithin f (Set.Ici 0) (c * ‖xHat‖ ^ 2) := by
  let fExt := iciQuadExtend f; have hfExt : ContDiff ℝ 2 fExt := contDiff_iciQuadExtend hf
  let ρ : ℝ → ℝ := fun r ↦ fExt (c * r)
  have hρ : ContDiff ℝ 2 ρ := hfExt.comp (contDiff_const.mul contDiff_id)
  have hfun : clsGspBasis f c xHat =
      (fun z ↦ ρ (‖z + -xHat‖ ^ 2)) - fun _ ↦ radialSqKernel f c 0 xHat := by
    ext z; rw [Pi.sub_apply, clsGspBasis_def, radialSqKernel_def,
      ← iciQuadExtend_of_nonneg f (mul_nonneg hc (sq_nonneg ‖z - xHat‖))]
    simp [ρ, fExt, sub_eq_add_neg]
  have hcd1 : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin D) ↦ ρ (‖z + -xHat‖ ^ 2)) 0 :=
    (hρ.comp ((contDiff_id.add contDiff_const).norm_sq ℝ)).contDiffAt
  rw [hfun, hcd1.laplacian_sub contDiffAt_const, laplacian_const, Pi.zero_apply, sub_zero,
    congrFun (TauCeti.laplacian_comp_add_right
      (fun y : EuclideanSpace ℝ (Fin D) ↦ ρ (‖y‖ ^ 2)) (-xHat)) 0,
    zero_add, hρ.laplacian_comp_norm_sq, norm_neg, finrank_euclideanSpace_fin]
  have hd_mul : ∀ y, deriv ρ y = c * deriv fExt (c * y) := fun y ↦ by
    have h := (hfExt.differentiable (by norm_num) (c * y)).hasDerivAt.comp
      y ((hasDerivAt_id y).const_mul c)
    change HasDerivAt ρ (deriv fExt (c * y) * (c * 1)) y at h; rw [h.deriv]; ring
  have hd2 : deriv (deriv ρ) (‖xHat‖ ^ 2) = c ^ 2 * deriv (deriv fExt) (c * ‖xHat‖ ^ 2) := by
    rw [show deriv ρ = fun y ↦ c * deriv fExt (c * y) from funext hd_mul]
    have h := ((hfExt.deriv'.differentiable one_ne_zero (c * ‖xHat‖ ^ 2)).hasDerivAt.comp
      (‖xHat‖ ^ 2) ((hasDerivAt_id (‖xHat‖ ^ 2)).const_mul c)).const_mul c
    change HasDerivAt (fun y ↦ c * deriv fExt (c * y))
      (c * (deriv (deriv fExt) (c * ‖xHat‖ ^ 2) * (c * 1))) (‖xHat‖ ^ 2) at h
    rw [h.deriv]; ring
  obtain ⟨hExt1, hExt2⟩ := deriv_iciQuadExtend_of_nonneg hf (mul_nonneg hc (sq_nonneg ‖xHat‖))
  rw [hd_mul, hd2, hExt1, hExt2]; ring

/-- Radial-derivative form of `laplacian_clsGspBasis_zero` (Section 3.2): writing
$\phi(r) = f(c r^2)$ and $\hat{r} = \|\hat{\mathbf{x}}\| \ne 0$,
$$\Delta \psi_{\hat{\mathbf{x}}}(\mathbf{0}) =
\phi''(\hat{r}) + \frac{D - 1}{\hat{r}} \phi'(\hat{r}).$$ -/
theorem laplacian_clsGspBasis_zero_radial_deriv {D : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ici 0)) {c : ℝ} (hc : 0 ≤ c)
    {xHat : EuclideanSpace ℝ (Fin D)} (hx : ‖xHat‖ ≠ 0) :
    let φ : ℝ → ℝ := fun r ↦ f (c * r ^ 2)
    Δ (clsGspBasis f c xHat) 0 =
      deriv (deriv φ) ‖xHat‖ + (((D : ℝ) - 1) / ‖xHat‖) * deriv φ ‖xHat‖ := by
  intro φ
  let fExt := iciQuadExtend f
  have hfExt : ContDiff ℝ 2 fExt := contDiff_iciQuadExtend hf
  let φExt : ℝ → ℝ := fun r ↦ fExt (c * r ^ 2)
  have hφ_eq : φ = φExt := funext fun r ↦
    (iciQuadExtend_of_nonneg f (mul_nonneg hc (sq_nonneg r))).symm
  have hd1 : ∀ r : ℝ, deriv φExt r = 2 * c * r * deriv fExt (c * r ^ 2) := fun r ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ c * t ^ 2) (c * (2 * r ^ (2 - 1) * 1)) r :=
      ((hasDerivAt_id r).pow 2).const_mul c
    have h2 := (hfExt.differentiable (by norm_num) (c * r ^ 2)).hasDerivAt.comp r h1
    change HasDerivAt φExt (deriv fExt (c * r ^ 2) * (c * (2 * r ^ (2 - 1) * 1))) r at h2
    rw [h2.deriv]; ring
  have hd2 : ∀ r : ℝ, deriv (deriv φExt) r =
      4 * c ^ 2 * r ^ 2 * deriv (deriv fExt) (c * r ^ 2) + 2 * c * deriv fExt (c * r ^ 2) :=
    fun r ↦ by
      rw [show deriv φExt = fun t ↦ 2 * c * t * deriv fExt (c * t ^ 2) from funext hd1]
      have hlin : HasDerivAt (fun t : ℝ ↦ 2 * c * t) (2 * c * 1) r :=
        (hasDerivAt_id r).const_mul (2 * c)
      have hsq : HasDerivAt (fun t : ℝ ↦ c * t ^ 2) (c * (2 * r ^ (2 - 1) * 1)) r :=
        ((hasDerivAt_id r).pow 2).const_mul c
      have hcomp := (hfExt.deriv'.differentiable one_ne_zero (c * r ^ 2)).hasDerivAt.comp r hsq
      have hprod := hlin.mul hcomp
      change HasDerivAt (fun t ↦ 2 * c * t * deriv fExt (c * t ^ 2))
        (2 * c * 1 * deriv fExt (c * r ^ 2) +
          2 * c * r * (deriv (deriv fExt) (c * r ^ 2) * (c * (2 * r ^ (2 - 1) * 1)))) r at hprod
      rw [hprod.deriv]; ring
  obtain ⟨hExt1, hExt2⟩ := deriv_iciQuadExtend_of_nonneg hf (mul_nonneg hc (sq_nonneg ‖xHat‖))
  rw [hφ_eq, hd1, hd2, hExt1, hExt2, laplacian_clsGspBasis_zero hf hc xHat]
  field_simp [hx]
  ring

end RadialProfiles

end Papers.arxiv_2407_06467
