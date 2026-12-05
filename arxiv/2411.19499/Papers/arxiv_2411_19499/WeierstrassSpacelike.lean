module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seher Kaya, Rafael López, "On intrinsic
   rotational surfaces in the Lorentz-Minkowski space", arXiv:2411.19499v1,
   https://arxiv.org/abs/2411.19499. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.ParametricHypersurface
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2411_19499.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Spacelike Weierstrass Representation and Stereographic Gauss Map (Section 4.1)

Formalization of the spacelike Weierstrass representation in Lorentz–Minkowski three-space
$\mathbb{E}_1^3$, the stereographic timelike Gauss map, Hopf-differential second fundamental form
and shape operator, and the `HasTwistOn` criterion for spacelike zero mean curvature immersions,
following Section 4.1 of Seher Kaya and Rafael López, *On intrinsic rotational surfaces in the
Lorentz-Minkowski space* (`arXiv:2411.19499v1`). See `SpacelikeExamples` for the Theorem 3.6
Weierstrass data and the explicit family $\mathcal{E}_s(n, m)$.

## Main declarations

- **Isothermal normal and complexified cross product**: `weierstrassUnitNormal`,
  `lorentzCrossComplex`, `lorentzCrossComplex_ofReal`,
  `weierstrassUnitNormal_isUnitNormalAt_of_conformal`,
  `weierstrassUnitNormal_meanCurv_eq_zero_of_conformal_harmonic`.
- **Spacelike Weierstrass representation**: `spacelikeWeierstrassPhi`,
  `spacelikeWeierstrassPhi_null`, `spacelikeWeierstrassPhi_sub_I_mul`,
  `spacelikeWeierstrassPhi_g_eq`, `spacelikeWeierstrassPhi_of_null`,
  `spacelikeWeierstrassPhi_normSq`, `spacelikeWeierstrassMap`,
  `spacelikeWeierstrassMap_wirtinger_and_firstFundForm`,
  `spacelikeWeierstrassMap_isMinimalHypersurfaceOn`.
- **Stereographic Gauss map, Hopf differential, and twist**: `spacelikeStereoNormal`,
  `spacelikeWeierstrass_secondFundForm_and_shapeOp`, `spacelikeWeierstrass_hasTwistOn_const`,
  `spacelikeWeierstrass_hasTwistOn`, `spacelikeWeierstrassMap_hasTwistOn`.

## Source correspondence

- `smyth-surfaces-finalversion.tex` (arXiv:2411.19499v1),
  Section 4.1 (lines 978–989).

## Formalization Notes

None.
-/

public section

open Complex Matrix PseudoEuclidean
open scoped Real ComplexConjugate ContDiff Topology

namespace Papers.arxiv_2411_19499

/-! ### 0. Isothermal Unit Normal and Complexified Lorentz Cross Product -/

section AmbientHelpers

/-- Canonical unit normal field `(∂₀ X ×_L ∂₁ X) / g₀₀(X)` for isothermal surfaces in `E₁³`. -/
noncomputable def weierstrassUnitNormal (X : (Fin 2 → ℝ) → Fin 3 → ℝ)
    (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  (firstFundForm minkowski3Sign X p 0 0)⁻¹ •
    lorentzCross (coordPartial 0 X p) (coordPartial 1 X p)

/-- Definitional unfolding of `weierstrassUnitNormal`. -/
theorem weierstrassUnitNormal_def (X : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    weierstrassUnitNormal X p =
      (firstFundForm minkowski3Sign X p 0 0)⁻¹ •
        lorentzCross (coordPartial 0 X p) (coordPartial 1 X p) := by rfl

/-- Complexified Lorentzian cross product on `Fin 3 → ℂ` for Björling analytic extensions. -/
def lorentzCrossComplex (u v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, -(u 0 * v 1 - u 1 * v 0)]

/-- Definitional unfolding of `lorentzCrossComplex`. -/
theorem lorentzCrossComplex_def (u v : Fin 3 → ℂ) :
    lorentzCrossComplex u v =
      ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, -(u 0 * v 1 - u 1 * v 0)] := by rfl

@[simp, grind =] theorem lorentzCrossComplex_zero (u v : Fin 3 → ℂ) :
    lorentzCrossComplex u v 0 = u 1 * v 2 - u 2 * v 1 := by rfl

@[simp, grind =] theorem lorentzCrossComplex_one (u v : Fin 3 → ℂ) :
    lorentzCrossComplex u v 1 = u 2 * v 0 - u 0 * v 2 := by rfl

@[simp, grind =] theorem lorentzCrossComplex_two (u v : Fin 3 → ℂ) :
    lorentzCrossComplex u v 2 = -(u 0 * v 1 - u 1 * v 0) := by rfl

/-- Compatibility of `lorentzCrossComplex` with `lorentzCross` on real vectors. -/
theorem lorentzCrossComplex_ofReal (u v : Fin 3 → ℝ) :
    lorentzCrossComplex (fun i ↦ (u i : ℂ)) (fun i ↦ (v i : ℂ)) =
      fun i ↦ (lorentzCross u v i : ℂ) := by
  ext i; fin_cases i <;> simp

/-- For a (para-)conformal immersion with `firstFundForm = diag(E, δ E)` (`E ≠ 0`, `δ² = 1`),
`X` is non-degenerate and `weierstrassUnitNormal X` is a unit normal at `p`. -/
theorem weierstrassUnitNormal_isUnitNormalAt_of_conformal {X : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {p : Fin 2 → ℝ} {E δ : ℝ} (hE : E ≠ 0) (hδ : δ ^ 2 = 1)
    (hg : firstFundForm minkowski3Sign X p = Matrix.diagonal ![E, δ * E]) :
    IsNonDegenerateAt minkowski3Sign X p ∧
      IsUnitNormalAt minkowski3Sign X (weierstrassUnitNormal X) p := by
  have h00 : firstFundForm minkowski3Sign X p 0 0 = E := by rw [hg]; rfl
  have h11 : firstFundForm minkowski3Sign X p 1 1 = δ * E := by rw [hg]; rfl
  have h01 : firstFundForm minkowski3Sign X p 0 1 = 0 := by
    rw [hg, Matrix.diagonal_apply_ne _ (by decide)]
  have hnd : IsNonDegenerateAt minkowski3Sign X p := by
    rw [isNonDegenerateAt_iff, hg, Matrix.det_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact mul_ne_zero hE (mul_ne_zero (fun h0 ↦ by rw [h0] at hδ; norm_num at hδ) hE)
  have hnorm : lorentzInner (weierstrassUnitNormal X p) (weierstrassUnitNormal X p) = -δ := by
    rw [weierstrassUnitNormal_def, h00, lorentzInner_smul_left, lorentzInner_smul_right,
      lorentzInner_lorentzCross_self]
    simp only [lorentzInner_def, ← firstFundForm_apply, h00, h11, h01]
    field_simp [hE]; ring
  refine ⟨hnd, ?_⟩
  rw [isUnitNormalAt_iff]
  refine ⟨by rw [← lorentzInner_def, hnorm]; simpa [neg_sq] using hδ, fun i ↦ ?_⟩
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rw [← lorentzInner_def, weierstrassUnitNormal_def, lorentzInner_smul_right,
      lorentzInner_comm, lorentzInner_lorentzCross_left, mul_zero]
  · rw [← lorentzInner_def, weierstrassUnitNormal_def, lorentzInner_smul_right,
      lorentzInner_comm, lorentzInner_lorentzCross_right, mul_zero]

/-- For a (para-)conformal immersion with `firstFundForm = diag(E, δ E)` (`E ≠ 0`, `δ² = 1`),
the (wave-)harmonicity condition `∂₀₀ X + δ ∂₁₁ X = 0` implies zero mean curvature. -/
theorem weierstrassUnitNormal_meanCurv_eq_zero_of_conformal_harmonic
    {X : (Fin 2 → ℝ) → Fin 3 → ℝ} {p : Fin 2 → ℝ} {E δ : ℝ} (hE : E ≠ 0) (hδ : δ ^ 2 = 1)
    (hg : firstFundForm minkowski3Sign X p = Matrix.diagonal ![E, δ * E])
    (hharm : secondPartial 0 0 X p + δ • secondPartial 1 1 X p = 0) :
    meanCurv minkowski3Sign X (weierstrassUnitNormal X) p = 0 := by
  obtain ⟨_, hN⟩ := weierstrassUnitNormal_isUnitNormalAt_of_conformal hE hδ hg
  rw [meanCurv_eq_zero_iff (by norm_num) hN]
  have hgInv : (firstFundForm minkowski3Sign X p)⁻¹ = Matrix.diagonal ![E⁻¹, δ * E⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hg, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j
    · simp [hE]
    · simp
    · simp
    · simp only
      calc (δ * E) * (δ * E⁻¹) = δ ^ 2 * (E * E⁻¹) := by ring
        _ = 1 := by rw [hδ, mul_inv_cancel₀ hE, mul_one]
  rw [shapeOp_def, hgInv]
  dsimp only [Matrix.trace, Matrix.diag]
  rw [Fin.sum_univ_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, zero_add, secondFundForm_apply]
  have hsum : secondPartial 1 1 X p = (-δ) • secondPartial 0 0 X p := by
    have h1 := congrArg (fun v ↦ δ • v) hharm
    simp only [smul_add, smul_smul, ← sq, hδ, one_smul, smul_zero] at h1
    ext k
    have hk := congrFun h1 k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
    linarith
  rw [hsum, signedInner_smul_left]
  calc E⁻¹ * signedInner minkowski3Sign (secondPartial 0 0 X p) (weierstrassUnitNormal X p) +
        δ * E⁻¹ * (-δ * signedInner minkowski3Sign (secondPartial 0 0 X p)
          (weierstrassUnitNormal X p))
      = (1 - δ ^ 2) * E⁻¹ * signedInner minkowski3Sign (secondPartial 0 0 X p)
          (weierstrassUnitNormal X p) := by ring
    _ = 0 := by rw [hδ]; ring

end AmbientHelpers

/-! ### 1. Spacelike Weierstrass Representation, Stereographic Gauss Map, and Hopf Differential -/

section SpacelikeWeierstrass

/-- Spacelike Weierstrass 1-form `φ(z) = ((1 + g²) f / 2, i(1 - g²) f / 2, g f)`. -/
noncomputable def spacelikeWeierstrassPhi (g f : ℂ → ℂ) (z : ℂ) : Fin 3 → ℂ :=
  ![(1 / 2 : ℂ) * (1 + g z ^ 2) * f z, (Complex.I / 2) * (1 - g z ^ 2) * f z, g z * f z]

/-- Definitional unfolding of `spacelikeWeierstrassPhi`. -/
theorem spacelikeWeierstrassPhi_def (g f : ℂ → ℂ) (z : ℂ) :
    spacelikeWeierstrassPhi g f z =
      ![(1 / 2 : ℂ) * (1 + g z ^ 2) * f z, (Complex.I / 2) * (1 - g z ^ 2) * f z, g z * f z] := by
  rfl

@[simp, grind =] theorem spacelikeWeierstrassPhi_zero (g f : ℂ → ℂ) (z : ℂ) :
    spacelikeWeierstrassPhi g f z 0 = (1 / 2 : ℂ) * (1 + g z ^ 2) * f z := by rfl

@[simp, grind =] theorem spacelikeWeierstrassPhi_one (g f : ℂ → ℂ) (z : ℂ) :
    spacelikeWeierstrassPhi g f z 1 = (Complex.I / 2) * (1 - g z ^ 2) * f z := by rfl

@[simp, grind =] theorem spacelikeWeierstrassPhi_two (g f : ℂ → ℂ) (z : ℂ) :
    spacelikeWeierstrassPhi g f z 2 = g z * f z := by rfl

/-- Complexified nullity identity `φ₁² + φ₂² - φ₃² = 0`. -/
theorem spacelikeWeierstrassPhi_null (g f : ℂ → ℂ) (z : ℂ) :
    spacelikeWeierstrassPhi g f z 0 ^ 2 + spacelikeWeierstrassPhi g f z 1 ^ 2 -
      spacelikeWeierstrassPhi g f z 2 ^ 2 = 0 := by
  simp only [spacelikeWeierstrassPhi_zero, spacelikeWeierstrassPhi_one, spacelikeWeierstrassPhi_two]
  linear_combination ((1 - g z ^ 2) * f z / 2) ^ 2 * Complex.I_sq

/-- Reconstruction `φ₁ - i φ₂ = f(z)`. -/
theorem spacelikeWeierstrassPhi_sub_I_mul (g f : ℂ → ℂ) (z : ℂ) :
    spacelikeWeierstrassPhi g f z 0 - I * spacelikeWeierstrassPhi g f z 1 = f z := by
  simp only [spacelikeWeierstrassPhi_zero, spacelikeWeierstrassPhi_one]
  linear_combination -((1 - g z ^ 2) * f z / 2) * Complex.I_sq

/-- Recovery `g(z) = φ₃ / (φ₁ - i φ₂)` whenever `f z ≠ 0`. -/
theorem spacelikeWeierstrassPhi_g_eq (g f : ℂ → ℂ) {z : ℂ} (hf : f z ≠ 0) :
    spacelikeWeierstrassPhi g f z 2 /
        (spacelikeWeierstrassPhi g f z 0 - I * spacelikeWeierstrassPhi g f z 1) = g z := by
  rw [spacelikeWeierstrassPhi_sub_I_mul, spacelikeWeierstrassPhi_two, mul_div_cancel_right₀ _ hf]

/-- Converse reconstruction from any complexified null vector `ψ` with `ψ₀ - i ψ₁ ≠ 0`. -/
theorem spacelikeWeierstrassPhi_of_null (ψ : Fin 3 → ℂ)
    (hnull : ψ 0 ^ 2 + ψ 1 ^ 2 - ψ 2 ^ 2 = 0) (hne : ψ 0 - I * ψ 1 ≠ 0) (z : ℂ) :
    spacelikeWeierstrassPhi (fun _ ↦ ψ 2 / (ψ 0 - I * ψ 1)) (fun _ ↦ ψ 0 - I * ψ 1) z = ψ := by
  have h2 : ψ 2 ^ 2 = ψ 0 ^ 2 + ψ 1 ^ 2 := by linear_combination -hnull
  have hI3 : (I : ℂ) ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring
  ext k; fin_cases k
  · change (1 / 2 : ℂ) * (1 + (ψ 2 / (ψ 0 - I * ψ 1)) ^ 2) * (ψ 0 - I * ψ 1) = ψ 0
    field_simp [hne]; rw [h2]; ring_nf; simp only [Complex.I_sq]; ring
  · change (Complex.I / 2) * (1 - (ψ 2 / (ψ 0 - I * ψ 1)) ^ 2) * (ψ 0 - I * ψ 1) = ψ 1
    field_simp [hne]; rw [h2]; ring_nf; simp only [Complex.I_sq, hI3]; ring
  · change (ψ 2 / (ψ 0 - I * ψ 1)) * (ψ 0 - I * ψ 1) = ψ 2
    exact div_mul_cancel₀ _ hne

/-- Hermitian Minkowski squared norm `‖φ₁‖² + ‖φ₂‖² - ‖φ₃‖² = (1/2) |f|² (1 - |g|²)²`. -/
theorem spacelikeWeierstrassPhi_normSq (g f : ℂ → ℂ) (z : ℂ) :
    Complex.normSq (spacelikeWeierstrassPhi g f z 0) +
        Complex.normSq (spacelikeWeierstrassPhi g f z 1) -
        Complex.normSq (spacelikeWeierstrassPhi g f z 2) =
      (1 / 2 : ℝ) * Complex.normSq (f z) * (1 - Complex.normSq (g z)) ^ 2 := by
  simp only [spacelikeWeierstrassPhi_zero, spacelikeWeierstrassPhi_one,
    spacelikeWeierstrassPhi_two, map_mul, Complex.normSq_I, Complex.normSq_div,
    Complex.normSq_ofNat, Complex.normSq_one]
  have hsq : Complex.normSq (1 + g z ^ 2) + Complex.normSq (1 - g z ^ 2) -
      4 * Complex.normSq (g z) = 2 * (1 - Complex.normSq (g z)) ^ 2 := by
    simp only [Complex.normSq_apply, sq, add_re, add_im, sub_re, sub_im, mul_re, mul_im,
      one_re, one_im]; ring
  linear_combination (1 / 4 : ℝ) * Complex.normSq (f z) * hsq

private lemma spacelikeWeierstrassPhi_re_im_lorentz (g f : ℂ → ℂ) (z : ℂ) :
    let φ := spacelikeWeierstrassPhi g f z
    ((φ 0).re ^ 2 + (φ 1).re ^ 2 - (φ 2).re ^ 2 =
        (1 / 4 : ℝ) * Complex.normSq (f z) * (1 - Complex.normSq (g z)) ^ 2) ∧
      ((φ 0).im ^ 2 + (φ 1).im ^ 2 - (φ 2).im ^ 2 =
        (1 / 4 : ℝ) * Complex.normSq (f z) * (1 - Complex.normSq (g z)) ^ 2) ∧
      ((φ 0).re * (φ 0).im + (φ 1).re * (φ 1).im - (φ 2).re * (φ 2).im = 0) := by
  intro φ
  have hnull : φ 0 ^ 2 + φ 1 ^ 2 - φ 2 ^ 2 = 0 := spacelikeWeierstrassPhi_null g f z
  have hn : Complex.normSq (φ 0) + Complex.normSq (φ 1) - Complex.normSq (φ 2) =
      (1 / 2 : ℝ) * Complex.normSq (f z) * (1 - Complex.normSq (g z)) ^ 2 :=
    spacelikeWeierstrassPhi_normSq g f z
  have hre_sub := congrArg Complex.re hnull
  have him_prod := congrArg Complex.im hnull
  simp only [sq, sub_re, add_re, mul_re, zero_re] at hre_sub
  simp only [sq, sub_im, add_im, mul_im, zero_im] at him_prod
  rw [Complex.normSq_apply (φ 0), Complex.normSq_apply (φ 1), Complex.normSq_apply (φ 2)] at hn
  have hsum : ((φ 0).re ^ 2 + (φ 1).re ^ 2 - (φ 2).re ^ 2) +
      ((φ 0).im ^ 2 + (φ 1).im ^ 2 - (φ 2).im ^ 2) =
      (1 / 2 : ℝ) * Complex.normSq (f z) * (1 - Complex.normSq (g z)) ^ 2 := by
    simp only [sq]; linarith
  have hdiff : ((φ 0).re ^ 2 + (φ 1).re ^ 2 - (φ 2).re ^ 2) -
      ((φ 0).im ^ 2 + (φ 1).im ^ 2 - (φ 2).im ^ 2) = 0 := by
    simp only [sq]; linarith
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Real-part Weierstrass immersion `X(u, v) = 2 Re F(u + i v)` associated with `F : ℂ → ℂ³`. -/
def spacelikeWeierstrassMap (F : ℂ → Fin 3 → ℂ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  fun k ↦ 2 * (F ((p 0 : ℂ) + (p 1 : ℂ) * I) k).re

/-- Definitional unfolding of `spacelikeWeierstrassMap`. -/
theorem spacelikeWeierstrassMap_def (F : ℂ → Fin 3 → ℂ) (p : Fin 2 → ℝ) :
    spacelikeWeierstrassMap F p = fun k ↦ 2 * (F ((p 0 : ℂ) + (p 1 : ℂ) * I) k).re := by rfl

@[simp, grind =] theorem spacelikeWeierstrassMap_apply (F : ℂ → Fin 3 → ℂ)
    (p : Fin 2 → ℝ) (k : Fin 3) :
    spacelikeWeierstrassMap F p k = 2 * (F ((p 0 : ℂ) + (p 1 : ℂ) * I) k).re := by rfl

private lemma hasDerivAt_spacelike_u {F : ℂ → Fin 3 → ℂ} {φ : ℂ → Fin 3 → ℂ} {p : Fin 2 → ℝ}
    (k : Fin 3) (hF : HasDerivAt (fun w ↦ F w k) (φ ((p 0 : ℂ) + (p 1 : ℂ) * I) k)
      ((p 0 : ℂ) + (p 1 : ℂ) * I)) :
    HasDerivAt (fun t : ℝ ↦ spacelikeWeierstrassMap F (Function.update p 0 t) k)
      (2 * (φ ((p 0 : ℂ) + (p 1 : ℂ) * I) k).re) (p 0) := by
  have hz : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (p 1 : ℂ) * I) (1 : ℂ) (p 0) := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := p 0)).add_const ((p 1 : ℂ) * I)
  simpa [spacelikeWeierstrassMap_def, update_zero_eq_uvVec, Function.comp_def] using
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (p 0) (hF.scomp (p 0) hz)).const_mul (2 : ℝ)

private lemma hasDerivAt_spacelike_v {F : ℂ → Fin 3 → ℂ} {φ : ℂ → Fin 3 → ℂ} {p : Fin 2 → ℝ}
    (k : Fin 3) (hF : HasDerivAt (fun w ↦ F w k) (φ ((p 0 : ℂ) + (p 1 : ℂ) * I) k)
      ((p 0 : ℂ) + (p 1 : ℂ) * I)) :
    HasDerivAt (fun t : ℝ ↦ spacelikeWeierstrassMap F (Function.update p 1 t) k)
      (-2 * (φ ((p 0 : ℂ) + (p 1 : ℂ) * I) k).im) (p 1) := by
  have hz : HasDerivAt (fun t : ℝ ↦ (p 0 : ℂ) + (t : ℂ) * I) I (p 1) := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := p 1)).mul_const I).const_add (p 0 : ℂ)
  have hcomp := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (p 1) (hF.scomp (p 1) hz)
  have him : (I * φ ((p 0 : ℂ) + (p 1 : ℂ) * I) k).re =
      -(φ ((p 0 : ℂ) + (p 1 : ℂ) * I) k).im := by simp
  simp only [smul_eq_mul, Complex.reCLM_apply, him] at hcomp
  simpa [spacelikeWeierstrassMap_def, update_one_eq_uvVec, Function.comp_def, mul_neg] using
    hcomp.const_mul (2 : ℝ)

private lemma firstFundForm_eq_of_spacelike_re_im {X : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {φ : Fin 3 → ℂ} {p : Fin 2 → ℝ} {E : ℝ}
    (hu : ∀ k, coordPartial 0 X p k = 2 * (φ k).re)
    (hv : ∀ k, coordPartial 1 X p k = -2 * (φ k).im)
    (hre : (φ 0).re ^ 2 + (φ 1).re ^ 2 - (φ 2).re ^ 2 = (1 / 4 : ℝ) * E)
    (him : (φ 0).im ^ 2 + (φ 1).im ^ 2 - (φ 2).im ^ 2 = (1 / 4 : ℝ) * E)
    (hort : (φ 0).re * (φ 0).im + (φ 1).re * (φ 1).im - (φ 2).re * (φ 2).im = 0) :
    firstFundForm minkowski3Sign X p = E • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · simp only [firstFundForm_apply, ← lorentzInner_def, lorentzInner_apply, hu,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      linear_combination 4 * hre
    · simp only [firstFundForm_apply, ← lorentzInner_def, lorentzInner_apply, hu, hv,
        Matrix.smul_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul,
        mul_zero]
      linear_combination -4 * hort
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · simp only [firstFundForm_apply, ← lorentzInner_def, lorentzInner_apply, hu, hv,
        Matrix.smul_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul,
        mul_zero]
      linear_combination -4 * hort
    · simp only [firstFundForm_apply, ← lorentzInner_def, lorentzInner_apply, hv,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      linear_combination 4 * him

/-- Pointwise Wirtinger derivative `∂X/∂z = φ` and conformal first fundamental form
`|f|² (1 - |g|²)² (du² + dv²)` for `X(u, v) = 2 Re F(u + i v)`. -/
theorem spacelikeWeierstrassMap_wirtinger_and_firstFundForm
    {F φ : ℂ → Fin 3 → ℂ} {g f : ℂ → ℂ} {p : Fin 2 → ℝ}
    (hF : ∀ k, HasDerivAt (fun w ↦ F w k) (φ ((p 0 : ℂ) + (p 1 : ℂ) * I) k)
      ((p 0 : ℂ) + (p 1 : ℂ) * I))
    (hφ : φ ((p 0 : ℂ) + (p 1 : ℂ) * I) =
      spacelikeWeierstrassPhi g f ((p 0 : ℂ) + (p 1 : ℂ) * I)) :
    (∀ k, coordPartial 0 (spacelikeWeierstrassMap F) p k =
        2 * (φ ((p 0 : ℂ) + (p 1 : ℂ) * I) k).re) ∧
      (∀ k, coordPartial 1 (spacelikeWeierstrassMap F) p k =
        -2 * (φ ((p 0 : ℂ) + (p 1 : ℂ) * I) k).im) ∧
      (TauCeti.wirtingerDeriv
        (fun w k ↦ (spacelikeWeierstrassMap F (uvVec w.re w.im) k : ℂ))
        ((p 0 : ℂ) + (p 1 : ℂ) * I) 1 = φ ((p 0 : ℂ) + (p 1 : ℂ) * I)) ∧
      (firstFundForm minkowski3Sign (spacelikeWeierstrassMap F) p =
        (Complex.normSq (f ((p 0 : ℂ) + (p 1 : ℂ) * I)) *
          (1 - Complex.normSq (g ((p 0 : ℂ) + (p 1 : ℂ) * I))) ^ 2) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      (IsNonDegenerateAt minkowski3Sign (spacelikeWeierstrassMap F) p ↔
        f ((p 0 : ℂ) + (p 1 : ℂ) * I) ≠ 0 ∧ ‖g ((p 0 : ℂ) + (p 1 : ℂ) * I)‖ ≠ 1) := by
  set z := (p 0 : ℂ) + (p 1 : ℂ) * I
  have hu : ∀ k, coordPartial 0 (spacelikeWeierstrassMap F) p k = 2 * (φ z k).re := fun k ↦
    congrFun (hasDerivAt_pi.mpr fun j ↦ hasDerivAt_spacelike_u j (hF j)).coordPartial_eq k
  have hv : ∀ k, coordPartial 1 (spacelikeWeierstrassMap F) p k = -2 * (φ z k).im := fun k ↦
    congrFun (hasDerivAt_pi.mpr fun j ↦ hasDerivAt_spacelike_v j (hF j)).coordPartial_eq k
  have hwirt : TauCeti.wirtingerDeriv
      (fun w k ↦ (spacelikeWeierstrassMap F (uvVec w.re w.im) k : ℂ)) z 1 = φ z := by
    let L : ℂ →L[ℝ] (Fin 3 → ℂ) := ContinuousLinearMap.pi fun k ↦ (2 : ℝ) •
      (Complex.ofRealCLM.comp (Complex.reCLM.comp
        (((ContinuousLinearMap.id ℂ ℂ).smulRight (φ z k)).restrictScalars ℝ)))
    have hL : HasFDerivAt
        (fun w : ℂ ↦ fun k ↦ (spacelikeWeierstrassMap F (uvVec w.re w.im) k : ℂ)) L z := by
      refine hasFDerivAt_pi.mpr fun k ↦ ?_
      have hk := ((Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt.comp z
        ((hF k).hasFDerivAt.restrictScalars ℝ)).const_mul (2 : ℝ)
      exact hk.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
        simp [Complex.re_add_im]) |>.congr_fderiv
        (by ext v; simp [smul_eq_mul])
    rw [TauCeti.wirtingerDeriv_apply, hL.fderiv]; ext k
    dsimp only [L]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, Complex.ofRealCLM_apply,
      Complex.reCLM_apply, Complex.real_smul, Complex.ofReal_ofNat, mul_one, FunLike.coe_smul]
    apply Complex.ext <;> simp
  obtain ⟨hre, him, hort⟩ := spacelikeWeierstrassPhi_re_im_lorentz g f z
  rw [← hφ] at hre him hort
  have hg : firstFundForm minkowski3Sign (spacelikeWeierstrassMap F) p =
      (Complex.normSq (f z) * (1 - Complex.normSq (g z)) ^ 2) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    firstFundForm_eq_of_spacelike_re_im hu hv (by linear_combination hre)
      (by linear_combination him) hort
  refine ⟨hu, hv, hwirt, hg, ?_⟩
  rw [isNonDegenerateAt_iff, hg, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
    pow_ne_zero_iff (by norm_num), mul_ne_zero_iff, pow_ne_zero_iff (by norm_num),
    ne_eq, Complex.normSq_eq_zero, sub_ne_zero]
  refine and_congr_right fun _ ↦ ?_
  rw [← Complex.sq_norm, ne_eq, ne_eq, eq_comm, sq_eq_one_iff, not_or]
  exact and_iff_left (by linarith [norm_nonneg (g z)])

/-- Open-domain zero mean curvature theorem: if `F' = φ = spacelikeWeierstrassPhi g f` on an open
set `U ⊆ ℂ`, then `X(u, v) = 2 Re F(u + i v)` is minimal on `{p | p 0 + p 1 * I ∈ U ∧ f z ≠ 0 ∧
‖g z‖ ≠ 1}`. -/
theorem spacelikeWeierstrassMap_isMinimalHypersurfaceOn
    {F φ : ℂ → Fin 3 → ℂ} {g f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : ∀ w ∈ U, ∀ k, HasDerivAt (fun t ↦ F t k) (φ w k) w)
    (hφ : ∀ w ∈ U, φ w = spacelikeWeierstrassPhi g f w) :
    IsMinimalHypersurfaceOn minkowski3Sign (spacelikeWeierstrassMap F)
      (weierstrassUnitNormal (spacelikeWeierstrassMap F))
      {p : Fin 2 → ℝ | (p 0 : ℂ) + (p 1 : ℂ) * I ∈ U ∧
        f ((p 0 : ℂ) + (p 1 : ℂ) * I) ≠ 0 ∧ ‖g ((p 0 : ℂ) + (p 1 : ℂ) * I)‖ ≠ 1} := by
  intro p ⟨hzU, hf0, hg1⟩; set z := (p 0 : ℂ) + (p 1 : ℂ) * I
  have hφderiv : ∀ k, DifferentiableAt ℂ (fun w ↦ φ w k) z := fun k ↦ by
    have hFd : DifferentiableOn ℂ (fun w ↦ F w k) U := fun w hw ↦
      (hF w hw k).differentiableAt.differentiableWithinAt
    exact ((hFd.deriv hU).congr fun w hw ↦ (hF w hw k).deriv.symm).differentiableAt
      (hU.mem_nhds hzU)
  have huu : HasDerivAt
      (fun t ↦ coordPartial 0 (spacelikeWeierstrassMap F) (Function.update p 0 t))
      (fun k ↦ 2 * (deriv (fun w ↦ φ w k) z).re) (p 0) := by
    refine hasDerivAt_pi.mpr fun k ↦ ?_
    have hev : (fun t : ℝ ↦ coordPartial 0 (spacelikeWeierstrassMap F) (Function.update p 0 t) k)
        =ᶠ[nhds (p 0)] fun t : ℝ ↦ 2 * (φ ((t : ℂ) + (p 1 : ℂ) * I) k).re := by
      have hcont : Continuous (fun t : ℝ ↦ (t : ℂ) + (p 1 : ℂ) * I) := by fun_prop
      filter_upwards [hcont.continuousAt.preimage_mem_nhds (show U ∈ nhds _ from hU.mem_nhds hzU)]
        with t ht
      have hd : HasDerivAt
          (fun x ↦ spacelikeWeierstrassMap F (Function.update (uvVec t (p 1)) 0 x))
          (fun m ↦ 2 * (φ ((t : ℂ) + (p 1 : ℂ) * I) m).re) (uvVec t (p 1) 0) :=
        hasDerivAt_pi.mpr fun m ↦ hasDerivAt_spacelike_u (p := uvVec t (p 1)) m (hF _ ht m)
      simpa [update_zero_eq_uvVec] using congrFun hd.coordPartial_eq k
    have htz : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (p 1 : ℂ) * I) (1 : ℂ) (p 0) := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := p 0)).add_const ((p 1 : ℂ) * I)
    exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt (p 0)
      ((hφderiv k).hasDerivAt.scomp (p 0) htz)).const_mul (2 : ℝ)).congr_of_eventuallyEq hev
      |>.congr_deriv (by simp)
  have hvv : HasDerivAt
      (fun t ↦ coordPartial 1 (spacelikeWeierstrassMap F) (Function.update p 1 t))
      (fun k ↦ -2 * (deriv (fun w ↦ φ w k) z).re) (p 1) := by
    refine hasDerivAt_pi.mpr fun k ↦ ?_
    have hev : (fun t : ℝ ↦ coordPartial 1 (spacelikeWeierstrassMap F) (Function.update p 1 t) k)
        =ᶠ[nhds (p 1)] fun t : ℝ ↦ -2 * (φ ((p 0 : ℂ) + (t : ℂ) * I) k).im := by
      have hcont : Continuous (fun t : ℝ ↦ (p 0 : ℂ) + (t : ℂ) * I) := by fun_prop
      filter_upwards [hcont.continuousAt.preimage_mem_nhds (show U ∈ nhds _ from hU.mem_nhds hzU)]
        with t ht
      have hd : HasDerivAt
          (fun x ↦ spacelikeWeierstrassMap F (Function.update (uvVec (p 0) t) 1 x))
          (fun m ↦ -2 * (φ ((p 0 : ℂ) + (t : ℂ) * I) m).im) (uvVec (p 0) t 1) :=
        hasDerivAt_pi.mpr fun m ↦ hasDerivAt_spacelike_v (p := uvVec (p 0) t) m (hF _ ht m)
      simpa [update_one_eq_uvVec] using congrFun hd.coordPartial_eq k
    have htz : HasDerivAt (fun t : ℝ ↦ (p 0 : ℂ) + (t : ℂ) * I) I (p 1) := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := p 1)).mul_const I).const_add (p 0 : ℂ)
    exact ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt (p 1)
      ((hφderiv k).hasDerivAt.scomp (p 1) htz)).const_mul (-2 : ℝ)).congr_of_eventuallyEq hev
      |>.congr_deriv (by simp)
  have hharm : secondPartial 0 0 (spacelikeWeierstrassMap F) p +
      (1 : ℝ) • secondPartial 1 1 (spacelikeWeierstrassMap F) p = 0 := by
    rw [huu.secondPartial_eq, hvv.secondPartial_eq]; ext k; simp
  obtain ⟨_, _, _, hg, hndiff⟩ :=
    spacelikeWeierstrassMap_wirtinger_and_firstFundForm (hF z hzU) (hφ z hzU)
  set E : ℝ := Complex.normSq (f z) * (1 - Complex.normSq (g z)) ^ 2
  have hE : E ≠ 0 := by
    have hnd := hndiff.mpr ⟨hf0, hg1⟩
    rw [isNonDegenerateAt_iff, hg, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_one, mul_one] at hnd
    exact pow_ne_zero_iff (by norm_num) |>.mp hnd
  have hgdiag : firstFundForm minkowski3Sign (spacelikeWeierstrassMap F) p =
      Matrix.diagonal ![E, (1 : ℝ) * E] := by
    rw [hg]; ext i j; fin_cases i <;> fin_cases j <;> simp [E]
  obtain ⟨hnd, hN⟩ := weierstrassUnitNormal_isUnitNormalAt_of_conformal hE (by norm_num) hgdiag
  exact ⟨hnd, hN,
    weierstrassUnitNormal_meanCurv_eq_zero_of_conformal_harmonic hE (by norm_num) hgdiag hharm⟩

/-- Stereographic timelike unit Gauss map `(1 - |g(z)|²)⁻¹ (2 Re g(z), 2 Im g(z), 1 + |g(z)|²)`
associated with a holomorphic Gauss map `g : ℂ → ℂ` at `z = p 0 + i p 1`. -/
noncomputable def spacelikeStereoNormal (g : ℂ → ℂ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  let z : ℂ := (p 0 : ℂ) + (p 1 : ℂ) * I
  (1 - Complex.normSq (g z))⁻¹ •
    ![2 * (g z).re, 2 * (g z).im, 1 + Complex.normSq (g z)]

/-- Definitional unfolding of `spacelikeStereoNormal`. -/
theorem spacelikeStereoNormal_def (g : ℂ → ℂ) (p : Fin 2 → ℝ) :
    spacelikeStereoNormal g p =
      let z : ℂ := (p 0 : ℂ) + (p 1 : ℂ) * I
      (1 - Complex.normSq (g z))⁻¹ •
        ![2 * (g z).re, 2 * (g z).im, 1 + Complex.normSq (g z)] := by rfl

@[simp, grind =] theorem spacelikeStereoNormal_zero (g : ℂ → ℂ) (p : Fin 2 → ℝ) :
    spacelikeStereoNormal g p 0 =
      (1 - Complex.normSq (g ((p 0 : ℂ) + (p 1 : ℂ) * I)))⁻¹ *
        (2 * (g ((p 0 : ℂ) + (p 1 : ℂ) * I)).re) := by rfl

@[simp, grind =] theorem spacelikeStereoNormal_one (g : ℂ → ℂ) (p : Fin 2 → ℝ) :
    spacelikeStereoNormal g p 1 =
      (1 - Complex.normSq (g ((p 0 : ℂ) + (p 1 : ℂ) * I)))⁻¹ *
        (2 * (g ((p 0 : ℂ) + (p 1 : ℂ) * I)).im) := by rfl

@[simp, grind =] theorem spacelikeStereoNormal_two (g : ℂ → ℂ) (p : Fin 2 → ℝ) :
    spacelikeStereoNormal g p 2 =
      (1 - Complex.normSq (g ((p 0 : ℂ) + (p 1 : ℂ) * I)))⁻¹ *
        (1 + Complex.normSq (g ((p 0 : ℂ) + (p 1 : ℂ) * I))) := by rfl

private lemma spacelikeWeierstrassPhi_cross_raw (g f : ℂ) :
    let φ := spacelikeWeierstrassPhi (fun _ ↦ g) (fun _ ↦ f) 0
    lorentzCross (fun k ↦ 2 * (φ k).re) (fun k ↦ -2 * (φ k).im) =
      (Complex.normSq f * (1 - Complex.normSq g)) •
        ![2 * g.re, 2 * g.im, 1 + Complex.normSq g] := by
  intro φ
  ext k
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  · simp only [φ, lorentzCross_apply_zero, spacelikeWeierstrassPhi_one, spacelikeWeierstrassPhi_two,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Complex.normSq_apply, sq, sub_re, sub_im,
      mul_re, mul_im, div_ofNat_re, div_ofNat_im, I_re, I_im, one_re, one_im]
    ring
  · simp only [φ, lorentzCross_apply_one, spacelikeWeierstrassPhi_zero, spacelikeWeierstrassPhi_two,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero, Complex.normSq_apply,
      sq, add_re, add_im, mul_re, mul_im, div_ofNat_re, div_ofNat_im, one_re, one_im]
    ring
  · simp only [φ, lorentzCross_apply_two, spacelikeWeierstrassPhi_zero, spacelikeWeierstrassPhi_one,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Complex.normSq_apply, sq, add_re, add_im, sub_re, sub_im, mul_re, mul_im, div_ofNat_re,
      div_ofNat_im, I_re, I_im, one_re, one_im]
    ring

private lemma hasDerivAt_spacelikeWeierstrassPhi {g f : ℂ → ℂ} {g' f' z : ℂ}
    (hg : HasDerivAt g g' z) (hf : HasDerivAt f f' z) :
    let dφ : Fin 3 → ℂ :=
      ![g z * (f z * g') + (1 / 2 : ℂ) * (1 + g z ^ 2) * f',
        -I * g z * (f z * g') + (I / 2) * (1 - g z ^ 2) * f',
        f z * g' + g z * f']
    ∀ k, HasDerivAt (fun w ↦ spacelikeWeierstrassPhi g f w k) (dφ k) z := by
  intro dφ k
  have hg2 : HasDerivAt (fun w ↦ g w ^ 2) (2 * g z * g') z := by
    simpa only [sq] using (hg.fun_mul hg).congr_deriv (by ring)
  fin_cases k
  · refine ((((hasDerivAt_const z (1 : ℂ)).add hg2).const_mul (1 / 2 : ℂ)).mul hf).congr_deriv ?_
    dsimp [dφ]; ring
  · refine ((((hasDerivAt_const z (1 : ℂ)).sub hg2).const_mul (I / 2)).mul hf).congr_deriv ?_
    dsimp [dφ]; ring
  · exact (hg.mul hf).congr_deriv (by dsimp [dφ]; ring)

private lemma spacelikeWeierstrass_hopf_raw (g f g' f' : ℂ) :
    (g * (f * g') + (1 / 2 : ℂ) * (1 + g ^ 2) * f') * ((2 * g.re : ℝ) : ℂ) +
      (-I * g * (f * g') + (I / 2) * (1 - g ^ 2) * f') * ((2 * g.im : ℝ) : ℂ) -
      (f * g' + g * f') * ((1 + Complex.normSq g : ℝ) : ℂ) =
      -((1 - Complex.normSq g : ℝ) : ℂ) * (f * g') := by
  apply Complex.ext <;>
    simp [Complex.normSq_apply, sq, div_ofNat_re, div_ofNat_im] <;> ring

/-- Stereographic Gauss map, Hopf-differential second fundamental form, and shape operator for any
spacelike Weierstrass surface `X` satisfying `∂_u X = 2 Re φ` and `∂_v X = -2 Im φ` near `p`. -/
theorem spacelikeWeierstrass_secondFundForm_and_shapeOp
    {X : (Fin 2 → ℝ) → Fin 3 → ℝ} {g f : ℂ → ℂ} {g' f' : ℂ} {p : Fin 2 → ℝ}
    (hX0 : coordPartial 0 X =ᶠ[nhds p]
      fun q k ↦ 2 * (spacelikeWeierstrassPhi g f ((q 0 : ℂ) + (q 1 : ℂ) * I) k).re)
    (hX1 : coordPartial 1 X =ᶠ[nhds p]
      fun q k ↦ -2 * (spacelikeWeierstrassPhi g f ((q 0 : ℂ) + (q 1 : ℂ) * I) k).im)
    (hg : HasDerivAt g g' ((p 0 : ℂ) + (p 1 : ℂ) * I))
    (hf : HasDerivAt f f' ((p 0 : ℂ) + (p 1 : ℂ) * I))
    (hf0 : f ((p 0 : ℂ) + (p 1 : ℂ) * I) ≠ 0)
    (hg1 : Complex.normSq (g ((p 0 : ℂ) + (p 1 : ℂ) * I)) ≠ 1) :
    let z : ℂ := (p 0 : ℂ) + (p 1 : ℂ) * I
    let E : ℝ := Complex.normSq (f z) * (1 - Complex.normSq (g z)) ^ 2
    firstFundForm minkowski3Sign X p = E • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      lorentzCross (coordPartial 0 X p) (coordPartial 1 X p) = E • spacelikeStereoNormal g p ∧
      (IsUnitNormalAt minkowski3Sign X (spacelikeStereoNormal g) p ∧
        lorentzInner (spacelikeStereoNormal g p) (spacelikeStereoNormal g p) = -1) ∧
      secondFundForm minkowski3Sign X (spacelikeStereoNormal g) p =
        Matrix.of ![![-2 * (f z * g').re, 2 * (f z * g').im],
          ![2 * (f z * g').im, 2 * (f z * g').re]] ∧
      (shapeOp minkowski3Sign X (spacelikeStereoNormal g) p =
          E⁻¹ • Matrix.of ![![-2 * (f z * g').re, 2 * (f z * g').im],
            ![2 * (f z * g').im, 2 * (f z * g').re]] ∧
        meanCurv minkowski3Sign X (spacelikeStereoNormal g) p = 0) := by
  intro z E
  have hu : ∀ k, coordPartial 0 X p k = 2 * (spacelikeWeierstrassPhi g f z k).re := fun k ↦
    congrFun hX0.self_of_nhds k
  have hv : ∀ k, coordPartial 1 X p k = -2 * (spacelikeWeierstrassPhi g f z k).im := fun k ↦
    congrFun hX1.self_of_nhds k
  have hd : 1 - Complex.normSq (g z) ≠ 0 := sub_ne_zero.mpr hg1.symm
  have hE : E ≠ 0 := mul_ne_zero (Complex.normSq_pos.mpr hf0).ne' (pow_ne_zero 2 hd)
  obtain ⟨hre, him, hort⟩ := spacelikeWeierstrassPhi_re_im_lorentz g f z
  have hff : firstFundForm minkowski3Sign X p = E • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    firstFundForm_eq_of_spacelike_re_im hu hv (by linear_combination hre)
      (by linear_combination him) hort
  have hcross : lorentzCross (coordPartial 0 X p) (coordPartial 1 X p) =
      E • spacelikeStereoNormal g p := by
    have hu' : coordPartial 0 X p =
        fun k ↦ 2 * (spacelikeWeierstrassPhi (fun _ ↦ g z) (fun _ ↦ f z) 0 k).re := by
      ext k; exact hu k
    have hv' : coordPartial 1 X p =
        fun k ↦ -2 * (spacelikeWeierstrassPhi (fun _ ↦ g z) (fun _ ↦ f z) 0 k).im := by
      ext k; exact hv k
    rw [hu', hv', spacelikeWeierstrassPhi_cross_raw, spacelikeStereoNormal_def]
    dsimp only [z, E]
    rw [smul_smul]
    congr 1
    field_simp [hd]
  have hNN : lorentzInner (spacelikeStereoNormal g p) (spacelikeStereoNormal g p) = -1 := by
    simp only [lorentzInner_apply, spacelikeStereoNormal_zero, spacelikeStereoNormal_one,
      spacelikeStereoNormal_two]
    have hns : (2 * (g z).re) ^ 2 + (2 * (g z).im) ^ 2 - (1 + Complex.normSq (g z)) ^ 2 =
        -(1 - Complex.normSq (g z)) ^ 2 := by
      rw [Complex.normSq_apply (g z)]; ring
    field_simp [hd]; linear_combination hns
  have hNp_cross : spacelikeStereoNormal g p =
      E⁻¹ • lorentzCross (coordPartial 0 X p) (coordPartial 1 X p) := by
    rw [hcross, smul_smul, inv_mul_cancel₀ hE, one_smul]
  have hunit : IsUnitNormalAt minkowski3Sign X (spacelikeStereoNormal g) p := by
    rw [isUnitNormalAt_iff, ← lorentzInner_def, hNN]
    refine ⟨by norm_num, fun i ↦ ?_⟩
    rw [← lorentzInner_def, hNp_cross, lorentzInner_smul_right, lorentzInner_comm]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rw [lorentzInner_lorentzCross_left, mul_zero]
    · rw [lorentzInner_lorentzCross_right, mul_zero]
  set dφ : Fin 3 → ℂ :=
    ![g z * (f z * g') + (1 / 2 : ℂ) * (1 + g z ^ 2) * f',
      -I * g z * (f z * g') + (I / 2) * (1 - g z ^ 2) * f',
      f z * g' + g z * f']
  have hdφ : ∀ k, HasDerivAt (fun w ↦ spacelikeWeierstrassPhi g f w k) (dφ k) z :=
    hasDerivAt_spacelikeWeierstrassPhi hg hf
  have hcu0 : Filter.Tendsto (fun t : ℝ ↦ Function.update p 0 t) (nhds (p 0)) (nhds p) := by
    have hc : Continuous (fun t : ℝ ↦ Function.update p 0 t) :=
      continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_id; exact continuous_const]
    simpa [Function.update_eq_self] using hc.tendsto (p 0)
  have hcu1 : Filter.Tendsto (fun t : ℝ ↦ Function.update p 1 t) (nhds (p 1)) (nhds p) := by
    have hc : Continuous (fun t : ℝ ↦ Function.update p 1 t) :=
      continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const; exact continuous_id]
    simpa [Function.update_eq_self] using hc.tendsto (p 1)
  have htz0 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (p 1 : ℂ) * I) (1 : ℂ) (p 0) := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := p 0)).add_const ((p 1 : ℂ) * I)
  have htz1 : HasDerivAt (fun t : ℝ ↦ (p 0 : ℂ) + (t : ℂ) * I) I (p 1) := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := p 1)).mul_const I).const_add (p 0 : ℂ)
  have hs00 : secondPartial 0 0 X p = fun k ↦ 2 * (dφ k).re := by
    refine (hasDerivAt_pi.mpr fun k ↦ ?_).secondPartial_eq
    have hev : (fun t : ℝ ↦ coordPartial 0 X (Function.update p 0 t) k) =ᶠ[nhds (p 0)]
        fun t ↦ 2 * (spacelikeWeierstrassPhi g f ((t : ℂ) + (p 1 : ℂ) * I) k).re := by
      filter_upwards [hX0.comp_tendsto hcu0] with t ht
      simpa [update_zero_eq_uvVec] using congrFun ht k
    exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt (p 0)
      ((hdφ k).scomp (p 0) htz0)).const_mul (2 : ℝ)).congr_of_eventuallyEq hev
      |>.congr_deriv (by simp)
  have hs01 : secondPartial 0 1 X p = fun k ↦ -2 * (dφ k).im := by
    refine (hasDerivAt_pi.mpr fun k ↦ ?_).secondPartial_eq
    have hev : (fun t : ℝ ↦ coordPartial 1 X (Function.update p 0 t) k) =ᶠ[nhds (p 0)]
        fun t ↦ -2 * (spacelikeWeierstrassPhi g f ((t : ℂ) + (p 1 : ℂ) * I) k).im := by
      filter_upwards [hX1.comp_tendsto hcu0] with t ht
      simpa [update_zero_eq_uvVec] using congrFun ht k
    exact ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt (p 0)
      ((hdφ k).scomp (p 0) htz0)).const_mul (-2 : ℝ)).congr_of_eventuallyEq hev
      |>.congr_deriv (by simp)
  have hs10 : secondPartial 1 0 X p = fun k ↦ -2 * (dφ k).im := by
    refine (hasDerivAt_pi.mpr fun k ↦ ?_).secondPartial_eq
    have hev : (fun t : ℝ ↦ coordPartial 0 X (Function.update p 1 t) k) =ᶠ[nhds (p 1)]
        fun t ↦ 2 * (spacelikeWeierstrassPhi g f ((p 0 : ℂ) + (t : ℂ) * I) k).re := by
      filter_upwards [hX0.comp_tendsto hcu1] with t ht
      simpa [update_one_eq_uvVec] using congrFun ht k
    exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt (p 1)
      ((hdφ k).scomp (p 1) htz1)).const_mul (2 : ℝ)).congr_of_eventuallyEq hev
      |>.congr_deriv (by simp)
  have hs11 : secondPartial 1 1 X p = fun k ↦ -2 * (dφ k).re := by
    refine (hasDerivAt_pi.mpr fun k ↦ ?_).secondPartial_eq
    have hev : (fun t : ℝ ↦ coordPartial 1 X (Function.update p 1 t) k) =ᶠ[nhds (p 1)]
        fun t ↦ -2 * (spacelikeWeierstrassPhi g f ((p 0 : ℂ) + (t : ℂ) * I) k).im := by
      filter_upwards [hX1.comp_tendsto hcu1] with t ht
      simpa [update_one_eq_uvVec] using congrFun ht k
    exact ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt (p 1)
      ((hdφ k).scomp (p 1) htz1)).const_mul (-2 : ℝ)).congr_of_eventuallyEq hev
      |>.congr_deriv (by simp)
  have hdφ_inner :
      dφ 0 * (spacelikeStereoNormal g p 0 : ℂ) +
        dφ 1 * (spacelikeStereoNormal g p 1 : ℂ) -
        dφ 2 * (spacelikeStereoNormal g p 2 : ℂ) = -(f z * g') := by
    have hdC : ((1 - Complex.normSq (g z) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
    have hraw : dφ 0 * ((2 * (g z).re : ℝ) : ℂ) + dφ 1 * ((2 * (g z).im : ℝ) : ℂ) -
        dφ 2 * ((1 + Complex.normSq (g z) : ℝ) : ℂ) =
        -((1 - Complex.normSq (g z) : ℝ) : ℂ) * (f z * g') :=
      spacelikeWeierstrass_hopf_raw (g z) (f z) g' f'
    simp only [spacelikeStereoNormal_zero, spacelikeStereoNormal_one, spacelikeStereoNormal_two]
    change dφ 0 * (((1 - Complex.normSq (g z))⁻¹ * (2 * (g z).re) : ℝ) : ℂ) +
      dφ 1 * (((1 - Complex.normSq (g z))⁻¹ * (2 * (g z).im) : ℝ) : ℂ) -
      dφ 2 * (((1 - Complex.normSq (g z))⁻¹ * (1 + Complex.normSq (g z)) : ℝ) : ℂ) = -(f z * g')
    simp only [Complex.ofReal_mul, Complex.ofReal_inv] at hraw ⊢
    have hfac :
        dφ 0 * (((1 - Complex.normSq (g z) : ℝ) : ℂ)⁻¹ * (((2 : ℝ) : ℂ) * ((g z).re : ℂ))) +
          dφ 1 * (((1 - Complex.normSq (g z) : ℝ) : ℂ)⁻¹ * (((2 : ℝ) : ℂ) * ((g z).im : ℂ))) -
          dφ 2 * (((1 - Complex.normSq (g z) : ℝ) : ℂ)⁻¹ * ((1 + Complex.normSq (g z) : ℝ) : ℂ)) =
        ((1 - Complex.normSq (g z) : ℝ) : ℂ)⁻¹ *
          (dφ 0 * (((2 : ℝ) : ℂ) * ((g z).re : ℂ)) + dφ 1 * (((2 : ℝ) : ℂ) * ((g z).im : ℂ)) -
            dφ 2 * ((1 + Complex.normSq (g z) : ℝ) : ℂ)) := by ring
    rw [hfac, hraw]
    field_simp [hdC]
  have hre_in : lorentzInner (fun k ↦ (dφ k).re) (spacelikeStereoNormal g p) =
      -(f z * g').re := by
    have h := congrArg Complex.re hdφ_inner
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, mul_zero, sub_zero] at h ⊢
    simpa only [lorentzInner_apply] using h
  have him_in : lorentzInner (fun k ↦ (dφ k).im) (spacelikeStereoNormal g p) =
      -(f z * g').im := by
    have h := congrArg Complex.im hdφ_inner
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_im, mul_zero, zero_add] at h ⊢
    simpa only [lorentzInner_apply] using h
  have hsff : secondFundForm minkowski3Sign X (spacelikeStereoNormal g) p =
      Matrix.of ![![-2 * (f z * g').re, 2 * (f z * g').im],
        ![2 * (f z * g').im, 2 * (f z * g').re]] := by
    ext i j
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · rw [secondFundForm_apply, ← lorentzInner_def, hs00]
        change lorentzInner ((2 : ℝ) • fun k ↦ (dφ k).re) (spacelikeStereoNormal g p) = _
        rw [lorentzInner_smul_left, hre_in]; simp; ring
      · rw [secondFundForm_apply, ← lorentzInner_def, hs01]
        change lorentzInner ((-2 : ℝ) • fun k ↦ (dφ k).im) (spacelikeStereoNormal g p) = _
        rw [lorentzInner_smul_left, him_in]; simp; ring
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · rw [secondFundForm_apply, ← lorentzInner_def, hs10]
        change lorentzInner ((-2 : ℝ) • fun k ↦ (dφ k).im) (spacelikeStereoNormal g p) = _
        rw [lorentzInner_smul_left, him_in]; simp; ring
      · rw [secondFundForm_apply, ← lorentzInner_def, hs11]
        change lorentzInner ((-2 : ℝ) • fun k ↦ (dφ k).re) (spacelikeStereoNormal g p) = _
        rw [lorentzInner_smul_left, hre_in]; simp; ring
  have hff_inv : (firstFundForm minkowski3Sign X p)⁻¹ = E⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hff]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hE, one_smul]
  have hshape : shapeOp minkowski3Sign X (spacelikeStereoNormal g) p =
      E⁻¹ • Matrix.of ![![-2 * (f z * g').re, 2 * (f z * g').im],
        ![2 * (f z * g').im, 2 * (f z * g').re]] := by
    rw [shapeOp_def, hff_inv, hsff, Matrix.smul_mul, Matrix.one_mul]
  have hmc : meanCurv minkowski3Sign X (spacelikeStereoNormal g) p = 0 := by
    rw [meanCurv_eq_zero_iff (by norm_num) hunit, hshape, Matrix.trace_fin_two]
    simp
  exact ⟨hff, hcross, ⟨hunit, hNN⟩, hsff, ⟨hshape, hmc⟩⟩

private lemma exp_real_mul_re_im (c u v : ℝ) :
    (Complex.exp ((c : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I))).re =
        Real.exp (c * u) * Real.cos (c * v) ∧
      (Complex.exp ((c : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I))).im =
        Real.exp (c * u) * Real.sin (c * v) := by
  have hid : (c : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I) =
      ((c * u : ℝ) : ℂ) + ((c * v : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hid, Complex.exp_add_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨by ring, by ring⟩

/-- General `HasTwistOn` and zero-mean-curvature theorem for any `C³` spacelike Weierstrass
surface on `rectDomain I_u J_v` whose Hopf differential satisfies `f(z) g'(z) = c e^{2 a z}`. -/
theorem spacelikeWeierstrass_hasTwistOn_const
    {X : (Fin 2 → ℝ) → Fin 3 → ℝ} {g f : ℂ → ℂ} {I_u J_v : Set ℝ} {ρ : ℝ → ℝ} {a c : ℝ}
    (hI : IsOpenInterval I_u) (hJ : IsOpenInterval J_v)
    (hX : ContDiffOn ℝ 3 X (rectDomain I_u J_v))
    (hρ_cd : ContDiffOn ℝ 2 ρ I_u) (hρ_pos : ∀ u ∈ I_u, 0 < ρ u)
    (hg_hol : DifferentiableOn ℂ g {z : ℂ | z.re ∈ I_u ∧ z.im ∈ J_v})
    (hf_hol : DifferentiableOn ℂ f {z : ℂ | z.re ∈ I_u ∧ z.im ∈ J_v})
    (hX0 : ∀ p ∈ rectDomain I_u J_v, coordPartial 0 X p =
      fun k ↦ 2 * (spacelikeWeierstrassPhi g f ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I) k).re)
    (hX1 : ∀ p ∈ rectDomain I_u J_v, coordPartial 1 X p =
      fun k ↦ -2 * (spacelikeWeierstrassPhi g f ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I) k).im)
    (hρ_eq : ∀ u ∈ I_u, ∀ v ∈ J_v,
      ‖f ((u : ℂ) + (v : ℂ) * Complex.I)‖ *
        |1 - Complex.normSq (g ((u : ℂ) + (v : ℂ) * Complex.I))| = ρ u)
    (hhopf : ∀ u ∈ I_u, ∀ v ∈ J_v,
      let z : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
      f z * deriv g z = (c : ℂ) * Complex.exp (2 * (a : ℂ) * z)) :
    HasTwistOn X (spacelikeStereoNormal g) I_u J_v ρ 1 1 (fun v ↦ a * v)
      (fun u ↦ -2 * c * Real.exp (2 * a * u) / ρ u ^ 2)
      (fun u ↦ 2 * c * Real.exp (2 * a * u) / ρ u ^ 2) ∧
      ∀ p ∈ rectDomain I_u J_v, meanCurv minkowski3Sign X (spacelikeStereoNormal g) p = 0 := by
  set U_C : Set ℂ := {z : ℂ | z.re ∈ I_u ∧ z.im ∈ J_v}
  have hU_C : IsOpen U_C :=
    (hI.isOpen.preimage Complex.continuous_re).inter (hJ.isOpen.preimage Complex.continuous_im)
  have hU_rect : IsOpen (rectDomain I_u J_v) := isOpen_rectDomain hI.isOpen hJ.isOpen
  have hz_mem : ∀ p ∈ rectDomain I_u J_v, (p 0 : ℂ) + (p 1 : ℂ) * Complex.I ∈ U_C := fun p hp ↦ by
    simp [U_C, hp.1, hp.2]
  have hfg_ne : ∀ p ∈ rectDomain I_u J_v,
      f ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I) ≠ 0 ∧
        Complex.normSq (g ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I)) ≠ 1 := fun p hp ↦ by
    have hpos : 0 < ‖f ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I)‖ *
        |1 - Complex.normSq (g ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I))| := by
      rw [hρ_eq (p 0) hp.1 (p 1) hp.2]; exact hρ_pos (p 0) hp.1
    have hne := hpos.ne'
    exact ⟨norm_ne_zero_iff.mp (left_ne_zero_of_mul hne),
      fun h1 ↦ right_ne_zero_of_mul hne (by simp [h1])⟩
  have hpoint : ∀ p ∈ rectDomain I_u J_v,
      let z : ℂ := (p 0 : ℂ) + (p 1 : ℂ) * Complex.I
      firstFundForm minkowski3Sign X p = (ρ (p 0)) ^ 2 • Matrix.diagonal ![1, 1] ∧
        IsUnitNormalAt minkowski3Sign X (spacelikeStereoNormal g) p ∧
        shapeOp minkowski3Sign X (spacelikeStereoNormal g) p =
          ((ρ (p 0)) ^ 2)⁻¹ • Matrix.of ![![-2 * (f z * deriv g z).re, 2 * (f z * deriv g z).im],
            ![2 * (f z * deriv g z).im, 2 * (f z * deriv g z).re]] ∧
        meanCurv minkowski3Sign X (spacelikeStereoNormal g) p = 0 := fun p hp ↦ by
    intro z
    have hzU := hz_mem p hp
    have hg_d := (hg_hol.differentiableAt (hU_C.mem_nhds hzU)).hasDerivAt
    have hf_d := (hf_hol.differentiableAt (hU_C.mem_nhds hzU)).hasDerivAt
    have hev0 := Filter.eventually_of_mem (hU_rect.mem_nhds hp) hX0
    have hev1 := Filter.eventually_of_mem (hU_rect.mem_nhds hp) hX1
    obtain ⟨hf0, hg1⟩ := hfg_ne p hp
    obtain ⟨hff, _, ⟨hunit, _⟩, _, ⟨hshape, hmc⟩⟩ :=
      spacelikeWeierstrass_secondFundForm_and_shapeOp hev0 hev1 hg_d hf_d hf0 hg1
    have hE_eq : Complex.normSq (f z) * (1 - Complex.normSq (g z)) ^ 2 = (ρ (p 0)) ^ 2 := by
      rw [← hρ_eq (p 0) hp.1 (p 1) hp.2, mul_pow, Complex.sq_norm, sq_abs]
    have h1diag : (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![1, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hE_eq, h1diag] at hff
    rw [hE_eq] at hshape
    exact ⟨hff, hunit, hshape, hmc⟩
  have hrot : IsIntrinsicRotationalOn X I_u J_v ρ 1 1 :=
    ⟨hI, hJ, hX, hρ_cd, hρ_pos, by norm_num, by norm_num, by norm_num,
      fun p hp ↦ (hpoint p hp).1⟩
  have hN_cd : ContDiffOn ℝ 2 (spacelikeStereoNormal g) (rectDomain I_u J_v) := by
    have hg_cd : ContDiffOn ℝ 2 g U_C := (hg_hol.contDiffOn hU_C).restrict_scalars ℝ
    have hz_cd : ContDiff ℝ 2 (fun p : Fin 2 → ℝ ↦ (p 0 : ℂ) + (p 1 : ℂ) * Complex.I) :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_fin2_proj 0)).add
        ((Complex.ofRealCLM.contDiff.comp (contDiff_fin2_proj 1)).mul contDiff_const)
    have hgp : ContDiffOn ℝ 2 (fun p : Fin 2 → ℝ ↦ g ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I))
        (rectDomain I_u J_v) := hg_cd.comp hz_cd.contDiffOn hz_mem
    have hre_cd : ContDiffOn ℝ 2 (fun p : Fin 2 → ℝ ↦ (g ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I)).re)
        (rectDomain I_u J_v) := Complex.reCLM.contDiff.comp_contDiffOn hgp
    have him_cd : ContDiffOn ℝ 2 (fun p : Fin 2 → ℝ ↦ (g ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I)).im)
        (rectDomain I_u J_v) := Complex.imCLM.contDiff.comp_contDiffOn hgp
    have hns_cd : ContDiffOn ℝ 2
        (fun p : Fin 2 → ℝ ↦ Complex.normSq (g ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I)))
        (rectDomain I_u J_v) :=
      ((hre_cd.pow 2).add (him_cd.pow 2)).congr fun p _ ↦ by
        simp [Complex.normSq_apply, sq]
    have hinv_cd : ContDiffOn ℝ 2
        (fun p : Fin 2 → ℝ ↦ (1 - Complex.normSq (g ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I)))⁻¹)
        (rectDomain I_u J_v) :=
      (contDiffOn_const.sub hns_cd).inv fun p hp ↦ sub_ne_zero.mpr (hfg_ne p hp).2.symm
    refine contDiffOn_pi.mpr fun k ↦ ?_
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · exact (hinv_cd.mul (contDiffOn_const.mul hre_cd)).congr fun _ _ ↦ rfl
    · exact (hinv_cd.mul (contDiffOn_const.mul him_cd)).congr fun _ _ ↦ rfl
    · exact (hinv_cd.mul (contDiffOn_const.add hns_cd)).congr fun _ _ ↦ rfl
  refine ⟨⟨hrot, fun p hp ↦ (hpoint p hp).2.1, hN_cd, contDiff_const.mul contDiff_id,
    fun p hp ↦ ?_⟩, fun p hp ↦ (hpoint p hp).2.2.2⟩
  simp only [one_mul, ↓reduceIte, rotMatrix_conj_diag]
  rw [(hpoint p hp).2.2.1, hhopf (p 0) hp.1 (p 1) hp.2]
  have hexp_ri := exp_real_mul_re_im (2 * a) (p 0) (p 1)
  have h2a : (2 * (a : ℂ) * ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I)) =
      ((2 * a : ℝ) : ℂ) * ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I) := by push_cast; ring
  have hre_val : (((c : ℂ) * Complex.exp (2 * (a : ℂ) * ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I)))).re =
      c * (Real.exp (2 * a * p 0) * Real.cos (2 * a * p 1)) := by
    rw [h2a, Complex.re_ofReal_mul, hexp_ri.1]
  have him_val : (((c : ℂ) * Complex.exp (2 * (a : ℂ) * ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I)))).im =
      c * (Real.exp (2 * a * p 0) * Real.sin (2 * a * p 1)) := by
    rw [h2a, Complex.im_ofReal_mul, hexp_ri.2]
  rw [hre_val, him_val]
  have hcos2 : Real.cos (2 * a * p 1) =
      Real.cos (a * p 1) ^ 2 - Real.sin (a * p 1) ^ 2 := by
    simpa [mul_assoc] using Real.cos_two_mul' (a * p 1)
  have h2ap : 2 * (a * p 1) = 2 * a * p 1 := by ring
  ext i j
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul, hcos2,
        div_eq_mul_inv]; ring
    · simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul, h2ap, div_eq_mul_inv]; ring
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul, h2ap, div_eq_mul_inv]; ring
    · simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul, hcos2, div_eq_mul_inv]; ring

/-- Specialization of `spacelikeWeierstrass_hasTwistOn_const` to the canonical normalization
`f(z) g'(z) = -(1/2) e^{2 a z}`. -/
theorem spacelikeWeierstrass_hasTwistOn
    {X : (Fin 2 → ℝ) → Fin 3 → ℝ} {g f : ℂ → ℂ} {I_u J_v : Set ℝ} {ρ : ℝ → ℝ} {a : ℝ}
    (hI : IsOpenInterval I_u) (hJ : IsOpenInterval J_v)
    (hX : ContDiffOn ℝ 3 X (rectDomain I_u J_v))
    (hρ_cd : ContDiffOn ℝ 2 ρ I_u) (hρ_pos : ∀ u ∈ I_u, 0 < ρ u)
    (hg_hol : DifferentiableOn ℂ g {z : ℂ | z.re ∈ I_u ∧ z.im ∈ J_v})
    (hf_hol : DifferentiableOn ℂ f {z : ℂ | z.re ∈ I_u ∧ z.im ∈ J_v})
    (hX0 : ∀ p ∈ rectDomain I_u J_v, coordPartial 0 X p =
      fun k ↦ 2 * (spacelikeWeierstrassPhi g f ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I) k).re)
    (hX1 : ∀ p ∈ rectDomain I_u J_v, coordPartial 1 X p =
      fun k ↦ -2 * (spacelikeWeierstrassPhi g f ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I) k).im)
    (hρ_eq : ∀ u ∈ I_u, ∀ v ∈ J_v,
      ‖f ((u : ℂ) + (v : ℂ) * Complex.I)‖ *
        |1 - Complex.normSq (g ((u : ℂ) + (v : ℂ) * Complex.I))| = ρ u)
    (hhopf : ∀ u ∈ I_u, ∀ v ∈ J_v,
      let z : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
      f z * deriv g z = -(1 / 2 : ℂ) * Complex.exp (2 * (a : ℂ) * z)) :
    HasTwistOn X (spacelikeStereoNormal g) I_u J_v ρ 1 1 (fun v ↦ a * v)
      (fun u ↦ Real.exp (2 * a * u) / ρ u ^ 2)
      (fun u ↦ -Real.exp (2 * a * u) / ρ u ^ 2) ∧
      ∀ p ∈ rectDomain I_u J_v, meanCurv minkowski3Sign X (spacelikeStereoNormal g) p = 0 := by
  have hh := spacelikeWeierstrass_hasTwistOn_const (a := a) (c := -(1 / 2 : ℝ)) hI hJ hX hρ_cd
    hρ_pos hg_hol hf_hol hX0 hX1 hρ_eq fun u hu v hv ↦ by
      simpa using hhopf u hu v hv
  refine ⟨?_, hh.2⟩
  have h1 : (fun u ↦ -2 * -(1 / 2 : ℝ) * Real.exp (2 * a * u) / ρ u ^ 2) =
      fun u ↦ Real.exp (2 * a * u) / ρ u ^ 2 := by ext u; ring
  have h2 : (fun u ↦ 2 * -(1 / 2 : ℝ) * Real.exp (2 * a * u) / ρ u ^ 2) =
      fun u ↦ -Real.exp (2 * a * u) / ρ u ^ 2 := by ext u; ring
  simpa only [h1, h2] using hh.1

/-- Holomorphic-primitive `HasTwistOn` theorem: if `F` has complex derivative
`spacelikeWeierstrassPhi g f` on `{u + i v | u ∈ I_u, v ∈ J_v}`, `spacelikeWeierstrassMap F` is
automatically `C³` and satisfies `HasTwistOn` whenever `f(z) g'(z) = c e^{2 a z}`. -/
theorem spacelikeWeierstrassMap_hasTwistOn
    {F : ℂ → Fin 3 → ℂ} {g f : ℂ → ℂ} {I_u J_v : Set ℝ} {ρ : ℝ → ℝ} {a c : ℝ}
    (hI : IsOpenInterval I_u) (hJ : IsOpenInterval J_v)
    (hρ_cd : ContDiffOn ℝ 2 ρ I_u) (hρ_pos : ∀ u ∈ I_u, 0 < ρ u)
    (hg_hol : DifferentiableOn ℂ g {z : ℂ | z.re ∈ I_u ∧ z.im ∈ J_v})
    (hf_hol : DifferentiableOn ℂ f {z : ℂ | z.re ∈ I_u ∧ z.im ∈ J_v})
    (hF : ∀ w ∈ {z : ℂ | z.re ∈ I_u ∧ z.im ∈ J_v}, ∀ k,
      HasDerivAt (fun ζ ↦ F ζ k) (spacelikeWeierstrassPhi g f w k) w)
    (hρ_eq : ∀ u ∈ I_u, ∀ v ∈ J_v,
      ‖f ((u : ℂ) + (v : ℂ) * Complex.I)‖ *
        |1 - Complex.normSq (g ((u : ℂ) + (v : ℂ) * Complex.I))| = ρ u)
    (hhopf : ∀ u ∈ I_u, ∀ v ∈ J_v,
      let z : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
      f z * deriv g z = (c : ℂ) * Complex.exp (2 * (a : ℂ) * z)) :
    HasTwistOn (spacelikeWeierstrassMap F) (spacelikeStereoNormal g) I_u J_v ρ 1 1 (fun v ↦ a * v)
      (fun u ↦ -2 * c * Real.exp (2 * a * u) / ρ u ^ 2)
      (fun u ↦ 2 * c * Real.exp (2 * a * u) / ρ u ^ 2) ∧
      ∀ p ∈ rectDomain I_u J_v,
        meanCurv minkowski3Sign (spacelikeWeierstrassMap F) (spacelikeStereoNormal g) p = 0 := by
  set U_C : Set ℂ := {z : ℂ | z.re ∈ I_u ∧ z.im ∈ J_v}
  have hU_C : IsOpen U_C :=
    (hI.isOpen.preimage Complex.continuous_re).inter (hJ.isOpen.preimage Complex.continuous_im)
  have hz_cd : ContDiff ℝ 3 (fun p : Fin 2 → ℝ ↦ (p 0 : ℂ) + (p 1 : ℂ) * Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_fin2_proj 0)).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_fin2_proj 1)).mul contDiff_const)
  have hX_cd : ContDiffOn ℝ 3 (spacelikeWeierstrassMap F) (rectDomain I_u J_v) := by
    refine contDiffOn_pi.mpr fun k ↦ ?_
    have hFk_hol : DifferentiableOn ℂ (fun w ↦ F w k) U_C := fun w hw ↦
      (hF w hw k).differentiableAt.differentiableWithinAt
    have hFk_cd : ContDiffOn ℝ 3 (fun w ↦ F w k) U_C :=
      (hFk_hol.contDiffOn hU_C).restrict_scalars ℝ
    exact (contDiffOn_const.mul (Complex.reCLM.contDiff.comp_contDiffOn
      (hFk_cd.comp hz_cd.contDiffOn fun p hp ↦ by simp [U_C, hp.1, hp.2]))).congr fun _ _ ↦ rfl
  refine spacelikeWeierstrass_hasTwistOn_const hI hJ hX_cd hρ_cd hρ_pos hg_hol hf_hol ?_ ?_
    hρ_eq hhopf
  · intro p hp
    ext k
    exact (spacelikeWeierstrassMap_wirtinger_and_firstFundForm
      (hF _ (by simp [U_C, hp.1, hp.2])) rfl).1 k
  · intro p hp
    ext k
    exact (spacelikeWeierstrassMap_wirtinger_and_firstFundForm
      (hF _ (by simp [U_C, hp.1, hp.2])) rfl).2.1 k

end SpacelikeWeierstrass

end Papers.arxiv_2411_19499
