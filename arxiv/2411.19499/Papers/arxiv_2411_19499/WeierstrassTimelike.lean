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

public import PaperLib.Algebra.QuadraticAlgebra.SplitComplex
public import PaperLib.Geometry.PseudoRiemannian.ParametricHypersurface
public import Papers.arxiv_2411_19499.Basic
public import Papers.arxiv_2411_19499.WeierstrassSpacelike

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Timelike Paracomplex Weierstrass Representation and Stereographic Gauss Map (Section 4.2)

Formalization of the timelike paracomplex Weierstrass representation over `SplitComplex ℝ` in
Lorentz–Minkowski three-space $\mathbb{E}_1^3$, including the split-complex Lorentz cross product,
paracomplex exponential and integer powers, paraconformal first fundamental form and zero mean
curvature criterion, paracomplex differentiability (`HasParaDerivAt`), stereographic spacelike
Gauss map (`timelikeStereoNormal`), Hopf-differential second fundamental form and shape operator,
and the unified `HasTwistOn` criterion covering both causal parameterizations $(\delta, \varepsilon)
= (1, -1)$ and $(-1, 1)$. See `TimelikeExamples` for the Theorem 3.8 Björling match and the
explicit family $\mathcal{E}_t(n, m)$.

## Main declarations

- **Split-complex algebra & functions**: `lorentzCrossSplit`, `lorentzCrossSplit_C`, `splitExp`,
  `splitExp_zero`, `splitExp_add`, `norm_splitExp`, `isUnit_splitExp`, `toNullCoords_splitExp`,
  `splitZPow`, `splitZPow_zero`, `splitZPow_one`, `splitZPow_natCast`, `splitZPow_add`,
  `splitZPow_splitExp`, `norm_splitZPow`.
- **Timelike Weierstrass representation**: `timelikeWeierstrassPhi`, `timelikeWeierstrassPhi_null`,
  `timelikeWeierstrassPhi_add_omega`, `timelikeWeierstrassPhi_g_eq`,
  `timelikeWeierstrassPhi_norm_identity`, `timelikeWeierstrass_firstFundForm_and_minimal`.
- **Paracomplex derivatives, stereographic Gauss map, and twist**: `HasParaDerivAt`,
  `hasParaDerivAt_const`, `hasParaDerivAt_id`, `HasParaDerivAt.add`, `HasParaDerivAt.sub`,
  `HasParaDerivAt.mul`, `HasParaDerivAt.const_mul`, `hasParaDerivAt_splitExp`,
  `hasParaDerivAt_splitExp_smul`, `timelikeStereoNormal`,
  `timelikeWeierstrass_secondFundForm_and_shapeOp`, `timelikeWeierstrass_hasTwistOn_const`.

## Source correspondence

- `smyth-surfaces-finalversion.tex` (arXiv:2411.19499v1),
  Section 4.2 (lines 1037–1046).

## Formalization Notes

- Sign convention between `φ₂ - τ φ₃` at line 1041 and `+(τ/2)(1 + g²) ω` at line 1043
  (`timelikeWeierstrassPhi_add_omega`).
-/

public section

open Matrix PseudoEuclidean
open scoped Real ContDiff Topology QuadraticAlgebra

namespace Papers.arxiv_2411_19499

/-! ### 1. Split-Complex Lorentz Cross Product, Exponential, and Integer Powers -/

section SplitComplexHelpers

/-- Split-complex Lorentzian cross product on `Fin 3 → SplitComplex ℝ` for Björling extensions. -/
def lorentzCrossSplit (u v : Fin 3 → SplitComplex ℝ) : Fin 3 → SplitComplex ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, -(u 0 * v 1 - u 1 * v 0)]

/-- Definitional unfolding of `lorentzCrossSplit`. -/
theorem lorentzCrossSplit_def (u v : Fin 3 → SplitComplex ℝ) :
    lorentzCrossSplit u v =
      ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, -(u 0 * v 1 - u 1 * v 0)] := by rfl

@[simp, grind =] theorem lorentzCrossSplit_zero (u v : Fin 3 → SplitComplex ℝ) :
    lorentzCrossSplit u v 0 = u 1 * v 2 - u 2 * v 1 := by rfl

@[simp, grind =] theorem lorentzCrossSplit_one (u v : Fin 3 → SplitComplex ℝ) :
    lorentzCrossSplit u v 1 = u 2 * v 0 - u 0 * v 2 := by rfl

@[simp, grind =] theorem lorentzCrossSplit_two (u v : Fin 3 → SplitComplex ℝ) :
    lorentzCrossSplit u v 2 = -(u 0 * v 1 - u 1 * v 0) := by rfl

/-- Compatibility of `lorentzCrossSplit` with `lorentzCross` on real vectors via `C`. -/
theorem lorentzCrossSplit_C (u v : Fin 3 → ℝ) :
    lorentzCrossSplit (fun i ↦ (QuadraticAlgebra.C (u i) : SplitComplex ℝ))
        (fun i ↦ (QuadraticAlgebra.C (v i) : SplitComplex ℝ)) =
      fun i ↦ (QuadraticAlgebra.C (lorentzCross u v i) : SplitComplex ℝ) := by
  funext i
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  all_goals (ext <;> simp)

/-- Paracomplex exponential `exp(u + τ v) = e^u (cosh v + τ sinh v)` in `SplitComplex ℝ`. -/
noncomputable def splitExp (z : SplitComplex ℝ) : SplitComplex ℝ :=
  ⟨Real.exp z.re * Real.cosh z.im, Real.exp z.re * Real.sinh z.im⟩

/-- Definitional unfolding of `splitExp`. -/
theorem splitExp_def (z : SplitComplex ℝ) :
    splitExp z = ⟨Real.exp z.re * Real.cosh z.im, Real.exp z.re * Real.sinh z.im⟩ := by rfl

@[simp, grind =] theorem re_splitExp (z : SplitComplex ℝ) :
    (splitExp z).re = Real.exp z.re * Real.cosh z.im := by rfl

@[simp, grind =] theorem im_splitExp (z : SplitComplex ℝ) :
    (splitExp z).im = Real.exp z.re * Real.sinh z.im := by rfl

/-- Value of `splitExp` at `0`. -/
@[simp, grind =] theorem splitExp_zero : splitExp 0 = 1 := by
  ext <;> simp

/-- Multiplicative addition law `splitExp (z + w) = splitExp z * splitExp w`. -/
theorem splitExp_add (z w : SplitComplex ℝ) : splitExp (z + w) = splitExp z * splitExp w := by
  ext <;> [simp [Real.exp_add, Real.cosh_add]; simp [Real.exp_add, Real.sinh_add]] <;> ring

/-- Quadratic norm `norm (splitExp z) = exp (2 * z.re)`. -/
theorem norm_splitExp (z : SplitComplex ℝ) :
    QuadraticAlgebra.norm (splitExp z) = Real.exp (2 * z.re) := by
  rw [SplitComplex.norm_eq_re_sq_sub_im_sq, re_splitExp, im_splitExp]
  calc (Real.exp z.re * Real.cosh z.im) ^ 2 - (Real.exp z.re * Real.sinh z.im) ^ 2
      = Real.exp z.re ^ 2 * (Real.cosh z.im ^ 2 - Real.sinh z.im ^ 2) := by ring
    _ = Real.exp (2 * z.re) := by
        rw [Real.cosh_sq_sub_sinh_sq, mul_one, sq, ← Real.exp_add, two_mul]

/-- Every paracomplex exponential is a unit in `SplitComplex ℝ`. -/
theorem isUnit_splitExp (z : SplitComplex ℝ) : IsUnit (splitExp z) := by
  rw [SplitComplex.isUnit_iff_re_sq_sub_im_sq_isUnit, ← SplitComplex.norm_eq_re_sq_sub_im_sq,
    norm_splitExp]
  exact (Real.exp_pos _).ne'.isUnit

/-- Null coordinates of `splitExp z` equal `(exp(z.re - z.im), exp(z.re + z.im))`. -/
theorem toNullCoords_splitExp (z : SplitComplex ℝ) :
    SplitComplex.toNullCoordsFieldAlgEquiv (splitExp z) =
      (Real.exp (z.re - z.im), Real.exp (z.re + z.im)) := by
  ext <;> [simp [Real.exp_sub, Real.cosh_eq, Real.sinh_eq, Real.exp_neg];
    simp [Real.exp_add, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]] <;> field_simp <;> ring

private lemma real_exp_int_mul (x : ℝ) (k : ℤ) : Real.exp x ^ k = Real.exp ((k : ℝ) * x) := by
  rcases k with n | n
  · simp [Real.exp_nat_mul]
  · simp only [zpow_negSucc]
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring

/-- Totalized integer power `z^k` on `SplitComplex ℝ` defined coordinatewise in null coordinates. -/
noncomputable def splitZPow (z : SplitComplex ℝ) (k : ℤ) : SplitComplex ℝ :=
  SplitComplex.toNullCoordsFieldAlgEquiv.symm ((z.re - z.im) ^ k, (z.re + z.im) ^ k)

/-- Definitional unfolding of `splitZPow`. -/
theorem splitZPow_def (z : SplitComplex ℝ) (k : ℤ) :
    splitZPow z k =
      SplitComplex.toNullCoordsFieldAlgEquiv.symm ((z.re - z.im) ^ k, (z.re + z.im) ^ k) := by rfl

/-- Null coordinates of `splitZPow z k`. -/
theorem toNullCoords_splitZPow (z : SplitComplex ℝ) (k : ℤ) :
    SplitComplex.toNullCoordsFieldAlgEquiv (splitZPow z k) =
      ((z.re - z.im) ^ k, (z.re + z.im) ^ k) := by
  rw [splitZPow_def, AlgEquiv.apply_symm_apply]

@[simp, grind =] theorem splitZPow_zero (z : SplitComplex ℝ) : splitZPow z 0 = 1 := by
  apply SplitComplex.toNullCoordsFieldAlgEquiv.injective
  rw [toNullCoords_splitZPow, map_one]; simp

@[simp, grind =] theorem splitZPow_one (z : SplitComplex ℝ) : splitZPow z 1 = z := by
  apply SplitComplex.toNullCoordsFieldAlgEquiv.injective
  rw [toNullCoords_splitZPow]; simp [SplitComplex.toNullCoordsFieldAlgEquiv_apply]

/-- Compatibility of `splitZPow` with natural-number powers. -/
theorem splitZPow_natCast (z : SplitComplex ℝ) (n : ℕ) : splitZPow z (n : ℤ) = z ^ n := by
  apply SplitComplex.toNullCoordsFieldAlgEquiv.injective
  rw [toNullCoords_splitZPow, map_pow]; ext <;> simp

/-- Exponent addition law `splitZPow z (a + b) = splitZPow z a * splitZPow z b` for units `z`. -/
theorem splitZPow_add {z : SplitComplex ℝ} (hz : IsUnit z) (a b : ℤ) :
    splitZPow z (a + b) = splitZPow z a * splitZPow z b := by
  rw [SplitComplex.isUnit_iff_sub_and_add_isUnit] at hz
  apply SplitComplex.toNullCoordsFieldAlgEquiv.injective
  rw [map_mul, toNullCoords_splitZPow, toNullCoords_splitZPow, toNullCoords_splitZPow]
  simp only [Prod.mk_mul_mk]
  rw [zpow_add₀ hz.1.ne_zero, zpow_add₀ hz.2.ne_zero]

/-- Integer powers of `splitExp z` equal `splitExp (k • z)`. -/
theorem splitZPow_splitExp (z : SplitComplex ℝ) (k : ℤ) :
    splitZPow (splitExp z) k = splitExp ⟨(k : ℝ) * z.re, (k : ℝ) * z.im⟩ := by
  apply SplitComplex.toNullCoordsFieldAlgEquiv.injective
  rw [toNullCoords_splitZPow, toNullCoords_splitExp]
  have hsub : (splitExp z).re - (splitExp z).im = Real.exp (z.re - z.im) :=
    congrArg Prod.fst (toNullCoords_splitExp z)
  have hadd : (splitExp z).re + (splitExp z).im = Real.exp (z.re + z.im) :=
    congrArg Prod.snd (toNullCoords_splitExp z)
  rw [hsub, hadd, real_exp_int_mul, real_exp_int_mul]
  ext <;> simp [mul_sub, mul_add]

/-- Quadratic norm of `splitZPow z k` equals `norm z ^ k`. -/
theorem norm_splitZPow (z : SplitComplex ℝ) (k : ℤ) :
    QuadraticAlgebra.norm (splitZPow z k) = QuadraticAlgebra.norm z ^ k := by
  rw [SplitComplex.norm_eq_mul_toNullCoordsFieldAlgEquiv, toNullCoords_splitZPow,
    SplitComplex.norm_eq_sub_mul_add, mul_zpow]

private lemma split_half : (1 / 2 : SplitComplex ℝ) = ⟨1 / 2, 0⟩ := by
  apply QuadraticAlgebra.ext <;> simp [SplitComplex.norm_eq_re_sq_sub_im_sq]; norm_num

private lemma split_omega_half : (QuadraticAlgebra.omega / 2 : SplitComplex ℝ) = ⟨0, 1 / 2⟩ := by
  apply QuadraticAlgebra.ext <;> simp [SplitComplex.norm_eq_re_sq_sub_im_sq]; norm_num

end SplitComplexHelpers

/-! ### 2. Timelike Paracomplex Weierstrass Representation -/

section TimelikeWeierstrass

/-- Timelike paracomplex Weierstrass vector
`φ(z) = (g f, (1 - g²) f / 2, τ(1 + g²) f / 2)` over `SplitComplex ℝ`. -/
noncomputable def timelikeWeierstrassPhi (g f : SplitComplex ℝ → SplitComplex ℝ)
    (z : SplitComplex ℝ) : Fin 3 → SplitComplex ℝ :=
  ![g z * f z, (1 / 2 : SplitComplex ℝ) * (1 - g z ^ 2) * f z,
    (QuadraticAlgebra.omega / 2) * (1 + g z ^ 2) * f z]

/-- Definitional unfolding of `timelikeWeierstrassPhi`. -/
theorem timelikeWeierstrassPhi_def (g f : SplitComplex ℝ → SplitComplex ℝ)
    (z : SplitComplex ℝ) :
    timelikeWeierstrassPhi g f z =
      ![g z * f z, (1 / 2 : SplitComplex ℝ) * (1 - g z ^ 2) * f z,
        (QuadraticAlgebra.omega / 2) * (1 + g z ^ 2) * f z] := by rfl

@[simp, grind =] theorem timelikeWeierstrassPhi_zero (g f : SplitComplex ℝ → SplitComplex ℝ)
    (z : SplitComplex ℝ) : timelikeWeierstrassPhi g f z 0 = g z * f z := by rfl

@[simp, grind =] theorem timelikeWeierstrassPhi_one (g f : SplitComplex ℝ → SplitComplex ℝ)
    (z : SplitComplex ℝ) :
    timelikeWeierstrassPhi g f z 1 = (1 / 2 : SplitComplex ℝ) * (1 - g z ^ 2) * f z := by rfl

@[simp, grind =] theorem timelikeWeierstrassPhi_two (g f : SplitComplex ℝ → SplitComplex ℝ)
    (z : SplitComplex ℝ) :
    timelikeWeierstrassPhi g f z 2 =
      (QuadraticAlgebra.omega / 2) * (1 + g z ^ 2) * f z := by rfl

/-- Paracomplex nullity identity `φ₁² + φ₂² - φ₃² = 0` in `SplitComplex ℝ`. -/
theorem timelikeWeierstrassPhi_null (g f : SplitComplex ℝ → SplitComplex ℝ)
    (z : SplitComplex ℝ) :
    timelikeWeierstrassPhi g f z 0 ^ 2 + timelikeWeierstrassPhi g f z 1 ^ 2 -
      timelikeWeierstrassPhi g f z 2 ^ 2 = 0 := by
  simp only [timelikeWeierstrassPhi_zero, timelikeWeierstrassPhi_one, timelikeWeierstrassPhi_two,
    split_half, split_omega_half]
  ext <;> simp [sq] <;> ring

/-- Reconstruction `φ₂ + τ φ₃ = f` and `φ₂ - τ φ₃ = -g² f` for `timelikeWeierstrassPhi`. -/
theorem timelikeWeierstrassPhi_add_omega (g f : SplitComplex ℝ → SplitComplex ℝ)
    (z : SplitComplex ℝ) :
    timelikeWeierstrassPhi g f z 1 + QuadraticAlgebra.omega * timelikeWeierstrassPhi g f z 2 =
        f z ∧
      timelikeWeierstrassPhi g f z 1 - QuadraticAlgebra.omega * timelikeWeierstrassPhi g f z 2 =
        -(g z ^ 2 * f z) := by
  simp only [timelikeWeierstrassPhi_one, timelikeWeierstrassPhi_two, split_half, split_omega_half]
  constructor <;> ext <;> simp [sq] <;> ring

/-- Recovery `g(z) = φ₁ (φ₂ + τ φ₃)⁻¹` whenever `f z` is a unit in `SplitComplex ℝ`. -/
theorem timelikeWeierstrassPhi_g_eq (g f : SplitComplex ℝ → SplitComplex ℝ)
    {z : SplitComplex ℝ} (hf : IsUnit (f z)) :
    timelikeWeierstrassPhi g f z 0 *
        splitZPow (timelikeWeierstrassPhi g f z 1 +
          QuadraticAlgebra.omega * timelikeWeierstrassPhi g f z 2) (-1) = g z := by
  rw [(timelikeWeierstrassPhi_add_omega g f z).1, timelikeWeierstrassPhi_zero]
  rw [SplitComplex.isUnit_iff_sub_and_add_isUnit] at hf
  apply SplitComplex.toNullCoordsFieldAlgEquiv.injective
  rw [map_mul, toNullCoords_splitZPow]
  ext <;> simp [SplitComplex.toNullCoordsFieldAlgEquiv_apply]
  · field_simp [hf.1.ne_zero]; ring
  · field_simp [hf.2.ne_zero]; ring

/-- Exact paracomplex metric identity: `(φ.re)²_L = -(φ.im)²_L = (1/4) norm(f) (1 + norm(g))²` and
`⟨φ.re, φ.im⟩_L = 0`. -/
theorem timelikeWeierstrassPhi_norm_identity (g f : SplitComplex ℝ → SplitComplex ℝ)
    (z : SplitComplex ℝ) :
    let φ := timelikeWeierstrassPhi g f z
    ((φ 0).re ^ 2 + (φ 1).re ^ 2 - (φ 2).re ^ 2 =
        (1 / 4 : ℝ) * QuadraticAlgebra.norm (f z) * (1 + QuadraticAlgebra.norm (g z)) ^ 2) ∧
      ((φ 0).im ^ 2 + (φ 1).im ^ 2 - (φ 2).im ^ 2 =
        -(1 / 4 : ℝ) * QuadraticAlgebra.norm (f z) * (1 + QuadraticAlgebra.norm (g z)) ^ 2) ∧
      ((φ 0).re * (φ 0).im + (φ 1).re * (φ 1).im - (φ 2).re * (φ 2).im = 0) := by
  intro φ
  have hre_add_im := congrArg QuadraticAlgebra.re (timelikeWeierstrassPhi_null g f z)
  have hort_raw := congrArg QuadraticAlgebra.im (timelikeWeierstrassPhi_null g f z)
  simp only [sq, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.re_zero] at hre_add_im
  simp only [sq, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul,
    QuadraticAlgebra.im_zero] at hort_raw
  have hort : (φ 0).re * (φ 0).im + (φ 1).re * (φ 1).im - (φ 2).re * (φ 2).im = 0 := by linarith
  have hn0 : QuadraticAlgebra.norm (φ 0) =
      QuadraticAlgebra.norm (g z) * QuadraticAlgebra.norm (f z) := by simp [φ]
  have hn1 : QuadraticAlgebra.norm (φ 1) =
      (1 / 4 : ℝ) * QuadraticAlgebra.norm (1 - g z ^ 2) * QuadraticAlgebra.norm (f z) := by
    simp only [φ, timelikeWeierstrassPhi_one, split_half,
      SplitComplex.norm_eq_re_sq_sub_im_sq]; norm_num; ring
  have hn2 : QuadraticAlgebra.norm (φ 2) =
      -(1 / 4 : ℝ) * QuadraticAlgebra.norm (1 + g z ^ 2) * QuadraticAlgebra.norm (f z) := by
    simp only [φ, timelikeWeierstrassPhi_two, split_omega_half,
      SplitComplex.norm_eq_re_sq_sub_im_sq]; norm_num; ring
  have hsq : QuadraticAlgebra.norm (1 - g z ^ 2) + QuadraticAlgebra.norm (1 + g z ^ 2) =
      2 * (1 + QuadraticAlgebra.norm (g z) ^ 2) := by
    simp only [SplitComplex.norm_eq_re_sq_sub_im_sq, sq, QuadraticAlgebra.re_sub,
      QuadraticAlgebra.im_sub, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
      QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul, one_mul, zero_mul, add_zero]; ring
  have hnorm : QuadraticAlgebra.norm (φ 0) + QuadraticAlgebra.norm (φ 1) -
      QuadraticAlgebra.norm (φ 2) =
      (1 / 2 : ℝ) * QuadraticAlgebra.norm (f z) * (1 + QuadraticAlgebra.norm (g z)) ^ 2 := by
    rw [hn0, hn1, hn2]; linear_combination (1 / 4 : ℝ) * QuadraticAlgebra.norm (f z) * hsq
  rw [SplitComplex.norm_eq_re_sq_sub_im_sq (φ 0), SplitComplex.norm_eq_re_sq_sub_im_sq (φ 1),
    SplitComplex.norm_eq_re_sq_sub_im_sq (φ 2)] at hnorm
  ring_nf at hre_add_im hnorm ⊢
  exact ⟨by linarith, by linarith, hort⟩

private lemma firstFundForm_eq_of_timelike_re_im {X : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {φ : Fin 3 → SplitComplex ℝ} {p : Fin 2 → ℝ} {E : ℝ}
    (hu : ∀ k, coordPartial 0 X p k = (φ k).re)
    (hv : ∀ k, coordPartial 1 X p k = (φ k).im)
    (hre : (φ 0).re ^ 2 + (φ 1).re ^ 2 - (φ 2).re ^ 2 = E)
    (him : (φ 0).im ^ 2 + (φ 1).im ^ 2 - (φ 2).im ^ 2 = -E)
    (hort : (φ 0).re * (φ 0).im + (φ 1).re * (φ 1).im - (φ 2).re * (φ 2).im = 0) :
    firstFundForm minkowski3Sign X p = Matrix.diagonal ![E, -E] := by
  ext i j
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · simp only [firstFundForm_apply, ← lorentzInner_def, lorentzInner_apply, hu,
        Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
      linear_combination hre
    · simp only [firstFundForm_apply, ← lorentzInner_def, lorentzInner_apply, hu, hv,
        Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)]
      exact hort
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · simp only [firstFundForm_apply, ← lorentzInner_def, lorentzInner_apply, hu, hv,
        Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0)]
      linear_combination hort
    · simp only [firstFundForm_apply, ← lorentzInner_def, lorentzInner_apply, hv,
        Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
      linear_combination him

/-- Paraconformal timelike Weierstrass theorem on `PseudoEuclidean.ParametricHypersurface`:
computes the diagonal first fundamental form `diag(E, -E)` and establishes zero mean curvature on
`{p ∈ U | norm (f (z p)) ≠ 0 ∧ norm (g (z p)) ≠ -1}`. -/
theorem timelikeWeierstrass_firstFundForm_and_minimal
    {X : (Fin 2 → ℝ) → Fin 3 → ℝ} {φ ψ : (Fin 2 → ℝ) → Fin 3 → SplitComplex ℝ}
    {g f : SplitComplex ℝ → SplitComplex ℝ} {z : (Fin 2 → ℝ) → SplitComplex ℝ}
    {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    (hXu : ∀ p ∈ U, ∀ k, HasDerivAt (fun t ↦ X (Function.update p 0 t) k) ((φ p k).re) (p 0))
    (hXv : ∀ p ∈ U, ∀ k, HasDerivAt (fun t ↦ X (Function.update p 1 t) k) ((φ p k).im) (p 1))
    (hφu : ∀ p ∈ U, ∀ k, HasDerivAt (fun t ↦ (φ (Function.update p 0 t) k).re) ((ψ p k).re) (p 0))
    (hφv : ∀ p ∈ U, ∀ k, HasDerivAt (fun t ↦ (φ (Function.update p 1 t) k).im)
        ((QuadraticAlgebra.omega * ψ p k).im) (p 1))
    (hφ : ∀ p ∈ U, φ p = timelikeWeierstrassPhi g f (z p)) :
    (∀ p ∈ U, firstFundForm minkowski3Sign X p =
      Matrix.diagonal ![(1 / 4 : ℝ) * QuadraticAlgebra.norm (f (z p)) *
          (1 + QuadraticAlgebra.norm (g (z p))) ^ 2,
        -(1 / 4 : ℝ) * QuadraticAlgebra.norm (f (z p)) *
          (1 + QuadraticAlgebra.norm (g (z p))) ^ 2]) ∧
      IsMinimalHypersurfaceOn minkowski3Sign X (weierstrassUnitNormal X)
        {p ∈ U | QuadraticAlgebra.norm (f (z p)) ≠ 0 ∧ QuadraticAlgebra.norm (g (z p)) ≠ -1} := by
  have hg : ∀ p ∈ U, firstFundForm minkowski3Sign X p =
      Matrix.diagonal ![(1 / 4 : ℝ) * QuadraticAlgebra.norm (f (z p)) *
          (1 + QuadraticAlgebra.norm (g (z p))) ^ 2,
        -(1 / 4 : ℝ) * QuadraticAlgebra.norm (f (z p)) *
          (1 + QuadraticAlgebra.norm (g (z p))) ^ 2] := fun p hp ↦ by
    have hu : ∀ k, coordPartial 0 X p k = (φ p k).re := fun k ↦
      congrFun (hasDerivAt_pi.mpr (hXu p hp)).coordPartial_eq k
    have hv : ∀ k, coordPartial 1 X p k = (φ p k).im := fun k ↦
      congrFun (hasDerivAt_pi.mpr (hXv p hp)).coordPartial_eq k
    obtain ⟨hre, him, hort⟩ := timelikeWeierstrassPhi_norm_identity g f (z p)
    rw [← hφ p hp] at hre him hort
    have hdiag := firstFundForm_eq_of_timelike_re_im hu hv hre (by linear_combination him) hort
    simpa [neg_mul] using hdiag
  refine ⟨hg, fun p ⟨hpU, hf0, hg1⟩ ↦ ?_⟩
  set E : ℝ := (1 / 4 : ℝ) * QuadraticAlgebra.norm (f (z p)) *
    (1 + QuadraticAlgebra.norm (g (z p))) ^ 2
  have hE : E ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hf0) (pow_ne_zero 2 fun h0 ↦ hg1 (by linarith))
  have hgdiag : firstFundForm minkowski3Sign X p = Matrix.diagonal ![E, (-1 : ℝ) * E] := by
    rw [hg p hpU]; ext i j; fin_cases i <;> fin_cases j <;> simp [E]
  have huu : HasDerivAt (fun t ↦ coordPartial 0 X (Function.update p 0 t))
      (fun k ↦ (ψ p k).re) (p 0) := by
    refine hasDerivAt_pi.mpr fun k ↦ (hφu p hpU k).congr_of_eventuallyEq ?_
    have hcont : Continuous (fun t : ℝ ↦ Function.update p 0 t) :=
      continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_id; exact continuous_const]
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (show U ∈ nhds _ by
      simpa [Function.update_eq_self] using hU.mem_nhds hpU)] with t ht
    simpa [Function.update_idem] using
      congrFun (hasDerivAt_pi.mpr (hXu (Function.update p 0 t) ht)).coordPartial_eq k
  have hvv : HasDerivAt (fun t ↦ coordPartial 1 X (Function.update p 1 t))
      (fun k ↦ (ψ p k).re) (p 1) := by
    refine hasDerivAt_pi.mpr fun k ↦ ?_
    have hev : (fun t : ℝ ↦ coordPartial 1 X (Function.update p 1 t) k) =ᶠ[nhds (p 1)]
        fun t ↦ (φ (Function.update p 1 t) k).im := by
      have hcont : Continuous (fun t : ℝ ↦ Function.update p 1 t) :=
        continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const; exact continuous_id]
      filter_upwards [hcont.continuousAt.preimage_mem_nhds (show U ∈ nhds _ by
        simpa [Function.update_eq_self] using hU.mem_nhds hpU)] with t ht
      simpa [Function.update_idem] using
        congrFun (hasDerivAt_pi.mpr (hXv (Function.update p 1 t) ht)).coordPartial_eq k
    exact (hφv p hpU k).congr_of_eventuallyEq hev |>.congr_deriv (by simp)
  have hharm : secondPartial 0 0 X p + (-1 : ℝ) • secondPartial 1 1 X p = 0 := by
    rw [huu.secondPartial_eq, hvv.secondPartial_eq]; ext k; simp
  obtain ⟨hnd, hN⟩ := weierstrassUnitNormal_isUnitNormalAt_of_conformal hE (by norm_num) hgdiag
  exact ⟨hnd, hN,
    weierstrassUnitNormal_meanCurv_eq_zero_of_conformal_harmonic hE (by norm_num) hgdiag hharm⟩

/-! ### 3. Paracomplex Derivatives, Stereographic Gauss Map, Hopf Differential, and Twist -/

/-- Paracomplex differentiability (para-Cauchy–Riemann derivatives) of `h` at `w` with paracomplex
derivative `h'`: `∂_u h = h'` and `∂_v h = τ * h'`. -/
def HasParaDerivAt (h : SplitComplex ℝ → SplitComplex ℝ) (h' w : SplitComplex ℝ) : Prop :=
  HasDerivAt (fun t ↦ (h ⟨t, w.im⟩).re) h'.re w.re ∧
    HasDerivAt (fun t ↦ (h ⟨t, w.im⟩).im) h'.im w.re ∧
    HasDerivAt (fun t ↦ (h ⟨w.re, t⟩).re) h'.im w.im ∧
    HasDerivAt (fun t ↦ (h ⟨w.re, t⟩).im) h'.re w.im

/-- Definitional unfolding of `HasParaDerivAt`. -/
theorem hasParaDerivAt_def (h : SplitComplex ℝ → SplitComplex ℝ) (h' w : SplitComplex ℝ) :
    HasParaDerivAt h h' w =
      (HasDerivAt (fun t ↦ (h ⟨t, w.im⟩).re) h'.re w.re ∧
        HasDerivAt (fun t ↦ (h ⟨t, w.im⟩).im) h'.im w.re ∧
        HasDerivAt (fun t ↦ (h ⟨w.re, t⟩).re) h'.im w.im ∧
        HasDerivAt (fun t ↦ (h ⟨w.re, t⟩).im) h'.re w.im) := by rfl

@[simp, grind =] theorem hasParaDerivAt_iff {h : SplitComplex ℝ → SplitComplex ℝ}
    {h' w : SplitComplex ℝ} :
    HasParaDerivAt h h' w ↔
      HasDerivAt (fun t ↦ (h ⟨t, w.im⟩).re) h'.re w.re ∧
        HasDerivAt (fun t ↦ (h ⟨t, w.im⟩).im) h'.im w.re ∧
        HasDerivAt (fun t ↦ (h ⟨w.re, t⟩).re) h'.im w.im ∧
        HasDerivAt (fun t ↦ (h ⟨w.re, t⟩).im) h'.re w.im := by rfl

/-- Constant functions have paracomplex derivative `0`. -/
theorem hasParaDerivAt_const (c w : SplitComplex ℝ) :
    HasParaDerivAt (fun _ ↦ c) 0 w :=
  ⟨hasDerivAt_const w.re c.re, hasDerivAt_const w.re c.im,
    hasDerivAt_const w.im c.re, hasDerivAt_const w.im c.im⟩

/-- The identity map on `SplitComplex ℝ` has paracomplex derivative `1`. -/
theorem hasParaDerivAt_id (w : SplitComplex ℝ) :
    HasParaDerivAt (fun ζ ↦ ζ) 1 w :=
  ⟨hasDerivAt_id w.re, hasDerivAt_const w.re w.im,
    hasDerivAt_const w.im w.re, hasDerivAt_id w.im⟩

/-- Sum rule for `HasParaDerivAt`. -/
theorem HasParaDerivAt.add {h₁ h₂ : SplitComplex ℝ → SplitComplex ℝ} {h₁' h₂' w : SplitComplex ℝ}
    (hh₁ : HasParaDerivAt h₁ h₁' w) (hh₂ : HasParaDerivAt h₂ h₂' w) :
    HasParaDerivAt (fun ζ ↦ h₁ ζ + h₂ ζ) (h₁' + h₂') w :=
  ⟨hh₁.1.add hh₂.1, hh₁.2.1.add hh₂.2.1, hh₁.2.2.1.add hh₂.2.2.1, hh₁.2.2.2.add hh₂.2.2.2⟩

/-- Difference rule for `HasParaDerivAt`. -/
theorem HasParaDerivAt.sub {h₁ h₂ : SplitComplex ℝ → SplitComplex ℝ} {h₁' h₂' w : SplitComplex ℝ}
    (hh₁ : HasParaDerivAt h₁ h₁' w) (hh₂ : HasParaDerivAt h₂ h₂' w) :
    HasParaDerivAt (fun ζ ↦ h₁ ζ - h₂ ζ) (h₁' - h₂') w :=
  ⟨hh₁.1.sub hh₂.1, hh₁.2.1.sub hh₂.2.1, hh₁.2.2.1.sub hh₂.2.2.1, hh₁.2.2.2.sub hh₂.2.2.2⟩

/-- Product rule for `HasParaDerivAt`. -/
theorem HasParaDerivAt.mul {h₁ h₂ : SplitComplex ℝ → SplitComplex ℝ} {h₁' h₂' w : SplitComplex ℝ}
    (hh₁ : HasParaDerivAt h₁ h₁' w) (hh₂ : HasParaDerivAt h₂ h₂' w) :
    HasParaDerivAt (fun ζ ↦ h₁ ζ * h₂ ζ) (h₁' * h₂ w + h₁ w * h₂') w := by
  have hw : (⟨w.re, w.im⟩ : SplitComplex ℝ) = w := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [QuadraticAlgebra.re_mul, hw] using
      ((hh₁.1.fun_mul hh₂.1).fun_add (hh₁.2.1.fun_mul hh₂.2.1)).congr_deriv (by simp; ring)
  · simpa [QuadraticAlgebra.im_mul, hw] using
      ((hh₁.1.fun_mul hh₂.2.1).fun_add (hh₁.2.1.fun_mul hh₂.1)).congr_deriv (by simp; ring)
  · simpa [QuadraticAlgebra.re_mul, hw] using
      ((hh₁.2.2.1.fun_mul hh₂.2.2.1).fun_add (hh₁.2.2.2.fun_mul hh₂.2.2.2)).congr_deriv (by
        simp; ring)
  · simpa [QuadraticAlgebra.im_mul, hw] using
      ((hh₁.2.2.1.fun_mul hh₂.2.2.2).fun_add (hh₁.2.2.2.fun_mul hh₂.2.2.1)).congr_deriv (by
        simp; ring)

/-- Left constant-multiplication rule for `HasParaDerivAt`. -/
theorem HasParaDerivAt.const_mul {h : SplitComplex ℝ → SplitComplex ℝ} {h' w : SplitComplex ℝ}
    (hh : HasParaDerivAt h h' w) (c : SplitComplex ℝ) :
    HasParaDerivAt (fun ζ ↦ c * h ζ) (c * h') w := by
  simpa using (hasParaDerivAt_const c w).mul hh

/-- Paracomplex exponential `splitExp` has paracomplex derivative `splitExp w` at `w`. -/
theorem hasParaDerivAt_splitExp (w : SplitComplex ℝ) :
    HasParaDerivAt splitExp (splitExp w) w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [re_splitExp] using (Real.hasDerivAt_exp w.re).mul_const (Real.cosh w.im)
  · simpa [im_splitExp] using (Real.hasDerivAt_exp w.re).mul_const (Real.sinh w.im)
  · simpa [re_splitExp, im_splitExp] using (Real.hasDerivAt_cosh w.im).const_mul (Real.exp w.re)
  · simpa [re_splitExp, im_splitExp] using (Real.hasDerivAt_sinh w.im).const_mul (Real.exp w.re)

/-- Scaled paracomplex exponential `w ↦ splitExp (c • w)` has paracomplex derivative
`C c * splitExp (c • w)`. -/
theorem hasParaDerivAt_splitExp_smul (c : ℝ) (w : SplitComplex ℝ) :
    HasParaDerivAt (fun ζ ↦ splitExp (c • ζ))
      (QuadraticAlgebra.C c * splitExp (c • w)) w := by
  have he : HasDerivAt (fun t : ℝ ↦ Real.exp (c * t)) (c * Real.exp (c * w.re)) w.re :=
    ((Real.hasDerivAt_exp (c * w.re)).scomp w.re
      ((hasDerivAt_id w.re).const_mul c)).congr_deriv (by ring)
  have hch : HasDerivAt (fun t : ℝ ↦ Real.cosh (c * t)) (c * Real.sinh (c * w.im)) w.im :=
    ((Real.hasDerivAt_cosh (c * w.im)).scomp w.im
      ((hasDerivAt_id w.im).const_mul c)).congr_deriv (by ring)
  have hsh : HasDerivAt (fun t : ℝ ↦ Real.sinh (c * t)) (c * Real.cosh (c * w.im)) w.im :=
    ((Real.hasDerivAt_sinh (c * w.im)).scomp w.im
      ((hasDerivAt_id w.im).const_mul c)).congr_deriv (by ring)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (he.mul_const (Real.cosh (c * w.im))).congr_deriv (by simp; ring)
  · exact (he.mul_const (Real.sinh (c * w.im))).congr_deriv (by simp; ring)
  · exact (hch.const_mul (Real.exp (c * w.re))).congr_deriv (by simp; ring)
  · exact (hsh.const_mul (Real.exp (c * w.re))).congr_deriv (by simp; ring)

/-- Stereographic spacelike unit Gauss map
`(1 + norm(g(u + τ v)))⁻¹ (1 - norm(g), -2 Re g, 2 Im g)` associated with a paracomplex Gauss map
`g : SplitComplex ℝ → SplitComplex ℝ` at `w = ⟨p 0, p 1⟩`. -/
noncomputable def timelikeStereoNormal (g : SplitComplex ℝ → SplitComplex ℝ)
    (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  let w : SplitComplex ℝ := ⟨p 0, p 1⟩
  (1 + QuadraticAlgebra.norm (g w))⁻¹ •
    ![1 - QuadraticAlgebra.norm (g w), -2 * (g w).re, 2 * (g w).im]

/-- Definitional unfolding of `timelikeStereoNormal`. -/
theorem timelikeStereoNormal_def (g : SplitComplex ℝ → SplitComplex ℝ) (p : Fin 2 → ℝ) :
    timelikeStereoNormal g p =
      let w : SplitComplex ℝ := ⟨p 0, p 1⟩
      (1 + QuadraticAlgebra.norm (g w))⁻¹ •
        ![1 - QuadraticAlgebra.norm (g w), -2 * (g w).re, 2 * (g w).im] := by rfl

@[simp, grind =] theorem timelikeStereoNormal_zero (g : SplitComplex ℝ → SplitComplex ℝ)
    (p : Fin 2 → ℝ) :
    timelikeStereoNormal g p 0 =
      (1 + QuadraticAlgebra.norm (g ⟨p 0, p 1⟩))⁻¹ *
        (1 - QuadraticAlgebra.norm (g ⟨p 0, p 1⟩)) := by rfl

@[simp, grind =] theorem timelikeStereoNormal_one (g : SplitComplex ℝ → SplitComplex ℝ)
    (p : Fin 2 → ℝ) :
    timelikeStereoNormal g p 1 =
      (1 + QuadraticAlgebra.norm (g ⟨p 0, p 1⟩))⁻¹ * (-2 * (g ⟨p 0, p 1⟩).re) := by rfl

@[simp, grind =] theorem timelikeStereoNormal_two (g : SplitComplex ℝ → SplitComplex ℝ)
    (p : Fin 2 → ℝ) :
    timelikeStereoNormal g p 2 =
      (1 + QuadraticAlgebra.norm (g ⟨p 0, p 1⟩))⁻¹ * (2 * (g ⟨p 0, p 1⟩).im) := by rfl

private lemma timelikeWeierstrassPhi_cross_raw (g f : SplitComplex ℝ) :
    let φ := timelikeWeierstrassPhi (fun _ ↦ g) (fun _ ↦ f) 0
    lorentzCross (fun k ↦ (φ k).re) (fun k ↦ (φ k).im) =
      ((1 / 4 : ℝ) * QuadraticAlgebra.norm f * (1 + QuadraticAlgebra.norm g)) •
        ![1 - QuadraticAlgebra.norm g, -2 * g.re, 2 * g.im] := by
  intro φ
  ext k
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  · simp only [φ, lorentzCross_apply_zero, timelikeWeierstrassPhi_one, timelikeWeierstrassPhi_two,
      split_half, split_omega_half, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      SplitComplex.norm_eq_re_sq_sub_im_sq, sq, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_add,
      QuadraticAlgebra.im_add, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    ring
  · simp only [φ, lorentzCross_apply_one, timelikeWeierstrassPhi_zero, timelikeWeierstrassPhi_two,
      split_omega_half, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero,
      SplitComplex.norm_eq_re_sq_sub_im_sq, sq, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_one,
      QuadraticAlgebra.im_one]
    ring
  · simp only [φ, lorentzCross_apply_two, timelikeWeierstrassPhi_zero, timelikeWeierstrassPhi_one,
      split_half, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, SplitComplex.norm_eq_re_sq_sub_im_sq, sq, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
      QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    ring

private lemma hasParaDerivAt_timelikeWeierstrassPhi {g f : SplitComplex ℝ → SplitComplex ℝ}
    {g' f' w : SplitComplex ℝ} (hg : HasParaDerivAt g g' w) (hf : HasParaDerivAt f f' w) :
    let dφ : Fin 3 → SplitComplex ℝ :=
      ![g' * f w + g w * f',
        -(g w * g') * f w + (1 / 2 : SplitComplex ℝ) * (1 - g w ^ 2) * f',
        QuadraticAlgebra.omega * (g w * g') * f w +
          (QuadraticAlgebra.omega / 2) * (1 + g w ^ 2) * f']
    ∀ k, HasParaDerivAt (fun ζ ↦ timelikeWeierstrassPhi g f ζ k) (dφ k) w := by
  intro dφ k
  have hg2 : HasParaDerivAt (fun ζ ↦ g ζ ^ 2) ((2 : SplitComplex ℝ) * g w * g') w := by
    have hmul := hg.mul hg
    have hEq : g' * g w + g w * g' = (2 : SplitComplex ℝ) * g w * g' := by ring
    simpa only [sq, hEq] using hmul
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  · simpa only [timelikeWeierstrassPhi_zero, dφ, Matrix.cons_val_zero] using hg.mul hf
  · have hsub := (((hasParaDerivAt_const (1 : SplitComplex ℝ) w).sub hg2).const_mul
      (1 / 2 : SplitComplex ℝ)).mul hf
    have hEq : (1 / 2 : SplitComplex ℝ) * (0 - 2 * g w * g') * f w +
        (1 / 2 : SplitComplex ℝ) * (1 - g w ^ 2) * f' = dφ 1 := by
      simp only [dφ, Matrix.cons_val_one, Matrix.cons_val_zero, split_half]
      ext <;> simp <;> ring
    simpa only [timelikeWeierstrassPhi_one, hEq] using hsub
  · have hadd := (((hasParaDerivAt_const (1 : SplitComplex ℝ) w).add hg2).const_mul
      (QuadraticAlgebra.omega / 2)).mul hf
    have hEq : (QuadraticAlgebra.omega / 2) * (0 + 2 * g w * g') * f w +
        (QuadraticAlgebra.omega / 2) * (1 + g w ^ 2) * f' = dφ 2 := by
      simp only [dφ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, split_omega_half]
      ext <;> simp <;> ring
    simpa only [timelikeWeierstrassPhi_two, hEq] using hadd

private lemma timelikeWeierstrass_hopf_raw (g f g' f' : SplitComplex ℝ) :
    (g' * f + g * f') * QuadraticAlgebra.C (1 - QuadraticAlgebra.norm g) +
      (-(g * g') * f + (1 / 2 : SplitComplex ℝ) * (1 - g ^ 2) * f') *
        QuadraticAlgebra.C (-2 * g.re) -
      (QuadraticAlgebra.omega * (g * g') * f + (QuadraticAlgebra.omega / 2) * (1 + g ^ 2) * f') *
        QuadraticAlgebra.C (2 * g.im) =
      QuadraticAlgebra.C (1 + QuadraticAlgebra.norm g) * (f * g') := by
  simp only [split_half, split_omega_half, SplitComplex.norm_eq_re_sq_sub_im_sq, sq]
  ext <;> simp <;> ring

/-- Stereographic spacelike Gauss map, paracomplex Hopf-differential second fundamental form, and
shape operator for any timelike Weierstrass surface `X` satisfying `∂_u X = Re φ` and
`∂_v X = Im φ` near `p`. Covers both causal cases `norm(f) > 0` (`δ = 1, ε = -1`) and
`norm(f) < 0` (`δ = -1, ε = 1`). -/
theorem timelikeWeierstrass_secondFundForm_and_shapeOp
    {X : (Fin 2 → ℝ) → Fin 3 → ℝ} {g f : SplitComplex ℝ → SplitComplex ℝ}
    {g' f' : SplitComplex ℝ} {p : Fin 2 → ℝ}
    (hX0 : coordPartial 0 X =ᶠ[nhds p]
      fun q k ↦ (timelikeWeierstrassPhi g f ⟨q 0, q 1⟩ k).re)
    (hX1 : coordPartial 1 X =ᶠ[nhds p]
      fun q k ↦ (timelikeWeierstrassPhi g f ⟨q 0, q 1⟩ k).im)
    (hg : HasParaDerivAt g g' ⟨p 0, p 1⟩)
    (hf : HasParaDerivAt f f' ⟨p 0, p 1⟩)
    (hf0 : QuadraticAlgebra.norm (f ⟨p 0, p 1⟩) ≠ 0)
    (hg1 : QuadraticAlgebra.norm (g ⟨p 0, p 1⟩) ≠ -1) :
    let w : SplitComplex ℝ := ⟨p 0, p 1⟩
    let E : ℝ := (1 / 4 : ℝ) * QuadraticAlgebra.norm (f w) * (1 + QuadraticAlgebra.norm (g w)) ^ 2
    firstFundForm minkowski3Sign X p = E • Matrix.diagonal ![1, -1] ∧
      lorentzCross (coordPartial 0 X p) (coordPartial 1 X p) = E • timelikeStereoNormal g p ∧
      (IsUnitNormalAt minkowski3Sign X (timelikeStereoNormal g) p ∧
        lorentzInner (timelikeStereoNormal g p) (timelikeStereoNormal g p) = 1) ∧
      secondFundForm minkowski3Sign X (timelikeStereoNormal g) p =
        Matrix.of ![![(f w * g').re, (f w * g').im], ![(f w * g').im, (f w * g').re]] ∧
      (shapeOp minkowski3Sign X (timelikeStereoNormal g) p =
          E⁻¹ • Matrix.of ![![(f w * g').re, (f w * g').im],
            ![-(f w * g').im, -(f w * g').re]] ∧
        meanCurv minkowski3Sign X (timelikeStereoNormal g) p = 0) := by
  intro w E
  have hu : ∀ k, coordPartial 0 X p k = (timelikeWeierstrassPhi g f w k).re := fun k ↦
    congrFun hX0.self_of_nhds k
  have hv : ∀ k, coordPartial 1 X p k = (timelikeWeierstrassPhi g f w k).im := fun k ↦
    congrFun hX1.self_of_nhds k
  have hd : 1 + QuadraticAlgebra.norm (g w) ≠ 0 := fun h0 ↦ hg1 (by linarith)
  have hE : E ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hf0) (pow_ne_zero 2 hd)
  obtain ⟨hre, him, hort⟩ := timelikeWeierstrassPhi_norm_identity g f w
  have hff : firstFundForm minkowski3Sign X p = E • Matrix.diagonal ![1, -1] := by
    have hdiag := firstFundForm_eq_of_timelike_re_im hu hv hre (by linear_combination him) hort
    rw [hdiag]
    ext i j
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · simp [E]
      · simp
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · simp
      · simp [E]
  have hcross : lorentzCross (coordPartial 0 X p) (coordPartial 1 X p) =
      E • timelikeStereoNormal g p := by
    have hu' : coordPartial 0 X p =
        fun k ↦ (timelikeWeierstrassPhi (fun _ ↦ g w) (fun _ ↦ f w) 0 k).re := by
      ext k; exact hu k
    have hv' : coordPartial 1 X p =
        fun k ↦ (timelikeWeierstrassPhi (fun _ ↦ g w) (fun _ ↦ f w) 0 k).im := by
      ext k; exact hv k
    rw [hu', hv', timelikeWeierstrassPhi_cross_raw, timelikeStereoNormal_def]
    dsimp only [w, E]
    rw [smul_smul]
    congr 1
    field_simp [hd]
  have hNN : lorentzInner (timelikeStereoNormal g p) (timelikeStereoNormal g p) = 1 := by
    simp only [lorentzInner_apply, timelikeStereoNormal_zero, timelikeStereoNormal_one,
      timelikeStereoNormal_two]
    have hns : (1 - QuadraticAlgebra.norm (g ⟨p 0, p 1⟩)) ^ 2 +
        (-2 * (g ⟨p 0, p 1⟩).re) ^ 2 - (2 * (g ⟨p 0, p 1⟩).im) ^ 2 =
        (1 + QuadraticAlgebra.norm (g ⟨p 0, p 1⟩)) ^ 2 := by
      rw [SplitComplex.norm_eq_re_sq_sub_im_sq (g ⟨p 0, p 1⟩)]; ring
    have hd' : 1 + QuadraticAlgebra.norm (g ⟨p 0, p 1⟩) ≠ 0 := hd
    have hinv :
        (1 + QuadraticAlgebra.norm (g ⟨p 0, p 1⟩))⁻¹ * (1 - QuadraticAlgebra.norm (g ⟨p 0, p 1⟩)) *
            ((1 + QuadraticAlgebra.norm (g ⟨p 0, p 1⟩))⁻¹ *
              (1 - QuadraticAlgebra.norm (g ⟨p 0, p 1⟩))) +
          (1 + QuadraticAlgebra.norm (g ⟨p 0, p 1⟩))⁻¹ * (-2 * (g ⟨p 0, p 1⟩).re) *
            ((1 + QuadraticAlgebra.norm (g ⟨p 0, p 1⟩))⁻¹ * (-2 * (g ⟨p 0, p 1⟩).re)) -
          (1 + QuadraticAlgebra.norm (g ⟨p 0, p 1⟩))⁻¹ * (2 * (g ⟨p 0, p 1⟩).im) *
            ((1 + QuadraticAlgebra.norm (g ⟨p 0, p 1⟩))⁻¹ * (2 * (g ⟨p 0, p 1⟩).im)) =
        ((1 + QuadraticAlgebra.norm (g ⟨p 0, p 1⟩)) ^ 2)⁻¹ *
          ((1 - QuadraticAlgebra.norm (g ⟨p 0, p 1⟩)) ^ 2 +
            (-2 * (g ⟨p 0, p 1⟩).re) ^ 2 - (2 * (g ⟨p 0, p 1⟩).im) ^ 2) := by
      rw [← inv_pow]; ring
    rw [hinv, hns, inv_mul_cancel₀ (pow_ne_zero 2 hd')]
  have hNp_cross : timelikeStereoNormal g p =
      E⁻¹ • lorentzCross (coordPartial 0 X p) (coordPartial 1 X p) := by
    rw [hcross, smul_smul, inv_mul_cancel₀ hE, one_smul]
  have hunit : IsUnitNormalAt minkowski3Sign X (timelikeStereoNormal g) p := by
    rw [isUnitNormalAt_iff, ← lorentzInner_def, hNN]
    refine ⟨by norm_num, fun i ↦ ?_⟩
    rw [← lorentzInner_def, hNp_cross, lorentzInner_smul_right, lorentzInner_comm]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rw [lorentzInner_lorentzCross_left, mul_zero]
    · rw [lorentzInner_lorentzCross_right, mul_zero]
  set dφ : Fin 3 → SplitComplex ℝ :=
    ![g' * f w + g w * f',
      -(g w * g') * f w + (1 / 2 : SplitComplex ℝ) * (1 - g w ^ 2) * f',
      QuadraticAlgebra.omega * (g w * g') * f w +
        (QuadraticAlgebra.omega / 2) * (1 + g w ^ 2) * f']
  have hdφ : ∀ k, HasParaDerivAt (fun ζ ↦ timelikeWeierstrassPhi g f ζ k) (dφ k) w :=
    hasParaDerivAt_timelikeWeierstrassPhi hg hf
  have hcu0 : Filter.Tendsto (fun t : ℝ ↦ Function.update p 0 t) (nhds (p 0)) (nhds p) := by
    have hc : Continuous (fun t : ℝ ↦ Function.update p 0 t) :=
      continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_id; exact continuous_const]
    simpa [Function.update_eq_self] using hc.tendsto (p 0)
  have hcu1 : Filter.Tendsto (fun t : ℝ ↦ Function.update p 1 t) (nhds (p 1)) (nhds p) := by
    have hc : Continuous (fun t : ℝ ↦ Function.update p 1 t) :=
      continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const; exact continuous_id]
    simpa [Function.update_eq_self] using hc.tendsto (p 1)
  have hs00 : secondPartial 0 0 X p = fun k ↦ (dφ k).re := by
    refine (hasDerivAt_pi.mpr fun k ↦ ?_).secondPartial_eq
    have hev : (fun t : ℝ ↦ coordPartial 0 X (Function.update p 0 t) k) =ᶠ[nhds (p 0)]
        fun t ↦ (timelikeWeierstrassPhi g f ⟨t, p 1⟩ k).re := by
      filter_upwards [hX0.comp_tendsto hcu0] with t ht
      simpa [update_zero_eq_uvVec] using congrFun ht k
    exact (hdφ k).1.congr_of_eventuallyEq hev
  have hs01 : secondPartial 0 1 X p = fun k ↦ (dφ k).im := by
    refine (hasDerivAt_pi.mpr fun k ↦ ?_).secondPartial_eq
    have hev : (fun t : ℝ ↦ coordPartial 1 X (Function.update p 0 t) k) =ᶠ[nhds (p 0)]
        fun t ↦ (timelikeWeierstrassPhi g f ⟨t, p 1⟩ k).im := by
      filter_upwards [hX1.comp_tendsto hcu0] with t ht
      simpa [update_zero_eq_uvVec] using congrFun ht k
    exact (hdφ k).2.1.congr_of_eventuallyEq hev
  have hs10 : secondPartial 1 0 X p = fun k ↦ (dφ k).im := by
    refine (hasDerivAt_pi.mpr fun k ↦ ?_).secondPartial_eq
    have hev : (fun t : ℝ ↦ coordPartial 0 X (Function.update p 1 t) k) =ᶠ[nhds (p 1)]
        fun t ↦ (timelikeWeierstrassPhi g f ⟨p 0, t⟩ k).re := by
      filter_upwards [hX0.comp_tendsto hcu1] with t ht
      simpa [update_one_eq_uvVec] using congrFun ht k
    exact (hdφ k).2.2.1.congr_of_eventuallyEq hev
  have hs11 : secondPartial 1 1 X p = fun k ↦ (dφ k).re := by
    refine (hasDerivAt_pi.mpr fun k ↦ ?_).secondPartial_eq
    have hev : (fun t : ℝ ↦ coordPartial 1 X (Function.update p 1 t) k) =ᶠ[nhds (p 1)]
        fun t ↦ (timelikeWeierstrassPhi g f ⟨p 0, t⟩ k).im := by
      filter_upwards [hX1.comp_tendsto hcu1] with t ht
      simpa [update_one_eq_uvVec] using congrFun ht k
    exact (hdφ k).2.2.2.congr_of_eventuallyEq hev
  have hdφ_inner :
      dφ 0 * QuadraticAlgebra.C (timelikeStereoNormal g p 0) +
        dφ 1 * QuadraticAlgebra.C (timelikeStereoNormal g p 1) -
        dφ 2 * QuadraticAlgebra.C (timelikeStereoNormal g p 2) = f w * g' := by
    have hraw : dφ 0 * QuadraticAlgebra.C (1 - QuadraticAlgebra.norm (g w)) +
        dφ 1 * QuadraticAlgebra.C (-2 * (g w).re) -
        dφ 2 * QuadraticAlgebra.C (2 * (g w).im) =
        QuadraticAlgebra.C (1 + QuadraticAlgebra.norm (g w)) * (f w * g') :=
      timelikeWeierstrass_hopf_raw (g w) (f w) g' f'
    have hC_mul (a b : ℝ) :
        (QuadraticAlgebra.C (a * b) : SplitComplex ℝ) =
          QuadraticAlgebra.C a * QuadraticAlgebra.C b := by
      ext <;> simp
    have hC_one : (QuadraticAlgebra.C (1 : ℝ) : SplitComplex ℝ) = 1 := by ext <;> simp
    simp only [timelikeStereoNormal_zero, timelikeStereoNormal_one, timelikeStereoNormal_two]
    change dφ 0 * QuadraticAlgebra.C ((1 + QuadraticAlgebra.norm (g w))⁻¹ *
        (1 - QuadraticAlgebra.norm (g w))) +
      dφ 1 * QuadraticAlgebra.C ((1 + QuadraticAlgebra.norm (g w))⁻¹ * (-2 * (g w).re)) -
      dφ 2 * QuadraticAlgebra.C ((1 + QuadraticAlgebra.norm (g w))⁻¹ * (2 * (g w).im)) = f w * g'
    rw [hC_mul (1 + QuadraticAlgebra.norm (g w))⁻¹,
      hC_mul (1 + QuadraticAlgebra.norm (g w))⁻¹,
      hC_mul (1 + QuadraticAlgebra.norm (g w))⁻¹]
    have hfac :
        dφ 0 * (QuadraticAlgebra.C (1 + QuadraticAlgebra.norm (g w))⁻¹ *
            QuadraticAlgebra.C (1 - QuadraticAlgebra.norm (g w))) +
          dφ 1 * (QuadraticAlgebra.C (1 + QuadraticAlgebra.norm (g w))⁻¹ *
            QuadraticAlgebra.C (-2 * (g w).re)) -
          dφ 2 * (QuadraticAlgebra.C (1 + QuadraticAlgebra.norm (g w))⁻¹ *
            QuadraticAlgebra.C (2 * (g w).im)) =
        QuadraticAlgebra.C (1 + QuadraticAlgebra.norm (g w))⁻¹ *
          (dφ 0 * QuadraticAlgebra.C (1 - QuadraticAlgebra.norm (g w)) +
            dφ 1 * QuadraticAlgebra.C (-2 * (g w).re) -
            dφ 2 * QuadraticAlgebra.C (2 * (g w).im)) := by ring
    rw [hfac, hraw, ← mul_assoc, ← hC_mul, inv_mul_cancel₀ hd, hC_one, one_mul]
  have hre_in : lorentzInner (fun k ↦ (dφ k).re) (timelikeStereoNormal g p) = (f w * g').re := by
    have h := congrArg QuadraticAlgebra.re hdφ_inner
    simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.re_C, QuadraticAlgebra.im_C, mul_zero, add_zero] at h
    rw [lorentzInner_apply, QuadraticAlgebra.re_mul]; linarith
  have him_in : lorentzInner (fun k ↦ (dφ k).im) (timelikeStereoNormal g p) = (f w * g').im := by
    have h := congrArg QuadraticAlgebra.im hdφ_inner
    simp only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_C, QuadraticAlgebra.im_C, mul_zero, zero_add] at h
    rw [lorentzInner_apply, QuadraticAlgebra.im_mul]; linarith
  have hsff : secondFundForm minkowski3Sign X (timelikeStereoNormal g) p =
      Matrix.of ![![(f w * g').re, (f w * g').im], ![(f w * g').im, (f w * g').re]] := by
    ext i j
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · rw [secondFundForm_apply, ← lorentzInner_def, hs00, hre_in]; rfl
      · rw [secondFundForm_apply, ← lorentzInner_def, hs01, him_in]; rfl
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · rw [secondFundForm_apply, ← lorentzInner_def, hs10, him_in]; rfl
      · rw [secondFundForm_apply, ← lorentzInner_def, hs11, hre_in]; rfl
  have hff_inv : (firstFundForm minkowski3Sign X p)⁻¹ = E⁻¹ • Matrix.diagonal ![1, -1] := by
    rw [hff]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hE, one_smul,
      Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hshape : shapeOp minkowski3Sign X (timelikeStereoNormal g) p =
      E⁻¹ • Matrix.of ![![(f w * g').re, (f w * g').im], ![-(f w * g').im, -(f w * g').re]] := by
    rw [shapeOp_def, hff_inv, hsff, Matrix.smul_mul]
    congr 1
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · simp
      · simp
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · simp
      · simp
  have hmc : meanCurv minkowski3Sign X (timelikeStereoNormal g) p = 0 := by
    rw [meanCurv_eq_zero_iff (by norm_num) hunit, hshape, Matrix.trace_fin_two]
    simp; ring
  exact ⟨hff, hcross, ⟨hunit, hNN⟩, hsff, ⟨hshape, hmc⟩⟩

/-- Unified `HasTwistOn` and zero-mean-curvature theorem for any `C³` timelike Weierstrass surface
on `rectDomain I_u J_v` of causal type `(δ, -δ)` (`δ² = 1`) whose paracomplex Hopf differential
satisfies `f(u + τ v) g'(u + τ v) = c exp(2 a (u + τ v))`. Covers both `(1, -1)` and `(-1, 1)`. -/
theorem timelikeWeierstrass_hasTwistOn_const
    {X : (Fin 2 → ℝ) → Fin 3 → ℝ} {g f : SplitComplex ℝ → SplitComplex ℝ}
    {g' f' : (Fin 2 → ℝ) → SplitComplex ℝ} {I_u J_v : Set ℝ} {ρ : ℝ → ℝ} {δ a c : ℝ}
    (hI : IsOpenInterval I_u) (hJ : IsOpenInterval J_v) (hδ : δ ^ 2 = 1)
    (hX : ContDiffOn ℝ 3 X (rectDomain I_u J_v))
    (hρ_cd : ContDiffOn ℝ 2 ρ I_u) (hρ_pos : ∀ u ∈ I_u, 0 < ρ u)
    (hg_re_cd : ContDiffOn ℝ 2 (fun p : Fin 2 → ℝ ↦ (g ⟨p 0, p 1⟩).re) (rectDomain I_u J_v))
    (hg_im_cd : ContDiffOn ℝ 2 (fun p : Fin 2 → ℝ ↦ (g ⟨p 0, p 1⟩).im) (rectDomain I_u J_v))
    (hg_pd : ∀ p ∈ rectDomain I_u J_v, HasParaDerivAt g (g' p) ⟨p 0, p 1⟩)
    (hf_pd : ∀ p ∈ rectDomain I_u J_v, HasParaDerivAt f (f' p) ⟨p 0, p 1⟩)
    (hX0 : ∀ p ∈ rectDomain I_u J_v, coordPartial 0 X p =
      fun k ↦ (timelikeWeierstrassPhi g f ⟨p 0, p 1⟩ k).re)
    (hX1 : ∀ p ∈ rectDomain I_u J_v, coordPartial 1 X p =
      fun k ↦ (timelikeWeierstrassPhi g f ⟨p 0, p 1⟩ k).im)
    (hE_eq : ∀ u ∈ I_u, ∀ v ∈ J_v,
      (1 / 4 : ℝ) * QuadraticAlgebra.norm (f ⟨u, v⟩) *
        (1 + QuadraticAlgebra.norm (g ⟨u, v⟩)) ^ 2 = δ * ρ u ^ 2)
    (hhopf : ∀ u ∈ I_u, ∀ v ∈ J_v,
      f ⟨u, v⟩ * g' (uvVec u v) =
        QuadraticAlgebra.C c * splitExp ⟨2 * a * u, 2 * a * v⟩) :
    HasTwistOn X (timelikeStereoNormal g) I_u J_v ρ δ (-δ) (fun v ↦ a * v)
      (fun u ↦ δ * c * Real.exp (2 * a * u) / ρ u ^ 2)
      (fun u ↦ -(δ * c * Real.exp (2 * a * u) / ρ u ^ 2)) ∧
      ∀ p ∈ rectDomain I_u J_v, meanCurv minkowski3Sign X (timelikeStereoNormal g) p = 0 := by
  have hU_rect : IsOpen (rectDomain I_u J_v) := isOpen_rectDomain hI.isOpen hJ.isOpen
  have hδne : δ ≠ 0 := fun h0 ↦ by rw [h0] at hδ; norm_num at hδ
  have hfg_ne : ∀ p ∈ rectDomain I_u J_v,
      QuadraticAlgebra.norm (f ⟨p 0, p 1⟩) ≠ 0 ∧ QuadraticAlgebra.norm (g ⟨p 0, p 1⟩) ≠ -1 := by
    intro p hp
    have hEne : (1 / 4 : ℝ) * QuadraticAlgebra.norm (f ⟨p 0, p 1⟩) *
        (1 + QuadraticAlgebra.norm (g ⟨p 0, p 1⟩)) ^ 2 ≠ 0 := by
      rw [hE_eq (p 0) hp.1 (p 1) hp.2]
      exact mul_ne_zero hδne (pow_ne_zero 2 (hρ_pos (p 0) hp.1).ne')
    refine ⟨fun hf0 ↦ hEne (by simp [hf0]), fun hg1 ↦ hEne (by simp [hg1])⟩
  have hpoint : ∀ p ∈ rectDomain I_u J_v,
      let w : SplitComplex ℝ := ⟨p 0, p 1⟩
      firstFundForm minkowski3Sign X p = (ρ (p 0)) ^ 2 • Matrix.diagonal ![δ, -δ] ∧
        IsUnitNormalAt minkowski3Sign X (timelikeStereoNormal g) p ∧
        shapeOp minkowski3Sign X (timelikeStereoNormal g) p =
          (δ * (ρ (p 0)) ^ 2)⁻¹ • Matrix.of ![![(f w * g' p).re, (f w * g' p).im],
            ![-(f w * g' p).im, -(f w * g' p).re]] ∧
        meanCurv minkowski3Sign X (timelikeStereoNormal g) p = 0 := fun p hp ↦ by
    intro w
    have hev0 := Filter.eventually_of_mem (hU_rect.mem_nhds hp) hX0
    have hev1 := Filter.eventually_of_mem (hU_rect.mem_nhds hp) hX1
    obtain ⟨hf0, hg1⟩ := hfg_ne p hp
    obtain ⟨hff, _, ⟨hunit, _⟩, _, ⟨hshape, hmc⟩⟩ :=
      timelikeWeierstrass_secondFundForm_and_shapeOp hev0 hev1 (hg_pd p hp) (hf_pd p hp) hf0 hg1
    have hEw : (1 / 4 : ℝ) * QuadraticAlgebra.norm (f w) *
        (1 + QuadraticAlgebra.norm (g w)) ^ 2 = δ * (ρ (p 0)) ^ 2 := hE_eq (p 0) hp.1 (p 1) hp.2
    rw [hEw] at hff hshape
    have hff' : firstFundForm minkowski3Sign X p = (ρ (p 0)) ^ 2 • Matrix.diagonal ![δ, -δ] := by
      rw [hff]; ext i j
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
        · simp [mul_comm]
        · simp
      · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
        · simp
        · simp; ring
    exact ⟨hff', hunit, hshape, hmc⟩
  have hrot : IsIntrinsicRotationalOn X I_u J_v ρ δ (-δ) := by
    refine ⟨hI, hJ, hX, hρ_cd, hρ_pos, hδ, by simpa [neg_sq] using hδ, ?_,
      fun p hp ↦ (hpoint p hp).1⟩
    rintro ⟨rfl, h2⟩; norm_num at h2
  have hN_cd : ContDiffOn ℝ 2 (timelikeStereoNormal g) (rectDomain I_u J_v) := by
    have hnorm_cd : ContDiffOn ℝ 2
        (fun p : Fin 2 → ℝ ↦ QuadraticAlgebra.norm (g ⟨p 0, p 1⟩)) (rectDomain I_u J_v) :=
      ((hg_re_cd.pow 2).sub (hg_im_cd.pow 2)).congr fun p _ ↦
        SplitComplex.norm_eq_re_sq_sub_im_sq _
    have hinv_cd : ContDiffOn ℝ 2
        (fun p : Fin 2 → ℝ ↦ (1 + QuadraticAlgebra.norm (g ⟨p 0, p 1⟩))⁻¹) (rectDomain I_u J_v) :=
      (contDiffOn_const.add hnorm_cd).inv fun p hp h0 ↦ (hfg_ne p hp).2 (by linarith)
    refine contDiffOn_pi.mpr fun k ↦ ?_
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · exact (hinv_cd.mul (contDiffOn_const.sub hnorm_cd)).congr fun _ _ ↦ rfl
    · exact (hinv_cd.mul (contDiffOn_const.mul hg_re_cd)).congr fun _ _ ↦ rfl
    · exact (hinv_cd.mul (contDiffOn_const.mul hg_im_cd)).congr fun _ _ ↦ rfl
  refine ⟨⟨hrot, fun p hp ↦ (hpoint p hp).2.1, hN_cd, contDiff_const.mul contDiff_id,
    fun p hp ↦ ?_⟩, fun p hp ↦ (hpoint p hp).2.2.2⟩
  have hneg : ¬(δ * -δ = 1) := by
    rw [mul_neg, ← sq, hδ]; norm_num
  simp only [hneg, ↓reduceIte, hypRotMatrix_conj_diag]
  have hhopf_p : f ⟨p 0, p 1⟩ * g' p =
      QuadraticAlgebra.C c * splitExp ⟨2 * a * p 0, 2 * a * p 1⟩ := by
    simpa [uvVec_eq] using hhopf (p 0) hp.1 (p 1) hp.2
  rw [(hpoint p hp).2.2.1, hhopf_p]
  have hre_val : (QuadraticAlgebra.C c * splitExp ⟨2 * a * p 0, 2 * a * p 1⟩).re =
      c * (Real.exp (2 * a * p 0) * Real.cosh (2 * a * p 1)) := by simp
  have him_val : (QuadraticAlgebra.C c * splitExp ⟨2 * a * p 0, 2 * a * p 1⟩).im =
      c * (Real.exp (2 * a * p 0) * Real.sinh (2 * a * p 1)) := by simp
  rw [hre_val, him_val]
  have hδinv : δ⁻¹ = δ := inv_eq_of_mul_eq_one_left (by rw [← sq, hδ])
  have hcosh2 : Real.cosh (2 * a * p 1) =
      Real.cosh (a * p 1) ^ 2 + Real.sinh (a * p 1) ^ 2 := by
    simpa [mul_assoc] using Real.cosh_two_mul (a * p 1)
  have h2ap : 2 * (a * p 1) = 2 * a * p 1 := by ring
  ext i j
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul,
        _root_.mul_inv_rev, hδinv, hcosh2, div_eq_mul_inv]; ring
    · simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul, _root_.mul_inv_rev, hδinv, h2ap, div_eq_mul_inv]; ring
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul, _root_.mul_inv_rev, hδinv, h2ap, div_eq_mul_inv]; ring
    · simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul, _root_.mul_inv_rev, hδinv, hcosh2, div_eq_mul_inv]; ring

end TimelikeWeierstrass

end Papers.arxiv_2411_19499
