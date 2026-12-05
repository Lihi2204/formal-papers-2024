module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Mateljević, N. Mutavdžić, B. Purtić,
   "Green function for $T_\alpha$-Laplacian in higher dimensions", arXiv:2410.01271,
   https://arxiv.org/abs/2410.01271. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Conformal
public import TauCeti.Geometry.Euclidean.Inversion
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Möbius Involutions, Conformality, and Volume Change of Variables

This module formalizes the Ahlfors bracket, Euclidean Möbius involutions $\varphi_a$ on
$\mathbb{B}^n \subset \mathbb{R}^n$, their conformality, operator norm, Jacobian determinant, and
ball change-of-variables formulas from `arXiv:2410.01271v1` (`main.tex`, lines 724–778), proved
unconditionally under standard Lean axioms. Boundary surface-measure transformation and weighted
Laplacian covariance are proved in `Papers.«arxiv-2410.01271».MobiusCovariance`.

## Main declarations

* `Papers.«arxiv-2410.01271».mobiusBracketSq`, `Papers.«arxiv-2410.01271».mobiusBracket`:
  the Ahlfors bracket $[x, y] = \sqrt{1 + \|x\|^2 \|y\|^2 - 2 \langle x, y \rangle_{\mathbb{R}}}$,
  its norm-difference identity $[x, y]^2 = \|x - y\|^2 + (1 - \|x\|^2)(1 - \|y\|^2)$, positivity,
  unit-sphere reduction $[x, \zeta] = \|x - \zeta\|$, and inversion identity
  $[x, a] = \|a\|\|x-a^*\|$.
* `Papers.«arxiv-2410.01271».mobiusMap`: the involutive Möbius transformation
  $\varphi_a(x) = \frac{\|x - a\|^2 a - (1 - \|a\|^2)(x - a)}{[x, a]^2}$ satisfying
  $\varphi_a(0) = a$, $\varphi_a(a) = 0$, $\varphi_a(\varphi_a(x)) = x$,
  $1 - \|\varphi_a(x)\|^2 = \frac{(1 - \|a\|^2)(1 - \|x\|^2)}{[a, x]^2}$,
  $\|\varphi_a(x) - \varphi_a(y)\| = \frac{(1 - \|a\|^2)\|x - y\|}{[a, x][a, y]}$,
  $[a, \varphi_a(x)] = \frac{1 - \|a\|^2}{[a, x]}$, and factorization through sphere inversion.
* `Papers.«arxiv-2410.01271».isConformalMap_fderiv_mobiusMap`,
  `Papers.«arxiv-2410.01271».opNorm_fderiv_mobiusMap`,
  `Papers.«arxiv-2410.01271».det_fderiv_mobiusMap`,
  `Papers.«arxiv-2410.01271».abs_det_fderiv_mobiusMap`: conformality, operator norm, and Jacobian.
* `Papers.«arxiv-2410.01271».setIntegral_ball_comp_mobiusMap`: ball change of variables.

## Source correspondence

* `main.tex` lines 724–729: `mobiusBracketSq`, `mobiusBracket`,
  `mobiusBracket_eq_norm_mul_norm_sub_inversion_right`,
  `mobiusBracket_eq_norm_mul_norm_inversion_sub_left`, `mobiusMap`.
* `main.tex` lines 734–778: `mobiusMap_zero_right`,
  `mobiusMap_self`, `mobiusMap_involutive`, `one_sub_norm_sq_mobiusMap`, `norm_sub_mobiusMap`,
  `mobiusBracket_mobiusMap`, `isConformalMap_fderiv_mobiusMap`, `opNorm_fderiv_mobiusMap`.

## Formalization notes

None.
-/

public section

noncomputable section

open EuclideanGeometry Filter Function InnerProductSpace MeasureTheory Metric Module Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2410_01271

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### 1. Ahlfors Bracket `[x, y]` and Quadratic Identities -/

/-- Squared Ahlfors bracket
$[x, y]^2 = 1 + \|x\|^2 \|y\|^2 - 2 \langle x, y \rangle_{\mathbb{R}}$. -/
def mobiusBracketSq {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 + ‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ

/-- Definitional unfolding of `mobiusBracketSq`. -/
theorem mobiusBracketSq_def {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    mobiusBracketSq x y = 1 + ‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ := by rfl

/-- Ahlfors bracket $[x, y] = \sqrt{1 + \|x\|^2 \|y\|^2 - 2 \langle x, y \rangle_{\mathbb{R}}}$. -/
def mobiusBracket {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (mobiusBracketSq x y)

/-- Definitional unfolding of `mobiusBracket`. -/
theorem mobiusBracket_def {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    mobiusBracket x y = Real.sqrt (mobiusBracketSq x y) := by rfl

/-- Symmetry of the squared Ahlfors bracket: $[x, y]^2 = [y, x]^2$. -/
theorem mobiusBracketSq_comm {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    mobiusBracketSq x y = mobiusBracketSq y x := by
  rw [mobiusBracketSq_def, mobiusBracketSq_def, real_inner_comm]; ring

/-- Symmetry of the Ahlfors bracket: $[x, y] = [y, x]$. -/
theorem mobiusBracket_comm {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    mobiusBracket x y = mobiusBracket y x := by
  rw [mobiusBracket_def, mobiusBracket_def, mobiusBracketSq_comm]

/-- Left evaluation at the origin: $[0, y]^2 = 1$. -/
@[simp, grind =] theorem mobiusBracketSq_zero_left {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    mobiusBracketSq 0 y = 1 := by simp [mobiusBracketSq_def]

/-- Right evaluation at the origin: $[x, 0]^2 = 1$. -/
@[simp, grind =] theorem mobiusBracketSq_zero_right {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    mobiusBracketSq x 0 = 1 := by simp [mobiusBracketSq_def]

/-- Left evaluation at the origin: $[0, y] = 1$. -/
@[simp, grind =] theorem mobiusBracket_zero_left {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    mobiusBracket 0 y = 1 := by simp [mobiusBracket_def]

/-- Right evaluation at the origin: $[x, 0] = 1$. -/
@[simp, grind =] theorem mobiusBracket_zero_right {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    mobiusBracket x 0 = 1 := by simp [mobiusBracket_def]

/-- Diagonal value of the squared Ahlfors bracket: $[x, x]^2 = (1 - \|x\|^2)^2$. -/
@[simp, grind =] theorem mobiusBracketSq_self {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    mobiusBracketSq x x = (1 - ‖x‖ ^ 2) ^ 2 := by
  rw [mobiusBracketSq_def, real_inner_self_eq_norm_sq]; ring

/-- Diagonal value of the Ahlfors bracket: $[x, x] = |1 - \|x\|^2|$. -/
theorem mobiusBracket_self {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    mobiusBracket x x = |1 - ‖x‖ ^ 2| := by
  rw [mobiusBracket_def, mobiusBracketSq_self, Real.sqrt_sq_eq_abs]

/-- On the closed unit ball $\|x\| \le 1$, $[x, x] = 1 - \|x\|^2$. -/
theorem mobiusBracket_self_of_norm_le_one {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ 1) :
    mobiusBracket x x = 1 - ‖x‖ ^ 2 := by
  rw [mobiusBracket_self, abs_of_nonneg (by nlinarith [norm_nonneg x])]

/-- Linear isometries preserve `mobiusBracketSq`. -/
theorem mobiusBracketSq_linearIsometry {n m : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (x y : EuclideanSpace ℝ (Fin n)) :
    mobiusBracketSq (L x) (L y) = mobiusBracketSq x y := by
  simp [mobiusBracketSq_def, L.norm_map, L.inner_map_map]

/-- Linear isometries preserve `mobiusBracket`. -/
theorem mobiusBracket_linearIsometry {n m : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (x y : EuclideanSpace ℝ (Fin n)) :
    mobiusBracket (L x) (L y) = mobiusBracket x y := by
  rw [mobiusBracket_def, mobiusBracket_def, mobiusBracketSq_linearIsometry]

/-- Simultaneous negation invariance: $[-x, -y]^2 = [x, y]^2$. -/
@[simp, grind =] theorem mobiusBracketSq_neg_neg {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    mobiusBracketSq (-x) (-y) = mobiusBracketSq x y := by simp [mobiusBracketSq_def]

/-- Simultaneous negation invariance: $[-x, -y] = [x, y]$. -/
@[simp, grind =] theorem mobiusBracket_neg_neg {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    mobiusBracket (-x) (-y) = mobiusBracket x y := by simp [mobiusBracket_def]

/-- Norm-difference decomposition $[x, y]^2 = \|x - y\|^2 + (1 - \|x\|^2)(1 - \|y\|^2)$. -/
theorem mobiusBracketSq_eq_norm_sub_sq_add {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    mobiusBracketSq x y = ‖x - y‖ ^ 2 + (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) := by
  rw [mobiusBracketSq_def, norm_sub_sq_real]; ring

/-- Cauchy–Schwarz lower bound $(1 - \|x\| \|y\|)^2 \le [x, y]^2$. -/
theorem one_sub_norm_mul_sq_le_mobiusBracketSq {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    (1 - ‖x‖ * ‖y‖) ^ 2 ≤ mobiusBracketSq x y := by
  have hcs : ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  rw [mobiusBracketSq_def]; nlinarith

/-- Unconditional nonnegativity of $[x, y]^2$ across all $x, y \in \mathbb{R}^n$. -/
theorem mobiusBracketSq_nonneg {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ mobiusBracketSq x y :=
  (sq_nonneg _).trans (one_sub_norm_mul_sq_le_mobiusBracketSq x y)

/-- Unconditional nonnegativity of $[x, y]$ across all $x, y \in \mathbb{R}^n$. -/
theorem mobiusBracket_nonneg {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ mobiusBracket x y := Real.sqrt_nonneg _

/-- Squaring `mobiusBracket` recovers `mobiusBracketSq` unconditionally. -/
@[simp, grind =] theorem sq_mobiusBracket {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    mobiusBracket x y ^ 2 = mobiusBracketSq x y :=
  Real.sq_sqrt (mobiusBracketSq_nonneg x y)

/-- Whenever $\|x\| \|y\| \neq 1$, $[x, y]^2 > 0$. -/
theorem mobiusBracketSq_pos_of_norm_mul_ne_one {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (h : ‖x‖ * ‖y‖ ≠ 1) : 0 < mobiusBracketSq x y :=
  (sq_pos_of_ne_zero (sub_ne_zero.mpr h.symm)).trans_le (one_sub_norm_mul_sq_le_mobiusBracketSq x y)

/-- Strict positivity of $[x, y]^2$ when $\|x\| < 1$ and $\|y\| \le 1$. -/
theorem mobiusBracketSq_pos_of_lt_of_le {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ < 1) (hy : ‖y‖ ≤ 1) : 0 < mobiusBracketSq x y :=
  mobiusBracketSq_pos_of_norm_mul_ne_one (by nlinarith [norm_nonneg x, norm_nonneg y])

/-- Strict positivity of $[x, y]^2$ when $\|x\| \le 1$ and $\|y\| < 1$. -/
theorem mobiusBracketSq_pos_of_le_of_lt {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ < 1) : 0 < mobiusBracketSq x y :=
  mobiusBracketSq_pos_of_norm_mul_ne_one (by nlinarith [norm_nonneg x, norm_nonneg y])

/-- Strict positivity of $[x, y]$ when $\|x\| < 1$ and $\|y\| \le 1$. -/
theorem mobiusBracket_pos_of_lt_of_le {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ < 1) (hy : ‖y‖ ≤ 1) : 0 < mobiusBracket x y :=
  Real.sqrt_pos.mpr (mobiusBracketSq_pos_of_lt_of_le hx hy)

/-- Strict positivity of $[x, y]$ when $\|x\| \le 1$ and $\|y\| < 1$. -/
theorem mobiusBracket_pos_of_le_of_lt {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ < 1) : 0 < mobiusBracket x y :=
  Real.sqrt_pos.mpr (mobiusBracketSq_pos_of_le_of_lt hx hy)

/-- When $\|\zeta\| = 1$, $[x, \zeta]^2 = \|x - \zeta\|^2$. -/
theorem mobiusBracketSq_of_norm_right_eq_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {ζ : EuclideanSpace ℝ (Fin n)} (hζ : ‖ζ‖ = 1) :
    mobiusBracketSq x ζ = ‖x - ζ‖ ^ 2 := by
  rw [mobiusBracketSq_eq_norm_sub_sq_add, hζ]; ring

/-- When $\|\zeta\| = 1$, $[\zeta, x]^2 = \|\zeta - x\|^2$. -/
theorem mobiusBracketSq_of_norm_left_eq_one {n : ℕ} {ζ : EuclideanSpace ℝ (Fin n)}
    (hζ : ‖ζ‖ = 1) (x : EuclideanSpace ℝ (Fin n)) :
    mobiusBracketSq ζ x = ‖ζ - x‖ ^ 2 := by
  rw [mobiusBracketSq_eq_norm_sub_sq_add, hζ]; ring

/-- When $\|\zeta\| = 1$, $[x, \zeta] = \|x - \zeta\|$. -/
theorem mobiusBracket_of_norm_right_eq_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {ζ : EuclideanSpace ℝ (Fin n)} (hζ : ‖ζ‖ = 1) :
    mobiusBracket x ζ = ‖x - ζ‖ := by
  rw [mobiusBracket_def, mobiusBracketSq_of_norm_right_eq_one x hζ, Real.sqrt_sq (norm_nonneg _)]

/-- When $\zeta \in \mathbb{S}^{n - 1}$, $[x, \zeta] = \|x - \zeta\|$. -/
theorem mobiusBracket_eq_norm_sub_of_mem_sphere {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {ζ : EuclideanSpace ℝ (Fin n)} (hζ : ζ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    mobiusBracket x ζ = ‖x - ζ‖ :=
  mobiusBracket_of_norm_right_eq_one x (mem_sphere_zero_iff_norm.mp hζ)

/-- Unit-sphere inversion identity $[x, a]^2 = \|a\|^2 \|x - a^*\|^2$ for $a \neq 0$. -/
theorem mobiusBracketSq_eq_norm_sq_mul_norm_sub_inversion {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) :
    mobiusBracketSq x a = ‖a‖ ^ 2 * ‖x - inversion (0 : EuclideanSpace ℝ (Fin n)) 1 a‖ ^ 2 := by
  have ha2 : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  have hinv : inversion (0 : Euc n) 1 a = (‖a‖ ^ 2)⁻¹ • a := by
    simp [inversion, dist_zero_right, inv_pow]
  rw [hinv, norm_sub_sq_real, real_inner_smul_right, norm_smul, norm_inv, norm_pow,
    norm_norm, mobiusBracketSq_def]
  field_simp [ha2]; ring

/-- Unit-sphere inversion identity $[x, a] = \|a\| \|x - a^*\|$ for $a \neq 0$. -/
theorem mobiusBracket_eq_norm_mul_norm_sub_inversion_right {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) :
    mobiusBracket x a = ‖a‖ * ‖x - inversion (0 : EuclideanSpace ℝ (Fin n)) 1 a‖ := by
  rw [mobiusBracket_def, mobiusBracketSq_eq_norm_sq_mul_norm_sub_inversion x ha,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- Symmetric unit-sphere inversion identity $[x, a] = \|x\| \|x^* - a\|$ for $x \neq 0$. -/
theorem mobiusBracket_eq_norm_mul_norm_inversion_sub_left {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (a : EuclideanSpace ℝ (Fin n)) :
    mobiusBracket x a = ‖x‖ * ‖inversion (0 : EuclideanSpace ℝ (Fin n)) 1 x - a‖ := by
  rw [mobiusBracket_comm, mobiusBracket_eq_norm_mul_norm_sub_inversion_right a hx, norm_sub_rev]

/-- For fixed $a$, $y \mapsto [a, y]^2$ is $C^k$ for all $k \in \mathbb{N}_\infty^\omega$. -/
theorem contDiff_mobiusBracketSq {n : ℕ} {k : ℕ∞ω} (a : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ k (mobiusBracketSq a) := by
  unfold mobiusBracketSq
  exact (contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).sub
    (contDiff_const.mul (innerSL ℝ a).contDiff)

/-- Away from the zero locus $[a, y]^2 = 0$, $y \mapsto [a, y]$ is $C^k$. -/
theorem contDiffAt_mobiusBracket {n : ℕ} {k : ℕ∞ω} {a y : EuclideanSpace ℝ (Fin n)}
    (h : mobiusBracketSq a y ≠ 0) : ContDiffAt ℝ k (mobiusBracket a) y := by
  rw [show mobiusBracket a = fun z ↦ (mobiusBracketSq a z) ^ ((1 : ℝ) / 2) from
    funext fun _ ↦ Real.sqrt_eq_rpow _]
  exact (contDiff_mobiusBracketSq a).contDiffAt.rpow_const_of_ne h

/-! ### 2. Ahlfors Möbius Involution `mobiusMap` and Metric Identities -/

/-- Ahlfors Möbius involution
$\varphi_a(x) = \frac{\|x - a\|^2 a - (1 - \|a\|^2)(x - a)}{[x, a]^2}$. -/
def mobiusMap {n : ℕ} (a x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (mobiusBracketSq x a)⁻¹ • (‖x - a‖ ^ 2 • a - (1 - ‖a‖ ^ 2) • (x - a))

/-- Definitional unfolding of `mobiusMap`. -/
theorem mobiusMap_def {n : ℕ} (a x : EuclideanSpace ℝ (Fin n)) :
    mobiusMap a x = (mobiusBracketSq x a)⁻¹ • (‖x - a‖ ^ 2 • a - (1 - ‖a‖ ^ 2) • (x - a)) := by rfl

/-- Expanded two-vector combination for `mobiusMap`. -/
theorem mobiusMap_eq_smul_sub {n : ℕ} (a x : EuclideanSpace ℝ (Fin n)) :
    mobiusMap a x =
      (mobiusBracketSq a x)⁻¹ • ((1 + ‖x‖ ^ 2 - 2 * ⟪a, x⟫_ℝ) • a - (1 - ‖a‖ ^ 2) • x) := by
  rw [mobiusMap_def, mobiusBracketSq_comm, norm_sub_sq_real, real_inner_comm]; module

/-- $\varphi_a(0) = a$. -/
@[simp, grind =] theorem mobiusMap_zero_right {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    mobiusMap a 0 = a := by rw [mobiusMap_eq_smul_sub]; simp

/-- $\varphi_a(a) = 0$. -/
@[simp, grind =] theorem mobiusMap_self {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    mobiusMap a a = 0 := by simp [mobiusMap_def]

/-- $\varphi_0(x) = -x$. -/
@[simp, grind =] theorem mobiusMap_zero_left {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    mobiusMap 0 x = -x := by rw [mobiusMap_eq_smul_sub]; simp

/-- Linear isometric equivariance of `mobiusMap`: $L(\varphi_a(x)) = \varphi_{L(a)}(L(x))$. -/
theorem mobiusMap_linearIsometry {n m : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (a x : EuclideanSpace ℝ (Fin n)) :
    mobiusMap (L a) (L x) = L (mobiusMap a x) := by
  simp only [mobiusMap_eq_smul_sub, mobiusBracketSq_linearIsometry, L.norm_map, L.inner_map_map,
    map_smul, map_sub]

private lemma norm_mobiusMap_num_sq {n : ℕ} (a x : Euc n) :
    ‖(1 + ‖x‖ ^ 2 - 2 * ⟪a, x⟫_ℝ) • a - (1 - ‖a‖ ^ 2) • x‖ ^ 2 =
      mobiusBracketSq a x * ‖x - a‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, mobiusBracketSq_def,
    norm_sub_sq_real, real_inner_comm a x]; ring

/-- Squared norm identity $\|\varphi_a(x)\|^2 = \|x - a\|^2 / [a, x]^2$ for $[a, x]^2 \neq 0$. -/
theorem norm_sq_mobiusMap {n : ℕ} {a x : EuclideanSpace ℝ (Fin n)}
    (h : mobiusBracketSq a x ≠ 0) :
    ‖mobiusMap a x‖ ^ 2 = ‖x - a‖ ^ 2 / mobiusBracketSq a x := by
  rw [mobiusMap_eq_smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
    norm_mobiusMap_num_sq]; field_simp [h]

/-- Norm identity $\|\varphi_a(x)\| = \|x - a\| / [a, x]$ for $[a, x]^2 \neq 0$. -/
theorem norm_mobiusMap {n : ℕ} {a x : EuclideanSpace ℝ (Fin n)} (h : mobiusBracketSq a x ≠ 0) :
    ‖mobiusMap a x‖ = ‖x - a‖ / mobiusBracket a x := by
  rw [← Real.sqrt_sq (norm_nonneg (mobiusMap a x)), norm_sq_mobiusMap h,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), ← mobiusBracket_def]

/-- Conformal depletion identity $1 - \|\varphi_a(x)\|^2 = (1 - \|a\|^2)(1 - \|x\|^2)/[a, x]^2$. -/
theorem one_sub_norm_sq_mobiusMap {n : ℕ} {a x : EuclideanSpace ℝ (Fin n)}
    (h : mobiusBracketSq a x ≠ 0) :
    1 - ‖mobiusMap a x‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖x‖ ^ 2) / mobiusBracketSq a x := by
  rw [norm_sq_mobiusMap h, one_sub_div h, mobiusBracketSq_eq_norm_sub_sq_add a x, norm_sub_rev]
  ring

/-- For $\|a\| < 1$ and $\|x\| < 1$, $\|\varphi_a(x)\| < 1$. -/
theorem norm_mobiusMap_lt_one {n : ℕ} {a x : EuclideanSpace ℝ (Fin n)}
    (ha : ‖a‖ < 1) (hx : ‖x‖ < 1) : ‖mobiusMap a x‖ < 1 := by
  have hpos := mobiusBracketSq_pos_of_lt_of_le ha hx.le
  have h1 : 0 < 1 - ‖mobiusMap a x‖ ^ 2 := by
    rw [one_sub_norm_sq_mobiusMap hpos.ne']
    exact div_pos (mul_pos (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg x])) hpos
  nlinarith [norm_nonneg (mobiusMap a x)]

/-- For $\|a\| < 1$, $\varphi_a$ maps the open unit ball into itself. -/
theorem mapsTo_ball_mobiusMap {n : ℕ} {a : EuclideanSpace ℝ (Fin n)}
    (ha : a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    MapsTo (mobiusMap a) (Metric.ball 0 1) (Metric.ball 0 1) := fun _ hx ↦ by
  rw [mem_ball_zero_iff] at ha hx ⊢; exact norm_mobiusMap_lt_one ha hx

/-- For $\|a\| < 1$ and $\|x\| \le 1$, $\|\varphi_a(x)\| \le 1$. -/
theorem norm_mobiusMap_le_one {n : ℕ} {a x : EuclideanSpace ℝ (Fin n)}
    (ha : ‖a‖ < 1) (hx : ‖x‖ ≤ 1) : ‖mobiusMap a x‖ ≤ 1 := by
  have hpos := mobiusBracketSq_pos_of_lt_of_le ha hx
  have h1 : 0 ≤ 1 - ‖mobiusMap a x‖ ^ 2 := by
    rw [one_sub_norm_sq_mobiusMap hpos.ne']
    exact div_nonneg (mul_nonneg (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg x]))
      hpos.le
  nlinarith [norm_nonneg (mobiusMap a x)]

/-- For $\|a\| < 1$, $\varphi_a$ maps the closed unit ball into itself. -/
theorem mapsTo_closedBall_mobiusMap {n : ℕ} {a : EuclideanSpace ℝ (Fin n)}
    (ha : a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    MapsTo (mobiusMap a) (Metric.closedBall 0 1) (Metric.closedBall 0 1) := fun _ hx ↦ by
  rw [mem_ball_zero_iff] at ha; rw [mem_closedBall_zero_iff] at hx ⊢
  exact norm_mobiusMap_le_one ha hx

/-- For $\|a\| < 1$ and $\|x\| = 1$, $\|\varphi_a(x)\| = 1$. -/
theorem norm_mobiusMap_eq_one {n : ℕ} {a x : EuclideanSpace ℝ (Fin n)}
    (ha : ‖a‖ < 1) (hx : ‖x‖ = 1) : ‖mobiusMap a x‖ = 1 := by
  have hpos := mobiusBracketSq_pos_of_lt_of_le ha hx.le
  have h1 : 1 - ‖mobiusMap a x‖ ^ 2 = 0 := by rw [one_sub_norm_sq_mobiusMap hpos.ne', hx]; simp
  nlinarith [norm_nonneg (mobiusMap a x)]

/-- For $\|a\| < 1$, $\varphi_a$ maps the unit sphere $\mathbb{S}^{n - 1}$ into itself. -/
theorem mapsTo_sphere_mobiusMap {n : ℕ} {a : EuclideanSpace ℝ (Fin n)}
    (ha : a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    MapsTo (mobiusMap a) (Metric.sphere 0 1) (Metric.sphere 0 1) := fun _ hx ↦ by
  rw [mem_ball_zero_iff] at ha; rw [mem_sphere_zero_iff_norm] at hx ⊢
  exact norm_mobiusMap_eq_one ha hx

/-- Inner product $\langle a, \varphi_a(x) \rangle_{\mathbb{R}}$. -/
theorem inner_left_mobiusMap {n : ℕ} (a x : EuclideanSpace ℝ (Fin n)) :
    ⟪a, mobiusMap a x⟫_ℝ =
      ((1 + ‖x‖ ^ 2) * ‖a‖ ^ 2 - (1 + ‖a‖ ^ 2) * ⟪a, x⟫_ℝ) / mobiusBracketSq a x := by
  rw [mobiusMap_eq_smul_sub, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, div_eq_inv_mul]; ring

/-- Bracket transformation law $[a, \varphi_a(x)]^2 = (1 - \|a\|^2)^2 / [a, x]^2$. -/
theorem mobiusBracketSq_mobiusMap {n : ℕ} {a x : EuclideanSpace ℝ (Fin n)}
    (h : mobiusBracketSq a x ≠ 0) :
    mobiusBracketSq a (mobiusMap a x) = (1 - ‖a‖ ^ 2) ^ 2 / mobiusBracketSq a x := by
  rw [mobiusBracketSq_def a (mobiusMap a x), norm_sq_mobiusMap h, inner_left_mobiusMap,
    norm_sub_sq_real]
  field_simp [h]; unfold mobiusBracketSq; simp only [real_inner_comm a x]; ring

/-- Bracket transformation law $[a, \varphi_a(x)] = (1 - \|a\|^2) / [a, x]$ for $\|a\| \le 1$. -/
theorem mobiusBracket_mobiusMap {n : ℕ} {a x : EuclideanSpace ℝ (Fin n)}
    (ha : ‖a‖ ≤ 1) (h : mobiusBracketSq a x ≠ 0) :
    mobiusBracket a (mobiusMap a x) = (1 - ‖a‖ ^ 2) / mobiusBracket a x := by
  rw [mobiusBracket_def, mobiusBracketSq_mobiusMap h, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (by nlinarith [norm_nonneg a]), ← mobiusBracket_def]

/-- Algebraic involution law $\varphi_a(\varphi_a(x)) = x$ for $\|a\| \neq 1$, $[a, x]^2 \neq 0$. -/
theorem mobiusMap_involutive_of_ne {n : ℕ} {a x : EuclideanSpace ℝ (Fin n)}
    (ha : ‖a‖ ≠ 1) (h : mobiusBracketSq a x ≠ 0) :
    mobiusMap a (mobiusMap a x) = x := by
  have ha1 : 1 - ‖a‖ ^ 2 ≠ 0 := fun h0 ↦
    ha ((sq_eq_one_iff.mp (by linarith : ‖a‖ ^ 2 = 1)).resolve_right (by linarith [norm_nonneg a]))
  set y := mobiusMap a x
  have hcoef : 1 + ‖y‖ ^ 2 - 2 * ⟪a, y⟫_ℝ =
      (1 - ‖a‖ ^ 2) * (1 + ‖x‖ ^ 2 - 2 * ⟪a, x⟫_ℝ) / mobiusBracketSq a x := by
    rw [norm_sq_mobiusMap h, inner_left_mobiusMap, norm_sub_sq_real]
    field_simp [h]; unfold mobiusBracketSq; simp only [real_inner_comm a x]; ring
  rw [mobiusMap_eq_smul_sub a y, mobiusBracketSq_mobiusMap h, hcoef]
  dsimp only [y]; rw [mobiusMap_eq_smul_sub a x]
  match_scalars
  · field_simp [h, ha1]; ring
  · field_simp [h, ha1]

/-- For $\|a\| < 1$ and $\|x\| \le 1$, $\varphi_a(\varphi_a(x)) = x$. -/
theorem mobiusMap_involutive {n : ℕ} {a x : EuclideanSpace ℝ (Fin n)}
    (ha : ‖a‖ < 1) (hx : ‖x‖ ≤ 1) : mobiusMap a (mobiusMap a x) = x :=
  mobiusMap_involutive_of_ne ha.ne (mobiusBracketSq_pos_of_lt_of_le ha hx).ne'

/-- Squared chordal distortion
$\|\varphi_a(x) - \varphi_a(y)\|^2 = \frac{(1 - \|a\|^2)^2 \|x - y\|^2}{[a, x]^2 [a, y]^2}$. -/
theorem norm_sub_mobiusMap_sq {n : ℕ} {a x y : EuclideanSpace ℝ (Fin n)}
    (hx : mobiusBracketSq a x ≠ 0) (hy : mobiusBracketSq a y ≠ 0) :
    ‖mobiusMap a x - mobiusMap a y‖ ^ 2 =
      (1 - ‖a‖ ^ 2) ^ 2 * ‖x - y‖ ^ 2 / (mobiusBracketSq a x * mobiusBracketSq a y) := by
  let K := ‖x‖ ^ 2 - ‖y‖ ^ 2 - 2 * (‖x‖ ^ 2 * ⟪a, y⟫_ℝ - ‖y‖ ^ 2 * ⟪a, x⟫_ℝ)
  have hvec : mobiusMap a x - mobiusMap a y =
      ((1 - ‖a‖ ^ 2) / (mobiusBracketSq a x * mobiusBracketSq a y)) •
        (K • a - mobiusBracketSq a y • x + mobiusBracketSq a x • y) := by
    rw [mobiusMap_eq_smul_sub, mobiusMap_eq_smul_sub]
    match_scalars
    · field_simp [hx, hy]; dsimp only [K]; unfold mobiusBracketSq; ring
    · field_simp [hx, hy]
    · field_simp [hx, hy]
  have hnormW :
      ‖K • a - mobiusBracketSq a y • x + mobiusBracketSq a x • y‖ ^ 2 =
        mobiusBracketSq a x * mobiusBracketSq a y * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, norm_smul,
      real_inner_smul_left, real_inner_smul_right, inner_sub_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs, norm_sub_sq_real]
    dsimp only [K]; unfold mobiusBracketSq; ring
  rw [hvec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnormW]; field_simp [hx, hy]

/-- Chordal distortion $\|\varphi_a(x) - \varphi_a(y)\| = \frac{(1 - \|a\|^2)\|x - y\|}{[a,x][a,y]}$
for $\|a\| \le 1$. -/
theorem norm_sub_mobiusMap {n : ℕ} {a x y : EuclideanSpace ℝ (Fin n)}
    (ha : ‖a‖ ≤ 1) (hx : mobiusBracketSq a x ≠ 0) (hy : mobiusBracketSq a y ≠ 0) :
    ‖mobiusMap a x - mobiusMap a y‖ =
      (1 - ‖a‖ ^ 2) * ‖x - y‖ / (mobiusBracket a x * mobiusBracket a y) := by
  have ha1 : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  rw [← Real.sqrt_sq (norm_nonneg (mobiusMap a x - mobiusMap a y)), norm_sub_mobiusMap_sq hx hy,
    ← mul_pow, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (mul_nonneg ha1 (norm_nonneg _)),
    Real.sqrt_mul (mobiusBracketSq_nonneg a x), ← mobiusBracket_def, ← mobiusBracket_def]

private lemma dist_inversion_sq_and_ne {n : ℕ} {a x : Euc n} (ha0 : a ≠ 0)
    (hx : mobiusBracketSq a x ≠ 0) :
    dist x (inversion (0 : Euc n) 1 a) ^ 2 = mobiusBracketSq a x / ‖a‖ ^ 2 ∧
      x ≠ inversion (0 : Euc n) 1 a := by
  have ha2_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha0)
  have hdist2 : dist x (inversion (0 : Euc n) 1 a) ^ 2 = mobiusBracketSq a x / ‖a‖ ^ 2 := by
    rw [dist_eq_norm, mobiusBracketSq_comm, mobiusBracketSq_eq_norm_sq_mul_norm_sub_inversion x ha0,
      mul_div_cancel_left₀ _ ha2_pos.ne']
  refine ⟨hdist2, fun heq ↦ hx ?_⟩
  subst heq; rw [dist_self, zero_pow two_ne_zero] at hdist2
  exact (div_eq_zero_iff.mp hdist2.symm).resolve_right ha2_pos.ne'

/-- Factorization of $\varphi_a$ ($a \neq 0$, $\|a\| < 1$) through sphere inversion and reflection
across $\mathbb{R} a$. -/
theorem mobiusMap_eq_reflection_inversion {n : ℕ} {a x : EuclideanSpace ℝ (Fin n)}
    (ha0 : a ≠ 0) (ha : ‖a‖ < 1) (hx : mobiusBracketSq a x ≠ 0) :
    mobiusMap a x =
      (ℝ ∙ a).reflection
        (inversion (inversion (0 : EuclideanSpace ℝ (Fin n)) 1 a)
          (Real.sqrt ((1 - ‖a‖ ^ 2) / ‖a‖ ^ 2)) x) := by
  set astar := inversion (0 : Euc n) 1 a
  set R := Real.sqrt ((1 - ‖a‖ ^ 2) / ‖a‖ ^ 2)
  have ha2_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha0)
  have hR2 : R ^ 2 = (1 - ‖a‖ ^ 2) / ‖a‖ ^ 2 :=
    Real.sq_sqrt (div_nonneg (by nlinarith [norm_nonneg a]) ha2_pos.le)
  have hastar : astar = (‖a‖ ^ 2)⁻¹ • a := by simp [astar, inversion, dist_zero_right, inv_pow]
  obtain ⟨hdist2, -⟩ := dist_inversion_sq_and_ne ha0 hx
  have hscale : (R / dist x astar) ^ 2 = (1 - ‖a‖ ^ 2) / mobiusBracketSq a x := by
    rw [div_pow, hR2, hdist2]; field_simp [ha2_pos.ne', hx]
  have hrefl_v : ∀ v : Euc n, (ℝ ∙ a).reflection v = (2 * ⟪a, v⟫_ℝ / ‖a‖ ^ 2) • a - v := fun v ↦ by
    have hmem : (⟪a, v⟫_ℝ / ‖a‖ ^ 2) • a ∈ ℝ ∙ a :=
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a)
    have horth : v - (⟪a, v⟫_ℝ / ‖a‖ ^ 2) • a ∈ (ℝ ∙ a)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm a v,
        div_mul_cancel₀ _ ha2_pos.ne', sub_self]
    conv_lhs => rw [show v = (⟪a, v⟫_ℝ / ‖a‖ ^ 2) • a + (v - (⟪a, v⟫_ℝ / ‖a‖ ^ 2) • a) by abel]
    rw [map_add, Submodule.reflection_mem_subspace_eq_self hmem,
      Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg horth]
    match_scalars <;> ring
  rw [show inversion astar R x = ((1 - ‖a‖ ^ 2) / mobiusBracketSq a x) • (x - astar) + astar by
      simp [inversion, hscale],
    map_add, map_smul, hrefl_v (x - astar), hrefl_v astar, hastar, mobiusMap_eq_smul_sub,
    inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  match_scalars
  · field_simp [ha2_pos.ne', hx]; unfold mobiusBracketSq; ring
  · field_simp [ha2_pos.ne', hx]

/-! ### 3. Smoothness, Conformality, Operator Norm, and Jacobian Determinant -/

/-- Away from $[a, x]^2 = 0$, $\varphi_a$ is $C^k$ for all $k \in \mathbb{N}_\infty^\omega$. -/
theorem contDiffAt_mobiusMap {n : ℕ} {k : ℕ∞ω} {a x : EuclideanSpace ℝ (Fin n)}
    (hx : mobiusBracketSq a x ≠ 0) : ContDiffAt ℝ k (mobiusMap a) x := by
  rw [show mobiusMap a = fun y ↦
      (mobiusBracketSq a y)⁻¹ • ((1 + ‖y‖ ^ 2 - 2 * ⟪a, y⟫_ℝ) • a - (1 - ‖a‖ ^ 2) • y) from
    funext (mobiusMap_eq_smul_sub a)]
  have h1 : ContDiffAt ℝ k (fun y : Euc n ↦ 1 + ‖y‖ ^ 2 - 2 * ⟪a, y⟫_ℝ) x :=
    ((contDiff_const.add (contDiff_norm_sq ℝ)).sub
      (contDiff_const.mul (innerSL ℝ a).contDiff)).contDiffAt
  exact ((contDiff_mobiusBracketSq a).contDiffAt.inv hx).smul
    ((h1.smul contDiffAt_const).sub (contDiffAt_id.const_smul (1 - ‖a‖ ^ 2)))

/-- For $\|a\| < 1$, $\varphi_a$ is $C^k$ on the closed unit ball $\overline{\mathbb{B}^n}$. -/
theorem contDiffOn_mobiusMap_closedBall {n : ℕ} {k : ℕ∞ω} {a : EuclideanSpace ℝ (Fin n)}
    (ha : a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ContDiffOn ℝ k (mobiusMap a) (Metric.closedBall 0 1) := fun _ hx ↦
  (contDiffAt_mobiusMap (mobiusBracketSq_pos_of_lt_of_le (mem_ball_zero_iff.mp ha)
    (mem_closedBall_zero_iff.mp hx)).ne').contDiffWithinAt

/-- For $\|a\| < 1$, $\varphi_a$ is $C^k$ on the open unit ball $\mathbb{B}^n$. -/
theorem contDiffOn_mobiusMap_ball {n : ℕ} {k : ℕ∞ω} {a : EuclideanSpace ℝ (Fin n)}
    (ha : a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ContDiffOn ℝ k (mobiusMap a) (Metric.ball 0 1) :=
  (contDiffOn_mobiusMap_closedBall ha).mono ball_subset_closedBall

/-- For $\|a\| < 1$, $\varphi_a$ is continuous on the closed unit ball $\overline{\mathbb{B}^n}$. -/
theorem continuousOn_mobiusMap_closedBall {n : ℕ} {a : EuclideanSpace ℝ (Fin n)}
    (ha : a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ContinuousOn (mobiusMap a) (Metric.closedBall 0 1) :=
  (contDiffOn_mobiusMap_closedBall (k := 0) ha).continuousOn

/-- Explicit Fréchet derivative of `mobiusBracketSq a` at `x`. -/
theorem hasFDerivAt_mobiusBracketSq {n : ℕ} (a x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (mobiusBracketSq a) ((2 : ℝ) • innerSL ℝ (‖a‖ ^ 2 • x - a)) x := by
  have h1 := (hasFDerivAt_const (1 : ℝ) x).add
    (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (‖a‖ ^ 2))
  have h2 := ((innerSL ℝ a).hasFDerivAt (x := x)).const_mul 2
  refine (h1.sub h2).congr_fderiv ?_
  ext v; simp; ring

/-- Explicit directional formula for `fderiv ℝ (mobiusMap a) x`. -/
theorem fderiv_mobiusMap_apply {n : ℕ} {a x : EuclideanSpace ℝ (Fin n)}
    (hx : mobiusBracketSq a x ≠ 0) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (mobiusMap a) x v =
      (mobiusBracketSq a x)⁻¹ •
        ((2 * ⟪x - a, v⟫_ℝ) • a - (1 - ‖a‖ ^ 2) • v -
          (2 * ⟪‖a‖ ^ 2 • x - a, v⟫_ℝ) • mobiusMap a x) := by
  let N : Euc n → Euc n := fun y ↦ (1 + ‖y‖ ^ 2 - 2 * ⟪a, y⟫_ℝ) • a - (1 - ‖a‖ ^ 2) • y
  have hcoef : HasFDerivAt (fun y : Euc n ↦ 1 + ‖y‖ ^ 2 - 2 * ⟪a, y⟫_ℝ)
      ((2 : ℝ) • innerSL ℝ (x - a)) x := by
    refine (((hasFDerivAt_const (1 : ℝ) x).add (hasStrictFDerivAt_norm_sq x).hasFDerivAt).sub
      (((innerSL ℝ a).hasFDerivAt (x := x)).const_mul 2)).congr_fderiv ?_
    ext w; simp; ring
  have hN : HasFDerivAt N
      (((2 : ℝ) • innerSL ℝ (x - a)).smulRight a -
        (1 - ‖a‖ ^ 2) • ContinuousLinearMap.id ℝ (Euc n)) x :=
    (hcoef.smul_const a).sub ((hasFDerivAt_id x).const_smul (1 - ‖a‖ ^ 2))
  have hBinv : HasFDerivAt (fun y ↦ (mobiusBracketSq a y)⁻¹)
      (-(mobiusBracketSq a x ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ (‖a‖ ^ 2 • x - a))) x := by
    refine ((hasDerivAt_inv hx).comp_hasFDerivAt x
      (hasFDerivAt_mobiusBracketSq a x)).congr_fderiv ?_
    ext w; simp
  have hφ : HasFDerivAt (mobiusMap a)
      ((mobiusBracketSq a x)⁻¹ •
        (((2 : ℝ) • innerSL ℝ (x - a)).smulRight a -
          (1 - ‖a‖ ^ 2) • ContinuousLinearMap.id ℝ (Euc n)) +
      (-(mobiusBracketSq a x ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ (‖a‖ ^ 2 • x - a))).smulRight (N x))
      x := by
    rw [show mobiusMap a = fun y ↦ (mobiusBracketSq a y)⁻¹ • N y from
      funext (mobiusMap_eq_smul_sub a)]
    exact hBinv.smul hN
  rw [hφ.fderiv]
  simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, N]
  rw [mobiusMap_eq_smul_sub a x]
  match_scalars
  · field_simp [hx]; ring
  · field_simp [hx]
  · field_simp [hx]

private lemma fderiv_mobiusMap_eq_reflection_comp_inversion {n : ℕ} {a x : Euc n}
    (ha0 : a ≠ 0) (ha : ‖a‖ < 1) (hx : mobiusBracketSq a x ≠ 0) :
    fderiv ℝ (mobiusMap a) x =
      ((ℝ ∙ a).reflection.toContinuousLinearEquiv : Euc n →L[ℝ] Euc n).comp
        (fderiv ℝ (inversion (inversion (0 : Euc n) 1 a)
          (Real.sqrt ((1 - ‖a‖ ^ 2) / ‖a‖ ^ 2))) x) := by
  set astar := inversion (0 : Euc n) 1 a
  set R := Real.sqrt ((1 - ‖a‖ ^ 2) / ‖a‖ ^ 2)
  obtain ⟨-, hxa⟩ := dist_inversion_sq_and_ne ha0 hx
  have hopen : IsOpen {y : Euc n | mobiusBracketSq a y ≠ 0} :=
    isOpen_ne_fun (contDiff_mobiusBracketSq (k := 0) a).continuous continuous_const
  have hev : mobiusMap a =ᶠ[𝓝 x] (ℝ ∙ a).reflection ∘ inversion astar R := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact mobiusMap_eq_reflection_inversion ha0 ha hy
  rw [hev.fderiv_eq]
  exact (((ℝ ∙ a).reflection.toContinuousLinearEquiv : Euc n →L[ℝ] Euc n).hasFDerivAt.comp x
    ((contDiffAt_inversion (R := R) (n := 1) hxa).differentiableAt one_ne_zero).hasFDerivAt).fderiv

/-- **Conformality of `mobiusMap`** (inner product form): for $\|a\| < 1$ and $[a, x]^2 \neq 0$,
`fderiv ℝ (mobiusMap a) x` scales inner products by $((1 - \|a\|^2) / [a, x]^2)^2$. -/
theorem inner_fderiv_mobiusMap {n : ℕ} {a x : EuclideanSpace ℝ (Fin n)}
    (ha : ‖a‖ < 1) (hx : mobiusBracketSq a x ≠ 0) (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪fderiv ℝ (mobiusMap a) x u, fderiv ℝ (mobiusMap a) x v⟫_ℝ =
      ((1 - ‖a‖ ^ 2) / mobiusBracketSq a x) ^ 2 * ⟪u, v⟫_ℝ := by
  by_cases ha0 : a = 0
  · subst ha0
    rw [show mobiusMap (0 : Euc n) = -id from funext mobiusMap_zero_left, fderiv_neg, fderiv_id]
    simp
  · have ha2_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha0)
    obtain ⟨hdist2, -⟩ := dist_inversion_sq_and_ne ha0 hx
    rw [fderiv_mobiusMap_eq_reflection_comp_inversion ha0 ha hx, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.inner_map_map,
      EuclideanGeometry.inner_fderiv_inversion]
    congr 1
    rw [show (Real.sqrt ((1 - ‖a‖ ^ 2) / ‖a‖ ^ 2) / dist x (inversion (0 : Euc n) 1 a)) ^ 4 =
        ((Real.sqrt ((1 - ‖a‖ ^ 2) / ‖a‖ ^ 2) ^ 2) /
          (dist x (inversion (0 : Euc n) 1 a) ^ 2)) ^ 2 by ring,
      Real.sq_sqrt (div_nonneg (by nlinarith [norm_nonneg a]) ha2_pos.le), hdist2]
    congr 1; field_simp [ha2_pos.ne', hx]

/-- Norm-scaling $\|\varphi_a'(x) v\| = \frac{1 - \|a\|^2}{[a, x]^2} \|v\|$. -/
theorem norm_fderiv_mobiusMap_apply {n : ℕ} {a x : EuclideanSpace ℝ (Fin n)}
    (ha : ‖a‖ < 1) (hx : mobiusBracketSq a x ≠ 0) (v : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (mobiusMap a) x v‖ = ((1 - ‖a‖ ^ 2) / mobiusBracketSq a x) * ‖v‖ := by
  have hq : 0 ≤ (1 - ‖a‖ ^ 2) / mobiusBracketSq a x :=
    div_nonneg (by nlinarith [norm_nonneg a]) (mobiusBracketSq_nonneg a x)
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hq (norm_nonneg _))).mp ?_
  rw [← real_inner_self_eq_norm_sq, inner_fderiv_mobiusMap ha hx, real_inner_self_eq_norm_sq,
    mul_pow]

/-- `fderiv ℝ (mobiusMap a) x` is a conformal linear map for $\|a\| < 1$ and $[a, x]^2 \neq 0$. -/
theorem isConformalMap_fderiv_mobiusMap {n : ℕ} {a x : EuclideanSpace ℝ (Fin n)}
    (ha : ‖a‖ < 1) (hx : mobiusBracketSq a x ≠ 0) :
    IsConformalMap (fderiv ℝ (mobiusMap a) x) := by
  set q := (1 - ‖a‖ ^ 2) / mobiusBracketSq a x
  have hq : 0 < q := div_pos (by nlinarith [norm_nonneg a])
    ((mobiusBracketSq_nonneg a x).lt_of_ne' hx)
  let li : Euc n →ₗᵢ[ℝ] Euc n :=
    { toLinearMap := q⁻¹ • (fderiv ℝ (mobiusMap a) x).toLinearMap
      norm_map' := fun v ↦ by
        simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hq.le), norm_fderiv_mobiusMap_apply ha hx]
        exact inv_mul_cancel_left₀ hq.ne' ‖v‖ }
  refine ⟨q, hq.ne', li, ?_⟩
  ext v; simp [li, smul_smul, mul_inv_cancel₀ hq.ne']

/-- Operator norm $\|\varphi_a'(x)\| = \frac{1 - \|a\|^2}{[a, x]^2}$ for $n \ge 1$, $\|a\| < 1$. -/
theorem opNorm_fderiv_mobiusMap {n : ℕ} (hn : 1 ≤ n) {a x : EuclideanSpace ℝ (Fin n)}
    (ha : ‖a‖ < 1) (hx : mobiusBracketSq a x ≠ 0) :
    ‖fderiv ℝ (mobiusMap a) x‖ = (1 - ‖a‖ ^ 2) / mobiusBracketSq a x := by
  have hq : 0 ≤ (1 - ‖a‖ ^ 2) / mobiusBracketSq a x :=
    div_nonneg (by nlinarith [norm_nonneg a]) (mobiusBracketSq_nonneg a x)
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ hq fun v ↦ (norm_fderiv_mobiusMap_apply ha hx v).le) ?_
  let e0 : Euc n := EuclideanSpace.single ⟨0, hn⟩ 1
  simpa [e0, norm_fderiv_mobiusMap_apply ha hx] using (fderiv ℝ (mobiusMap a) x).le_opNorm e0

/-- Signed Jacobian determinant $\det(\varphi_a'(x)) = (-1)^n ((1 - \|a\|^2)/[a, x]^2)^n$. -/
theorem det_fderiv_mobiusMap {n : ℕ} {a x : EuclideanSpace ℝ (Fin n)}
    (ha : ‖a‖ < 1) (hx : mobiusBracketSq a x ≠ 0) :
    LinearMap.det (fderiv ℝ (mobiusMap a) x :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      (-1) ^ n * ((1 - ‖a‖ ^ 2) / mobiusBracketSq a x) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LinearMap.det_eq_one_of_subsingleton]
  have : Nontrivial (Euc n) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact hn)
  by_cases ha0 : a = 0
  · subst ha0
    rw [show mobiusMap (0 : Euc n) = -id from funext mobiusMap_zero_left, fderiv_neg, fderiv_id,
      ContinuousLinearMap.toLinearMap_neg, ContinuousLinearMap.coe_id,
      show -(LinearMap.id : Euc n →ₗ[ℝ] Euc n) = (-1 : ℝ) • LinearMap.id by ext; simp,
      LinearMap.det_smul, finrank_euclideanSpace_fin, LinearMap.det_id]
    simp
  · have ha2_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha0)
    obtain ⟨hdist2, -⟩ := dist_inversion_sq_and_ne ha0 hx
    have hfd := fderiv_mobiusMap_eq_reflection_comp_inversion ha0 ha hx
    have hcomp : (fderiv ℝ (mobiusMap a) x : Euc n →ₗ[ℝ] Euc n) =
        (ℝ ∙ a).reflection.toLinearMap.comp
          (fderiv ℝ (inversion (inversion (0 : Euc n) 1 a)
            (Real.sqrt ((1 - ‖a‖ ^ 2) / ‖a‖ ^ 2))) x : Euc n →ₗ[ℝ] Euc n) := by
      rw [hfd]; rfl
    have hdim : finrank ℝ (ℝ ∙ a)ᗮ = n - 1 := by
      have hsum := (ℝ ∙ a).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton ha0, finrank_euclideanSpace_fin] at hsum; omega
    rw [hcomp, LinearMap.det_comp, Submodule.det_reflection, hdim,
      EuclideanGeometry.det_fderiv_inversion, finrank_euclideanSpace_fin]
    have hpow : (Real.sqrt ((1 - ‖a‖ ^ 2) / ‖a‖ ^ 2) /
        dist x (inversion (0 : Euc n) 1 a)) ^ (2 * n) =
        ((1 - ‖a‖ ^ 2) / mobiusBracketSq a x) ^ n := by
      rw [pow_mul, div_pow, Real.sq_sqrt (div_nonneg (by nlinarith [norm_nonneg a]) ha2_pos.le),
        hdist2]
      congr 1; field_simp [ha2_pos.ne', hx]
    have hsign : (-1 : ℝ) ^ (n - 1) * -1 = (-1) ^ n := by
      conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    rw [hpow, show (-1 : ℝ) ^ (n - 1) * -((1 - ‖a‖ ^ 2) / mobiusBracketSq a x) ^ n =
      ((-1 : ℝ) ^ (n - 1) * -1) * ((1 - ‖a‖ ^ 2) / mobiusBracketSq a x) ^ n by ring, hsign]

/-- Absolute Jacobian determinant $|\det(\varphi_a'(x))| = ((1 - \|a\|^2)/[a, x]^2)^n$. -/
theorem abs_det_fderiv_mobiusMap {n : ℕ} {a x : EuclideanSpace ℝ (Fin n)}
    (ha : ‖a‖ < 1) (hx : mobiusBracketSq a x ≠ 0) :
    |(fderiv ℝ (mobiusMap a) x).det| = ((1 - ‖a‖ ^ 2) / mobiusBracketSq a x) ^ n := by
  have hq : 0 ≤ (1 - ‖a‖ ^ 2) / mobiusBracketSq a x :=
    div_nonneg (by nlinarith [norm_nonneg a]) (mobiusBracketSq_nonneg a x)
  change |LinearMap.det (fderiv ℝ (mobiusMap a) x : Euc n →ₗ[ℝ] Euc n)| = _
  rw [det_fderiv_mobiusMap ha hx, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (pow_nonneg hq n)]

/-! ### 4. Change of Variables on the Unit Ball and Unit Sphere -/

/-- For $a \in \mathbb{B}^n$, $\varphi_a(\mathbb{B}^n) = \mathbb{B}^n$. -/
theorem image_ball_mobiusMap {n : ℕ} {a : EuclideanSpace ℝ (Fin n)}
    (ha : a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    mobiusMap a '' Metric.ball 0 1 = Metric.ball 0 1 := by
  ext y
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ mapsTo_ball_mobiusMap ha hx, fun hy ↦
    ⟨mobiusMap a y, mapsTo_ball_mobiusMap ha hy,
      mobiusMap_involutive (mem_ball_zero_iff.mp ha) (mem_ball_zero_iff.mp hy).le⟩⟩

/-- For $a \in \mathbb{B}^n$, $\varphi_a$ is injective on $\overline{\mathbb{B}^n}$. -/
theorem injOn_closedBall_mobiusMap {n : ℕ} {a : EuclideanSpace ℝ (Fin n)}
    (ha : a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    InjOn (mobiusMap a) (Metric.closedBall 0 1) := fun x hx y hy hxy ↦ by
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have := congrArg (mobiusMap a) hxy
  rwa [mobiusMap_involutive ha' (mem_closedBall_zero_iff.mp hx),
    mobiusMap_involutive ha' (mem_closedBall_zero_iff.mp hy)] at this

private lemma hasFDerivWithinAt_ball_mobiusMap {n : ℕ} {a : Euc n} (ha : a ∈ Metric.ball 0 1) :
    ∀ x ∈ Metric.ball (0 : Euc n) 1,
      HasFDerivWithinAt (mobiusMap a) (fderiv ℝ (mobiusMap a) x) (Metric.ball 0 1) x :=
  fun _ hx ↦ ((contDiffAt_mobiusMap (k := 1)
    (mobiusBracketSq_pos_of_lt_of_le (mem_ball_zero_iff.mp ha)
      (mem_ball_zero_iff.mp hx).le).ne').differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt

/-- Integrability equivalence under `mobiusMap a` on the open unit ball $\mathbb{B}^n$. -/
theorem integrableOn_ball_comp_mobiusMap_smul_iff {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    {f : EuclideanSpace ℝ (Fin n) → F} :
    IntegrableOn (fun x ↦ ((1 - ‖a‖ ^ 2) / mobiusBracketSq a x) ^ n • f (mobiusMap a x))
        (Metric.ball 0 1) volume ↔
      IntegrableOn f (Metric.ball 0 1) volume := by
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  conv_rhs => rw [← image_ball_mobiusMap ha]
  rw [MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    measurableSet_ball (hasFDerivWithinAt_ball_mobiusMap ha)
    ((injOn_closedBall_mobiusMap ha).mono ball_subset_closedBall)]
  exact integrableOn_congr_fun (fun x hx ↦ by
    rw [abs_det_fderiv_mobiusMap ha'
      (mobiusBracketSq_pos_of_lt_of_le ha' (mem_ball_zero_iff.mp hx).le).ne']) measurableSet_ball

/-- Real-valued integrability equivalence under `mobiusMap a` on $\mathbb{B}^n$. -/
theorem integrableOn_ball_comp_mobiusMap_iff {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IntegrableOn (fun x ↦ ((1 - ‖a‖ ^ 2) / mobiusBracketSq a x) ^ n * f (mobiusMap a x))
        (Metric.ball 0 1) volume ↔
      IntegrableOn f (Metric.ball 0 1) volume :=
  integrableOn_ball_comp_mobiusMap_smul_iff ha

/-- Bochner change-of-variables formula on $\mathbb{B}^n$ under `mobiusMap a` (normed-space
version). -/
theorem setIntegral_ball_comp_mobiusMap_smul {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (f : EuclideanSpace ℝ (Fin n) → F) :
    ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, f y =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ((1 - ‖a‖ ^ 2) / mobiusBracketSq a x) ^ n • f (mobiusMap a x) := by
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  conv_lhs => rw [← image_ball_mobiusMap ha]
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball
    (hasFDerivWithinAt_ball_mobiusMap ha)
    ((injOn_closedBall_mobiusMap ha).mono ball_subset_closedBall)]
  exact setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
    rw [abs_det_fderiv_mobiusMap ha'
      (mobiusBracketSq_pos_of_lt_of_le ha' (mem_ball_zero_iff.mp hx).le).ne']

/-- Real-valued change-of-variables formula on $\mathbb{B}^n$ under `mobiusMap a`. -/
theorem setIntegral_ball_comp_mobiusMap {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, f y =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ((1 - ‖a‖ ^ 2) / mobiusBracketSq a x) ^ n * f (mobiusMap a x) :=
  setIntegral_ball_comp_mobiusMap_smul ha f


end Papers.arxiv_2410_01271
