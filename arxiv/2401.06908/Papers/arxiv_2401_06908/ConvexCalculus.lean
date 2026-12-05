module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Mach, Zdenek Becvar, Mohammadsaleh
   Nikooroo, "Multi-hop Relaying with Mixed Half and Full Duplex Relays for Offloading to MEC",
   arXiv:2401.06908 (v1), https://arxiv.org/abs/2401.06908v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Analytic and Differential Convexity Lemmas

This module provides the univariate and bivariate differential convexity results used across
Section IV of Pavel Mach, Zdenek Becvar, and Mohammadsaleh Nikooroo, *"Multi-hop Relaying with
Mixed Half and Full Duplex Relays for Offloading to MEC"* (`arXiv:2401.06908v1`).

## Main declarations

* `Papers.arxiv_2401_06908.rpowTwoDiv`: the exponential-reciprocal kernel $u \mapsto 2^{a/u} - 1$,
  with first and second derivatives, strict antitonicity, and strict convexity on $(0, \infty)$.
* `Papers.arxiv_2401_06908.mulRpowTwoDiv`: the energy-delay kernel $u \mapsto u(2^{a/u} - 1)$,
  with first and second derivatives, strict antitonicity (used for bandwidth optimality), and
  strict convexity on $(0, \infty)$.
* `Papers.arxiv_2401_06908.fdOrthoHopQuadForm`,
  `Papers.arxiv_2401_06908.fdOrthoHopQuadForm_pos`, and
  `Papers.arxiv_2401_06908.strictConvexOn_bivariateEnergy`: positive definiteness of the
  $2 \times 2$ Hessian quadratic form of $(t, b) \mapsto t b (2^{a/(tb)} - 1)$ and its strict
  joint convexity on $(0, \infty) \times (0, \infty)$ (for Lemma 2).
* `Papers.arxiv_2401_06908.strictConvexOn_bivariatePower`: strict joint convexity of
  $(t, b) \mapsto b (2^{a/(tb)} - 1)$ on $(0, \infty) \times (0, \infty)$ (for Lemma 2 power
  constraints).
* `Papers.arxiv_2401_06908.convexOn_mul_of_antitoneOn` and
  `Papers.arxiv_2401_06908.strictConvexOn_mul_of_deriv2`: convexity and strict convexity of the
  product of positive, decreasing, convex functions via $(fg)'' = f''g + fg'' + 2f'g'$ (for
  Lemma 3).

## Source correspondence

Read against `Offloading_relaying_CR2.tex` (`arXiv:2401.06908v1`):
* Section IV.A (line 274): `strictAntiOn_mulRpowTwoDiv` (monotonicity in bandwidth $b_n$).
* Section IV.B, Lemma 2 proof (Eqs. 19–22 `\label{E_FD1_convex_step1}`–`\label{E_FD1_convex_step4}`,
  lines 358–377): `fdOrthoHopQuadForm`, `fdOrthoHopQuadForm_pos`, `strictConvexOn_bivariateEnergy`,
  `strictConvexOn_bivariatePower`.
* Section IV.C, Lemma 3 proof (line 439): `convexOn_mul_of_antitoneOn`,
  `strictConvexOn_mul_of_deriv2`.

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace Papers.arxiv_2401_06908

/-! ### Univariate kernels $2^{a/u} - 1$ and $u(2^{a/u} - 1)$ -/

/-- The exponential-reciprocal kernel $u \mapsto 2^{a/u} - 1$. -/
def rpowTwoDiv (a u : ℝ) : ℝ := (2 : ℝ) ^ (a / u) - 1

/-- Definitional unfolding of `rpowTwoDiv`. -/
theorem rpowTwoDiv_def (a u : ℝ) : rpowTwoDiv a u = (2 : ℝ) ^ (a / u) - 1 := rfl

/-- Exponential representation $2^{a/u} - 1 = \exp(a \ln 2 / u) - 1$. -/
theorem rpowTwoDiv_eq_exp_sub_one (a u : ℝ) :
    rpowTwoDiv a u = Real.exp (a * Real.log 2 / u) - 1 := by
  rw [rpowTwoDiv_def, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring_nf

/-- Positivity of `rpowTwoDiv a u` for $a > 0$ and $u > 0$. -/
theorem rpowTwoDiv_pos {a u : ℝ} (ha : 0 < a) (hu : 0 < u) : 0 < rpowTwoDiv a u := by
  rw [rpowTwoDiv_def]
  linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (div_pos ha hu)]

/-- First derivative of $u \mapsto 2^{a/u} - 1$ at $u \ne 0$. -/
theorem hasDerivAt_rpowTwoDiv {a u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (rpowTwoDiv a) (-(a * Real.log 2 / u ^ 2) * (2 : ℝ) ^ (a / u)) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ a / x) (-a / u ^ 2) u := by
    convert (hasDerivAt_inv hu).const_mul a using 1
    · ext x; ring
    · ring
  have h2 : HasDerivAt (fun x : ℝ ↦ (2 : ℝ) ^ (a / x))
      (Real.log 2 * (-a / u ^ 2) * (2 : ℝ) ^ (a / u)) u :=
    HasDerivAt.const_rpow (by norm_num : (0 : ℝ) < 2) h1
  convert h2.sub_const (1 : ℝ) using 1
  · ext x; simp [rpowTwoDiv]
  · ring

/-- Second derivative of $u \mapsto 2^{a/u} - 1$ at $u \ne 0$. -/
theorem hasDerivAt_rpowTwoDiv_deriv {a u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ -(a * Real.log 2 / x ^ 2) * (2 : ℝ) ^ (a / x))
      ((2 * a * Real.log 2 / u ^ 3 + (a * Real.log 2) ^ 2 / u ^ 4) * (2 : ℝ) ^ (a / u)) u := by
  have hpow2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by
    convert (hasDerivAt_id u).mul (hasDerivAt_id u) using 1
    · ext x; simp; ring
    · simp; ring
  have hinv2 : HasDerivAt (fun x : ℝ ↦ (x ^ 2)⁻¹) (-(2 * u) / (u ^ 2) ^ 2) u :=
    hpow2.inv (pow_ne_zero 2 hu)
  have hfront : HasDerivAt (fun x : ℝ ↦ -(a * Real.log 2 / x ^ 2))
      (-(a * Real.log 2) * (-(2 * u) / (u ^ 2) ^ 2)) u := by
    convert hinv2.const_mul (-(a * Real.log 2)) using 1
    ext x; ring
  have h1 : HasDerivAt (fun x : ℝ ↦ a / x) (-a / u ^ 2) u := by
    convert (hasDerivAt_inv hu).const_mul a using 1
    · ext x; ring
    · ring
  have hback : HasDerivAt (fun x : ℝ ↦ (2 : ℝ) ^ (a / x))
      (Real.log 2 * (-a / u ^ 2) * (2 : ℝ) ^ (a / u)) u :=
    HasDerivAt.const_rpow (by norm_num : (0 : ℝ) < 2) h1
  convert hfront.mul hback using 1
  field_simp [hu]

/-- Strict antitonicity of $u \mapsto 2^{a/u} - 1$ on $(0, \infty)$ for $a > 0$. -/
theorem strictAntiOn_rpowTwoDiv {a : ℝ} (ha : 0 < a) :
    StrictAntiOn (rpowTwoDiv a) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun u hu ↦ (hasDerivAt_rpowTwoDiv (ne_of_gt hu)).continuousAt.continuousWithinAt) ?_
  intro u hu
  rw [interior_Ioi] at hu
  rw [(hasDerivAt_rpowTwoDiv (ne_of_gt hu)).deriv]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : 0 < (2 : ℝ) ^ (a / u) := Real.rpow_pos_of_pos (by norm_num) _
  have hnum : 0 < a * Real.log 2 / u ^ 2 := div_pos (mul_pos ha hlog2) (sq_pos_of_pos hu)
  nlinarith

/-- Strict convexity of $u \mapsto 2^{a/u} - 1$ on $(0, \infty)$ for $a > 0$. -/
theorem strictConvexOn_rpowTwoDiv {a : ℝ} (ha : 0 < a) :
    StrictConvexOn ℝ (Ioi 0) (rpowTwoDiv a) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi 0)
    (fun u hu ↦ (hasDerivAt_rpowTwoDiv (ne_of_gt hu)).continuousAt.continuousWithinAt) ?_
  intro u hu
  have hu0 : u ≠ 0 := ne_of_gt hu
  have h1 : (Ioi (0 : ℝ)).EqOn (deriv (rpowTwoDiv a))
      (fun x : ℝ ↦ -(a * Real.log 2 / x ^ 2) * (2 : ℝ) ^ (a / x)) :=
    fun x hx ↦ (hasDerivAt_rpowTwoDiv (ne_of_gt hx)).deriv
  have h2 : deriv (deriv (rpowTwoDiv a)) u =
      (2 * a * Real.log 2 / u ^ 3 + (a * Real.log 2) ^ 2 / u ^ 4) * (2 : ℝ) ^ (a / u) := by
    rw [Filter.EventuallyEq.deriv_eq (h1.eventuallyEq_of_mem (Ioi_mem_nhds hu))]
    exact (hasDerivAt_rpowTwoDiv_deriv hu0).deriv
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, h2]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : 0 < (2 : ℝ) ^ (a / u) := Real.rpow_pos_of_pos (by norm_num) _
  have ht1 : 0 < 2 * a * Real.log 2 / u ^ 3 :=
    div_pos (mul_pos (mul_pos (by norm_num) ha) hlog2) (pow_pos hu 3)
  have ht2 : 0 < (a * Real.log 2) ^ 2 / u ^ 4 :=
    div_pos (sq_pos_of_pos (mul_pos ha hlog2)) (pow_pos hu 4)
  positivity

/-- Convexity of $u \mapsto 2^{a/u} - 1$ on $(0, \infty)$ for $a > 0$. -/
theorem convexOn_rpowTwoDiv {a : ℝ} (ha : 0 < a) :
    ConvexOn ℝ (Ioi 0) (rpowTwoDiv a) :=
  (strictConvexOn_rpowTwoDiv ha).convexOn

/-- The energy-delay product kernel $u \mapsto u(2^{a/u} - 1)$. -/
def mulRpowTwoDiv (a u : ℝ) : ℝ := u * ((2 : ℝ) ^ (a / u) - 1)

/-- Definitional unfolding of `mulRpowTwoDiv`. -/
theorem mulRpowTwoDiv_def (a u : ℝ) : mulRpowTwoDiv a u = u * ((2 : ℝ) ^ (a / u) - 1) := rfl

/-- Positivity of `mulRpowTwoDiv a u` for $a > 0$ and $u > 0$. -/
theorem mulRpowTwoDiv_pos {a u : ℝ} (ha : 0 < a) (hu : 0 < u) : 0 < mulRpowTwoDiv a u :=
  mul_pos hu (rpowTwoDiv_pos ha hu)

/-- First derivative of $u \mapsto u(2^{a/u} - 1)$ at $u \ne 0$. -/
theorem hasDerivAt_mulRpowTwoDiv {a u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (mulRpowTwoDiv a)
      ((2 : ℝ) ^ (a / u) - 1 - (a * Real.log 2 / u) * (2 : ℝ) ^ (a / u)) u := by
  have h := (hasDerivAt_id u).mul (hasDerivAt_rpowTwoDiv (a := a) hu)
  convert h using 1
  · ext x; simp [mulRpowTwoDiv, rpowTwoDiv]
  · simp [rpowTwoDiv]; field_simp [hu]; ring

/-- Second derivative of $u \mapsto u(2^{a/u} - 1)$ at $u \ne 0$. -/
theorem hasDerivAt_mulRpowTwoDiv_deriv {a u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ (2 : ℝ) ^ (a / x) - 1 - (a * Real.log 2 / x) * (2 : ℝ) ^ (a / x))
      (((a * Real.log 2) ^ 2 / u ^ 3) * (2 : ℝ) ^ (a / u)) u := by
  have hr : HasDerivAt (rpowTwoDiv a) (-(a * Real.log 2 / u ^ 2) * (2 : ℝ) ^ (a / u)) u :=
    hasDerivAt_rpowTwoDiv hu
  have hinv : HasDerivAt (fun x : ℝ ↦ a * Real.log 2 / x) (-(a * Real.log 2) / u ^ 2) u := by
    convert (hasDerivAt_inv hu).const_mul (a * Real.log 2) using 1
    · ext x; ring
    · ring
  have h1 : HasDerivAt (fun x : ℝ ↦ a / x) (-a / u ^ 2) u := by
    convert (hasDerivAt_inv hu).const_mul a using 1
    · ext x; ring
    · ring
  have hpow : HasDerivAt (fun x : ℝ ↦ (2 : ℝ) ^ (a / x))
      (Real.log 2 * (-a / u ^ 2) * (2 : ℝ) ^ (a / u)) u :=
    HasDerivAt.const_rpow (by norm_num : (0 : ℝ) < 2) h1
  have hprod := hinv.mul hpow
  convert hr.sub hprod using 1
  · ext x; simp [rpowTwoDiv]
  · field_simp [hu]; ring

/-- Strict antitonicity of $u \mapsto u(2^{a/u} - 1)$ on $(0, \infty)$ for $a > 0$. -/
theorem strictAntiOn_mulRpowTwoDiv {a : ℝ} (ha : 0 < a) :
    StrictAntiOn (mulRpowTwoDiv a) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun u hu ↦ (hasDerivAt_mulRpowTwoDiv (ne_of_gt hu)).continuousAt.continuousWithinAt) ?_
  intro u hu
  rw [interior_Ioi] at hu
  rw [(hasDerivAt_mulRpowTwoDiv (ne_of_gt hu)).deriv]
  set x : ℝ := a * Real.log 2 / u
  have hx : 0 < x := div_pos (mul_pos ha (Real.log_pos (by norm_num))) hu
  have hrpow : (2 : ℝ) ^ (a / u) = Real.exp x := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    dsimp [x]
    ring
  rw [hrpow]
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hexp_neg : -x + 1 < Real.exp (-x) := Real.add_one_lt_exp (neg_ne_zero.2 hx.ne')
  have hmul : Real.exp x * (-x + 1) < Real.exp x * Real.exp (-x) :=
    mul_lt_mul_of_pos_left hexp_neg hexp_pos
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  linarith

/-- Strict convexity of $u \mapsto u(2^{a/u} - 1)$ on $(0, \infty)$ for $a > 0$. -/
theorem strictConvexOn_mulRpowTwoDiv {a : ℝ} (ha : 0 < a) :
    StrictConvexOn ℝ (Ioi 0) (mulRpowTwoDiv a) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi 0)
    (fun u hu ↦ (hasDerivAt_mulRpowTwoDiv (ne_of_gt hu)).continuousAt.continuousWithinAt) ?_
  intro u hu
  have hu0 : u ≠ 0 := ne_of_gt hu
  have h1 : (Ioi (0 : ℝ)).EqOn (deriv (mulRpowTwoDiv a))
      (fun x : ℝ ↦ (2 : ℝ) ^ (a / x) - 1 - (a * Real.log 2 / x) * (2 : ℝ) ^ (a / x)) :=
    fun x hx ↦ (hasDerivAt_mulRpowTwoDiv (ne_of_gt hx)).deriv
  have h2 : deriv (deriv (mulRpowTwoDiv a)) u =
      ((a * Real.log 2) ^ 2 / u ^ 3) * (2 : ℝ) ^ (a / u) := by
    rw [Filter.EventuallyEq.deriv_eq (h1.eventuallyEq_of_mem (Ioi_mem_nhds hu))]
    exact (hasDerivAt_mulRpowTwoDiv_deriv hu0).deriv
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, h2]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : 0 < (2 : ℝ) ^ (a / u) := Real.rpow_pos_of_pos (by norm_num) _
  have hnum : 0 < (a * Real.log 2) ^ 2 / u ^ 3 :=
    div_pos (sq_pos_of_pos (mul_pos ha hlog2)) (pow_pos hu 3)
  positivity

/-- Convexity of $u \mapsto u(2^{a/u} - 1)$ on $(0, \infty)$ for $a > 0$. -/
theorem convexOn_mulRpowTwoDiv {a : ℝ} (ha : 0 < a) :
    ConvexOn ℝ (Ioi 0) (mulRpowTwoDiv a) :=
  (strictConvexOn_mulRpowTwoDiv ha).convexOn

/-! ### Bivariate Hessian quadratic form and joint strict convexity -/

/-- Scaled $2 \times 2$ Hessian quadratic form $(tb)^3 [v_1, v_2] H [v_1, v_2]^T$ for the
full-duplex orthogonal energy kernel $(t, b) \mapsto t b (2^{a/(tb)} - 1)$ with
$\alpha = 2^{a/(tb)}$. -/
def fdOrthoHopQuadForm (a t b v₁ v₂ : ℝ) : ℝ :=
  let α : ℝ := (2 : ℝ) ^ (a / (t * b))
  b ^ 2 * v₁ ^ 2 * a ^ 2 * (Real.log 2) ^ 2 * α +
    t ^ 2 * v₂ ^ 2 * a ^ 2 * (Real.log 2) ^ 2 * α +
    2 * v₁ * v₂ * ((t * b) ^ 3 * (α - 1) - t * b * α * a * Real.log 2 * (t * b - a * Real.log 2))

/-- Definitional unfolding of `fdOrthoHopQuadForm`. -/
theorem fdOrthoHopQuadForm_def (a t b v₁ v₂ : ℝ) :
    fdOrthoHopQuadForm a t b v₁ v₂ =
      b ^ 2 * v₁ ^ 2 * a ^ 2 * (Real.log 2) ^ 2 * (2 : ℝ) ^ (a / (t * b)) +
        t ^ 2 * v₂ ^ 2 * a ^ 2 * (Real.log 2) ^ 2 * (2 : ℝ) ^ (a / (t * b)) +
        2 * v₁ * v₂ * ((t * b) ^ 3 * ((2 : ℝ) ^ (a / (t * b)) - 1) -
          t * b * (2 : ℝ) ^ (a / (t * b)) * a * Real.log 2 * (t * b - a * Real.log 2)) := rfl

/-- Positive definiteness of `fdOrthoHopQuadForm`: for any $a > 0$, $t > 0$, $b > 0$, and
nonzero direction $(v_1, v_2) \ne (0, 0)$, the $2 \times 2$ Hessian quadratic form is strictly
positive. -/
theorem fdOrthoHopQuadForm_pos {a t b v₁ v₂ : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hb : 0 < b) (hv : (v₁, v₂) ≠ (0, 0)) :
    0 < fdOrthoHopQuadForm a t b v₁ v₂ := by
  rw [fdOrthoHopQuadForm_def]
  set u : ℝ := t * b
  set c : ℝ := a * Real.log 2
  set x : ℝ := c / u
  have hu : 0 < u := mul_pos ht hb
  have hc : 0 < c := mul_pos ha (Real.log_pos (by norm_num))
  have hx : 0 < x := div_pos hc hu
  have hrpow : (2 : ℝ) ^ (a / (t * b)) = Real.exp x := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    dsimp [x, c, u]
    ring
  rw [hrpow]
  set α : ℝ := Real.exp x
  have hα : 0 < α := Real.exp_pos x
  have hc_eq : c = x * u := (div_eq_iff hu.ne').1 rfl
  set M : ℝ := u ^ 3 * (α - 1) - u * α * c * (u - c)
  have hM_eq : M = u ^ 3 * (α - 1 - x * α + x ^ 2 * α) := by
    dsimp [M]
    rw [hc_eq]
    ring
  have hM_upper : M < u ^ 3 * (x ^ 2 * α) := by
    rw [hM_eq]
    refine mul_lt_mul_of_pos_left ?_ (pow_pos hu 3)
    have hexp_neg : -x + 1 < Real.exp (-x) := Real.add_one_lt_exp (neg_ne_zero.2 hx.ne')
    have hmul : α * (-x + 1) < α * Real.exp (-x) := mul_lt_mul_of_pos_left hexp_neg hα
    dsimp [α] at hmul
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  have hM_lower : -(u ^ 3 * (x ^ 2 * α)) < M := by
    rw [hM_eq]
    have hpos_u : 0 < u ^ 3 := pow_pos hu 3
    have hquad : 0 < 2 * x ^ 2 - x + 1 := by nlinarith [sq_nonneg (x - 1 / 2)]
    have hexp_gt : x + 1 < α := Real.add_one_lt_exp hx.ne'
    have hmul : (x + 1) * (2 * x ^ 2 - x + 1) < α * (2 * x ^ 2 - x + 1) :=
      mul_lt_mul_of_pos_right hexp_gt hquad
    have hpoly : 1 < (x + 1) * (2 * x ^ 2 - x + 1) := by
      have : (x + 1) * (2 * x ^ 2 - x + 1) = 1 + x ^ 2 + 2 * x ^ 3 := by ring
      have hcube : 0 < x ^ 3 := pow_pos hx 3
      nlinarith [sq_nonneg x]
    have hkey : 0 < α - 1 - x * α + 2 * x ^ 2 * α := by
      have : α * (2 * x ^ 2 - x + 1) - 1 = α - 1 - x * α + 2 * x ^ 2 * α := by ring
      linarith
    nlinarith
  have habs_M : |M| < u * c ^ 2 * α := by
    rw [abs_lt]
    have huc : u * c ^ 2 * α = u ^ 3 * (x ^ 2 * α) := by
      rw [hc_eq]
      ring
    rw [huc]
    exact ⟨hM_lower, hM_upper⟩
  have hgoal_eq :
      b ^ 2 * v₁ ^ 2 * a ^ 2 * (Real.log 2) ^ 2 * α +
        t ^ 2 * v₂ ^ 2 * a ^ 2 * (Real.log 2) ^ 2 * α +
        2 * v₁ * v₂ * ((t * b) ^ 3 * (α - 1) -
          t * b * α * a * Real.log 2 * (t * b - a * Real.log 2)) =
      (b ^ 2 * v₁ ^ 2 + t ^ 2 * v₂ ^ 2) * c ^ 2 * α + 2 * v₁ * v₂ * M := by
    dsimp [M, c, u]
    ring
  rw [hgoal_eq]
  by_cases hv12 : v₁ * v₂ = 0
  · have hsum_pos : 0 < b ^ 2 * v₁ ^ 2 + t ^ 2 * v₂ ^ 2 := by
      rcases mul_eq_zero.1 hv12 with rfl | rfl
      · have hv2 : v₂ ≠ 0 := fun h ↦ hv (by simp [h])
        positivity
      · have hv1 : v₁ ≠ 0 := fun h ↦ hv (by simp [h])
        positivity
    have h1 : 0 < (b ^ 2 * v₁ ^ 2 + t ^ 2 * v₂ ^ 2) * c ^ 2 * α := by positivity
    have h2 : 2 * v₁ * v₂ * M = 0 := by
      calc 2 * v₁ * v₂ * M = 2 * (v₁ * v₂) * M := by ring
        _ = 0 := by rw [hv12]; ring
    linarith
  · have habs_v : 0 < |v₁ * v₂| := abs_pos.2 hv12
    have hAMGM : 2 * |v₁ * v₂| * u ≤ b ^ 2 * v₁ ^ 2 + t ^ 2 * v₂ ^ 2 := by
      have hsq : 0 ≤ (|b * v₁| - |t * v₂|) ^ 2 := sq_nonneg _
      have hb_abs : |b * v₁| ^ 2 = b ^ 2 * v₁ ^ 2 := by rw [sq_abs]; ring
      have ht_abs : |t * v₂| ^ 2 = t ^ 2 * v₂ ^ 2 := by rw [sq_abs]; ring
      have hprod_abs : |b * v₁| * |t * v₂| = |v₁ * v₂| * u := by
        have hmul_eq : b * v₁ * (t * v₂) = (v₁ * v₂) * u := by dsimp [u]; ring
        rw [← abs_mul, hmul_eq, abs_mul, abs_of_pos hu]
      nlinarith
    have h1 : 2 * |v₁ * v₂| * (u * c ^ 2 * α) ≤
        (b ^ 2 * v₁ ^ 2 + t ^ 2 * v₂ ^ 2) * c ^ 2 * α := by
      have : 2 * |v₁ * v₂| * (u * c ^ 2 * α) = (2 * |v₁ * v₂| * u) * c ^ 2 * α := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAMGM (sq_nonneg c)) hα.le
    have h2 : -(2 * |v₁ * v₂| * |M|) ≤ 2 * v₁ * v₂ * M := by
      have hneg : -(2 * |v₁ * v₂ * M|) ≤ 2 * v₁ * v₂ * M := by
        linarith [neg_abs_le (v₁ * v₂ * M)]
      have habs_eq : |v₁ * v₂ * M| = |v₁ * v₂| * |M| := abs_mul _ _
      linarith
    have h3 : 2 * |v₁ * v₂| * |M| < 2 * |v₁ * v₂| * (u * c ^ 2 * α) :=
      mul_lt_mul_of_pos_left habs_M (by positivity)
    linarith

/-- Strict joint convexity of $(t, b) \mapsto t b (2^{a/(tb)} - 1)$ on
$(0, \infty) \times (0, \infty)$ for $a > 0$, proved via positive definiteness of the $2 \times 2$
Hessian along line segments. -/
theorem strictConvexOn_bivariateEnergy {a : ℝ} (ha : 0 < a) :
    StrictConvexOn ℝ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
      (fun p : ℝ × ℝ ↦ p.1 * p.2 * ((2 : ℝ) ^ (a / (p.1 * p.2)) - 1)) := by
  refine ⟨(convex_Ioi 0).prod (convex_Ioi 0), fun p hp q hq hpq c d hc hd hcd ↦ ?_⟩
  set v₁ : ℝ := q.1 - p.1
  set v₂ : ℝ := q.2 - p.2
  have hv_ne : (v₁, v₂) ≠ (0, 0) := by
    intro h0
    apply hpq
    ext
    · exact (sub_eq_zero.1 (congrArg Prod.fst h0)).symm
    · exact (sub_eq_zero.1 (congrArg Prod.snd h0)).symm
  let t : ℝ → ℝ := fun s ↦ p.1 + s * v₁
  let b : ℝ → ℝ := fun s ↦ p.2 + s * v₂
  let u : ℝ → ℝ := fun s ↦ t s * b s
  let u' : ℝ → ℝ := fun s ↦ v₁ * b s + t s * v₂
  let g : ℝ → ℝ := fun s ↦ mulRpowTwoDiv a (u s)
  let g' : ℝ → ℝ := fun s ↦
    ((2 : ℝ) ^ (a / u s) - 1 - (a * Real.log 2 / u s) * (2 : ℝ) ^ (a / u s)) * u' s
  have ht_deriv : ∀ s : ℝ, HasDerivAt t v₁ s := fun s ↦ by
    simpa [t] using ((hasDerivAt_id s).mul_const v₁).const_add p.1
  have hb_deriv : ∀ s : ℝ, HasDerivAt b v₂ s := fun s ↦ by
    simpa [b] using ((hasDerivAt_id s).mul_const v₂).const_add p.2
  have hu_deriv : ∀ s : ℝ, HasDerivAt u (u' s) s := fun s ↦
    (ht_deriv s).mul (hb_deriv s)
  have hu'_deriv : ∀ s : ℝ, HasDerivAt u' (2 * v₁ * v₂) s := fun s ↦ by
    convert ((hb_deriv s).const_mul v₁).add ((ht_deriv s).const_mul v₂) using 1
    · ext y; simp [u']; ring
    · ring
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, 0 < t s ∧ 0 < b s := by
    intro s hs
    have hcombo : (1 - s) • p + s • q = (t s, b s) := by
      ext <;> simp [t, b, v₁, v₂, smul_eq_mul] <;> ring
    have hpt : (t s, b s) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
      rw [← hcombo]
      exact ((convex_Ioi 0).prod (convex_Ioi 0)) hp hq (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
    exact hpt
  have hg_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' s) s := by
    intro s hs
    obtain ⟨hts, hbs⟩ := hmem s hs
    have hus : u s ≠ 0 := (mul_pos hts hbs).ne'
    exact (hasDerivAt_mulRpowTwoDiv hus).comp s (hu_deriv s)
  have hg'_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt g' (fdOrthoHopQuadForm a (t s) (b s) v₁ v₂ / (u s) ^ 3) s := by
    intro s hs
    obtain ⟨hts, hbs⟩ := hmem s hs
    have hus : u s ≠ 0 := (mul_pos hts hbs).ne'
    have h1 := (hasDerivAt_mulRpowTwoDiv_deriv (a := a) hus).comp s (hu_deriv s)
    have h2 := h1.mul (hu'_deriv s)
    convert h2 using 1
    · ext y; simp [g', Function.comp_apply, Pi.mul_apply]
    · rw [fdOrthoHopQuadForm_def]
      dsimp [u, u']
      field_simp [hus]
      ring
  have hg_strict : StrictConvexOn ℝ (Icc (0 : ℝ) 1) g := by
    refine strictConvexOn_of_deriv2_pos (convex_Icc 0 1)
      (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt) ?_
    intro s hs
    rw [interior_Icc] at hs
    have hs_icc : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
    obtain ⟨hts, hbs⟩ := hmem s hs_icc
    have hus_pos : 0 < u s := mul_pos hts hbs
    have h1 : (Icc (0 : ℝ) 1).EqOn (deriv g) g' := fun x hx ↦ (hg_deriv x hx).deriv
    have h2 : deriv (deriv g) s = fdOrthoHopQuadForm a (t s) (b s) v₁ v₂ / (u s) ^ 3 := by
      rw [Filter.EventuallyEq.deriv_eq (h1.eventuallyEq_of_mem (Icc_mem_nhds hs.1 hs.2))]
      exact (hg'_deriv s hs_icc).deriv
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, h2]
    exact div_pos (fdOrthoHopQuadForm_pos ha hts hbs hv_ne) (pow_pos hus_pos 3)
  have hg_ineq := hg_strict.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    zero_ne_one hc hd hcd
  have hg0 : g 0 = p.1 * p.2 * ((2 : ℝ) ^ (a / (p.1 * p.2)) - 1) := by
    simp [g, mulRpowTwoDiv, u, t, b]
  have hg1 : g 1 = q.1 * q.2 * ((2 : ℝ) ^ (a / (q.1 * q.2)) - 1) := by
    simp [g, mulRpowTwoDiv, u, t, b, v₁, v₂]
  have hgd : g (c • (0 : ℝ) + d • (1 : ℝ)) =
      (c • p + d • q).1 * (c • p + d • q).2 *
        ((2 : ℝ) ^ (a / ((c • p + d • q).1 * (c • p + d • q).2)) - 1) := by
    have h1 : (c • p + d • q).1 = t (c • (0 : ℝ) + d • (1 : ℝ)) := by
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, t, v₁]
      linear_combination (p.1) * hcd
    have h2 : (c • p + d • q).2 = b (c • (0 : ℝ) + d • (1 : ℝ)) := by
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, b, v₂]
      linear_combination (p.2) * hcd
    simp only [g, mulRpowTwoDiv, u, h1, h2]
  rw [hgd, hg0, hg1] at hg_ineq
  simpa [smul_eq_mul] using hg_ineq

/-- Strict joint convexity of the bivariate power kernel $(t, b) \mapsto b(2^{a/(tb)} - 1)$ on
$(0, \infty) \times (0, \infty)$ for $a > 0$, used for the nonlinear power constraints of
problem `(P2)` in Lemma 2. -/
theorem strictConvexOn_bivariatePower {a : ℝ} (ha : 0 < a) :
    StrictConvexOn ℝ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
      (fun p : ℝ × ℝ ↦ p.2 * ((2 : ℝ) ^ (a / (p.1 * p.2)) - 1)) := by
  refine ⟨(convex_Ioi 0).prod (convex_Ioi 0), fun p hp q hq hpq c d hc hd hcd ↦ ?_⟩
  set v₁ : ℝ := q.1 - p.1
  set v₂ : ℝ := q.2 - p.2
  have hv_ne : (v₁, v₂) ≠ (0, 0) := by
    intro h0
    apply hpq
    ext
    · exact (sub_eq_zero.1 (congrArg Prod.fst h0)).symm
    · exact (sub_eq_zero.1 (congrArg Prod.snd h0)).symm
  let t : ℝ → ℝ := fun s ↦ p.1 + s * v₁
  let b : ℝ → ℝ := fun s ↦ p.2 + s * v₂
  let u : ℝ → ℝ := fun s ↦ t s * b s
  let u' : ℝ → ℝ := fun s ↦ v₁ * b s + t s * v₂
  let g : ℝ → ℝ := fun s ↦ b s * rpowTwoDiv a (u s)
  let g' : ℝ → ℝ := fun s ↦
    v₂ * rpowTwoDiv a (u s) +
      b s * (-(a * Real.log 2 / (u s) ^ 2) * (2 : ℝ) ^ (a / u s)) * u' s
  let g'' : ℝ → ℝ := fun s ↦
    (a * Real.log 2 * (2 : ℝ) ^ (a / u s) / ((t s) ^ 3 * (b s) ^ 3)) *
      (2 * (b s) ^ 3 * v₁ ^ 2 + (a * Real.log 2 / t s) * (b s * v₁ + t s * v₂) ^ 2)
  have ht_deriv : ∀ s : ℝ, HasDerivAt t v₁ s := fun s ↦ by
    simpa [t] using ((hasDerivAt_id s).mul_const v₁).const_add p.1
  have hb_deriv : ∀ s : ℝ, HasDerivAt b v₂ s := fun s ↦ by
    simpa [b] using ((hasDerivAt_id s).mul_const v₂).const_add p.2
  have hu_deriv : ∀ s : ℝ, HasDerivAt u (u' s) s := fun s ↦
    (ht_deriv s).mul (hb_deriv s)
  have hu'_deriv : ∀ s : ℝ, HasDerivAt u' (2 * v₁ * v₂) s := fun s ↦ by
    convert ((hb_deriv s).const_mul v₁).add ((ht_deriv s).const_mul v₂) using 1
    · ext y; simp [u']; ring
    · ring
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, 0 < t s ∧ 0 < b s := by
    intro s hs
    have hcombo : (1 - s) • p + s • q = (t s, b s) := by
      ext <;> simp [t, b, v₁, v₂, smul_eq_mul] <;> ring
    have hpt : (t s, b s) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
      rw [← hcombo]
      exact ((convex_Ioi 0).prod (convex_Ioi 0)) hp hq (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
    exact hpt
  have hg_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' s) s := by
    intro s hs
    obtain ⟨hts, hbs⟩ := hmem s hs
    have hus : u s ≠ 0 := (mul_pos hts hbs).ne'
    have hcomp := (hasDerivAt_rpowTwoDiv (a := a) hus).comp s (hu_deriv s)
    convert (hb_deriv s).mul hcomp using 1
    · ext y; simp [g, Function.comp_apply, Pi.mul_apply]
    · simp [g']; ring
  have hg'_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g' (g'' s) s := by
    intro s hs
    obtain ⟨hts, hbs⟩ := hmem s hs
    have hts0 : t s ≠ 0 := hts.ne'
    have hbs0 : b s ≠ 0 := hbs.ne'
    have hus : u s ≠ 0 := (mul_pos hts hbs).ne'
    have h1 := ((hasDerivAt_rpowTwoDiv (a := a) hus).comp s (hu_deriv s)).const_mul v₂
    have h2 := ((hasDerivAt_rpowTwoDiv_deriv (a := a) hus).comp s (hu_deriv s))
    have h3 := ((hb_deriv s).mul h2).mul (hu'_deriv s)
    convert h1.add h3 using 1
    · ext y
      simp only [g', Function.comp_apply, Pi.add_apply, Pi.mul_apply]
    · simp only [g'', u, u', Function.comp_apply, Pi.mul_apply]
      field_simp [hts0, hbs0, hus]
      ring
  have hg_strict : StrictConvexOn ℝ (Icc (0 : ℝ) 1) g := by
    refine strictConvexOn_of_deriv2_pos (convex_Icc 0 1)
      (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt) ?_
    intro s hs
    rw [interior_Icc] at hs
    have hs_icc : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
    obtain ⟨hts, hbs⟩ := hmem s hs_icc
    have h1 : (Icc (0 : ℝ) 1).EqOn (deriv g) g' := fun x hx ↦ (hg_deriv x hx).deriv
    have h2 : deriv (deriv g) s = g'' s := by
      rw [Filter.EventuallyEq.deriv_eq (h1.eventuallyEq_of_mem (Icc_mem_nhds hs.1 hs.2))]
      exact (hg'_deriv s hs_icc).deriv
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, h2]
    dsimp [g'']
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpow : 0 < (2 : ℝ) ^ (a / u s) := Real.rpow_pos_of_pos (by norm_num) _
    have hfront : 0 < a * Real.log 2 * (2 : ℝ) ^ (a / u s) / ((t s) ^ 3 * (b s) ^ 3) :=
      div_pos (mul_pos (mul_pos ha hlog2) hpow) (mul_pos (pow_pos hts 3) (pow_pos hbs 3))
    have hback :
        0 < 2 * (b s) ^ 3 * v₁ ^ 2 + (a * Real.log 2 / t s) * (b s * v₁ + t s * v₂) ^ 2 := by
      by_cases hv1 : v₁ = 0
      · rw [hv1]
        have hv2 : v₂ ≠ 0 := fun h ↦ hv_ne (by simp [hv1, h])
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
        have hct : 0 < a * Real.log 2 / t s := div_pos (mul_pos ha hlog2) hts
        positivity
      · have hpos1 : 0 < 2 * (b s) ^ 3 * v₁ ^ 2 := by positivity
        have hct : 0 < a * Real.log 2 / t s := div_pos (mul_pos ha hlog2) hts
        have hnonneg2 : 0 ≤ (a * Real.log 2 / t s) * (b s * v₁ + t s * v₂) ^ 2 := by positivity
        linarith
    exact mul_pos hfront hback
  have hg_ineq := hg_strict.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    zero_ne_one hc hd hcd
  have hg0 : g 0 = p.2 * ((2 : ℝ) ^ (a / (p.1 * p.2)) - 1) := by
    simp [g, rpowTwoDiv, u, t, b]
  have hg1 : g 1 = q.2 * ((2 : ℝ) ^ (a / (q.1 * q.2)) - 1) := by
    simp [g, rpowTwoDiv, u, t, b, v₁, v₂]
  have hgd : g (c • (0 : ℝ) + d • (1 : ℝ)) =
      (c • p + d • q).2 * ((2 : ℝ) ^ (a / ((c • p + d • q).1 * (c • p + d • q).2)) - 1) := by
    have h1 : (c • p + d • q).1 = t (c • (0 : ℝ) + d • (1 : ℝ)) := by
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, t, v₁]
      linear_combination (p.1) * hcd
    have h2 : (c • p + d • q).2 = b (c • (0 : ℝ) + d • (1 : ℝ)) := by
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, b, v₂]
      linear_combination (p.2) * hcd
    simp only [g, rpowTwoDiv, u, h1, h2]
  rw [hgd, hg0, hg1] at hg_ineq
  simpa [smul_eq_mul] using hg_ineq

/-! ### Product of positive, decreasing, convex functions (Lemma 3) -/

/-- Any two antitone functions on a set `S` monovary on `S`. -/
theorem antitoneOn_monovaryOn {α : Type*} [LinearOrder α] {S : Set α} {f g : α → ℝ}
    (hf : AntitoneOn f S) (hg : AntitoneOn g S) : MonovaryOn f g S := by
  intro x hx y hy hxy
  by_cases hle : x ≤ y
  · exact absurd (hg hx hy hle) (not_le.2 hxy)
  · push Not at hle
    exact hf hy hx hle.le

/-- The product of two nonnegative, antitone, convex functions on a convex set `S ⊆ ℝ` is
nonnegative, antitone, and convex on `S`. -/
theorem convexOn_mul_of_antitoneOn {S : Set ℝ} {f g : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ S f) (hg_conv : ConvexOn ℝ S g)
    (hf_nonneg : ∀ x ∈ S, 0 ≤ f x) (hg_nonneg : ∀ x ∈ S, 0 ≤ g x)
    (hf_anti : AntitoneOn f S) (hg_anti : AntitoneOn g S) :
    (∀ x ∈ S, 0 ≤ (f * g) x) ∧ AntitoneOn (f * g) S ∧ ConvexOn ℝ S (f * g) := by
  refine ⟨fun x hx ↦ mul_nonneg (hf_nonneg x hx) (hg_nonneg x hx), ?_, ?_⟩
  · intro x hx y hy hxy
    exact mul_le_mul (hf_anti hx hy hxy) (hg_anti hx hy hxy) (hg_nonneg y hy) (hf_nonneg x hx)
  · exact hf_conv.mul hg_conv hf_nonneg hg_nonneg (antitoneOn_monovaryOn hf_anti hg_anti)

/-- Second-derivative product rule and strict convexity criterion for Lemma 3: if $f, g$ are
positive on an open convex set $D \subseteq \mathbb{R}$ with $f' < 0$, $g' < 0$, $f'' \ge 0$, and
$g'' \ge 0$ on $D$, then $(fg)'' = f''g + fg'' + 2f'g' > 0$ and $f \cdot g$ is strictly convex
on $D$. -/
theorem strictConvexOn_mul_of_deriv2 {D : Set ℝ} (hD : Convex ℝ D) (hD_open : IsOpen D)
    {f g f' g' f'' g'' : ℝ → ℝ}
    (hf' : ∀ x ∈ D, HasDerivAt f (f' x) x) (hg' : ∀ x ∈ D, HasDerivAt g (g' x) x)
    (hf'' : ∀ x ∈ D, HasDerivAt f' (f'' x) x) (hg'' : ∀ x ∈ D, HasDerivAt g' (g'' x) x)
    (hf_pos : ∀ x ∈ D, 0 < f x) (hg_pos : ∀ x ∈ D, 0 < g x)
    (hf'_neg : ∀ x ∈ D, f' x < 0) (hg'_neg : ∀ x ∈ D, g' x < 0)
    (hf''_nonneg : ∀ x ∈ D, 0 ≤ f'' x) (hg''_nonneg : ∀ x ∈ D, 0 ≤ g'' x) :
    StrictConvexOn ℝ D (f * g) := by
  refine strictConvexOn_of_deriv2_pos' hD
    (fun x hx ↦ ((hf' x hx).mul (hg' x hx)).continuousAt.continuousWithinAt) ?_
  intro x hx
  have h1 : D.EqOn (deriv (f * g)) (fun y ↦ f' y * g y + f y * g' y) :=
    fun y hy ↦ ((hf' y hy).mul (hg' y hy)).deriv
  have hprod_deriv : HasDerivAt (fun y ↦ f' y * g y + f y * g' y)
      (f'' x * g x + f x * g'' x + 2 * f' x * g' x) x := by
    have hA := (hf'' x hx).mul (hg' x hx)
    have hB := (hf' x hx).mul (hg'' x hx)
    convert hA.add hB using 1
    ring
  have h2 : deriv (deriv (f * g)) x = f'' x * g x + f x * g'' x + 2 * f' x * g' x := by
    rw [Filter.EventuallyEq.deriv_eq (h1.eventuallyEq_of_mem (hD_open.mem_nhds hx))]
    exact hprod_deriv.deriv
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, h2]
  have hfx := hf_pos x hx
  have hgx := hg_pos x hx
  have hf'x := hf'_neg x hx
  have hg'x := hg'_neg x hx
  have hf''x := hf''_nonneg x hx
  have hg''x := hg''_nonneg x hx
  have ht1 : 0 ≤ f'' x * g x := mul_nonneg hf''x hgx.le
  have ht2 : 0 ≤ f x * g'' x := mul_nonneg hfx.le hg''x
  have ht3 : 0 < 2 * f' x * g' x := by nlinarith
  linarith

end Papers.arxiv_2401_06908
