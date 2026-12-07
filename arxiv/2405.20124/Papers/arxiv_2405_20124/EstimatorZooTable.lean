module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Man-Chung Yue, Yves Rychener, Daniel Kuhn,
   Viet Anh Nguyen, "A Geometric Unification of Distributionally Robust Covariance Estimators:
   Shrinking the Spectrum by Inflating the Ambiguity Set", arXiv:2405.20124 (v3),
   https://arxiv.org/abs/2405.20124. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Papers.arxiv_2405_20124.MasterTheorem
public import Papers.arxiv_2405_20124.Rearrangement

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed-Form Eigenvalue Maps for Table 2 Covariance Shrinkage Estimators

This module defines the closed-form eigenvalue shrinkage maps $s(\gamma, b)$ for all seven
structured divergences in Table 2 of Yue–Rychener–Kuhn–Nguyen (`arXiv:2405.20124`), proves that
they coincide with `eigenvalueMap (genDiv k) γ b` for $\gamma > 0$
and $b > 0$ given convexity/smoothness of `genDiv k`, proves the Lambert $W$ square-root identity
for the Fisher–Rao shrinkage map, and establishes counterexamples documenting the two typographical
errors in Table 2 (Quadratic and Symmetrized Stein). All results are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2405_20124.klEigMap`, `Papers.arxiv_2405_20124.wassEigMap`,
  `Papers.arxiv_2405_20124.frEigMap`, `Papers.arxiv_2405_20124.invSteinEigMap`,
  `Papers.arxiv_2405_20124.symmSteinEigMap`, `Papers.arxiv_2405_20124.quadEigMap`,
  `Papers.arxiv_2405_20124.weightedQuadEigMap`, `Papers.arxiv_2405_20124.tableAEigMap`:
  closed-form Table 2 eigenvalue shrinkage maps.
- `Papers.arxiv_2405_20124.frEigMap_eq_sqrt`: equivalence of the exponential and square-root
  Lambert $W$ forms of the Fisher–Rao eigenvalue map.
- `Papers.arxiv_2405_20124.eigenvalueMap_genDiv_eq_tableAEigMap_of_conv`: identification of
  `eigenvalueMap (genDiv k) γ b` with `tableAEigMap k γ b` for every `k : DivergenceKind`.
- `Papers.arxiv_2405_20124.erratum_table_a_quadratic_counterexample`,
  `Papers.arxiv_2405_20124.erratum_table_a_symmStein_counterexample`: refutations of the literal
  Table 2 formulas for the Quadratic and Symmetrized Stein divergences.

## Source correspondence

- `main.tex`: Table 2 (`\label{table:a}`, lines 581–601),
  `\eqref{eq:KL-xiopt}`, `\eqref{eq:Wass-xiopt}`, `\eqref{eq:FR-xiopt}`, and
  `\eqref{eq:FR_a_proof_1}`.

## Formalization Notes

- In Table 2 (`\label{table:a}`, `main.tex:596`), the Quadratic / Squared Frobenius eigenvalue map
  is printed as $b / (\gamma + b)$ instead of $\gamma b / (\gamma + 1)$.
- In Table 2 (`\label{table:a}`, `main.tex:592`), the Symmetrized Stein / Jeffreys eigenvalue map
  omits the cube-root exponents $(\cdot)^{1/3}$ on the Cardano radical terms and writes
  $108(\gamma^2 b^8 - 3(\gamma b)^4)$ instead of $108 \gamma^2 b^8 - \gamma^4 b^4$ (moreover
  requiring the trigonometric branch when $\gamma^2 > 108 b^4$).
-/

public section

namespace Papers.arxiv_2405_20124

open Finset Filter Topology

noncomputable section

/-! ### 1. Closed-Form Table 2 Eigenvalue Maps -/

/-- Closed-form eigenvalue shrinkage map for the Kullback–Leibler divergence:
`(-γ + √(γ² + 16 b² γ)) / (8 b)`. -/
def klEigMap (γ b : ℝ) : ℝ :=
  (-γ + Real.sqrt (γ ^ 2 + 16 * b ^ 2 * γ)) / (8 * b)

theorem klEigMap_def (γ b : ℝ) :
    klEigMap γ b = (-γ + Real.sqrt (γ ^ 2 + 16 * b ^ 2 * γ)) / (8 * b) := by rfl

/-- Closed-form eigenvalue shrinkage map for the Wasserstein divergence:
`(w^(1/3) - (γ/6) w^(-1/3))²` where `w = (γ/4)(√b + √(b + 2γ/27))`. -/
def wassEigMap (γ b : ℝ) : ℝ :=
  let w := (γ / 4) * (Real.sqrt b + Real.sqrt (b + 2 / 27 * γ))
  (w ^ (1 / 3 : ℝ) - (γ / 6) * w ^ (-(1 / 3 : ℝ))) ^ 2

theorem wassEigMap_def (γ b : ℝ) :
    wassEigMap γ b =
      let w := (γ / 4) * (Real.sqrt b + Real.sqrt (b + 2 / 27 * γ))
      (w ^ (1 / 3 : ℝ) - (γ / 6) * w ^ (-(1 / 3 : ℝ))) ^ 2 := by rfl

/-- Closed-form eigenvalue shrinkage map for the Fisher–Rao divergence:
`b * exp (-(1/2) * W₀(2 b² / γ))`. -/
def frEigMap (γ b : ℝ) : ℝ :=
  b * Real.exp (-(1 / 2 : ℝ) * Real.lambertW (2 * b ^ 2 / γ))

theorem frEigMap_def (γ b : ℝ) :
    frEigMap γ b = b * Real.exp (-(1 / 2 : ℝ) * Real.lambertW (2 * b ^ 2 / γ)) := by rfl

/-- Closed-form eigenvalue shrinkage map for the Inverse Stein divergence. -/
def invSteinEigMap (γ b : ℝ) : ℝ :=
  let M := Real.sqrt (3 * γ ^ 2 * (27 * b ^ 2 + γ)) + 9 * γ * b
  (3 ^ (1 / 3 : ℝ) * M ^ (2 / 3 : ℝ) - 3 ^ (2 / 3 : ℝ) * γ) / (6 * M ^ (1 / 3 : ℝ))

theorem invSteinEigMap_def (γ b : ℝ) :
    invSteinEigMap γ b =
      let M := Real.sqrt (3 * γ ^ 2 * (27 * b ^ 2 + γ)) + 9 * γ * b
      (3 ^ (1 / 3 : ℝ) * M ^ (2 / 3 : ℝ) - 3 ^ (2 / 3 : ℝ) * γ) / (6 * M ^ (1 / 3 : ℝ)) := by rfl

/-- Closed-form eigenvalue shrinkage map for the Symmetrized Stein (Jeffreys) divergence,
using Cardano's radical formula when `γ² ≤ 108 b⁴` and Viète's trigonometric branch when
`108 b⁴ < γ²`. -/
def symmSteinEigMap (γ b : ℝ) : ℝ :=
  if γ ^ 2 ≤ 108 * b ^ 4 then
    let U := (216 * γ * b ^ 4 - γ ^ 3 +
      12 * Real.sqrt (3 * (108 * γ ^ 2 * b ^ 8 - γ ^ 4 * b ^ 4))) ^ (1 / 3 : ℝ)
    (U + γ ^ 2 / U - γ) / (12 * b)
  else
    (2 * γ * Real.cos ((1 / 3 : ℝ) * Real.arccos (216 * b ^ 4 / γ ^ 2 - 1)) - γ) / (12 * b)

theorem symmSteinEigMap_def (γ b : ℝ) :
    symmSteinEigMap γ b =
      if γ ^ 2 ≤ 108 * b ^ 4 then
        let U := (216 * γ * b ^ 4 - γ ^ 3 +
          12 * Real.sqrt (3 * (108 * γ ^ 2 * b ^ 8 - γ ^ 4 * b ^ 4))) ^ (1 / 3 : ℝ)
        (U + γ ^ 2 / U - γ) / (12 * b)
      else
        (2 * γ * Real.cos ((1 / 3 : ℝ) * Real.arccos (216 * b ^ 4 / γ ^ 2 - 1)) - γ) /
          (12 * b) := by rfl

/-- Closed-form eigenvalue shrinkage map for the Quadratic (Squared Frobenius) divergence:
`γ * b / (γ + 1)`. -/
def quadEigMap (γ b : ℝ) : ℝ := γ * b / (γ + 1)

theorem quadEigMap_def (γ b : ℝ) : quadEigMap γ b = γ * b / (γ + 1) := by rfl

/-- Closed-form eigenvalue shrinkage map for the Weighted Quadratic divergence:
`γ * b / (γ + b)`. -/
def weightedQuadEigMap (γ b : ℝ) : ℝ := γ * b / (γ + b)

theorem weightedQuadEigMap_def (γ b : ℝ) : weightedQuadEigMap γ b = γ * b / (γ + b) := by rfl

/-- Unified closed-form Table 2 eigenvalue shrinkage map indexed by `k : DivergenceKind`. -/
def tableAEigMap (k : DivergenceKind) (γ b : ℝ) : ℝ :=
  match k with
  | .kl => klEigMap γ b
  | .wasserstein => wassEigMap γ b
  | .fisherRao => frEigMap γ b
  | .inverseStein => invSteinEigMap γ b
  | .symmStein => symmSteinEigMap γ b
  | .quadratic => quadEigMap γ b
  | .weightedQuadratic => weightedQuadEigMap γ b

theorem tableAEigMap_def (k : DivergenceKind) (γ b : ℝ) :
    tableAEigMap k γ b =
      match k with
      | .kl => klEigMap γ b
      | .wasserstein => wassEigMap γ b
      | .fisherRao => frEigMap γ b
      | .inverseStein => invSteinEigMap γ b
      | .symmStein => symmSteinEigMap γ b
      | .quadratic => quadEigMap γ b
      | .weightedQuadratic => weightedQuadEigMap γ b := by rfl

@[simp] theorem tableAEigMap_kl (γ b : ℝ) : tableAEigMap .kl γ b = klEigMap γ b := by rfl
@[simp] theorem tableAEigMap_wasserstein (γ b : ℝ) :
    tableAEigMap .wasserstein γ b = wassEigMap γ b := by rfl
@[simp] theorem tableAEigMap_fisherRao (γ b : ℝ) :
    tableAEigMap .fisherRao γ b = frEigMap γ b := by rfl
@[simp] theorem tableAEigMap_inverseStein (γ b : ℝ) :
    tableAEigMap .inverseStein γ b = invSteinEigMap γ b := by rfl
@[simp] theorem tableAEigMap_symmStein (γ b : ℝ) :
    tableAEigMap .symmStein γ b = symmSteinEigMap γ b := by rfl
@[simp] theorem tableAEigMap_quadratic (γ b : ℝ) :
    tableAEigMap .quadratic γ b = quadEigMap γ b := by rfl
@[simp] theorem tableAEigMap_weightedQuadratic (γ b : ℝ) :
    tableAEigMap .weightedQuadratic γ b = weightedQuadEigMap γ b := by rfl

/-- Equivalence of the exponential and square-root Lambert $W$ representations of the Fisher–Rao
eigenvalue map for $\gamma > 0$ and $b \ge 0$. -/
theorem frEigMap_eq_sqrt {γ b : ℝ} (hγ : 0 < γ) (hb : 0 ≤ b) :
    frEigMap γ b = Real.sqrt (γ / 2 * Real.lambertW (2 * b ^ 2 / γ)) := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [frEigMap_def, Real.lambertW_zero]
  · set t := 2 * b ^ 2 / γ
    have ht : 0 < t := div_pos (mul_pos two_pos (sq_pos_of_pos hb_pos)) hγ
    have hmul := Real.lambertW_mul_exp (by linarith [Real.exp_pos (-1)] : -Real.exp (-1) ≤ t)
    have hexp_sq : Real.exp (-(1 / 2 : ℝ) * Real.lambertW t) ^ 2 = Real.exp (-Real.lambertW t) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hsq : frEigMap γ b ^ 2 = γ / 2 * Real.lambertW t := by
      rw [frEigMap_def, mul_pow, hexp_sq, Real.exp_neg]
      have hexp_pos : 0 < Real.exp (Real.lambertW t) := Real.exp_pos _
      calc b ^ 2 * (Real.exp (Real.lambertW t))⁻¹
          = (γ / 2) * ((2 * b ^ 2 / γ) * (Real.exp (Real.lambertW t))⁻¹) := by
            field_simp [hγ.ne']
        _ = (γ / 2) * ((Real.lambertW t * Real.exp (Real.lambertW t)) *
              (Real.exp (Real.lambertW t))⁻¹) := by rw [hmul]
        _ = γ / 2 * Real.lambertW t := by field_simp [hexp_pos.ne']
    have hnn : 0 ≤ frEigMap γ b := by rw [frEigMap_def]; positivity
    rw [← Real.sqrt_sq hnn, hsq]

/-! ### 2. First-Order Derivatives of Scalar Generators -/

private lemma deriv_dReal_eq_of_eventually {k : DivergenceKind} {a b : ℝ}
    (g : ℝ → ℝ) (g' : ℝ) (heq : ∀ᶠ x in 𝓝 a, dReal (genDiv k) x b = g x)
    (hg : HasDerivAt g g' a) :
    deriv (fun x ↦ dReal (genDiv k) x b) a = g' :=
  (Filter.EventuallyEq.deriv_eq heq).trans hg.deriv

private lemma deriv_dReal_kl {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    deriv (fun x ↦ dReal (genDiv .kl) x b) a = (1 / 2 : ℝ) * (1 / b - 1 / a) := by
  have hev : ∀ᶠ x in 𝓝 a,
      dReal (genDiv .kl) x b = (1 / 2 : ℝ) * (x / b - 1 - Real.log (x / b)) := by
    filter_upwards [isOpen_Ioi.mem_nhds ha] with x hx
    rw [dReal_def, genDiv_kl hx hb, WithTop.untopD_coe]
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / b) ((1 * b - a * 0) / b ^ 2) a :=
    (hasDerivAt_id' a).fun_div (hasDerivAt_const a b) hb.ne'
  have hdiv' : HasDerivAt (fun x : ℝ ↦ x / b) (1 / b) a := by
    convert hdiv using 1; field_simp [hb.ne']; ring
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (x / b)) ((1 / b) / (a / b)) a :=
    hdiv'.log (div_pos ha hb).ne'
  have hg : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (x / b - 1 - Real.log (x / b)))
      ((1 / 2 : ℝ) * (1 / b - 1 / a)) a := by
    have hsub := ((hdiv'.fun_sub (hasDerivAt_const a (1 : ℝ))).fun_sub hlog)
    have hmul := (hasDerivAt_const a (1 / 2 : ℝ)).fun_mul hsub
    convert hmul using 1
    field_simp [ha.ne', hb.ne']; ring
  exact deriv_dReal_eq_of_eventually _ _ hev hg

private lemma deriv_dReal_wasserstein {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    deriv (fun x ↦ dReal (genDiv .wasserstein) x b) a = 1 - Real.sqrt (b / a) := by
  have hev : ∀ᶠ x in 𝓝 a,
      dReal (genDiv .wasserstein) x b = x + b - 2 * Real.sqrt (x * b) := by
    filter_upwards [isOpen_Ioi.mem_nhds ha] with x hx
    rw [dReal_def, genDiv_wasserstein hx.le hb.le, WithTop.untopD_coe]
  have hmul : HasDerivAt (fun x : ℝ ↦ x * b) (1 * b + a * 0) a :=
    (hasDerivAt_id' a).fun_mul (hasDerivAt_const a b)
  have hmul' : HasDerivAt (fun x : ℝ ↦ x * b) b a := by simpa using hmul
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x * b)) (b / (2 * Real.sqrt (a * b))) a :=
    hmul'.sqrt (mul_pos ha hb).ne'
  have htwo : HasDerivAt (fun x : ℝ ↦ 2 * Real.sqrt (x * b))
      (0 * Real.sqrt (a * b) + 2 * (b / (2 * Real.sqrt (a * b)))) a :=
    (hasDerivAt_const a (2 : ℝ)).fun_mul hsqrt
  have hg : HasDerivAt (fun x : ℝ ↦ x + b - 2 * Real.sqrt (x * b)) (1 - Real.sqrt (b / a)) a := by
    have hsub := ((hasDerivAt_id' a).fun_add (hasDerivAt_const a b)).fun_sub htwo
    convert hsub using 1
    rw [Real.sqrt_div hb.le, Real.sqrt_mul ha.le]
    have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
    calc 1 - Real.sqrt b / Real.sqrt a
        = 1 + 0 - (0 * (Real.sqrt a * Real.sqrt b) +
            2 * (Real.sqrt b * Real.sqrt b / (2 * (Real.sqrt a * Real.sqrt b)))) := by
          field_simp [hsa, hsb]; ring
      _ = 1 + 0 - (0 * (Real.sqrt a * Real.sqrt b) +
            2 * (b / (2 * (Real.sqrt a * Real.sqrt b)))) := by
          rw [Real.mul_self_sqrt hb.le]
  exact deriv_dReal_eq_of_eventually _ _ hev hg

private lemma deriv_dReal_fisherRao {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    deriv (fun x ↦ dReal (genDiv .fisherRao) x b) a = 2 * Real.log (a / b) / a := by
  have hev : ∀ᶠ x in 𝓝 a, dReal (genDiv .fisherRao) x b = Real.log (x / b) ^ 2 := by
    filter_upwards [isOpen_Ioi.mem_nhds ha] with x hx
    rw [dReal_def, genDiv_fisherRao hx hb, WithTop.untopD_coe]
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / b) (1 / b) a := by
    convert (hasDerivAt_id' a).fun_div (hasDerivAt_const a b) hb.ne' using 1
    field_simp [hb.ne']; ring
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (x / b)) ((1 / b) / (a / b)) a :=
    hdiv.log (div_pos ha hb).ne'
  have hg : HasDerivAt (fun x : ℝ ↦ Real.log (x / b) ^ 2) (2 * Real.log (a / b) / a) a := by
    convert hlog.fun_pow 2 using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [ha.ne', hb.ne']
  exact deriv_dReal_eq_of_eventually _ _ hev hg

private lemma deriv_dReal_inverseStein {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    deriv (fun x ↦ dReal (genDiv .inverseStein) x b) a = (1 / 2 : ℝ) * (-b / a ^ 2 + 1 / a) := by
  have hev : ∀ᶠ x in 𝓝 a,
      dReal (genDiv .inverseStein) x b = (1 / 2 : ℝ) * (b / x - 1 - Real.log (b / x)) := by
    filter_upwards [isOpen_Ioi.mem_nhds ha] with x hx
    rw [dReal_def, genDiv_inverseStein hx hb, WithTop.untopD_coe]
  have hdiv : HasDerivAt (fun x : ℝ ↦ b / x) (-b / a ^ 2) a := by
    convert (hasDerivAt_const a b).fun_div (hasDerivAt_id' a) ha.ne' using 1
    ring
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (b / x)) ((-b / a ^ 2) / (b / a)) a :=
    hdiv.log (div_pos hb ha).ne'
  have hg : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (b / x - 1 - Real.log (b / x)))
      ((1 / 2 : ℝ) * (-b / a ^ 2 + 1 / a)) a := by
    have hsub := (hdiv.fun_sub (hasDerivAt_const a (1 : ℝ))).fun_sub hlog
    convert (hasDerivAt_const a (1 / 2 : ℝ)).fun_mul hsub using 1
    field_simp [ha.ne', hb.ne']
    ring
  exact deriv_dReal_eq_of_eventually _ _ hev hg

private lemma deriv_dReal_symmStein {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    deriv (fun x ↦ dReal (genDiv .symmStein) x b) a = (1 / 2 : ℝ) * (-b / a ^ 2 + 1 / b) := by
  have hev : ∀ᶠ x in 𝓝 a,
      dReal (genDiv .symmStein) x b = (1 / 2 : ℝ) * (b / x + x / b - 2) := by
    filter_upwards [isOpen_Ioi.mem_nhds ha] with x hx
    rw [dReal_def, genDiv_symmStein hx hb, WithTop.untopD_coe]
  have h1 : HasDerivAt (fun x : ℝ ↦ b / x) (-b / a ^ 2) a := by
    convert (hasDerivAt_const a b).fun_div (hasDerivAt_id' a) ha.ne' using 1
    ring
  have h2 : HasDerivAt (fun x : ℝ ↦ x / b) (1 / b) a := by
    convert (hasDerivAt_id' a).fun_div (hasDerivAt_const a b) hb.ne' using 1
    field_simp [hb.ne']; ring
  have hg : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (b / x + x / b - 2))
      ((1 / 2 : ℝ) * (-b / a ^ 2 + 1 / b)) a := by
    have hsub := (h1.fun_add h2).fun_sub (hasDerivAt_const a (2 : ℝ))
    convert (hasDerivAt_const a (1 / 2 : ℝ)).fun_mul hsub using 1
    ring
  exact deriv_dReal_eq_of_eventually _ _ hev hg

private lemma deriv_dReal_quadratic {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    deriv (fun x ↦ dReal (genDiv .quadratic) x b) a = 2 * (a - b) := by
  have hev : ∀ᶠ x in 𝓝 a, dReal (genDiv .quadratic) x b = (x - b) ^ 2 := by
    filter_upwards [isOpen_Ioi.mem_nhds ha] with x hx
    rw [dReal_def, genDiv_quadratic hx.le hb.le, WithTop.untopD_coe]
  have hg : HasDerivAt (fun x : ℝ ↦ (x - b) ^ 2) (2 * (a - b)) a := by
    convert ((hasDerivAt_id' a).fun_sub (hasDerivAt_const a b)).fun_pow 2 using 1
    ring
  exact deriv_dReal_eq_of_eventually _ _ hev hg

private lemma deriv_dReal_weightedQuadratic {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    deriv (fun x ↦ dReal (genDiv .weightedQuadratic) x b) a = 2 * (a - b) / b := by
  have hev : ∀ᶠ x in 𝓝 a, dReal (genDiv .weightedQuadratic) x b = (x - b) ^ 2 / b := by
    filter_upwards [isOpen_Ioi.mem_nhds ha] with x hx
    rw [dReal_def, genDiv_weightedQuadratic hx.le hb, WithTop.untopD_coe]
  have hnum : HasDerivAt (fun x : ℝ ↦ (x - b) ^ 2) (2 * (a - b)) a := by
    convert ((hasDerivAt_id' a).fun_sub (hasDerivAt_const a b)).fun_pow 2 using 1
    ring
  have hg : HasDerivAt (fun x : ℝ ↦ (x - b) ^ 2 / b) (2 * (a - b) / b) a := by
    convert hnum.fun_div (hasDerivAt_const a b) hb.ne' using 1
    field_simp [hb.ne']
    ring
  exact deriv_dReal_eq_of_eventually _ _ hev hg

/-! ### 3. Verification of Each Table 2 Closed Form -/

private lemma rpow_one_third_cubed {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma rpow_two_third_eq_sq {x : ℝ} (hx : 0 ≤ x) :
    x ^ (2 / 3 : ℝ) = (x ^ (1 / 3 : ℝ)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma pow_three_rpow_one_third {x : ℝ} (hx : 0 ≤ x) :
    (x ^ 3) ^ (1 / 3 : ℝ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma pow_six_rpow_one_third {x : ℝ} (hx : 0 ≤ x) :
    (x ^ 6) ^ (1 / 3 : ℝ) = x ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_natCast]
  norm_num

private lemma klEigMap_mem_and_foc {γ b : ℝ} (hγ : 0 < γ) (hb : 0 < b) :
    klEigMap γ b ∈ Set.Ioo 0 b ∧
      2 * klEigMap γ b + γ * deriv (fun x ↦ dReal (genDiv .kl) x b) (klEigMap γ b) = 0 := by
  set a := klEigMap γ b
  set S := Real.sqrt (γ ^ 2 + 16 * b ^ 2 * γ)
  have hrad_gt : γ ^ 2 < γ ^ 2 + 16 * b ^ 2 * γ := by
    linarith [show 0 < 16 * b ^ 2 * γ by positivity]
  have hS_gt : γ < S := by
    calc γ = Real.sqrt (γ ^ 2) := (Real.sqrt_sq hγ.le).symm
      _ < S := Real.sqrt_lt_sqrt (sq_nonneg γ) hrad_gt
  have ha_pos : 0 < a := by
    rw [show a = (-γ + S) / (8 * b) from rfl]
    exact div_pos (by linarith) (by positivity)
  have hS_sq : S ^ 2 = γ ^ 2 + 16 * b ^ 2 * γ := Real.sq_sqrt (by positivity)
  have hS_lt : S < γ + 8 * b ^ 2 := by
    have hsq_lt : S ^ 2 < (γ + 8 * b ^ 2) ^ 2 := by
      rw [hS_sq]; linarith [show 0 < 64 * b ^ 4 by positivity]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  have ha_lt : a < b := by
    rw [show a = (-γ + S) / (8 * b) from rfl, div_lt_iff₀ (by positivity)]
    linarith
  refine ⟨⟨ha_pos, ha_lt⟩, ?_⟩
  rw [deriv_dReal_kl ha_pos hb]
  have h8ba : 8 * b * a + γ = S := by
    rw [show a = (-γ + S) / (8 * b) from rfl]
    field_simp [hb.ne']; ring
  have hquad : 4 * b * a ^ 2 + γ * a - γ * b = 0 := by
    have hsq : (8 * b * a + γ) ^ 2 = S ^ 2 := congrArg (· ^ 2) h8ba
    rw [hS_sq] at hsq
    have hmul : 16 * b * (4 * b * a ^ 2 + γ * a - γ * b) = 0 := by linear_combination hsq
    exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
  calc 2 * a + γ * ((1 / 2 : ℝ) * (1 / b - 1 / a))
      = (4 * b * a ^ 2 + γ * a - γ * b) / (2 * a * b) := by
        field_simp [ha_pos.ne', hb.ne']; ring
    _ = 0 := by rw [hquad, zero_div]

private lemma wassEigMap_mem_and_foc {γ b : ℝ} (hγ : 0 < γ) (hb : 0 < b) :
    wassEigMap γ b ∈ Set.Ioo 0 b ∧
      2 * wassEigMap γ b +
        γ * deriv (fun x ↦ dReal (genDiv .wasserstein) x b) (wassEigMap γ b) = 0 := by
  set r₁ := Real.sqrt b
  set r₂ := Real.sqrt (b + 2 / 27 * γ)
  have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr hb
  have hr₂_gt : r₁ < r₂ := Real.sqrt_lt_sqrt hb.le (by linarith)
  have hr₂_pos : 0 < r₂ := lt_trans hr₁_pos hr₂_gt
  set w := (γ / 4) * (r₁ + r₂)
  set w' := (γ / 4) * (r₂ - r₁)
  have hw_pos : 0 < w := by positivity
  have hw'_pos : 0 < w' := mul_pos (by positivity) (sub_pos.mpr hr₂_gt)
  have hw'_lt : w' < w := mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have hww' : w * w' = (γ / 6) ^ 3 := by
    dsimp only [w, w']
    have hdiff : (r₁ + r₂) * (r₂ - r₁) = r₂ ^ 2 - r₁ ^ 2 := by ring
    rw [mul_mul_mul_comm, hdiff, Real.sq_sqrt (by positivity), Real.sq_sqrt hb.le]
    ring
  set p := w ^ (1 / 3 : ℝ)
  set q := w' ^ (1 / 3 : ℝ)
  have hp_pos : 0 < p := Real.rpow_pos_of_pos hw_pos _
  have hq_pos : 0 < q := Real.rpow_pos_of_pos hw'_pos _
  have hpq : p * q = γ / 6 := by
    rw [← Real.mul_rpow hw_pos.le hw'_pos.le, hww', pow_three_rpow_one_third (by positivity)]
  have hq_eq : q = (γ / 6) * w ^ (-(1 / 3 : ℝ)) := by
    rw [Real.rpow_neg hw_pos.le, ← hpq]
    change q = (p * q) * p⁻¹
    field_simp [hp_pos.ne']
  set u := p - q
  have hq_lt_p : q < p := Real.rpow_lt_rpow hw'_pos.le hw'_lt (by norm_num)
  have hu_pos : 0 < u := sub_pos.mpr hq_lt_p
  have ha_eq : wassEigMap γ b = u ^ 2 := by
    rw [wassEigMap_def]
    change (p - (γ / 6) * w ^ (-(1 / 3 : ℝ))) ^ 2 = u ^ 2
    rw [← hq_eq]
  have hcub : u ^ 3 + (γ / 2) * u = (γ / 2) * r₁ := by
    have hp3 : p ^ 3 = w := rpow_one_third_cubed hw_pos.le
    have hq3 : q ^ 3 = w' := rpow_one_third_cubed hw'_pos.le
    have hww'_sub : w - w' = (γ / 2) * r₁ := by dsimp only [w, w']; ring
    calc u ^ 3 + (γ / 2) * u
        = (p - q) ^ 3 + 3 * (p * q) * (p - q) := by rw [hpq]; ring
      _ = p ^ 3 - q ^ 3 := by ring
      _ = (γ / 2) * r₁ := by rw [hp3, hq3, hww'_sub]
  have hu_lt : u < r₁ := by
    have hmul : (γ / 2) * u < (γ / 2) * r₁ := by linarith [pow_pos hu_pos 3]
    exact lt_of_mul_lt_mul_left hmul (by positivity)
  have ha_pos : 0 < wassEigMap γ b := by rw [ha_eq]; positivity
  have ha_lt : wassEigMap γ b < b := by
    rw [ha_eq, ← Real.sq_sqrt hb.le]
    exact sq_lt_sq' (by linarith) hu_lt
  refine ⟨⟨ha_pos, ha_lt⟩, ?_⟩
  rw [deriv_dReal_wasserstein ha_pos hb, ha_eq]
  have hsqrt_ba : Real.sqrt (b / u ^ 2) = r₁ / u := by
    rw [Real.sqrt_div hb.le, Real.sqrt_sq hu_pos.le]
  rw [hsqrt_ba]
  calc 2 * u ^ 2 + γ * (1 - r₁ / u)
      = 2 * (u ^ 3 + (γ / 2) * u - (γ / 2) * r₁) / u := by field_simp [hu_pos.ne']; ring
    _ = 0 := by rw [hcub, sub_self]; simp

private lemma frEigMap_mem_and_foc {γ b : ℝ} (hγ : 0 < γ) (hb : 0 < b) :
    frEigMap γ b ∈ Set.Ioo 0 b ∧
      2 * frEigMap γ b + γ * deriv (fun x ↦ dReal (genDiv .fisherRao) x b) (frEigMap γ b) = 0 := by
  set t := 2 * b ^ 2 / γ
  set w := Real.lambertW t
  have ht : 0 < t := div_pos (mul_pos two_pos (sq_pos_of_pos hb)) hγ
  have hw_pos : 0 < w := Real.lambertW_pos ht
  set a := frEigMap γ b
  have ha_pos : 0 < a := by rw [show a = b * Real.exp (-(1 / 2 : ℝ) * w) from rfl]; positivity
  have hexp_lt : Real.exp (-(1 / 2 : ℝ) * w) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have ha_lt : a < b := by
    rw [show a = b * Real.exp (-(1 / 2 : ℝ) * w) from rfl]
    exact mul_lt_of_lt_one_right hb hexp_lt
  refine ⟨⟨ha_pos, ha_lt⟩, ?_⟩
  rw [deriv_dReal_fisherRao ha_pos hb]
  have hlog : Real.log (a / b) = -(1 / 2 : ℝ) * w := by
    rw [show a / b = Real.exp (-(1 / 2 : ℝ) * w) by
      rw [show a = b * Real.exp (-(1 / 2 : ℝ) * w) from rfl]; field_simp [hb.ne'],
      Real.log_exp]
  have ha_sq : a ^ 2 = γ / 2 * w := by
    rw [show a = Real.sqrt (γ / 2 * w) from frEigMap_eq_sqrt hγ hb.le,
      Real.sq_sqrt (mul_nonneg (by positivity) hw_pos.le)]
  rw [hlog]
  calc 2 * a + γ * (2 * (-(1 / 2 : ℝ) * w) / a)
      = (2 * a ^ 2 - γ * w) / a := by field_simp [ha_pos.ne']; ring
    _ = 0 := by rw [ha_sq]; ring

private lemma invSteinEigMap_mem_and_foc {γ b : ℝ} (hγ : 0 < γ) (hb : 0 < b) :
    invSteinEigMap γ b ∈ Set.Ioo 0 b ∧
      2 * invSteinEigMap γ b +
        γ * deriv (fun x ↦ dReal (genDiv .inverseStein) x b) (invSteinEigMap γ b) = 0 := by
  set S := Real.sqrt (3 * γ ^ 2 * (27 * b ^ 2 + γ))
  have hS_sq : S ^ 2 = 81 * γ ^ 2 * b ^ 2 + 3 * γ ^ 3 := by
    rw [Real.sq_sqrt (by positivity)]; ring
  have hS_gt : 9 * γ * b < S := by
    have hsq_lt : (9 * γ * b) ^ 2 < S ^ 2 := by
      rw [hS_sq]; linarith [show 0 < 3 * γ ^ 3 by positivity]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  set M := S + 9 * γ * b
  set M₂ := S - 9 * γ * b
  have hM_pos : 0 < M := by positivity
  have hM₂_pos : 0 < M₂ := sub_pos.mpr hS_gt
  have hMM₂ : M * M₂ = 3 * γ ^ 3 := by
    have h1 : M * M₂ = S ^ 2 - (9 * γ * b) ^ 2 := by dsimp only [M, M₂]; ring
    rw [h1, hS_sq]; ring
  set r := M ^ (1 / 3 : ℝ)
  set c := (3 : ℝ) ^ (1 / 3 : ℝ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hM_pos _
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hr3 : r ^ 3 = M := rpow_one_third_cubed hM_pos.le
  have hc3 : c ^ 3 = 3 := rpow_one_third_cubed (by norm_num)
  have ha_eq : invSteinEigMap γ b = (c * r ^ 2 - c ^ 2 * γ) / (6 * r) := by
    rw [invSteinEigMap_def]
    dsimp only
    rw [rpow_two_third_eq_sq hM_pos.le, rpow_two_third_eq_sq (by norm_num)]
  set X := c * r / 6
  set Y := c ^ 2 * γ / (6 * r)
  have hX_pos : 0 < X := by positivity
  have hY_pos : 0 < Y := by positivity
  have ha_sub : invSteinEigMap γ b = X - Y := by
    rw [ha_eq]; dsimp only [X, Y]; field_simp [hr_pos.ne']
  have hX3 : X ^ 3 = M / 72 := by
    dsimp only [X]; rw [div_pow, mul_pow, hc3, hr3]; ring
  have hY3 : Y ^ 3 = M₂ / 72 := by
    have hc6 : (c ^ 2) ^ 3 = 9 := by
      rw [← pow_mul, mul_comm 2 3, pow_mul, hc3]; norm_num
    have h1 : Y ^ 3 * M = M₂ / 72 * M := by
      dsimp only [Y]
      rw [div_pow, mul_pow, hc6, mul_pow, hr3]
      calc (9 * γ ^ 3 / (6 ^ 3 * M)) * M = 9 * γ ^ 3 / 216 := by
            field_simp [hM_pos.ne']; norm_num
        _ = 3 * (3 * γ ^ 3) / 216 := by ring
        _ = 3 * (M * M₂) / 216 := by rw [hMM₂]
        _ = M₂ / 72 * M := by ring
    exact mul_right_cancel₀ hM_pos.ne' h1
  have hXY : X * Y = γ / 12 := by
    dsimp only [X, Y]
    calc (c * r / 6) * (c ^ 2 * γ / (6 * r)) = (c ^ 3 * γ) / 36 := by
          field_simp [hr_pos.ne']; ring
      _ = γ / 12 := by rw [hc3]; ring
  have hM_sub : M - M₂ = 18 * γ * b := by dsimp only [M, M₂]; ring
  set a := invSteinEigMap γ b
  have hcub : 4 * a ^ 3 + γ * a - γ * b = 0 := by
    have hpoly : (X - Y) ^ 3 = X ^ 3 - Y ^ 3 - 3 * (X * Y) * (X - Y) := by ring
    rw [hX3, hY3, hXY, ← ha_sub] at hpoly
    linarith [hM_sub, hpoly]
  have ha_pos : 0 < a := by
    have hlt3 : Y ^ 3 < X ^ 3 := by rw [hX3, hY3]; linarith [show 0 < 18 * γ * b by positivity]
    have hlt : Y < X := lt_of_pow_lt_pow_left₀ 3 hX_pos.le hlt3
    linarith [ha_sub]
  have ha_lt : a < b := by
    have hlt : γ * a < γ * b := by linarith [pow_pos ha_pos 3]
    exact lt_of_mul_lt_mul_left hlt hγ.le
  refine ⟨⟨ha_pos, ha_lt⟩, ?_⟩
  rw [deriv_dReal_inverseStein ha_pos hb]
  calc 2 * a + γ * ((1 / 2 : ℝ) * (-b / a ^ 2 + 1 / a))
      = (4 * a ^ 3 + γ * a - γ * b) / (2 * a ^ 2) := by field_simp [ha_pos.ne']; ring
    _ = 0 := by rw [hcub, zero_div]

private lemma symmSteinEigMap_mem_and_foc {γ b : ℝ} (hγ : 0 < γ) (hb : 0 < b) :
    symmSteinEigMap γ b ∈ Set.Ioo 0 b ∧
      2 * symmSteinEigMap γ b +
        γ * deriv (fun x ↦ dReal (genDiv .symmStein) x b) (symmSteinEigMap γ b) = 0 := by
  set a := symmSteinEigMap γ b
  have hbranch : 0 < a ∧ 4 * b * a ^ 3 + γ * a ^ 2 - γ * b ^ 2 = 0 := by
    by_cases hle : γ ^ 2 ≤ 108 * b ^ 4
    · set R := Real.sqrt (3 * (108 * γ ^ 2 * b ^ 8 - γ ^ 4 * b ^ 4))
      have hrad_nn : 0 ≤ 3 * (108 * γ ^ 2 * b ^ 8 - γ ^ 4 * b ^ 4) := by
        have hfac : 3 * (108 * γ ^ 2 * b ^ 8 - γ ^ 4 * b ^ 4) =
            3 * γ ^ 2 * b ^ 4 * (108 * b ^ 4 - γ ^ 2) := by ring
        rw [hfac]
        exact mul_nonneg (by positivity) (sub_nonneg.mpr hle)
      have hR_sq : R ^ 2 = 3 * (108 * γ ^ 2 * b ^ 8 - γ ^ 4 * b ^ 4) := Real.sq_sqrt hrad_nn
      set U₀ := 216 * γ * b ^ 4 - γ ^ 3 + 12 * R
      set V₀ := 216 * γ * b ^ 4 - γ ^ 3 - 12 * R
      have hmid_pos : 0 < 216 * γ * b ^ 4 - γ ^ 3 := by
        have hfac : 216 * γ * b ^ 4 - γ ^ 3 = γ * (216 * b ^ 4 - γ ^ 2) := by ring
        rw [hfac]
        exact mul_pos hγ (by linarith [show 0 < b ^ 4 by positivity])
      have hU₀_pos : 0 < U₀ := by
        dsimp only [U₀]
        linarith [Real.sqrt_nonneg (3 * (108 * γ ^ 2 * b ^ 8 - γ ^ 4 * b ^ 4))]
      have hUV₀ : U₀ * V₀ = γ ^ 6 := by
        dsimp only [U₀, V₀]
        have h1 : (216 * γ * b ^ 4 - γ ^ 3 + 12 * R) * (216 * γ * b ^ 4 - γ ^ 3 - 12 * R) =
            (216 * γ * b ^ 4 - γ ^ 3) ^ 2 - 144 * R ^ 2 := by ring
        rw [h1, hR_sq]; ring
      have hV₀_pos : 0 < V₀ := by
        by_contra hle0
        push Not at hle0
        linarith [mul_nonpos_of_nonneg_of_nonpos hU₀_pos.le hle0, pow_pos hγ 6]
      set U := U₀ ^ (1 / 3 : ℝ)
      set V := V₀ ^ (1 / 3 : ℝ)
      have hU_pos : 0 < U := Real.rpow_pos_of_pos hU₀_pos _
      have hUV : U * V = γ ^ 2 := by
        rw [← Real.mul_rpow hU₀_pos.le hV₀_pos.le, hUV₀, pow_six_rpow_one_third hγ.le]
      have hV_eq : V = γ ^ 2 / U := by
        rw [← hUV]; field_simp [hU_pos.ne']
      set z := U + γ ^ 2 / U
      have hz_gt : γ < z := by
        have hamgm : 2 * γ ≤ z := by
          have hsq : 0 ≤ (U - γ) ^ 2 := sq_nonneg _
          rw [show z = (U ^ 2 + γ ^ 2) / U by dsimp only [z]; field_simp [hU_pos.ne']]
          rw [le_div_iff₀ hU_pos]
          linarith
        linarith
      have ha_eq : a = (z - γ) / (12 * b) := by
        rw [show a = symmSteinEigMap γ b from rfl, symmSteinEigMap_def,
          ite_eq_left_iff.mpr fun h ↦ absurd hle h]
      have hz3 : z ^ 3 - 3 * γ ^ 2 * z = 432 * γ * b ^ 4 - 2 * γ ^ 3 := by
        have hU3 : U ^ 3 = U₀ := rpow_one_third_cubed hU₀_pos.le
        have hV3 : V ^ 3 = V₀ := rpow_one_third_cubed hV₀_pos.le
        have hzUV : z = U + V := by dsimp only [z]; rw [hV_eq]
        have hsum : U₀ + V₀ = 432 * γ * b ^ 4 - 2 * γ ^ 3 := by dsimp only [U₀, V₀]; ring
        calc z ^ 3 - 3 * γ ^ 2 * z
            = (U + V) ^ 3 - 3 * (U * V) * (U + V) := by rw [hzUV, hUV]
          _ = U ^ 3 + V ^ 3 := by ring
          _ = 432 * γ * b ^ 4 - 2 * γ ^ 3 := by rw [hU3, hV3, hsum]
      have h12ba : z = 12 * b * a + γ := by rw [ha_eq]; field_simp [hb.ne']; ring
      have ha_pos : 0 < a := by rw [ha_eq]; exact div_pos (sub_pos.mpr hz_gt) (by positivity)
      have hpoly : 432 * b ^ 2 * (4 * b * a ^ 3 + γ * a ^ 2 - γ * b ^ 2) = 0 := by
        rw [h12ba] at hz3
        linear_combination hz3
      exact ⟨ha_pos, (mul_eq_zero.mp hpoly).resolve_left (by positivity)⟩
    · have hgt : 108 * b ^ 4 < γ ^ 2 := lt_of_not_ge hle
      set u := 216 * b ^ 4 / γ ^ 2 - 1
      have hu_gt : -1 < u := by
        linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 216) (pow_pos hb 4))
          (sq_pos_of_pos hγ)]
      have hu_lt : u < 1 := by
        have hdiv : 216 * b ^ 4 / γ ^ 2 < 2 := by rw [div_lt_iff₀ (sq_pos_of_pos hγ)]; linarith
        linarith
      set θ := Real.arccos u
      have hθ_pos : 0 < θ := Real.arccos_pos.mpr hu_lt
      have hθ_lt : θ < Real.pi := Real.arccos_lt_pi.mpr hu_gt
      set φ := (1 / 3 : ℝ) * θ
      have hφ_pos : 0 < φ := by positivity
      have hφ_lt : φ < Real.pi / 3 := by dsimp only [φ]; linarith
      have hcos_gt : 1 / 2 < Real.cos φ := by
        rw [← Real.cos_pi_div_three]
        exact Real.strictAntiOn_cos ⟨hφ_pos.le, by linarith [Real.pi_pos]⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ hφ_lt
      set z := 2 * γ * Real.cos φ
      have hz_gt : γ < z := by dsimp only [z]; nlinarith
      have ha_eq : a = (z - γ) / (12 * b) := by
        rw [show a = symmSteinEigMap γ b from rfl, symmSteinEigMap_def,
          ite_eq_right_iff.mpr fun h ↦ absurd h hle]
      have ha_pos : 0 < a := by rw [ha_eq]; exact div_pos (sub_pos.mpr hz_gt) (by positivity)
      have h3φ : 3 * φ = θ := by dsimp only [φ]; ring
      have hcos3 : Real.cos (3 * φ) = u := by rw [h3φ]; exact Real.cos_arccos hu_gt.le hu_lt.le
      have hz3 : z ^ 3 - 3 * γ ^ 2 * z = 432 * γ * b ^ 4 - 2 * γ ^ 3 := by
        have htrig := Real.cos_three_mul φ
        rw [hcos3] at htrig
        have hcos_cub : 4 * Real.cos φ ^ 3 - 3 * Real.cos φ = 216 * b ^ 4 / γ ^ 2 - 1 := htrig.symm
        calc z ^ 3 - 3 * γ ^ 2 * z
            = 2 * γ ^ 3 * (4 * Real.cos φ ^ 3 - 3 * Real.cos φ) := by dsimp only [z]; ring
          _ = 2 * γ ^ 3 * (216 * b ^ 4 / γ ^ 2 - 1) := by rw [hcos_cub]
          _ = 432 * γ * b ^ 4 - 2 * γ ^ 3 := by field_simp [hγ.ne']; ring
      have h12ba : z = 12 * b * a + γ := by rw [ha_eq]; field_simp [hb.ne']; ring
      have hpoly : 432 * b ^ 2 * (4 * b * a ^ 3 + γ * a ^ 2 - γ * b ^ 2) = 0 := by
        rw [h12ba] at hz3
        linear_combination hz3
      exact ⟨ha_pos, (mul_eq_zero.mp hpoly).resolve_left (by positivity)⟩
  obtain ⟨ha_pos, hcubic⟩ := hbranch
  have ha_lt : a < b := by
    have hdiff : γ * (b ^ 2 - a ^ 2) = 4 * b * a ^ 3 := by linarith
    have hpos_diff : 0 < b ^ 2 - a ^ 2 := by
      by_contra hle0
      push Not at hle0
      linarith [mul_nonpos_of_nonneg_of_nonpos hγ.le hle0,
        show 0 < 4 * b * a ^ 3 by positivity]
    exact lt_of_pow_lt_pow_left₀ 2 hb.le (by linarith)
  refine ⟨⟨ha_pos, ha_lt⟩, ?_⟩
  rw [deriv_dReal_symmStein ha_pos hb]
  calc 2 * a + γ * ((1 / 2 : ℝ) * (-b / a ^ 2 + 1 / b))
      = (4 * b * a ^ 3 + γ * a ^ 2 - γ * b ^ 2) / (2 * b * a ^ 2) := by
        field_simp [ha_pos.ne', hb.ne']; ring
    _ = 0 := by rw [hcubic, zero_div]

private lemma quadEigMap_mem_and_foc {γ b : ℝ} (hγ : 0 < γ) (hb : 0 < b) :
    quadEigMap γ b ∈ Set.Ioo 0 b ∧
      2 * quadEigMap γ b +
        γ * deriv (fun x ↦ dReal (genDiv .quadratic) x b) (quadEigMap γ b) = 0 := by
  set a := quadEigMap γ b
  have hden : 0 < γ + 1 := by linarith
  have ha_pos : 0 < a := by rw [show a = γ * b / (γ + 1) from rfl]; positivity
  have ha_lt : a < b := by
    rw [show a = γ * b / (γ + 1) from rfl, div_lt_iff₀ hden]; nlinarith
  refine ⟨⟨ha_pos, ha_lt⟩, ?_⟩
  rw [deriv_dReal_quadratic ha_pos hb, show a = γ * b / (γ + 1) from rfl]
  field_simp [hden.ne']; ring

private lemma weightedQuadEigMap_mem_and_foc {γ b : ℝ} (hγ : 0 < γ) (hb : 0 < b) :
    weightedQuadEigMap γ b ∈ Set.Ioo 0 b ∧
      2 * weightedQuadEigMap γ b +
        γ * deriv (fun x ↦ dReal (genDiv .weightedQuadratic) x b)
          (weightedQuadEigMap γ b) = 0 := by
  set a := weightedQuadEigMap γ b
  have hden : 0 < γ + b := by linarith
  have ha_pos : 0 < a := by rw [show a = γ * b / (γ + b) from rfl]; positivity
  have ha_lt : a < b := by
    rw [show a = γ * b / (γ + b) from rfl, div_lt_iff₀ hden]; nlinarith
  refine ⟨⟨ha_pos, ha_lt⟩, ?_⟩
  rw [deriv_dReal_weightedQuadratic ha_pos hb, show a = γ * b / (γ + b) from rfl]
  field_simp [hden.ne', hb.ne']; ring

/-- Identification of the implicit `eigenvalueMap (genDiv k) γ b` with the closed-form Table 2
eigenvalue map `tableAEigMap k γ b` for every `k : DivergenceKind`, assuming convexity and
smoothness of `genDiv k`. -/
theorem eigenvalueMap_genDiv_eq_tableAEigMap_of_conv (k : DivergenceKind)
    (hConv : GeneratorConvexSmooth (genDiv k)) {γ b : ℝ} (hγ : 0 < γ) (hb : 0 < b) :
    eigenvalueMap (genDiv k) γ b = tableAEigMap k γ b := by
  symm
  rw [← eigenvalueMap_eq_iff (spectralDivergence_matrixDiv k (p := 1)) Nat.one_pos hConv hγ hb]
  cases k
  · exact klEigMap_mem_and_foc hγ hb
  · exact wassEigMap_mem_and_foc hγ hb
  · exact frEigMap_mem_and_foc hγ hb
  · exact invSteinEigMap_mem_and_foc hγ hb
  · exact symmSteinEigMap_mem_and_foc hγ hb
  · exact quadEigMap_mem_and_foc hγ hb
  · exact weightedQuadEigMap_mem_and_foc hγ hb

/-! ### 4. Table 2 Errata Counterexamples -/

/-- Counterexample refuting the Table 2 Quadratic / Squared Frobenius eigenvalue map formula
$b / (\gamma + b)$ printed in `main.tex:596`: at $\gamma = 1, b = 2$, the unique solution in
$(0, 2)$ of the first-order optimality condition is $a = 1$, whereas $b / (\gamma + b) = 2 / 3$
fails both equality and the first-order optimality condition. -/
theorem erratum_table_a_quadratic_counterexample :
    let γ : ℝ := 1
    let b : ℝ := 2
    eigenvalueMap (genDiv .quadratic) γ b = 1 ∧
      b / (γ + b) ≠ eigenvalueMap (genDiv .quadratic) γ b ∧
      2 * (b / (γ + b)) +
        γ * deriv (fun x ↦ dReal (genDiv .quadratic) x b) (b / (γ + b)) ≠ 0 := by
  intro γ b
  have huniq : ∃! a : ℝ, a ∈ Set.Ioo (0 : ℝ) b ∧
      2 * a + γ * deriv (fun x ↦ dReal (genDiv .quadratic) x b) a = 0 := by
    refine ⟨1, ⟨⟨by norm_num [b], by norm_num [b]⟩, ?_⟩, fun a ⟨ha, hfoc⟩ ↦ ?_⟩
    · rw [deriv_dReal_quadratic (by norm_num) (by norm_num [b])]; norm_num [γ, b]
    · rw [deriv_dReal_quadratic ha.1 (by norm_num [b])] at hfoc
      dsimp only [γ, b] at hfoc
      linarith
  have heig : eigenvalueMap (genDiv .quadratic) γ b = 1 := by
    rw [eigenvalueMap_def]
    split_ifs with h
    · exact huniq.unique h.2.2.choose_spec.1 ⟨⟨by norm_num [b], by norm_num [b]⟩, by
        rw [deriv_dReal_quadratic (by norm_num) (by norm_num [b])]; norm_num [γ, b]⟩
    · exact absurd ⟨by norm_num [γ], by norm_num [b], huniq⟩ h
  refine ⟨heig, ?_, ?_⟩
  · rw [heig]; norm_num [γ, b]
  · have h23_pos : (0 : ℝ) < b / (γ + b) := by norm_num [γ, b]
    rw [deriv_dReal_quadratic h23_pos (by norm_num [b])]
    norm_num [γ, b]

/-- Counterexample refuting the Table 2 Symmetrized Stein / Jeffreys eigenvalue map formula printed
in `main.tex:592`: at $\gamma = 1, b = 1$, the printed radicand
$3(108(\gamma^2 b^8 - 3(\gamma b)^4)) = -648 < 0$ is negative, and the expression without cube-root
exponents evaluates strictly above $b = 1$ (under both the corrected radicand
$3(108\gamma^2 b^8 - \gamma^4 b^4) = 321$ and the literal arithmetic reading
$3(108\gamma^2 b^8 - 3(\gamma b)^4)$). -/
theorem erratum_table_a_symmStein_counterexample :
    let γ : ℝ := 1
    let b : ℝ := 1
    3 * (108 * (γ ^ 2 * b ^ 8 - 3 * (γ * b) ^ 4)) < 0 ∧
    (let U_corr := 216 * γ * b ^ 4 +
        12 * Real.sqrt (3 * (108 * γ ^ 2 * b ^ 8 - γ ^ 4 * b ^ 4)) - γ ^ 3;
      b < (1 / 12 : ℝ) * (γ ^ 2 / (b * U_corr) + U_corr / b - γ / b)) ∧
    (let U_lit := 216 * γ * b ^ 4 +
        12 * Real.sqrt (3 * (108 * γ ^ 2 * b ^ 8 - 3 * (γ * b) ^ 4)) - γ ^ 3;
      b < (1 / 12 : ℝ) * (γ ^ 2 / (b * U_lit) + U_lit / b - γ / b)) := by
  intro γ b
  refine ⟨by norm_num [γ, b], ?_, ?_⟩
  · dsimp only [γ, b]
    norm_num only
    simp only [one_mul, div_one]
    set U := 216 + 12 * Real.sqrt 321 - 1
    have hU : 215 ≤ U := by dsimp only [U]; linarith [Real.sqrt_nonneg 321]
    have hinv : 0 < 1 / U := div_pos one_pos (by linarith)
    linarith
  · dsimp only [γ, b]
    norm_num only
    simp only [one_mul, div_one]
    set U := 216 + 12 * Real.sqrt 315 - 1
    have hU : 215 ≤ U := by dsimp only [U]; linarith [Real.sqrt_nonneg 315]
    have hinv : 0 < 1 / U := div_pos one_pos (by linarith)
    linarith

end

end Papers.arxiv_2405_20124
