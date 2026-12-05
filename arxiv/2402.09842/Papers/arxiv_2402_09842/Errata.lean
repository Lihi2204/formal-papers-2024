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

public import Papers.arxiv_2402_09842.Basic
public import Papers.arxiv_2402_09842.CubicSystems
public import Papers.arxiv_2402_09842.GeneralDegree
public import Papers.arxiv_2402_09842.LinearQuadratic
public import Papers.arxiv_2402_09842.Multivariate

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Formal Counterexamples for Source Discrepancies (`arXiv:2402.09842v1`)

This module collects compiling Lean 4 counterexamples on genuine carriers satisfying all standing
and local hypotheses of Kiprono and Tóth (`arXiv:2402.09842v1`), documenting each statement
discrepancy recorded in `README.md#formalization-notes`. Each repaired statement is proved in
the corresponding thematic module (`Basic`, `GeneralDegree`, `LinearQuadratic`, `CubicSystems`,
`Realizations`, `Multivariate`).

## Main declarations

1. **Section 2 (`L249--280`)**: `erratum_sec2_blockMatrix_dim_ne`, `erratum_sec2_n2_dim_ne` —
   the `4n × 4n` block matrix with `I_{2n}` blocks has dimension `4n ≠ 2n` for every `n ≥ 1` (in
   particular `8 ≠ 4` for `n = 2`), incompatible with the `2n × 2n` real Jacobian of `ℂⁿ → ℂⁿ`.
2. **Section 3.1 (`L331--334`, Fig. 1)**: `erratum_sec31_expanded_sol_counterexample`,
   `erratum_sec31_fig1_label_counterexample` — refutations of the `cos(bt)/sin(bt)` sign/argument
   typo in `(eq:linearcomplexsolexpanded)` and the `-c` edge label in `firstorderFHJneg.pdf`.
3. **Section 3.2 (`L415`)**: `erratum_sec32_secondkinetic_extra_term` — the extraneous `+ d y`
   term in `(eq:secondkinetic)` violates Cauchy--Riemann for kinetic parameters `d = -1`.
4. **Section 3.3 (`L511`, `L515--518`)**: `erratum_sec33_thirdcomplex_swapped_coeff`,
   `sec33CounterexampleZ`, `erratum_sec33_thirdcomplexsol_counterexample` — refutations of the
   swapped `(h - i g / 3) z³` cubic coefficient and the unexponentiated product formula
   `(eq:thirdcomplexsol)` via an explicit global solution on `[0, ∞)`.
5. **Section 3.4 Remark (`L579`)**: `erratum_sec34_param_count_ne` — the real dimension of
   degree-`≤ R` Cauchy--Riemann polynomial pairs is `2R + 2 ≠ 2R + 1`.
6. **Section 4 (`L735`, `L798`)**: `erratum_sec4_k15_independent_witness`,
   `erratum_sec4_kinetic_z2_coeff_counterexample` — `k₁₅` is an independent 12th parameter per
   complex equation (`2 * 12 = 24 ≠ 2 * 11`), and `(J₁ - i J₇/2) z₂²` vanishes for a valid
   Cauchy--Riemann kinetic system with `J₂ = -1`.
7. **Appendix Section 6.2 Proposition (`L1052--1069`)**:
   `erratum_app62_quad_roots_counterexample_im`, `erratum_app62_quad_roots_counterexample_sign`,
   `erratum_app62_quad_roots_negReal_denom_zero` — refutations of the `\dsqr`/`\deaF` discriminant
   expressions and the `η = 0, ξ < 0` vanishing denominator.
8. **Appendix Section 6.4 Example 2 (`L1134--1147`)**:
   `erratum_app64_thirdEx2_initial_condition_mismatch` — the displayed solution has
   `(x(0), y(0)) = (2, 1) ≠ (1, 2)`.

## Source correspondence

- `_main.tex` (`arXiv:2402.09842v1`): Sections 2, 3.1--3.4, 4,
  and Appendix Sections 6.2 and 6.4; see `README.md#formalization-notes`.

## Formalization Notes

All eight compiled-source discrepancies are documented with counterexamples below and paired with
their repaired theorems in `Basic.lean`, `GeneralDegree.lean`, `LinearQuadratic.lean`,
`CubicSystems.lean`, `Realizations.lean`, and `Multivariate.lean`.
-/

public section

namespace Papers.arxiv_2402_09842

open Complex MvPolynomial

/-! ## Item 1: Section 2 (L249--280) — Block Matrix `J` Dimension -/

/-- For every `n ≥ 1`, the real coordinate space `ℝⁿ × ℝⁿ` has dimension `2n`, whereas a block
matrix `[[0, I_{2n}], [-I_{2n}, 0]]` has dimension `4n ≠ 2n` (specifically `8 ≠ 4` for `n = 2`).
Compare the repaired `2n × 2n` block matrix `cauchyRiemannJ n`. -/
theorem erratum_sec2_blockMatrix_dim_ne {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (Fin (2 * n) ⊕ Fin (2 * n)) ≠ Fintype.card (Fin n ⊕ Fin n) := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- Concrete `n = 2` specialization (`L249--269`): `I₄` produces an `8 × 8` matrix while the real
Jacobian of `ℂ² → ℂ²` is `4 × 4`. -/
theorem erratum_sec2_n2_dim_ne :
    Fintype.card (Fin 4 ⊕ Fin 4) ≠ Fintype.card (Fin 2 ⊕ Fin 2) := by
  decide

/-! ## Item 2: Section 3.1 (L331--334 and Fig. 1) — Linear Expanded Solution and Edge Label -/

/-- The first coordinate displayed in `(eq:linearcomplexsolexpanded)` (`L332`), which writes
`cos(b t)`, `sin(b t)` instead of `cos(c t)`, `sin(c t)`. -/
noncomputable def paperLinearExpandedX (a A b c x₀ y₀ t : ℝ) : ℝ :=
  Real.exp (b * t) *
    (Real.cos (b * t) * (x₀ + (a * b - A * c) / (b ^ 2 + c ^ 2)) +
      Real.sin (b * t) * (y₀ + (a * c + A * b) / (b ^ 2 + c ^ 2))) -
    (a * b - A * c) / (b ^ 2 + c ^ 2)

/-- Definitional unfolding of `paperLinearExpandedX`. -/
theorem paperLinearExpandedX_def (a A b c x₀ y₀ t : ℝ) :
    paperLinearExpandedX a A b c x₀ y₀ t =
      Real.exp (b * t) *
        (Real.cos (b * t) * (x₀ + (a * b - A * c) / (b ^ 2 + c ^ 2)) +
          Real.sin (b * t) * (y₀ + (a * c + A * b) / (b ^ 2 + c ^ 2))) -
        (a * b - A * c) / (b ^ 2 + c ^ 2) := by rfl

/-- The second coordinate displayed in `(eq:linearcomplexsolexpanded)` (`L333`), which writes
`cos(b t)`, `sin(b t)` and `+ sin(b t)` instead of `- sin(c t)`. -/
noncomputable def paperLinearExpandedY (a A b c x₀ y₀ t : ℝ) : ℝ :=
  Real.exp (b * t) *
    (Real.sin (b * t) * (x₀ + (a * b - A * c) / (b ^ 2 + c ^ 2)) +
      Real.cos (b * t) * (y₀ + (a * c + A * b) / (b ^ 2 + c ^ 2))) -
    (a * c + A * b) / (b ^ 2 + c ^ 2)

/-- Definitional unfolding of `paperLinearExpandedY`. -/
theorem paperLinearExpandedY_def (a A b c x₀ y₀ t : ℝ) :
    paperLinearExpandedY a A b c x₀ y₀ t =
      Real.exp (b * t) *
        (Real.sin (b * t) * (x₀ + (a * b - A * c) / (b ^ 2 + c ^ 2)) +
          Real.cos (b * t) * (y₀ + (a * c + A * b) / (b ^ 2 + c ^ 2))) -
        (a * c + A * b) / (b ^ 2 + c ^ 2) := by rfl

/-- Counterexample to `(eq:linearcomplexsolexpanded)` (`L332--333`): for the linear
Cauchy--Riemann system with `a = A = b = 0, c = 1` (`b² + c² = 1 ≠ 0`), initial state
`(x₀, y₀) = (1, 0)`, and `t = π / 2`, the true solution `(eq:linearsolx)`--`(eq:linearsoly)`
evaluates to `(0, -1)`, whereas `(eq:linearcomplexsolexpanded)` gives `(1, 0)`. -/
theorem erratum_sec31_expanded_sol_counterexample :
    (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 ≠ 0 ∧
      linearRealSolX 0 0 0 1 1 0 (Real.pi / 2) = 0 ∧
      linearRealSolY 0 0 0 1 1 0 (Real.pi / 2) = -1 ∧
      paperLinearExpandedX 0 0 0 1 1 0 (Real.pi / 2) ≠
        linearRealSolX 0 0 0 1 1 0 (Real.pi / 2) ∧
      paperLinearExpandedY 0 0 0 1 1 0 (Real.pi / 2) ≠
        linearRealSolY 0 0 0 1 1 0 (Real.pi / 2) := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · simp [linearRealSolX_def, Real.cos_pi_div_two]
  · simp [linearRealSolY_def, Real.sin_pi_div_two]
  · simp [paperLinearExpandedX_def, linearRealSolX_def, Real.cos_pi_div_two]
  · simp [paperLinearExpandedY_def, linearRealSolY_def, Real.sin_pi_div_two]

/-- The reaction network literally labeled in Fig. 1 (`firstorderFHJneg.pdf`, `L356--361`), with
complexes `0, X, Y` and reactions `0 →[a] X`, `X →[-b] 0`, `0 →[A] Y`, `Y →[-c] 0`. -/
def paperFig1Network (a A b c : ℝ) : ODE.MassActionNetwork (Fin 2) (Fin 3) (Fin 4) ℝ where
  complexMatrix := Matrix.of fun i u ↦ match i, u with
    | 0, 1 => 1
    | 1, 2 => 1
    | _, _ => 0
  sourceComplex := fun j ↦ match j with
    | 0 => 0
    | 1 => 1
    | 2 => 0
    | 3 => 2
  targetComplex := fun j ↦ match j with
    | 0 => 1
    | 1 => 0
    | 2 => 2
    | 3 => 0
  rate := fun j ↦ match j with
    | 0 => a
    | 1 => -b
    | 2 => A
    | 3 => -c

/-- Counterexample to the `-c` label in Fig. 1 (`firstorderFHJneg.pdf`): for the kinetic linear
Cauchy--Riemann system (`c = 0`, `a = 1, A = 1, b = -1 < 0`), the network with edge `Y →[-c] 0`
induces `\dot y = 1` at `(x, y) = (0, 1)`, not `A + b y = 0`. -/
theorem erratum_sec31_fig1_label_counterexample :
    (paperFig1Network 1 1 (-1) 0).massActionDrift ![0, 1] 1 ≠ 1 + (-1 : ℝ) * 1 := by
  simp [paperFig1Network, ODE.MassActionNetwork.massActionDrift_apply,
    ODE.MassActionNetwork.massActionFlux_def, ODE.MassActionNetwork.complexMonomial_def,
    ODE.MassActionNetwork.stoichiometricMatrixRing_apply, Fin.sum_univ_four, Fin.prod_univ_two]

/-! ## Item 3: Section 3.2 (L415) — Extraneous `+ d y` Term in `(eq:secondkinetic)` -/

/-- Counterexample to `(eq:secondkinetic)` (`L414--415`): for valid kinetic parameters
`a = 1, A = 1, b = -1, d = -1, e = -2` (`a, A ≥ 0`, `d, e ≤ 0`, `b < 0`), adding the extraneous
`+ d y` term to `\dot y` changes the `y`-coefficient from `b` to `b + d` and breaks the
Cauchy--Riemann condition. -/
theorem erratum_sec32_secondkinetic_extra_term :
    ¬ SatisfiesCauchyRiemann2
      (quadPolyU 1 (-1) 0 (-1) (-2) 1)
      (quadPolyV 1 0 ((-1) + (-1)) 1 (-2) (-1)) := by
  rw [satisfiesCauchyRiemann2_quad_iff]
  norm_num

/-! ## Item 4: Section 3.3 (L511, L515--518) — Cubic Coefficient Swap and Implicit Formula -/

/-- Counterexample to `(eq:thirdcomplex)` (`L511`): for the cubic Cauchy--Riemann system with
`g = 1, h = 0` and all lower coefficients `0`, the true complex RHS at `z = 1` (`x = 1, y = 0`)
is `1`, whereas `(h - i g / 3) z³` evaluates to `-i / 3 ≠ 1`. -/
theorem erratum_sec33_thirdcomplex_swapped_coeff :
    (((0 : ℝ) : ℂ) - (((1 : ℝ) / 3 : ℝ) : ℂ) * I) * (1 : ℂ) ^ 3 ≠
      cubicComplexPoly 0 0 0 0 0 0 1 0 1 := by
  rw [cubicComplexPoly_def]
  intro h
  have hre := congrArg Complex.re h
  norm_num at hre

/-- Concrete real-valued trajectory `z(t) = 1 + √(2 eᵗ / (2 eᵗ - 1))` solving the cubic complex
Cauchy--Riemann ODE `\dot{z} = -(1/2) z (z - 1) (z - 2)` on `[0, ∞)` with distinct roots
`z₁ = 0, z₂ = 1, z₃ = 2` and initial value `z(0) = 1 + √2`. -/
noncomputable def sec33CounterexampleZ (t : ℝ) : ℂ :=
  ((1 + Real.sqrt (2 * Real.exp t / (2 * Real.exp t - 1)) : ℝ) : ℂ)

/-- Definitional unfolding of `sec33CounterexampleZ`. -/
theorem sec33CounterexampleZ_def (t : ℝ) :
    sec33CounterexampleZ t =
      ((1 + Real.sqrt (2 * Real.exp t / (2 * Real.exp t - 1)) : ℝ) : ℂ) := by rfl

private lemma sec33Counterexample_denom_pos {t : ℝ} (ht : 0 ≤ t) :
    0 < 2 * Real.exp t - 1 := by
  have he : 1 ≤ Real.exp t := Real.one_le_exp ht
  linarith

private lemma sec33Counterexample_rad_gt_one {t : ℝ} (ht : 0 ≤ t) :
    1 < 2 * Real.exp t / (2 * Real.exp t - 1) := by
  have hd : 0 < 2 * Real.exp t - 1 := sec33Counterexample_denom_pos ht
  rw [one_lt_div hd]
  linarith

private lemma sec33Counterexample_sqrt_gt_one {t : ℝ} (ht : 0 ≤ t) :
    1 < Real.sqrt (2 * Real.exp t / (2 * Real.exp t - 1)) := by
  have hr : 1 < 2 * Real.exp t / (2 * Real.exp t - 1) := sec33Counterexample_rad_gt_one ht
  have h1 : Real.sqrt 1 < Real.sqrt (2 * Real.exp t / (2 * Real.exp t - 1)) :=
    Real.sqrt_lt_sqrt (by norm_num) hr
  simpa using h1

private lemma hasDerivAt_sec33CounterexampleZ {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt sec33CounterexampleZ
      (cubicComplexPoly 0 0 (-1) 0 (3 / 2) 0 (-1 / 2) 0 (sec33CounterexampleZ t)) t := by
  have hd : 0 < 2 * Real.exp t - 1 := sec33Counterexample_denom_pos ht
  have hr : 0 < 2 * Real.exp t / (2 * Real.exp t - 1) :=
    lt_trans zero_lt_one (sec33Counterexample_rad_gt_one ht)
  have hs : 0 < Real.sqrt (2 * Real.exp t / (2 * Real.exp t - 1)) := Real.sqrt_pos.mpr hr
  have hnum : HasDerivAt (fun s : ℝ ↦ 2 * Real.exp s) (2 * Real.exp t) t :=
    (Real.hasDerivAt_exp t).const_mul 2
  have hden : HasDerivAt (fun s : ℝ ↦ 2 * Real.exp s - 1) (2 * Real.exp t) t :=
    hnum.sub_const 1
  have hquot : HasDerivAt (fun s : ℝ ↦ 2 * Real.exp s / (2 * Real.exp s - 1))
      ((-2 * Real.exp t) / (2 * Real.exp t - 1) ^ 2) t := by
    convert hnum.div hden hd.ne' using 1
    ring
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (2 * Real.exp s / (2 * Real.exp s - 1)))
      (((-2 * Real.exp t) / (2 * Real.exp t - 1) ^ 2) /
        (2 * Real.sqrt (2 * Real.exp t / (2 * Real.exp t - 1)))) t :=
    hquot.sqrt hr.ne'
  have hreal : HasDerivAt (fun s : ℝ ↦ 1 + Real.sqrt (2 * Real.exp s / (2 * Real.exp s - 1)))
      (((-2 * Real.exp t) / (2 * Real.exp t - 1) ^ 2) /
        (2 * Real.sqrt (2 * Real.exp t / (2 * Real.exp t - 1)))) t :=
    hsqrt.const_add 1
  have hsq : Real.sqrt (2 * Real.exp t / (2 * Real.exp t - 1)) ^ 2 =
      2 * Real.exp t / (2 * Real.exp t - 1) := Real.sq_sqrt hr.le
  have hreal_eq : (((-2 * Real.exp t) / (2 * Real.exp t - 1) ^ 2) /
      (2 * Real.sqrt (2 * Real.exp t / (2 * Real.exp t - 1)))) =
      -(1 / 2 : ℝ) * (1 + Real.sqrt (2 * Real.exp t / (2 * Real.exp t - 1))) *
        Real.sqrt (2 * Real.exp t / (2 * Real.exp t - 1)) *
        (Real.sqrt (2 * Real.exp t / (2 * Real.exp t - 1)) - 1) := by
    set u := Real.sqrt (2 * Real.exp t / (2 * Real.exp t - 1))
    have hu : u ≠ 0 := hs.ne'
    have hsq' : u ^ 2 * (2 * Real.exp t - 1) = 2 * Real.exp t := by
      rw [hsq]
      field_simp [hd.ne']
    have hsub : u ^ 2 - 1 = 1 / (2 * Real.exp t - 1) := by
      field_simp [hd.ne']
      linarith
    field_simp [hd.ne', hu]
    have hkey : (u ^ 2 - 1) * (2 * Real.exp t - 1) = 1 := by
      rw [hsub]
      field_simp [hd.ne']
    nlinarith [hsq', hkey]
  have hcomplex := hreal.ofReal_comp
  convert hcomplex using 1
  · funext s
    rw [sec33CounterexampleZ_def]
  · rw [cubicComplexPoly_def, sec33CounterexampleZ_def, hreal_eq]
    push_cast
    ring

/-- Counterexample to `(eq:thirdcomplexsol)` (`L515--518`): the explicit trajectory
`z = sec33CounterexampleZ` solves the real cubic Cauchy--Riemann ODE
`\dot{z} = -(1/2) z (z - 1) (z - 2) = cubicComplexPoly 0 0 (-1) 0 (3/2) 0 (-1/2) 0 z`
for all `t ≥ 0` (with distinct roots `z₁ = 0, z₂ = 1, z₃ = 2`), satisfies the repaired implicit
identity `cubic_implicit_exp_of_int` with exponents `(-1, 2, -1)`, and violates the paper's
unexponentiated product-exponential formula `(z t - 0)(z t - 1)(z t - 2) =
(z 0 - 0)(z 0 - 1)(z 0 - 2) exp(μ t)` for **every** `μ : ℂ` (in particular for both the literal
`L517` exponent and the leading-coefficient exponent `(-1/2) * (0 - 1)(0 - 2)(1 - 2)`). -/
theorem erratum_sec33_thirdcomplexsol_counterexample :
    (∀ z : ℂ, cubicComplexPoly 0 0 (-1) 0 (3 / 2) 0 (-1 / 2) 0 z =
        (-(1 / 2 : ℂ)) * (z - 0) * (z - 1) * (z - 2)) ∧
      (∀ t : ℝ, 0 ≤ t →
        HasDerivAt sec33CounterexampleZ
          (cubicComplexPoly 0 0 (-1) 0 (3 / 2) 0 (-1 / 2) 0 (sec33CounterexampleZ t)) t) ∧
      (∀ t : ℝ, 0 ≤ t →
        (sec33CounterexampleZ t - 0) ^ (-1 : ℤ) * (sec33CounterexampleZ t - 1) ^ (2 : ℤ) *
            (sec33CounterexampleZ t - 2) ^ (-1 : ℤ) =
          (sec33CounterexampleZ 0 - 0) ^ (-1 : ℤ) * (sec33CounterexampleZ 0 - 1) ^ (2 : ℤ) *
            (sec33CounterexampleZ 0 - 2) ^ (-1 : ℤ) *
            Complex.exp ((0 - 1) * (0 - 2) * (1 - 2) * (-(1 / 2 : ℂ)) * (t : ℂ))) ∧
      (∀ μ : ℂ, ¬ ∀ t : ℝ, 0 ≤ t →
        (sec33CounterexampleZ t - 0) * (sec33CounterexampleZ t - 1) *
            (sec33CounterexampleZ t - 2) =
          (sec33CounterexampleZ 0 - 0) * (sec33CounterexampleZ 0 - 1) *
            (sec33CounterexampleZ 0 - 2) * Complex.exp (μ * (t : ℂ))) := by
  have hfac : ∀ z : ℂ, cubicComplexPoly 0 0 (-1) 0 (3 / 2) 0 (-1 / 2) 0 z =
      (-(1 / 2 : ℂ)) * (z - 0) * (z - 1) * (z - 2) := by
    intro z
    rw [cubicComplexPoly_def]
    push_cast
    ring
  have hderiv : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt sec33CounterexampleZ
        (cubicComplexPoly 0 0 (-1) 0 (3 / 2) 0 (-1 / 2) 0 (sec33CounterexampleZ t)) t :=
    fun t ht ↦ hasDerivAt_sec33CounterexampleZ ht
  have hne : ∀ t : ℝ, 0 ≤ t →
      sec33CounterexampleZ t ≠ 0 ∧ sec33CounterexampleZ t ≠ 1 ∧ sec33CounterexampleZ t ≠ 2 := by
    intro t ht
    have hs : 1 < Real.sqrt (2 * Real.exp t / (2 * Real.exp t - 1)) :=
      sec33Counterexample_sqrt_gt_one ht
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have hre := congrArg Complex.re h <;>
      rw [sec33CounterexampleZ_def] at hre <;> simp at hre <;> linarith
  refine ⟨hfac, hderiv, ?_, ?_⟩
  · intro t ht
    refine cubic_implicit_exp_of_int (z := sec33CounterexampleZ) (c₃ := -(1 / 2 : ℂ))
      (z₁ := 0) (z₂ := 1) (z₃ := 2) (m₁ := -1) (m₂ := 2) (m₃ := -1)
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
    · intro s hs
      have hs0 : 0 ≤ s := by
        rw [Set.uIcc_of_le ht] at hs
        exact hs.1
      rw [← hfac]
      exact hderiv s hs0
    · intro s hs
      rw [Set.uIcc_of_le ht] at hs
      exact (hne s hs.1).1
    · intro s hs
      rw [Set.uIcc_of_le ht] at hs
      exact (hne s hs.1).2.1
    · intro s hs
      rw [Set.uIcc_of_le ht] at hs
      exact (hne s hs.1).2.2
  · intro μ heq
    have hprod_pos : ∀ t : ℝ, 0 ≤ t →
        0 < ((sec33CounterexampleZ t - 0) * (sec33CounterexampleZ t - 1) *
          (sec33CounterexampleZ t - 2)).re ∧
        ((sec33CounterexampleZ t - 0) * (sec33CounterexampleZ t - 1) *
          (sec33CounterexampleZ t - 2)).im = 0 := by
      intro t ht
      have hs : 1 < Real.sqrt (2 * Real.exp t / (2 * Real.exp t - 1)) :=
        sec33Counterexample_sqrt_gt_one ht
      have hre_eq : ((sec33CounterexampleZ t - 0) * (sec33CounterexampleZ t - 1) *
          (sec33CounterexampleZ t - 2)) =
          (((1 + Real.sqrt (2 * Real.exp t / (2 * Real.exp t - 1))) *
            Real.sqrt (2 * Real.exp t / (2 * Real.exp t - 1)) *
            (Real.sqrt (2 * Real.exp t / (2 * Real.exp t - 1)) - 1) : ℝ) : ℂ) := by
        rw [sec33CounterexampleZ_def]
        push_cast
        ring
      rw [hre_eq, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨mul_pos (mul_pos (by linarith) (by linarith)) (by linarith), rfl⟩
    let P : ℝ → ℂ := fun t ↦
      (sec33CounterexampleZ t - 0) * (sec33CounterexampleZ t - 1) *
        (sec33CounterexampleZ t - 2)
    have h1 := heq 1 (by norm_num)
    have h2 := heq 2 (by norm_num)
    have hsq_eq : P 1 ^ 2 = P 0 * P 2 := by
      have h1' : P 1 = P 0 * Complex.exp (μ * (1 : ℂ)) := by simpa [P] using h1
      have h2' : P 2 = P 0 * Complex.exp (μ * (2 : ℂ)) := by simpa [P] using h2
      rw [h1', h2']
      have hexp2 : Complex.exp (μ * (1 : ℂ)) ^ 2 = Complex.exp (μ * (2 : ℂ)) := by
        rw [sq, ← Complex.exp_add]
        congr 1
        ring
      calc
        (P 0 * Complex.exp (μ * (1 : ℂ))) ^ 2 = P 0 ^ 2 * Complex.exp (μ * (1 : ℂ)) ^ 2 := by
          ring
        _ = P 0 * (P 0 * Complex.exp (μ * (2 : ℂ))) := by rw [hexp2]; ring
    have hP_val (t : ℝ) (ht : 0 ≤ t) :
        (P t).re = Real.sqrt (2 * Real.exp t / (2 * Real.exp t - 1)) /
          (2 * Real.exp t - 1) := by
      have hd : 0 < 2 * Real.exp t - 1 := sec33Counterexample_denom_pos ht
      have hr : 0 < 2 * Real.exp t / (2 * Real.exp t - 1) :=
        lt_trans zero_lt_one (sec33Counterexample_rad_gt_one ht)
      have hsq : Real.sqrt (2 * Real.exp t / (2 * Real.exp t - 1)) ^ 2 =
          2 * Real.exp t / (2 * Real.exp t - 1) := Real.sq_sqrt hr.le
      have hre_eq : P t =
          (((1 + Real.sqrt (2 * Real.exp t / (2 * Real.exp t - 1))) *
            Real.sqrt (2 * Real.exp t / (2 * Real.exp t - 1)) *
            (Real.sqrt (2 * Real.exp t / (2 * Real.exp t - 1)) - 1) : ℝ) : ℂ) := by
        simp only [P, sec33CounterexampleZ_def]
        push_cast
        ring
      rw [hre_eq, Complex.ofReal_re]
      set u := Real.sqrt (2 * Real.exp t / (2 * Real.exp t - 1))
      have hsub : u ^ 2 - 1 = 1 / (2 * Real.exp t - 1) := by
        rw [hsq]
        field_simp [hd.ne']
        ring
      calc
        (1 + u) * u * (u - 1) = u * (u ^ 2 - 1) := by ring
        _ = u / (2 * Real.exp t - 1) := by rw [hsub]; ring
    have hre_sq : (P 1).re ^ 2 = (P 0).re * (P 2).re := by
      have hre := congrArg Complex.re hsq_eq
      have hi0 : (P 0).im = 0 := (hprod_pos 0 le_rfl).2
      have hi1 : (P 1).im = 0 := (hprod_pos 1 (by norm_num)).2
      have hi2 : (P 2).im = 0 := (hprod_pos 2 (by norm_num)).2
      simp only [sq, Complex.mul_re, hi0, hi1, hi2, mul_zero, sub_zero] at hre
      rw [sq]
      exact hre
    have hre_sq_sq : (P 1).re ^ 4 = (P 0).re ^ 2 * (P 2).re ^ 2 := by
      have := congrArg (fun x : ℝ ↦ x ^ 2) hre_sq
      nlinarith
    have hP0_sq : (P 0).re ^ 2 = 2 := by
      rw [hP_val 0 le_rfl, Real.exp_zero]
      have : (2 * (1 : ℝ) / (2 * 1 - 1)) = 2 := by norm_num
      rw [this]
      norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hP1_sq : (P 1).re ^ 2 = 2 * Real.exp 1 / (2 * Real.exp 1 - 1) ^ 3 := by
      rw [hP_val 1 (by norm_num), div_pow]
      have hd1 : 0 < 2 * Real.exp 1 - 1 := sec33Counterexample_denom_pos (by norm_num)
      have hr1 : 0 ≤ 2 * Real.exp 1 / (2 * Real.exp 1 - 1) := by positivity
      rw [Real.sq_sqrt hr1]
      field_simp [hd1.ne']
    have hP2_sq : (P 2).re ^ 2 = 2 * Real.exp 2 / (2 * Real.exp 2 - 1) ^ 3 := by
      rw [hP_val 2 (by norm_num), div_pow]
      have hd2 : 0 < 2 * Real.exp 2 - 1 := sec33Counterexample_denom_pos (by norm_num)
      have hr2 : 0 ≤ 2 * Real.exp 2 / (2 * Real.exp 2 - 1) := by positivity
      rw [Real.sq_sqrt hr2]
      field_simp [hd2.ne']
    have hpoly : (2 * Real.exp 1 / (2 * Real.exp 1 - 1) ^ 3) ^ 2 =
        2 * (2 * Real.exp 2 / (2 * Real.exp 2 - 1) ^ 3) := by
      have h4 : (P 1).re ^ 4 = ((P 1).re ^ 2) ^ 2 := by ring
      rw [h4, hP1_sq, hP0_sq, hP2_sq] at hre_sq_sq
      exact hre_sq_sq
    set E := Real.exp 1
    have hE2 : Real.exp 2 = E ^ 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, sq]
    have hE_gt : 2 < E := by
      have h1 := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have hd1 : 0 < 2 * E - 1 := by linarith
    have hd2 : 0 < 2 * E ^ 2 - 1 := by nlinarith
    rw [hE2] at hpoly
    have hfactor : (2 * E ^ 2 - 1) ^ 3 = (2 * E - 1) ^ 6 := by
      field_simp [hd1.ne', hd2.ne'] at hpoly
      exact hpoly
    have hlt : 2 * E ^ 2 - 1 < (2 * E - 1) ^ 2 := by nlinarith
    have hpow_lt : (2 * E ^ 2 - 1) ^ 3 < ((2 * E - 1) ^ 2) ^ 3 :=
      pow_lt_pow_left₀ hlt hd2.le (by norm_num)
    have hpow_eq : ((2 * E - 1) ^ 2) ^ 3 = (2 * E - 1) ^ 6 := by ring
    linarith

/-! ## Item 5: Section 3.4 Remark (L578--580) — Parameter Count `2R + 2` vs `2R + 1` -/

/-- Counterexample to Remark (`L579`): the space of degree-`≤ R` Cauchy--Riemann polynomial pairs
has real dimension `2R + 2`, never `2R + 1` (for `R = 0`, constant pairs `(a₀⁰, A₀⁰)` form a
2-dimensional space). -/
theorem erratum_sec34_param_count_ne (R : ℕ) :
    Module.finrank ℝ (cauchyRiemannPolySubmodule R) = 2 * R + 2 ∧
      Module.finrank ℝ (cauchyRiemannPolySubmodule R) ≠ 2 * R + 1 :=
  ⟨finrank_cauchyRiemannPolySubmodule R, finrank_cauchyRiemannPolySubmodule_ne_two_mul_add_one R⟩

/-! ## Item 6: Section 4 (L735, L798) — 4-Variable Quadratic Parameter Count and `z₂²` Coeff -/

/-- Counterexample to the parameter count `2 * 11` (`L735`): setting all 11 listed `j`-parameters
to `0` while keeping `k₁₅ = 1` still produces a nonzero Cauchy--Riemann polynomial pair
`(quad4Poly 0, quad4Poly k)`, demonstrating that `k₁₅` (and symmetrically `K₁₅`) is an
independent 12th real parameter per complex equation (`2 * 12 = 24 ≠ 2 * 11`). -/
theorem erratum_sec4_k15_independent_witness :
    let j : Fin 15 → ℝ := 0
    let k : Fin 15 → ℝ := fun idx ↦ if idx = 14 then 1 else 0
    SatisfiesCauchyRiemann 2 ![quad4Poly j, quad4Poly j] ![quad4Poly k, quad4Poly k] ∧
      quad4Poly k ≠ 0 := by
  intro j k
  constructor
  · rw [satisfiesCauchyRiemann_quad4_iff]
    refine ⟨?_, ?_⟩ <;> simp [j, k]
  · intro h
    have hev := congrArg (MvPolynomial.eval (Sum.elim (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ))) h
    rw [eval_quad4Poly, map_zero] at hev
    simp [k] at hev

/-- Counterexample to `L798` in the kinetic 4-variable quadratic complex system: taking the valid
Cauchy--Riemann kinetic 4-tuple `(j, k, J, K)` with `j = k = 0`, `J₂ = -1, J₄ = 1`
(`J 1 = -1, J 3 = 1`), and `K₁₀ = -2` (`K 9 = -2`), the system satisfies both
`SatisfiesCauchyRiemann 2` and `HasNoNegativeCrossEffect`, yet at `z₂ = 1` (`x₂ = 1, y₂ = 0`)
the printed expression `(J₁ - i J₇/2) z₂²` evaluates to `0`, whereas the true complex RHS
`(J₂ - i J₁₀/2) z₂²` evaluates to `-1`. -/
theorem erratum_sec4_kinetic_z2_coeff_counterexample :
    let j : Fin 15 → ℝ := 0
    let k : Fin 15 → ℝ := 0
    let J : Fin 15 → ℝ := fun idx ↦ if idx = 1 then -1 else if idx = 3 then 1 else 0
    let K : Fin 15 → ℝ := fun idx ↦ if idx = 9 then -2 else 0
    let x : Fin 2 → ℝ := ![0, 1]
    let y : Fin 2 → ℝ := ![0, 0]
    let z₂ : ℂ := (x 1 : ℂ) + (y 1 : ℂ) * I
    SatisfiesCauchyRiemann 2 ![quad4Poly j, quad4Poly J] ![quad4Poly k, quad4Poly K] ∧
      HasNoNegativeCrossEffect (Sum.elim ![quad4Poly j, quad4Poly J] ![quad4Poly k, quad4Poly K]) ∧
      ((J 0 : ℂ) - ((J 6 / 2 : ℝ) : ℂ) * I) * z₂ ^ 2 ≠
        ((J 1 : ℂ) - ((J 9 / 2 : ℝ) : ℂ) * I) * z₂ ^ 2 := by
  intro j k J K x y z₂
  have hCR : SatisfiesCauchyRiemann 2 ![quad4Poly j, quad4Poly J] ![quad4Poly k, quad4Poly K] := by
    rw [satisfiesCauchyRiemann_quad4_iff]
    refine ⟨?_, ?_⟩
    · simp [j, k]
    · simp [J, K]
  refine ⟨hCR, ?_, ?_⟩
  · rw [hasNoNegativeCrossEffect_quad4CR_iff j k J K hCR]
    simp [j, k, J, K]
  · simp [J, x, y, z₂]

/-! ## Item 7: Appendix Section 6.2 Proposition (L1052--1069) — Quadratic Root Formula -/

/-- The paper's `\dsqr` macro (`L104`): `b² - c² - 4 a d + 2 e A` (with `+ 2 e A` instead of
`- 2 e A`). -/
def paperDsqr (a b c d e A : ℝ) : ℝ := b ^ 2 - c ^ 2 - 4 * a * d + 2 * e * A

/-- Definitional unfolding of `paperDsqr`. -/
theorem paperDsqr_def (a b c d e A : ℝ) :
    paperDsqr a b c d e A = b ^ 2 - c ^ 2 - 4 * a * d + 2 * e * A := by rfl

/-- The paper's `\deaF` macro (`L105`) with `c` in place of the undefined symbol `C`:
`-a e / 2 - 2 b c + d A`. -/
noncomputable def paperDeaF (a b c d e A : ℝ) : ℝ := -(a * e) / 2 - 2 * b * c + d * A

/-- Definitional unfolding of `paperDeaF`. -/
theorem paperDeaF_def (a b c d e A : ℝ) :
    paperDeaF a b c d e A = -(a * e) / 2 - 2 * b * c + d * A := by rfl

/-- The paper's `q` expression (`L1066`). -/
noncomputable def paperQuadQ (a b c d e A : ℝ) : ℝ :=
  Real.sqrt ((1 / 2) * (paperDsqr a b c d e A +
    Real.sqrt (paperDsqr a b c d e A ^ 2 + 4 * paperDeaF a b c d e A ^ 2)))

/-- Definitional unfolding of `paperQuadQ`. -/
theorem paperQuadQ_def (a b c d e A : ℝ) :
    paperQuadQ a b c d e A =
      Real.sqrt ((1 / 2) * (paperDsqr a b c d e A +
        Real.sqrt (paperDsqr a b c d e A ^ 2 + 4 * paperDeaF a b c d e A ^ 2))) := by rfl

/-- The paper's `r` expression (`L1067`). -/
noncomputable def paperQuadR (a b c d e A : ℝ) : ℝ :=
  -Real.sqrt 2 * paperDeaF a b c d e A /
    Real.sqrt (paperDsqr a b c d e A +
      Real.sqrt (paperDsqr a b c d e A ^ 2 + 4 * paperDeaF a b c d e A ^ 2))

/-- Definitional unfolding of `paperQuadR`. -/
theorem paperQuadR_def (a b c d e A : ℝ) :
    paperQuadR a b c d e A =
      -Real.sqrt 2 * paperDeaF a b c d e A /
        Real.sqrt (paperDsqr a b c d e A +
          Real.sqrt (paperDsqr a b c d e A ^ 2 + 4 * paperDeaF a b c d e A ^ 2)) := by rfl

/-- Counterexample 1 to Appendix Section 6.2 Proposition (`L1052--1069`): for
`a = b = c = e = 0, d = 1, A = 1` (polynomial `z² + i`, with `d - i e / 2 = 1 ≠ 0`), neither
sign branch of `(eq:root01)` with the paper's `q, r` (`L1066--1067`) is a root. -/
theorem erratum_app62_quad_roots_counterexample_im :
    ((1 : ℝ) : ℂ) - ((0 : ℝ) / 2 : ℝ) * I ≠ 0 ∧
      ∀ s : ℝ, s = 1 ∨ s = -1 →
        quadComplexPoly 0 1 0 0 1 0
          (quadRootForm1 0 0 1 0 (paperQuadQ 0 0 0 1 0 1) (paperQuadR 0 0 0 1 0 1) s) ≠ 0 := by
  refine ⟨by norm_num, ?_⟩
  have hdsqr : paperDsqr 0 0 0 1 0 1 = 0 := by simp [paperDsqr_def]
  have hdeaf : paperDeaF 0 0 0 1 0 1 = 1 := by simp [paperDeaF_def]
  have hq : paperQuadQ 0 0 0 1 0 1 = 1 := by
    rw [paperQuadQ_def, hdsqr, hdeaf]
    have h4 : Real.sqrt (0 ^ 2 + 4 * (1 : ℝ) ^ 2) = 2 := by
      have : (0 : ℝ) ^ 2 + 4 * (1 : ℝ) ^ 2 = 2 ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    rw [h4]
    norm_num
  have hr : paperQuadR 0 0 0 1 0 1 = -1 := by
    rw [paperQuadR_def, hdsqr, hdeaf]
    have h4 : Real.sqrt (0 ^ 2 + 4 * (1 : ℝ) ^ 2) = 2 := by
      have : (0 : ℝ) ^ 2 + 4 * (1 : ℝ) ^ 2 = 2 ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    rw [h4]
    simp
  intro s hs hzero
  rw [hq, hr, quadComplexPoly_def, quadRootForm1_def] at hzero
  rcases hs with rfl | rfl
  · have him := congrArg Complex.im hzero
    simp only [zero_im] at him
    norm_num [Complex.div_ofNat, sq, Complex.mul_im] at him
  · have him := congrArg Complex.im hzero
    simp only [zero_im] at him
    norm_num [Complex.div_ofNat, sq, Complex.mul_im] at him

/-- Counterexample 2 to Appendix Section 6.2 Proposition (`L1052--1069`), isolating the sign error
on `+ 2 e A` in `\dsqr`: for `a = b = c = d = 0, e = 2, A = 1` (polynomial `i - i z²`, with
`d - i e / 2 = -i ≠ 0`), neither sign branch of `(eq:root01)` with the paper's `q, r` is a root. -/
theorem erratum_app62_quad_roots_counterexample_sign :
    ((0 : ℝ) : ℂ) - ((2 : ℝ) / 2 : ℝ) * I ≠ 0 ∧
      ∀ s : ℝ, s = 1 ∨ s = -1 →
        quadComplexPoly 0 1 0 0 0 2
          (quadRootForm1 0 0 0 2 (paperQuadQ 0 0 0 0 2 1) (paperQuadR 0 0 0 0 2 1) s) ≠ 0 := by
  refine ⟨by norm_num, ?_⟩
  have hdsqr : paperDsqr 0 0 0 0 2 1 = 4 := by simp [paperDsqr_def]; norm_num
  have hdeaf : paperDeaF 0 0 0 0 2 1 = 0 := by simp [paperDeaF_def]
  have hq : paperQuadQ 0 0 0 0 2 1 = 2 := by
    rw [paperQuadQ_def, hdsqr, hdeaf]
    have h16 : Real.sqrt ((4 : ℝ) ^ 2 + 4 * 0 ^ 2) = 4 := by
      have : (4 : ℝ) ^ 2 + 4 * (0 : ℝ) ^ 2 = 4 ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    rw [h16]
    have : (1 / 2 : ℝ) * (4 + 4) = 2 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hr : paperQuadR 0 0 0 0 2 1 = 0 := by
    simp [paperQuadR_def, hdeaf]
  intro s hs hzero
  rw [hq, hr, quadComplexPoly_def, quadRootForm1_def] at hzero
  rcases hs with rfl | rfl
  · have him := congrArg Complex.im hzero
    simp only [zero_im] at him
    norm_num [div_eq_mul_inv, sq, Complex.mul_re, Complex.mul_im] at him
  · have him := congrArg Complex.im hzero
    simp only [zero_im] at him
    norm_num [div_eq_mul_inv, sq, Complex.mul_re, Complex.mul_im] at him

/-- Boundary case of Appendix Section 6.2 Proposition: even after correcting `(ξ, η)` to
`(quadDiscRe, quadDiscIm)`, for `z² + 1` (`a = 1, d = 1, b = c = e = A = 0`, with
`d - i e / 2 = 1 ≠ 0`), we have `ξ = -4 < 0` and `η = 0`, so the radical denominator
`ξ + √(ξ² + η²)` vanishes (handled separately by `isRoot_quadComplexPoly_iff_negReal`). -/
theorem erratum_app62_quad_roots_negReal_denom_zero :
    quadDiscRe 1 0 0 1 0 0 = -4 ∧
      quadDiscIm 1 0 0 1 0 0 = 0 ∧
      quadDiscRe 1 0 0 1 0 0 +
        Real.sqrt (quadDiscRe 1 0 0 1 0 0 ^ 2 + quadDiscIm 1 0 0 1 0 0 ^ 2) = 0 := by
  have hre : quadDiscRe 1 0 0 1 0 0 = -4 := by simp [quadDiscRe_def]
  have him : quadDiscIm 1 0 0 1 0 0 = 0 := by simp [quadDiscIm_def]
  refine ⟨hre, him, ?_⟩
  rw [hre, him]
  have h16 : Real.sqrt ((-4 : ℝ) ^ 2 + 0 ^ 2) = 4 := by
    have : (-4 : ℝ) ^ 2 + 0 ^ 2 = 4 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  linarith

/-! ## Item 8: Appendix Section 6.4 Example 2 (L1134--1147) — Initial Condition Mismatch -/

/-- Counterexample to the stated initial condition `x(0) = 1, y(0) = 2` (`L1134`, `L1138`) for
the displayed solution `x(t) = 2 / √(1 - 8 t)`, `y(t) = 1` (`L1142--1147`) of `(eq:third02)`:
evaluating at `t = 0` yields `(2, 1) ≠ (1, 2)`. -/
theorem erratum_app64_thirdEx2_initial_condition_mismatch :
    thirdEx2X 0 ≠ 1 ∧ thirdEx2Y 0 ≠ 2 := by
  rw [thirdEx2X_zero, thirdEx2Y_zero]
  norm_num

end Papers.arxiv_2402_09842
