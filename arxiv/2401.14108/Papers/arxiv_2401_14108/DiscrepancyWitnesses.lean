/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2401_14108.LyapunovSchmidt
public import Papers.arxiv_2401_14108.PlanarCubic
public import Papers.arxiv_2401_14108.SpectralExamples
public import Papers.arxiv_2401_14108.TheoremFourLinear

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Standing-Assumption Witnesses for Source Statement Discrepancies

This module constructs non-degenerate standing-assumption witnesses on genuine `PeriodicWiener`
carriers verifying the statement discrepancies documented across the formalization of
`arXiv:2401.14108v1`.

## Main declarations

* `erratum_lemma_two_deriv_norm_counterexample`: standing-assumption witness
  $U(z) = 1 + \cos z \in Z$ verifying $\|U'\|_0 = \|U\|_1 - |c_0| \ne \|U\|_1$ and
  $\|U''\|_0 = \|U\|_2 - |c_0| \ne \|U\|_2$ when $c_0 \ne 0$.
* `erratum_bif2_eps_zero_remainder_counterexample`: standing-assumption witness
  verifying that the reduced bifurcation remainder `bifurcationMap - bifurcationJet` at
  $\varepsilon = 0$ has a nonzero fifth-order term $12 \mu_2^2 \mu_3 x^5$ and is not bounded by
  $C |\varepsilon| \|(x, y, \varepsilon)\|^2$.
* `erratum_remark_two_axis_root_and_aMinus_typo`: standing-assumption witnesses
  for coordinate-axis roots under `\eqref{con2}` when $\widetilde{c} = 0$, $\widetilde{a} < 0$ and
  for the tilded $\widetilde{c}$ correction in $a_-$.
* `erratum_remark_two_con3_unscaled_bound_counterexample`: standing-assumption witness
  on `PeriodicWiener 0` with `IsSimpleResonance` satisfying the literal unscaled inequality
  `0 < thmFourDiscriminant < 4 * μ₀ ^ 2` and `σ * μ₀ / υ < 0` in `\eqref{con3}`, yet having
  negative slope discriminant `(at_ - dt) ^ 2 + 4 * bt * ct < 0` and `(0, 0)` as the unique root of
  `planarCubicMap`.

## Source correspondence

* `P3.tex` (`arXiv:2401.14108v1`):
  * Section 2 (Lemma 2 proof, line 192):
    `erratum_lemma_two_deriv_norm_counterexample`.
  * Section 3 (`\label{res}`, `\eqref{bif2}`, lines 653 and 658):
    `erratum_bif2_eps_zero_remainder_counterexample`.
  * Remark 2.1 (`\label{Rem2}`, lines 816, 840, and 865–866):
    `erratum_remark_two_axis_root_and_aMinus_typo`,
    `erratum_remark_two_con3_unscaled_bound_counterexample`.

## Formalization Notes

* In `P3.tex` (`arXiv:2401.14108v1`, Lemma 2 proof, line 192), $\|U'\| = \|U\|_1$ and
  $\|U''\| = \|U\|_2$ omit the zero-mode subtraction $|c_0|$
  (`erratum_lemma_two_deriv_norm_counterexample`); the inequalities
  $\|U'\| \le \|U\|_1$ and $\|U''\| \le \|U\|_2$ still hold and Lemma 2 is unaffected.
* In `P3.tex` (`arXiv:2401.14108v1`, `\eqref{bif2}`, lines 653 and 658), the remainder written as
  $\varepsilon O(\|(x, y, \varepsilon)\|^2)$ vanishes on the $\varepsilon = 0$ slice, whereas the
  reduced map has a nonzero fifth-order term at $\varepsilon = 0$
  (`erratum_bif2_eps_zero_remainder_counterexample`); the sharp remainder bound
  $O(\|(x, y)\|^4 + |\varepsilon| (\|(x, y)\|^2 + |\varepsilon|^2))$ leaves the rescaled equations
  `\eqref{eqR11a}`–`\eqref{eqR11c}` unaffected.
* In `P3.tex` (`arXiv:2401.14108v1`, Remark 2.1, lines 816, 840, and 865–866), coordinate-axis
  roots occur under `\eqref{con2}` when $\widetilde{c} = 0$ and $\widetilde{a} < 0$, the upper
  bound in `\eqref{con3}` omits the factor $\delta_{2k_0}^2$ (`< 4 \delta_{2k_0}^2 \mu_0^2`), and
  two occurrences of $\widetilde{c}$ in $a_-$ are typeset as $c$
  (`erratum_remark_two_axis_root_and_aMinus_typo`,
  `erratum_remark_two_con3_unscaled_bound_counterexample`).
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2401_14108

/-! ### Standing-assumption witnesses for compiled-source statement discrepancies -/

section FormalizationWitnesses

/-- Non-degenerate standing-assumption witness $U(z) = 1 + \cos z \in Z$ verifying that
`‖deriv1CLM U‖ = 1 ≠ 2 = ‖U‖₁` and `‖deriv2CLM U‖ = 1 ≠ 2 = ‖U‖₂` whenever the zero Fourier mode
is nonzero. -/
theorem erratum_lemma_two_deriv_norm_counterexample :
    0 < (1 / 10 : ℝ) ∧ 0 < exampleLambda ∧ 0 < exampleOmega ∧ examplePhase ≠ 0 ∧
      let U : PeriodicWiener 2 :=
        PeriodicWiener.constMode 2 1 + PeriodicWiener.cosMode 2 1 one_ne_zero
      let U₁ : PeriodicWiener 1 := PeriodicWiener.inclCLM (Nat.le_succ 1) U
      U ≠ 0 ∧ PeriodicWiener.deriv2CLM U ≠ 0 ∧
        ‖PeriodicWiener.deriv1CLM U₁‖ = 1 ∧ ‖U₁‖ = 2 ∧
        ‖PeriodicWiener.deriv2CLM U‖ = 1 ∧ ‖U‖ = 2 ∧
        ‖PeriodicWiener.deriv1CLM U₁‖ ≠ ‖U₁‖ ∧
        ‖PeriodicWiener.deriv2CLM U‖ ≠ ‖U‖ := by
  refine ⟨by norm_num, exampleLambda_pos, exampleOmega_pos, examplePhase_ne_zero, ?_⟩
  dsimp only
  set U : PeriodicWiener 2 :=
    PeriodicWiener.constMode 2 1 + PeriodicWiener.cosMode 2 1 one_ne_zero
  set U₁ : PeriodicWiener 1 := PeriodicWiener.inclCLM (Nat.le_succ 1) U
  have hc0 : PeriodicWiener.coeff U 0 = 1 := by simp [U]
  have hU_ne : U ≠ 0 := fun h0 ↦ by simp [h0] at hc0
  have hd2 : PeriodicWiener.deriv2CLM U = -PeriodicWiener.cosMode 0 1 one_ne_zero := by
    simp [U]
  have hd2_ne : PeriodicWiener.deriv2CLM U ≠ 0 := fun h0 ↦ by
    have hc1 := congrArg (fun V ↦ PeriodicWiener.coeff V 1) (hd2.symm.trans h0)
    simp at hc1
  have hnorm_d2 : ‖PeriodicWiener.deriv2CLM U‖ = 1 := by
    rw [hd2, norm_neg, PeriodicWiener.norm_cosMode, wienerWeight_zero_order]
  have hnorm_U : ‖U‖ = 2 := by
    have heq := PeriodicWiener.norm_deriv2CLM_eq U
    rw [hnorm_d2, hc0, norm_one] at heq
    linarith
  have hU1_eq : U₁ = PeriodicWiener.constMode 1 1 + PeriodicWiener.cosMode 1 1 one_ne_zero :=
    PeriodicWiener.ext_apply fun z ↦ by simp [U₁, U]
  have hd1 : PeriodicWiener.deriv1CLM U₁ = -PeriodicWiener.sinMode 0 1 one_ne_zero := by
    rw [hU1_eq, map_add, PeriodicWiener.deriv1CLM_constMode, PeriodicWiener.deriv1CLM_cosMode]
    simp
  have hshift_sin : PeriodicWiener.shiftCLM 0 (Real.pi / 2)
      (PeriodicWiener.sinMode 0 1 one_ne_zero) = PeriodicWiener.cosMode 0 1 one_ne_zero :=
    PeriodicWiener.ext_apply fun z ↦ by simp [Real.sin_add_pi_div_two]
  have hnorm_d1 : ‖PeriodicWiener.deriv1CLM U₁‖ = 1 := by
    rw [hd1, norm_neg, ← PeriodicWiener.norm_shiftCLM 0 (Real.pi / 2), hshift_sin,
      PeriodicWiener.norm_cosMode, wienerWeight_zero_order]
  have hnorm_U1 : ‖U₁‖ = 2 := by
    have heq := PeriodicWiener.norm_deriv1CLM_eq U₁
    have hc10 : PeriodicWiener.coeff U₁ 0 = 1 := by simp [U₁, hc0]
    rw [hnorm_d1, hc10, norm_one] at heq
    linarith
  exact ⟨hU_ne, hd2_ne, hnorm_d1, hnorm_U1, hnorm_d2, hnorm_U,
    by rw [hnorm_d1, hnorm_U1]; norm_num, by rw [hnorm_d2, hnorm_U]; norm_num⟩

private theorem coeff_mulWeighted_pairMode_one {m : ℕ} (n : ℤ) (hn : n ≠ 0)
    (V : PeriodicWiener m) (k : ℤ) :
    PeriodicWiener.coeff
      (PeriodicWiener.mulWeighted (PeriodicWiener.pairMode m n hn 1) V) k =
      PeriodicWiener.coeff V (k - n) + PeriodicWiener.coeff V (k + n) := by
  have hne : n ≠ -n := fun h ↦ hn (by omega)
  rw [PeriodicWiener.coeff_mulWeighted, DiscreteConvolution.AddLpOneAlgebra.ofConv_mul_apply,
    tsum_eq_sum (s := {n, -n})]
  · rw [Finset.sum_pair hne]
    simp [sub_neg_eq_add]
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [hj.1, hj.2]

private theorem coeff_mulWeighted_pairMode_one_self {m : ℕ} (n : ℤ) (hn : n ≠ 0) (k : ℤ) :
    PeriodicWiener.coeff
      (PeriodicWiener.mulWeighted (PeriodicWiener.pairMode m n hn 1)
        (PeriodicWiener.pairMode m n hn 1)) k =
      if k = 2 * n ∨ k = -(2 * n) then 1 else if k = 0 then 2 else 0 := by
  rw [coeff_mulWeighted_pairMode_one, PeriodicWiener.coeff_pairMode, PeriodicWiener.coeff_pairMode]
  by_cases h1 : k = 2 * n
  · subst h1
    have ha : 2 * n - n = n := by omega
    have hb : 2 * n + n ≠ n := by omega
    have hc : 2 * n + n ≠ -n := by omega
    simp [ha, hb, hc]
  · by_cases h2 : k = -(2 * n)
    · subst h2
      have hne : n ≠ -n := fun h ↦ hn (by omega)
      have ha : -(2 * n) - n ≠ n := by omega
      have hb : -(2 * n) - n ≠ -n := by omega
      have hc : -(2 * n) + n = -n := by omega
      simp [ha, hb, hc, hne.symm]
    · by_cases h0 : k = 0
      · subst h0
        have ha : (0 : ℤ) - n = -n := by omega
        have hb : (0 : ℤ) + n = n := by omega
        have hne : -n ≠ n := fun h ↦ hn (by omega)
        simp [ha, hb, hne, h1, h2]
        ring
      · have h1' : k - n ≠ n := by omega
        have h2' : k - n ≠ -n := by omega
        have h3' : k + n ≠ n := by omega
        have h4' : k + n ≠ -n := by omega
        simp [h1, h2, h0, h1', h2', h3', h4']

private theorem norm_coeff_mulWeighted_le_two (U V : PeriodicWiener 2) (k : ℤ) :
    ‖PeriodicWiener.coeff (PeriodicWiener.mulWeighted U V) k‖ ≤ ‖U‖ * ‖V‖ := by
  have heq : PeriodicWiener.inclCLM (Nat.zero_le 2) (PeriodicWiener.mulWeighted U V) =
      PeriodicWiener.inclCLM (Nat.zero_le 2) U * PeriodicWiener.inclCLM (Nat.zero_le 2) V :=
    PeriodicWiener.ext_apply fun z ↦ by simp
  rw [← PeriodicWiener.coeff_inclCLM (Nat.zero_le 2), heq]
  exact (PeriodicWiener.norm_coeff_le _ k).trans
    ((PeriodicWiener.lemma_one _ _).trans (mul_le_mul (PeriodicWiener.norm_inclCLM_le _ U)
      (PeriodicWiener.norm_inclCLM_le _ V) (norm_nonneg _) (norm_nonneg _)))

private theorem resMultiplier_example_three :
    resMultiplier exampleLambda exampleOmega examplePhase 3 = -416 / 25 := by
  have hs2 : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  rw [resMultiplier_def, exampleOmega_sq, examplePhase_def, exampleLambda_def]
  rw [show ((3 : ℤ) : ℝ) * (Real.pi / 4) = Real.pi - Real.pi / 4 by push_cast; ring,
    Real.cos_pi_sub, Real.cos_pi_div_four]
  push_cast; field_simp [hs2]; norm_num

private theorem fifth_order_mode_identities
    {x₀ : ℝ} {u₀ : PeriodicWiener 2}
    (hu_mem : u₀ ∈ resRangeSubmodule 2 1)
    (hfp : u₀ = resRightInvCLM exampleSimpleResonanceOne
      (resQuadOp exampleLambda exampleOmega examplePhase
        (x₀ • PeriodicWiener.pairMode 2 1 one_ne_zero 1 + u₀))) :
    let P₁ := PeriodicWiener.pairMode 2 1 one_ne_zero 1
    let P₂ := PeriodicWiener.pairMode 2 2 (by decide) 1
    let μ₂ : ℝ := (1 - resMultiplier exampleLambda exampleOmega examplePhase 2) /
      resMultiplier exampleLambda exampleOmega examplePhase 2
    let μ₃ : ℝ := (1 - resMultiplier exampleLambda exampleOmega examplePhase 3) /
      resMultiplier exampleLambda exampleOmega examplePhase 3
    let E : PeriodicWiener 2 := u₀ - (μ₂ * x₀ ^ 2) • P₂
    let Uₓ : PeriodicWiener 2 := x₀ • P₁ + u₀
    PeriodicWiener.coeff E 3 - ((2 * μ₂ * μ₃ * x₀ ^ 3 : ℝ) : ℂ) =
        (μ₃ : ℂ) * (((2 * x₀ : ℝ) : ℂ) * (PeriodicWiener.coeff E 2 + PeriodicWiener.coeff E 4) +
          PeriodicWiener.coeff (PeriodicWiener.mulWeighted u₀ u₀) 3) ∧
      PeriodicWiener.coeff E 2 - ((4 * μ₂ ^ 2 * μ₃ * x₀ ^ 4 : ℝ) : ℂ) =
        ((2 * μ₂ * x₀ : ℝ) : ℂ) * (PeriodicWiener.coeff E 3 - ((2 * μ₂ * μ₃ * x₀ ^ 3 : ℝ) : ℂ)) +
          ((2 * μ₂ ^ 2 * x₀ ^ 2 : ℝ) : ℂ) *
            PeriodicWiener.coeff (PeriodicWiener.mulWeighted P₂ E) 2 +
          (μ₂ : ℂ) * PeriodicWiener.coeff (PeriodicWiener.mulWeighted E E) 2 ∧
      PeriodicWiener.coeff (PeriodicWiener.mulWeighted Uₓ Uₓ) 1 -
          ((2 * μ₂ * x₀ ^ 3 : ℝ) : ℂ) - ((12 * μ₂ ^ 2 * μ₃ * x₀ ^ 5 : ℝ) : ℂ) =
        ((2 * x₀ : ℝ) : ℂ) * (PeriodicWiener.coeff E 2 - ((4 * μ₂ ^ 2 * μ₃ * x₀ ^ 4 : ℝ) : ℂ)) +
          ((2 * μ₂ * x₀ ^ 2 : ℝ) : ℂ) *
            (PeriodicWiener.coeff E 3 - ((2 * μ₂ * μ₃ * x₀ ^ 3 : ℝ) : ℂ)) +
          PeriodicWiener.coeff (PeriodicWiener.mulWeighted E E) 1 := by
  dsimp only
  let P₁ := PeriodicWiener.pairMode 2 1 one_ne_zero 1
  let P₂ := PeriodicWiener.pairMode 2 2 (by decide) 1
  let μ₂ : ℝ := (1 - resMultiplier exampleLambda exampleOmega examplePhase 2) /
    resMultiplier exampleLambda exampleOmega examplePhase 2
  let μ₃ : ℝ := (1 - resMultiplier exampleLambda exampleOmega examplePhase 3) /
    resMultiplier exampleLambda exampleOmega examplePhase 3
  let E : PeriodicWiener 2 := u₀ - (μ₂ * x₀ ^ 2) • P₂
  let Uₓ : PeriodicWiener 2 := x₀ • P₁ + u₀
  have hE1 : PeriodicWiener.coeff E 1 = 0 ∧ PeriodicWiener.coeff E (-1) = 0 := by
    rcases mem_resRangeSubmodule_iff.mp hu_mem with ⟨h1, hm1⟩
    have hp1 : PeriodicWiener.coeff P₂ 1 = 0 := by simp [P₂]
    have hpm1 : PeriodicWiener.coeff P₂ (-1) = 0 := by simp [P₂]
    exact ⟨by dsimp [E]; rw [PeriodicWiener.coeff_sub, PeriodicWiener.coeff_smul, h1, hp1,
      mul_zero, sub_zero],
      by dsimp [E]; rw [PeriodicWiener.coeff_sub, PeriodicWiener.coeff_smul, hm1, hpm1,
      mul_zero, sub_zero]⟩
  have hE0 : PeriodicWiener.coeff E 0 = 0 := by
    have hu0 : PeriodicWiener.coeff u₀ 0 = 0 := by rw [hfp, coeff_resRightInvCLM]; simp
    have hp0 : PeriodicWiener.coeff P₂ 0 = 0 := by simp [P₂]
    dsimp [E]
    rw [PeriodicWiener.coeff_sub, PeriodicWiener.coeff_smul, hu0, hp0, mul_zero, sub_zero]
  have hu2_split : PeriodicWiener.coeff u₀ 2 = ((μ₂ * x₀ ^ 2 : ℝ) : ℂ) +
      PeriodicWiener.coeff E 2 := by
    have hP2_c2 : PeriodicWiener.coeff P₂ 2 = 1 := by simp [P₂]
    have hsub2 : PeriodicWiener.coeff E 2 =
        PeriodicWiener.coeff u₀ 2 - ((μ₂ * x₀ ^ 2 : ℝ) : ℂ) := by
      dsimp [E]
      rw [PeriodicWiener.coeff_sub, PeriodicWiener.coeff_smul, hP2_c2, mul_one]
    linear_combination -hsub2
  have hE3_eq : PeriodicWiener.coeff E 3 - ((2 * μ₂ * μ₃ * x₀ ^ 3 : ℝ) : ℂ) =
      (μ₃ : ℂ) * (((2 * x₀ : ℝ) : ℂ) * (PeriodicWiener.coeff E 2 + PeriodicWiener.coeff E 4) +
        PeriodicWiener.coeff (PeriodicWiener.mulWeighted u₀ u₀) 3) := by
    have hc3 : PeriodicWiener.coeff E 3 =
        (μ₃ : ℂ) * PeriodicWiener.coeff (PeriodicWiener.mulWeighted Uₓ Uₓ) 3 := by
      have hp2 : PeriodicWiener.coeff P₂ 3 = 0 := by simp [P₂]
      have hu3 : PeriodicWiener.coeff u₀ 3 =
          (μ₃ : ℂ) * PeriodicWiener.coeff (PeriodicWiener.mulWeighted Uₓ Uₓ) 3 := by
        conv_lhs => rw [hfp]
        rw [coeff_resRightInvCLM, coeff_resQuadOp, ite_eq_right (by decide)]
        dsimp [μ₃, Uₓ, P₁]; push_cast; ring
      dsimp [E]
      rw [PeriodicWiener.coeff_sub, PeriodicWiener.coeff_smul, hp2, mul_zero, sub_zero, hu3]
    have hexp3 : PeriodicWiener.mulWeighted Uₓ Uₓ =
        (x₀ ^ 2) • PeriodicWiener.mulWeighted P₁ P₁ +
          (2 * x₀) • PeriodicWiener.mulWeighted P₁ u₀ + PeriodicWiener.mulWeighted u₀ u₀ :=
      PeriodicWiener.ext_apply fun _ ↦ by dsimp [Uₓ]; simp; ring
    have hp11_3 : PeriodicWiener.coeff (PeriodicWiener.mulWeighted P₁ P₁) 3 = 0 := by
      dsimp [P₁]; rw [coeff_mulWeighted_pairMode_one_self]; simp
    have hu_4 : PeriodicWiener.coeff u₀ 4 = PeriodicWiener.coeff E 4 := by
      have hp24 : PeriodicWiener.coeff P₂ 4 = 0 := by simp [P₂]
      symm; dsimp [E]
      rw [PeriodicWiener.coeff_sub, PeriodicWiener.coeff_smul, hp24, mul_zero, sub_zero]
    rw [hc3, hexp3, PeriodicWiener.coeff_add, PeriodicWiener.coeff_add, PeriodicWiener.coeff_smul,
      PeriodicWiener.coeff_smul, hp11_3, mul_zero, zero_add]
    dsimp [P₁]; rw [coeff_mulWeighted_pairMode_one, show (3 : ℤ) - 1 = 2 by decide,
      show (3 : ℤ) + 1 = 4 by decide, hu2_split, hu_4]
    push_cast; ring
  have hexp6 : PeriodicWiener.mulWeighted Uₓ Uₓ =
      (x₀ ^ 2) • PeriodicWiener.mulWeighted P₁ P₁ +
        (2 * μ₂ * x₀ ^ 3) • PeriodicWiener.mulWeighted P₁ P₂ +
        (μ₂ ^ 2 * x₀ ^ 4) • PeriodicWiener.mulWeighted P₂ P₂ +
        (2 * x₀) • PeriodicWiener.mulWeighted P₁ E +
        (2 * μ₂ * x₀ ^ 2) • PeriodicWiener.mulWeighted P₂ E +
        PeriodicWiener.mulWeighted E E := by
    have hU_split : Uₓ = x₀ • P₁ + (μ₂ * x₀ ^ 2) • P₂ + E := by dsimp [Uₓ, E]; abel
    rw [hU_split]; exact PeriodicWiener.ext_apply fun _ ↦ by simp; ring
  have hE2_eq : PeriodicWiener.coeff E 2 - ((4 * μ₂ ^ 2 * μ₃ * x₀ ^ 4 : ℝ) : ℂ) =
      ((2 * μ₂ * x₀ : ℝ) : ℂ) * (PeriodicWiener.coeff E 3 - ((2 * μ₂ * μ₃ * x₀ ^ 3 : ℝ) : ℂ)) +
        ((2 * μ₂ ^ 2 * x₀ ^ 2 : ℝ) : ℂ) *
          PeriodicWiener.coeff (PeriodicWiener.mulWeighted P₂ E) 2 +
        (μ₂ : ℂ) * PeriodicWiener.coeff (PeriodicWiener.mulWeighted E E) 2 := by
    have hu2 : ((μ₂ * x₀ ^ 2 : ℝ) : ℂ) + PeriodicWiener.coeff E 2 =
        (μ₂ : ℂ) * PeriodicWiener.coeff (PeriodicWiener.mulWeighted Uₓ Uₓ) 2 := by
      rw [← hu2_split]
      conv_lhs => rw [hfp]
      rw [coeff_resRightInvCLM, coeff_resQuadOp, ite_eq_right (by decide)]
      dsimp [μ₂, Uₓ, P₁]; push_cast; ring
    have hp11_2 : PeriodicWiener.coeff (PeriodicWiener.mulWeighted P₁ P₁) 2 = 1 := by
      dsimp [P₁]; rw [coeff_mulWeighted_pairMode_one_self]; simp
    have hp12_2 : PeriodicWiener.coeff (PeriodicWiener.mulWeighted P₁ P₂) 2 = 0 := by
      dsimp [P₁]; rw [coeff_mulWeighted_pairMode_one]; simp [P₂]
    have hp22_2 : PeriodicWiener.coeff (PeriodicWiener.mulWeighted P₂ P₂) 2 = 0 := by
      dsimp [P₂]; rw [coeff_mulWeighted_pairMode_one_self]; simp
    have hp1E_2 : PeriodicWiener.coeff (PeriodicWiener.mulWeighted P₁ E) 2 =
        PeriodicWiener.coeff E 3 := by
      dsimp [P₁]
      rw [coeff_mulWeighted_pairMode_one, show (2 : ℤ) - 1 = 1 by decide,
        show (2 : ℤ) + 1 = 3 by decide, hE1.1, zero_add]
    rw [hexp6] at hu2
    simp only [PeriodicWiener.coeff_add, PeriodicWiener.coeff_smul, hp11_2, hp12_2, hp22_2,
      hp1E_2, mul_one, mul_zero, add_zero] at hu2
    push_cast at hu2 ⊢
    linear_combination hu2
  have hmode1_eq : PeriodicWiener.coeff (PeriodicWiener.mulWeighted Uₓ Uₓ) 1 -
      ((2 * μ₂ * x₀ ^ 3 : ℝ) : ℂ) - ((12 * μ₂ ^ 2 * μ₃ * x₀ ^ 5 : ℝ) : ℂ) =
      ((2 * x₀ : ℝ) : ℂ) * (PeriodicWiener.coeff E 2 - ((4 * μ₂ ^ 2 * μ₃ * x₀ ^ 4 : ℝ) : ℂ)) +
        ((2 * μ₂ * x₀ ^ 2 : ℝ) : ℂ) *
          (PeriodicWiener.coeff E 3 - ((2 * μ₂ * μ₃ * x₀ ^ 3 : ℝ) : ℂ)) +
        PeriodicWiener.coeff (PeriodicWiener.mulWeighted E E) 1 := by
    have hp11_1 : PeriodicWiener.coeff (PeriodicWiener.mulWeighted P₁ P₁) 1 = 0 := by
      dsimp [P₁]; rw [coeff_mulWeighted_pairMode_one_self]; simp
    have hp12_1 : PeriodicWiener.coeff (PeriodicWiener.mulWeighted P₁ P₂) 1 = 1 := by
      dsimp [P₁]; rw [coeff_mulWeighted_pairMode_one]; simp [P₂]
    have hp22_1 : PeriodicWiener.coeff (PeriodicWiener.mulWeighted P₂ P₂) 1 = 0 := by
      dsimp [P₂]; rw [coeff_mulWeighted_pairMode_one_self]; simp
    have hp1E_1 : PeriodicWiener.coeff (PeriodicWiener.mulWeighted P₁ E) 1 =
        PeriodicWiener.coeff E 2 := by
      dsimp [P₁]
      rw [coeff_mulWeighted_pairMode_one, show (1 : ℤ) - 1 = 0 by decide,
        show (1 : ℤ) + 1 = 2 by decide, hE0, zero_add]
    have hp2E_1 : PeriodicWiener.coeff (PeriodicWiener.mulWeighted P₂ E) 1 =
        PeriodicWiener.coeff E 3 := by
      dsimp [P₂]
      rw [coeff_mulWeighted_pairMode_one, show (1 : ℤ) - 2 = -1 by decide,
        show (1 : ℤ) + 2 = 3 by decide, hE1.2, zero_add]
    rw [hexp6]
    simp only [PeriodicWiener.coeff_add, PeriodicWiener.coeff_smul, hp11_1, hp12_1, hp22_1,
      hp1E_1, hp2E_1, mul_zero, mul_one, zero_add, add_zero]
    push_cast; ring
  exact ⟨hE3_eq, hE2_eq, hmode1_eq⟩

private theorem fifth_order_norm_bootstrap
    {x₀ C₀ μ₂ μ₃ : ℝ} {u₀ P₂ : PeriodicWiener 2}
    (hx₀_pos : 0 < x₀) (hx₀_le1 : x₀ ≤ 1) (hC₀_pos : 0 < C₀)
    (hE_le : ‖u₀ - (μ₂ * x₀ ^ 2) • P₂‖ ≤ C₀ * x₀ ^ 3)
    (hE3_eq : PeriodicWiener.coeff (u₀ - (μ₂ * x₀ ^ 2) • P₂) 3 -
        ((2 * μ₂ * μ₃ * x₀ ^ 3 : ℝ) : ℂ) =
      (μ₃ : ℂ) * (((2 * x₀ : ℝ) : ℂ) *
        (PeriodicWiener.coeff (u₀ - (μ₂ * x₀ ^ 2) • P₂) 2 +
          PeriodicWiener.coeff (u₀ - (μ₂ * x₀ ^ 2) • P₂) 4) +
        PeriodicWiener.coeff (PeriodicWiener.mulWeighted u₀ u₀) 3))
    (hE2_eq : PeriodicWiener.coeff (u₀ - (μ₂ * x₀ ^ 2) • P₂) 2 -
        ((4 * μ₂ ^ 2 * μ₃ * x₀ ^ 4 : ℝ) : ℂ) =
      ((2 * μ₂ * x₀ : ℝ) : ℂ) *
        (PeriodicWiener.coeff (u₀ - (μ₂ * x₀ ^ 2) • P₂) 3 -
          ((2 * μ₂ * μ₃ * x₀ ^ 3 : ℝ) : ℂ)) +
        ((2 * μ₂ ^ 2 * x₀ ^ 2 : ℝ) : ℂ) *
          PeriodicWiener.coeff (PeriodicWiener.mulWeighted P₂ (u₀ - (μ₂ * x₀ ^ 2) • P₂)) 2 +
        (μ₂ : ℂ) * PeriodicWiener.coeff
          (PeriodicWiener.mulWeighted (u₀ - (μ₂ * x₀ ^ 2) • P₂) (u₀ - (μ₂ * x₀ ^ 2) • P₂)) 2) :
    let E := u₀ - (μ₂ * x₀ ^ 2) • P₂
    let Ku : ℝ := |μ₂| * ‖P₂‖ + C₀
    let C₃ : ℝ := |μ₃| * (4 * C₀ + Ku ^ 2)
    let C₂ : ℝ := 2 * |μ₂| * C₃ + 2 * μ₂ ^ 2 * ‖P₂‖ * C₀ + |μ₂| * C₀ ^ 2
    let M : ℝ := 2 * C₂ + 2 * |μ₂| * C₃ + C₀ ^ 2 + 1
    ‖((2 * x₀ : ℝ) : ℂ) * (PeriodicWiener.coeff E 2 - ((4 * μ₂ ^ 2 * μ₃ * x₀ ^ 4 : ℝ) : ℂ)) +
      ((2 * μ₂ * x₀ ^ 2 : ℝ) : ℂ) *
        (PeriodicWiener.coeff E 3 - ((2 * μ₂ * μ₃ * x₀ ^ 3 : ℝ) : ℂ)) +
      PeriodicWiener.coeff (PeriodicWiener.mulWeighted E E) 1‖ ≤ M * x₀ ^ 6 := by
  dsimp only
  set E := u₀ - (μ₂ * x₀ ^ 2) • P₂
  let Ku : ℝ := |μ₂| * ‖P₂‖ + C₀
  let C₃ : ℝ := |μ₃| * (4 * C₀ + Ku ^ 2)
  let C₂ : ℝ := 2 * |μ₂| * C₃ + 2 * μ₂ ^ 2 * ‖P₂‖ * C₀ + |μ₂| * C₀ ^ 2
  let M : ℝ := 2 * C₂ + 2 * |μ₂| * C₃ + C₀ ^ 2 + 1
  have hu_norm : ‖u₀‖ ≤ Ku * x₀ ^ 2 := by
    have hsplit : u₀ = (μ₂ * x₀ ^ 2) • P₂ + E := by dsimp [E]; abel
    rw [hsplit]
    calc ‖(μ₂ * x₀ ^ 2) • P₂ + E‖
        ≤ ‖(μ₂ * x₀ ^ 2) • P₂‖ + ‖E‖ := norm_add_le _ _
      _ ≤ |μ₂| * x₀ ^ 2 * ‖P₂‖ + C₀ * x₀ ^ 3 := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg x₀)]
          exact add_le_add le_rfl hE_le
      _ ≤ |μ₂| * x₀ ^ 2 * ‖P₂‖ + C₀ * x₀ ^ 2 := by
          have hx3 : x₀ ^ 3 ≤ x₀ ^ 2 := by nlinarith [sq_nonneg x₀, hx₀_le1]
          linarith [mul_le_mul_of_nonneg_left hx3 hC₀_pos.le]
      _ = Ku * x₀ ^ 2 := by dsimp [Ku]; ring
  have hE3_le : ‖PeriodicWiener.coeff E 3 - ((2 * μ₂ * μ₃ * x₀ ^ 3 : ℝ) : ℂ)‖ ≤ C₃ * x₀ ^ 4 := by
    rw [hE3_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h24 : ‖PeriodicWiener.coeff E 2 + PeriodicWiener.coeff E 4‖ ≤ 2 * C₀ * x₀ ^ 3 := by
      calc ‖PeriodicWiener.coeff E 2 + PeriodicWiener.coeff E 4‖
          ≤ ‖PeriodicWiener.coeff E 2‖ + ‖PeriodicWiener.coeff E 4‖ := norm_add_le _ _
        _ ≤ ‖E‖ + ‖E‖ := add_le_add (PeriodicWiener.norm_coeff_le _ _)
            (PeriodicWiener.norm_coeff_le _ _)
        _ ≤ C₀ * x₀ ^ 3 + C₀ * x₀ ^ 3 := add_le_add hE_le hE_le
        _ = 2 * C₀ * x₀ ^ 3 := by ring
    have huu3 : ‖PeriodicWiener.coeff (PeriodicWiener.mulWeighted u₀ u₀) 3‖ ≤ Ku ^ 2 * x₀ ^ 4 :=
      (norm_coeff_mulWeighted_le_two _ _ 3).trans
        ((mul_le_mul hu_norm hu_norm (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hsum : ‖((2 * x₀ : ℝ) : ℂ) * (PeriodicWiener.coeff E 2 + PeriodicWiener.coeff E 4) +
        PeriodicWiener.coeff (PeriodicWiener.mulWeighted u₀ u₀) 3‖ ≤
        (4 * C₀ + Ku ^ 2) * x₀ ^ 4 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [mul_le_mul_of_nonneg_left h24 (by positivity : 0 ≤ 2 * x₀), huu3,
        show 2 * x₀ * (2 * C₀ * x₀ ^ 3) + Ku ^ 2 * x₀ ^ 4 = (4 * C₀ + Ku ^ 2) * x₀ ^ 4 by ring]
    exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg μ₃)).trans_eq (by dsimp [C₃]; ring)
  have hE2_le : ‖PeriodicWiener.coeff E 2 - ((4 * μ₂ ^ 2 * μ₃ * x₀ ^ 4 : ℝ) : ℂ)‖ ≤
      C₂ * x₀ ^ 5 := by
    rw [hE2_eq]
    have ht1 : ‖((2 * μ₂ * x₀ : ℝ) : ℂ) *
        (PeriodicWiener.coeff E 3 - ((2 * μ₂ * μ₃ * x₀ ^ 3 : ℝ) : ℂ))‖ ≤
        2 * |μ₂| * C₃ * x₀ ^ 5 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg zero_le_two, abs_of_pos hx₀_pos]
      exact (mul_le_mul_of_nonneg_left hE3_le (by positivity)).trans_eq (by ring)
    have ht2 : ‖((2 * μ₂ ^ 2 * x₀ ^ 2 : ℝ) : ℂ) *
        PeriodicWiener.coeff (PeriodicWiener.mulWeighted P₂ E) 2‖ ≤
        2 * μ₂ ^ 2 * ‖P₂‖ * C₀ * x₀ ^ 5 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hm := (norm_coeff_mulWeighted_le_two P₂ E 2).trans
        (mul_le_mul_of_nonneg_left hE_le (norm_nonneg P₂))
      exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by ring)
    have ht3 : ‖(μ₂ : ℂ) * PeriodicWiener.coeff (PeriodicWiener.mulWeighted E E) 2‖ ≤
        |μ₂| * C₀ ^ 2 * x₀ ^ 5 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hm := (norm_coeff_mulWeighted_le_two E E 2).trans
        ((mul_le_mul hE_le hE_le (norm_nonneg _) (by positivity)).trans_eq
          (by ring : C₀ * x₀ ^ 3 * (C₀ * x₀ ^ 3) = C₀ ^ 2 * x₀ ^ 6))
      have hx65 : C₀ ^ 2 * x₀ ^ 6 ≤ C₀ ^ 2 * x₀ ^ 5 := by
        have hx : x₀ ^ 6 ≤ x₀ ^ 5 := by
          rw [show x₀ ^ 6 = x₀ ^ 5 * x₀ by ring]
          exact mul_le_of_le_one_right (by positivity) hx₀_le1
        exact mul_le_mul_of_nonneg_left hx (sq_nonneg C₀)
      exact (mul_le_mul_of_nonneg_left (hm.trans hx65) (abs_nonneg μ₂)).trans_eq (by ring)
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    dsimp [C₂]; linarith
  have hs1 : ‖((2 * x₀ : ℝ) : ℂ) *
      (PeriodicWiener.coeff E 2 - ((4 * μ₂ ^ 2 * μ₃ * x₀ ^ 4 : ℝ) : ℂ))‖ ≤ 2 * C₂ * x₀ ^ 6 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hE2_le (by positivity)).trans_eq (by ring)
  have hs2 : ‖((2 * μ₂ * x₀ ^ 2 : ℝ) : ℂ) *
      (PeriodicWiener.coeff E 3 - ((2 * μ₂ * μ₃ * x₀ ^ 3 : ℝ) : ℂ))‖ ≤
      2 * |μ₂| * C₃ * x₀ ^ 6 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg zero_le_two, abs_of_nonneg (sq_nonneg x₀)]
    exact (mul_le_mul_of_nonneg_left hE3_le (by positivity)).trans_eq (by ring)
  have hs3 : ‖PeriodicWiener.coeff (PeriodicWiener.mulWeighted E E) 1‖ ≤ C₀ ^ 2 * x₀ ^ 6 :=
    (norm_coeff_mulWeighted_le_two _ _ 1).trans
      ((mul_le_mul hE_le hE_le (norm_nonneg _) (by positivity)).trans_eq (by ring))
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  linarith [pow_pos hx₀_pos 6]

/-- Standing-assumption counterexample showing that the reduced bifurcation remainder
`bifurcationMap - bifurcationJet` at `γ = 1 / 10`, `la = 12 / (37 * √2)`, `ω = √37 / 5`,
`p = π / 4`, `k₀ = 1`, and `h(z) = cos z` is not bounded by `C * |ε| * ‖((x, y), ε)‖ ^ 2` near
`((0, 0), 0)`, because its `ε = 0` slice has a nonzero fifth-order term `12 * μ₂ ^ 2 * μ₃ * x ^ 5`.
-/
theorem erratum_bif2_eps_zero_remainder_counterexample :
    0 < (1 / 10 : ℝ) ∧ 0 < exampleLambda ∧ 0 < exampleOmega ∧ examplePhase ≠ 0 ∧
      ¬ ∃ C : ℝ, ∀ᶠ p_arg : (ℝ × ℝ) × ℝ in 𝓝 ((0, 0), 0),
        ‖bifurcationMap (1 / 10) exampleLambda exampleOmega examplePhase
            (PeriodicWiener.cosMode 0 1 one_ne_zero) exampleSimpleResonanceOne p_arg -
          bifurcationJet (1 / 10) exampleLambda exampleOmega examplePhase 1
            (PeriodicWiener.cosMode 0 1 one_ne_zero) p_arg‖ ≤
          C * |p_arg.2| * ‖p_arg‖ ^ 2 := by
  refine ⟨by norm_num, exampleLambda_pos, exampleOmega_pos, examplePhase_ne_zero, ?_⟩
  rintro ⟨C_false, hC_false⟩
  let h₀ := PeriodicWiener.cosMode 0 1 one_ne_zero
  let hR := exampleSimpleResonanceOne
  let P₁ := PeriodicWiener.pairMode 2 1 one_ne_zero 1
  let P₂ := PeriodicWiener.pairMode 2 2 (by decide) 1
  have hδ1 : resMultiplier exampleLambda exampleOmega examplePhase 1 = 0 :=
    hR.resMultiplier_eq_zero_iff.mpr (Or.inl rfl)
  have hδ2 : resMultiplier exampleLambda exampleOmega examplePhase 2 = -123 / 25 :=
    remark_two_2_simple.2.2.2.1
  have hδ3 : resMultiplier exampleLambda exampleOmega examplePhase 3 = -416 / 25 :=
    resMultiplier_example_three
  let μ₂ : ℝ := (1 - resMultiplier exampleLambda exampleOmega examplePhase 2) /
    resMultiplier exampleLambda exampleOmega examplePhase 2
  let μ₃ : ℝ := (1 - resMultiplier exampleLambda exampleOmega examplePhase 3) /
    resMultiplier exampleLambda exampleOmega examplePhase 3
  have hμ2_val : μ₂ = -148 / 123 := by dsimp [μ₂]; rw [hδ2]; norm_num
  have hμ3_val : μ₃ = -441 / 416 := by dsimp [μ₃]; rw [hδ3]; norm_num
  let u : ℝ → PeriodicWiener 2 := fun x ↦
    (lyapunovSchmidtU2 (1 / 10) exampleLambda exampleOmega examplePhase h₀ hR ((x, 0), 0)).1
  let E : ℝ → PeriodicWiener 2 := fun x ↦ u x - (μ₂ * x ^ 2) • P₂
  have hU1_eq : ∀ x : ℝ,
      PeriodicWiener.pairMode 2 1 hR.k₀_ne_zero ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) =
        x • P₁ := fun x ↦ PeriodicWiener.ext_coeff fun k ↦ by
    simp only [PeriodicWiener.coeff_pairMode, PeriodicWiener.coeff_smul, P₁,
      Complex.ofReal_zero, zero_mul, add_zero]
    split_ifs <;> simp
  have hW2_eq : ∀ x : ℝ,
      resRightInvCLM hR (resQuadOp exampleLambda exampleOmega examplePhase (x • P₁)) =
        (μ₂ * x ^ 2) • P₂ := fun x ↦ by
    refine PeriodicWiener.ext_coeff fun k ↦ ?_
    have hsq : PeriodicWiener.mulWeighted (x • P₁) (x • P₁) =
        (x ^ 2) • PeriodicWiener.mulWeighted P₁ P₁ :=
      PeriodicWiener.ext_apply fun _ ↦ by simp; ring
    rw [coeff_resRightInvCLM, coeff_resQuadOp, hsq, PeriodicWiener.coeff_smul,
      coeff_mulWeighted_pairMode_one_self, PeriodicWiener.coeff_smul, PeriodicWiener.coeff_pairMode]
    by_cases hk2 : k = 2
    · subst hk2; simp [μ₂, div_eq_inv_mul]; ring
    · by_cases hkm2 : k = -2
      · subst hkm2; simp [μ₂, div_eq_inv_mul]; ring
      · by_cases hk0 : k = 0
        · subst hk0; simp
        · by_cases hres : k = 1 ∨ k = -1
          · simp [hres, hk2, hkm2]
          · simp [hres, hk0, hk2, hkm2]
  have hslice_cont : Continuous (fun x : ℝ ↦ (((x, (0 : ℝ)), (0 : ℝ)) : (ℝ × ℝ) × ℝ)) := by
    fun_prop
  have hev_false : ∀ᶠ x : ℝ in 𝓝 0,
      (PeriodicWiener.coeff (PeriodicWiener.mulWeighted
        (x • P₁ + u x) (x • P₁ + u x)) 1).re = 2 * μ₂ * x ^ 3 := by
    filter_upwards [hslice_cont.continuousAt.eventually
      (show _ ∈ 𝓝 (((0 : ℝ), (0 : ℝ)), (0 : ℝ)) from hC_false)] with x hx
    simp only [abs_zero, mul_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at hx
    have hx1 := congrArg Prod.fst hx
    rw [bifurcationMap_def, bifurcationJet_fst] at hx1
    dsimp only at hx1
    rw [lyapunovSchmidtTotal_def, hU1_eq x, resFullOp_def, zero_smul, sub_zero,
      PeriodicWiener.coeff_sub, coeff_resLinOp, hδ1, Complex.ofReal_zero, zero_mul,
      coeff_resQuadOp, hδ1, sub_zero, Complex.ofReal_one, one_mul] at hx1
    simp only [zero_sub, Complex.neg_re, mul_zero, add_zero] at hx1
    rw [neg_neg, show (2 * 1 : ℤ) = 2 by decide] at hx1
    change (PeriodicWiener.coeff (PeriodicWiener.mulWeighted (x • P₁ + u x) (x • P₁ + u x)) 1).re =
      _ at hx1
    rw [hx1]
    dsimp [μ₂]; ring
  have hev_fp : ∀ᶠ x : ℝ in 𝓝 0,
      u x = resRightInvCLM hR (resQuadOp exampleLambda exampleOmega examplePhase
        (x • P₁ + u x)) := by
    filter_upwards [hslice_cont.continuousAt.eventually
      (eventually_resProj_resFullOp_lyapunovSchmidtTotal (1 / 10) exampleLambda exampleOmega
        examplePhase h₀ hR)] with x hx
    have hinv := congrArg (resRightInvCLM hR) hx
    rw [map_zero, resRightInvCLM_resProjCLM, lyapunovSchmidtTotal_def, hU1_eq x, resFullOp_def,
      zero_smul, sub_zero, map_sub, map_add] at hinv
    have hlinP1 : resLinOp exampleLambda exampleOmega examplePhase (x • P₁) = 0 :=
      PeriodicWiener.ext_coeff fun k ↦ by
        rw [coeff_resLinOp, PeriodicWiener.coeff_smul, PeriodicWiener.coeff_pairMode,
          PeriodicWiener.coeff_zero]
        by_cases hk1 : k = 1
        · subst hk1; simp [hδ1]
        · by_cases hkm1 : k = -1
          · subst hkm1; simp [resMultiplier_neg, hδ1]
          · simp [hk1, hkm1]
    have hu_mem : u x ∈ resRangeSubmodule 2 1 :=
      (lyapunovSchmidtU2 (1 / 10) exampleLambda exampleOmega examplePhase h₀ hR ((x, 0), 0)).2
    rw [hlinP1, zero_add, resRightInvCLM_resLinOp,
      (resProjCLM_eq_self_iff one_ne_zero).mpr hu_mem] at hinv
    exact sub_eq_zero.mp hinv
  obtain ⟨C₀, hC₀_pos, hev_E0⟩ :=
    exists_lyapunovSchmidtU2_eps_zero_bound (1 / 10) exampleLambda exampleOmega examplePhase h₀ hR
  have hev_E : ∀ᶠ x : ℝ in 𝓝 0, ‖E x‖ ≤ C₀ * |x| ^ 3 := by
    have hc2 : Continuous (fun x : ℝ ↦ (x, (0 : ℝ))) := by fun_prop
    filter_upwards [hc2.continuousAt.eventually
      (show _ ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) from hev_E0)] with x hx
    change ‖u x - resRightInvCLM hR (resQuadOp exampleLambda exampleOmega examplePhase _)‖ ≤ _ at hx
    rw [hU1_eq x, hW2_eq x, show ‖(x, (0 : ℝ))‖ = |x| by simp [Prod.norm_def]] at hx
    exact hx
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
    ((hev_false.and (hev_fp.and hev_E)).and (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one))
  let Ku : ℝ := |μ₂| * ‖P₂‖ + C₀
  let C₃ : ℝ := |μ₃| * (4 * C₀ + Ku ^ 2)
  let C₂ : ℝ := 2 * |μ₂| * C₃ + 2 * μ₂ ^ 2 * ‖P₂‖ * C₀ + |μ₂| * C₀ ^ 2
  let M : ℝ := 2 * C₂ + 2 * |μ₂| * C₃ + C₀ ^ 2 + 1
  have hM_pos : 0 < M := by positivity
  let x₀ : ℝ := min (r / 2) (1 / (M + 1))
  have hx₀_pos : 0 < x₀ := lt_min (half_pos hr_pos) (by positivity)
  have hx₀_r : |x₀| < r := by
    rw [abs_of_pos hx₀_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  obtain ⟨⟨hjet_eq, hfp_x, hE_le⟩, hx1_ball⟩ :=
    hr_sub (by simpa [Metric.mem_ball, Real.dist_eq] using hx₀_r)
  have hx₀_le1 : x₀ ≤ 1 := by
    have hlt : |x₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx1_ball
    rw [abs_of_pos hx₀_pos] at hlt; exact hlt.le
  rw [abs_of_pos hx₀_pos] at hE_le
  have hu_mem : u x₀ ∈ resRangeSubmodule 2 1 :=
    (lyapunovSchmidtU2 (1 / 10) exampleLambda exampleOmega examplePhase h₀ hR ((x₀, 0), 0)).2
  obtain ⟨hE3_eq, hE2_eq, hmode1_eq⟩ := fifth_order_mode_identities hu_mem hfp_x
  have hboot := fifth_order_norm_bootstrap hx₀_pos hx₀_le1 hC₀_pos hE_le hE3_eq hE2_eq
  let Uₓ := x₀ • P₁ + u x₀
  have hmode1_le : |12 * μ₂ ^ 2 * μ₃| * x₀ ^ 5 ≤ M * x₀ ^ 6 := by
    have hre_lhs : (PeriodicWiener.coeff (PeriodicWiener.mulWeighted Uₓ Uₓ) 1 -
        ((2 * μ₂ * x₀ ^ 3 : ℝ) : ℂ) - ((12 * μ₂ ^ 2 * μ₃ * x₀ ^ 5 : ℝ) : ℂ)).re =
        -(12 * μ₂ ^ 2 * μ₃ * x₀ ^ 5) := by
      simp only [Complex.sub_re, Complex.ofReal_re]
      dsimp [Uₓ]
      rw [hjet_eq]; ring
    have habs_lhs : |(PeriodicWiener.coeff (PeriodicWiener.mulWeighted Uₓ Uₓ) 1 -
        ((2 * μ₂ * x₀ ^ 3 : ℝ) : ℂ) - ((12 * μ₂ ^ 2 * μ₃ * x₀ ^ 5 : ℝ) : ℂ)).re| =
        |12 * μ₂ ^ 2 * μ₃| * x₀ ^ 5 := by
      rw [hre_lhs, abs_neg, abs_mul, abs_of_pos (pow_pos hx₀_pos 5)]
    rw [← habs_lhs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [hmode1_eq]
    exact hboot
  have hK5_gt : 1 < |12 * μ₂ ^ 2 * μ₃| := by
    rw [hμ2_val, hμ3_val]; norm_num
  have hMx0_lt : M * x₀ < 1 := by
    have hle : x₀ ≤ 1 / (M + 1) := min_le_right _ _
    have hmul : M * x₀ ≤ M / (M + 1) :=
      (mul_le_mul_of_nonneg_left hle hM_pos.le).trans_eq (mul_one_div M (M + 1))
    have hlt1 : M / (M + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    exact hmul.trans_lt hlt1
  have hpow5 : 0 < x₀ ^ 5 := pow_pos hx₀_pos 5
  nlinarith [show M * x₀ ^ 6 = (M * x₀) * x₀ ^ 5 by ring]

private theorem aMinusLiteral_neg_of_bounds {bt ct c q r₁ υ : ℝ}
    (hbt_lb : -12 / 100 < bt) (hbt_ub : bt < -118 / 1000)
    (hct_ub : ct < -219 / 1000)
    (hc_lb : 527 / 1000 < c) (hc_ub : c < 529 / 1000)
    (hq_lb : 9 / 5 < q) (hq_ub : q < 19 / 10)
    (hr1 : r₁ = -25 / 123) (hυ : υ = -296 / 123) :
    c * (-bt + (bt + 5 * ct) * q ^ 2 + 3 * ct * q ^ 4) * υ ^ 2 +
      4 * r₁ * (q * (bt + c * (5 + 2 * q ^ 2)) * υ + 4 * r₁) < 0 := by
  have hq2_lb : (9 / 5 : ℝ) ^ 2 < q ^ 2 := by nlinarith
  have hq2_ub : q ^ 2 < (19 / 10 : ℝ) ^ 2 := by nlinarith
  have hq4_lb : (9 / 5 : ℝ) ^ 4 < q ^ 4 := by
    have h4 : q ^ 4 = (q ^ 2) ^ 2 := by ring
    rw [h4]; nlinarith
  have hin1 : -bt + (bt + 5 * ct) * q ^ 2 + 3 * ct * q ^ 4 < -10 := by nlinarith
  have ht1 : c * (-bt + (bt + 5 * ct) * q ^ 2 + 3 * ct * q ^ 4) * υ ^ 2 < -30 := by
    rw [hυ]; nlinarith
  have hin2_ub : bt + c * (5 + 2 * q ^ 2) < 13 / 2 := by nlinarith
  have hin2_pos : 0 < bt + c * (5 + 2 * q ^ 2) := by nlinarith
  have hprod_pos : 0 < q * (bt + c * (5 + 2 * q ^ 2)) := by nlinarith
  have hprod_ub : q * (bt + c * (5 + 2 * q ^ 2)) < (19 / 10) * (13 / 2) := by nlinarith
  have ht2 : 4 * r₁ * (q * (bt + c * (5 + 2 * q ^ 2)) * υ + 4 * r₁) < 25 := by
    rw [hr1, hυ]; linarith
  linarith

private theorem exampleFour_minus_branch_check :
    let δ₂ : ℝ := -123 / 25
    let υ := 2 * (1 - δ₂) / δ₂
    let r₁ := (1 : ℝ) / δ₂
    let b := -(2 * (1 : ℝ) / δ₂ + (1 / 10) * exampleOmega)
    let c := -(2 * (1 : ℝ) / δ₂ - (1 / 10) * exampleOmega)
    let bt := b / υ; let ct := c / υ
    let at_ := -(2 / υ) * (r₁ + 0); let dt := -(2 / υ) * (-r₁ + 0)
    let q := remarkTwoQ2 at_ bt ct dt; let y := remarkTwoY1 ct dt q
    let aMinusLiteral :=
      c * (-bt + (bt + 5 * ct) * q ^ 2 + 3 * ct * q ^ 4) * υ ^ 2 +
        4 * r₁ * (q * (bt + c * (5 + 2 * q ^ 2)) * υ + 4 * r₁)
    δ₂ ^ 2 * (4 * (0 : ℝ) ^ 2 + (1 / 10) ^ 2 * exampleOmega ^ 2) - 4 * (1 ^ 2 + 1 ^ 2) < 0 ∧
      y ^ 2 = (-ct * υ * q - 2 * (r₁ - 0)) / (υ * (1 + q ^ 2)) ∧
      planarCubicJacDet at_ bt ct dt (q * y, y) =
        (1 / (υ ^ 2 * (1 + q ^ 2))) *
          (remarkTwoAMinus r₁ q bt ct υ + remarkTwoBMinus r₁ q bt ct υ * 0) ∧
      planarCubicJacDet at_ bt ct dt (q * y, y) ≠
        (1 / (υ ^ 2 * (1 + q ^ 2))) *
          (aMinusLiteral + remarkTwoBMinus r₁ q bt ct υ * 0) := by
  dsimp only
  set δ₂ : ℝ := -123 / 25
  set υ : ℝ := 2 * (1 - δ₂) / δ₂
  have hυ_val : υ = -296 / 123 := by dsimp [υ, δ₂]; norm_num
  have hυ_ne : υ ≠ 0 := by rw [hυ_val]; norm_num
  set r₁ : ℝ := 1 / δ₂
  have hr1_val : r₁ = -25 / 123 := by dsimp [r₁, δ₂]; norm_num
  set b : ℝ := -(2 * 1 / δ₂ + (1 / 10) * exampleOmega)
  set c : ℝ := -(2 * 1 / δ₂ - (1 / 10) * exampleOmega)
  set bt : ℝ := b / υ
  set ct : ℝ := c / υ
  set at_ : ℝ := -(2 / υ) * (r₁ + 0)
  set dt : ℝ := -(2 / υ) * (-r₁ + 0)
  set q : ℝ := remarkTwoQ2 at_ bt ct dt
  set y : ℝ := remarkTwoY1 ct dt q
  have hs37_lb : 608 / 100 < Real.sqrt 37 := by
    have hsq : (608 / 100 : ℝ) ^ 2 < Real.sqrt 37 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 37]
  have hs37_ub : Real.sqrt 37 < 609 / 100 := by
    have hsq : Real.sqrt 37 ^ 2 < (609 / 100 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 37]
  have hcon2_lt : δ₂ ^ 2 * (4 * (0 : ℝ) ^ 2 + (1 / 10) ^ 2 * exampleOmega ^ 2) -
      4 * (1 ^ 2 + 1 ^ 2) < 0 := by
    rw [exampleOmega_sq]; dsimp [δ₂]; norm_num
  have hat_val : at_ = -25 / 148 := by dsimp [at_]; rw [hυ_val, hr1_val]; norm_num
  have hdt_val : dt = 25 / 148 := by dsimp [dt]; rw [hυ_val, hr1_val]; norm_num
  have hbt_bounds : -12 / 100 < bt ∧ bt < -118 / 1000 := by
    dsimp [bt, b]; rw [hυ_val, exampleOmega_def]; dsimp [δ₂]; constructor <;> linarith
  have hct_bounds : -22 / 100 < ct ∧ ct < -219 / 1000 := by
    dsimp [ct, c]; rw [hυ_val, exampleOmega_def]; dsimp [δ₂]; constructor <;> linarith
  have hc_bounds : 527 / 1000 < c ∧ c < 529 / 1000 := by
    dsimp [c]; rw [exampleOmega_def]; dsimp [δ₂]; constructor <;> linarith
  have hct_ne : ct ≠ 0 := by linarith [hct_bounds.2]
  have hdet_neg : at_ * dt - bt * ct < 0 := by
    rw [hat_val, hdt_val]; nlinarith [hbt_bounds.1, hbt_bounds.2, hct_bounds.1, hct_bounds.2]
  set disc : ℝ := (at_ - dt) ^ 2 + 4 * bt * ct
  have hdisc_bounds : (46 / 100) ^ 2 < disc ∧ disc < (47 / 100) ^ 2 := by
    dsimp [disc]; rw [hat_val, hdt_val]
    constructor <;> nlinarith [hbt_bounds.1, hbt_bounds.2, hct_bounds.1, hct_bounds.2]
  have hsqrt_disc : 46 / 100 < Real.sqrt disc ∧ Real.sqrt disc < 47 / 100 := by
    have hd_nn : 0 ≤ disc := by linarith [hdisc_bounds.1]
    have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hd_nn
    exact ⟨by nlinarith [Real.sqrt_nonneg disc], by nlinarith [Real.sqrt_nonneg disc]⟩
  have hq_bounds : 9 / 5 < q ∧ q < 19 / 10 := by
    have hq_def : q = ((at_ - dt) - Real.sqrt disc) / (2 * ct) := remarkTwoQ2_def at_ bt ct dt
    rw [hq_def, hat_val, hdt_val]
    have h2ct_neg : 2 * ct < 0 := by linarith [hct_bounds.2]
    constructor
    · rw [lt_div_iff_of_neg h2ct_neg]; linarith [hct_bounds.1, hsqrt_disc.1]
    · rw [div_lt_iff_of_neg h2ct_neg]; linarith [hct_bounds.2, hsqrt_disc.2]
  have hcq_dt_neg : ct * q + dt < 0 := by rw [hdt_val]; nlinarith [hct_bounds.2, hq_bounds.1]
  have hy2 : y ^ 2 = (-ct * υ * q - 2 * (r₁ - 0)) / (υ * (1 + q ^ 2)) := by
    have hy_def : y = Real.sqrt (-(ct * q + dt) / (1 + q ^ 2)) := remarkTwoY1_def ct dt q
    have h1q2 : 0 < 1 + q ^ 2 := by positivity
    rw [hy_def, Real.sq_sqrt (div_nonneg (by linarith) h1q2.le)]
    have hdt_eq : dt = 2 * r₁ / υ := by dsimp [dt]; ring
    rw [hdt_eq]
    have hne1 : 1 + q ^ 2 ≠ 0 := h1q2.ne'
    field_simp [hυ_ne, hne1]; ring
  have hjac_eq := planarCubicJacDet_mu0_minus_eq (bt := bt) (μ₀ := 0) hυ_ne hy2
  have hjac_pos : 0 < planarCubicJacDet at_ bt ct dt (q * y, y) := by
    rw [← (saddleCubicRoot_eq_remarkTwo hdet_neg hct_ne).1]
    exact planarCubicJacDet_saddleCubicRoot_pos hdet_neg
  let aMinusLiteral : ℝ :=
    c * (-bt + (bt + 5 * ct) * q ^ 2 + 3 * ct * q ^ 4) * υ ^ 2 +
      4 * r₁ * (q * (bt + c * (5 + 2 * q ^ 2)) * υ + 4 * r₁)
  have haLit_neg : aMinusLiteral < 0 :=
    aMinusLiteral_neg_of_bounds hbt_bounds.1 hbt_bounds.2 hct_bounds.2
      hc_bounds.1 hc_bounds.2 hq_bounds.1 hq_bounds.2 hr1_val hυ_val
  have hrhs_neg : (1 / (υ ^ 2 * (1 + q ^ 2))) *
      (aMinusLiteral + remarkTwoBMinus r₁ q bt ct υ * 0) < 0 := by
    rw [mul_zero, add_zero]
    have hden_pos : 0 < 1 / (υ ^ 2 * (1 + q ^ 2)) :=
      div_pos zero_lt_one (mul_pos (sq_pos_of_ne_zero hυ_ne) (by positivity))
    exact mul_neg_of_pos_of_neg hden_pos haLit_neg
  exact ⟨hcon2_lt, hy2, hjac_eq, fun heq ↦ by
    rw [heq] at hjac_pos; exact lt_asymm hjac_pos hrhs_neg⟩

/-- Standing-assumption witnesses at `γ = 1 / 10`, `la = 12 / (37 * √2)`, `ω = √37 / 5`,
`p = π / 4`, and `k₀ = 1` demonstrating:
(1) a pure second-harmonic forcing `h_axis` satisfying `(μ₁, ν₁) = (0, 0)` and the strict saddle
inequality `δ₂ ^ 2 * (4 * μ₀ ^ 2 + γ ^ 2 * ω ^ 2) - 4 * (μ₂ ^ 2 + ν₂ ^ 2) = -4 < 0` whose `-`
branch normalized cubic map has `ct = 0`, `at_ = -25 / 148 < 0`, and nontrivial `x`-axis root
`(√(25 / 148), 0)`; and
(2) the forcing `h_ex4 = 2 cos(2z) - 2 sin(2z)` (`μ₀ = 0`), on whose `-` branch the repaired
polynomial `remarkTwoAMinus` reproduces `planarCubicJacDet` whereas replacing `ct` by `c = ct * υ`
gives a strictly negative expression disagreeing with the positive Jacobian determinant. -/
theorem erratum_remark_two_axis_root_and_aMinus_typo :
    0 < (1 / 10 : ℝ) ∧ 0 < exampleLambda ∧ 0 < exampleOmega ∧ examplePhase ≠ 0 ∧
      IsSimpleResonance exampleLambda exampleOmega examplePhase 1 ∧
      (let δ₂ := resMultiplier exampleLambda exampleOmega examplePhase 2
       let υ := 2 * (1 - δ₂) / δ₂
       let h_axis : PeriodicWiener 0 :=
         (2 : ℝ) • PeriodicWiener.cosMode 0 2 two_ne_zero -
           (2 * ((1 / 2) * (-123 / 25) * (1 / 10) * exampleOmega)) •
             PeriodicWiener.sinMode 0 2 two_ne_zero
       let at_a := -(2 * (muCoeff h_axis 2 / δ₂ + muCoeff h_axis 0)) / υ
       let bt_a := -(2 * nuCoeff h_axis 2 / δ₂ + (1 / 10) * exampleOmega) / υ
       let ct_a := -(2 * nuCoeff h_axis 2 / δ₂ - (1 / 10) * exampleOmega) / υ
       let dt_a := -(2 * (-muCoeff h_axis 2 / δ₂ + muCoeff h_axis 0)) / υ
       (muCoeff h_axis 1, nuCoeff h_axis 1) = (0, 0) ∧
         δ₂ ^ 2 * (4 * muCoeff h_axis 0 ^ 2 + (1 / 10) ^ 2 * exampleOmega ^ 2) -
           4 * (muCoeff h_axis 2 ^ 2 + nuCoeff h_axis 2 ^ 2) = -4 ∧
         ct_a = 0 ∧ at_a = -25 / 148 ∧ Real.sqrt (25 / 148) ≠ 0 ∧
         planarCubicMap at_a bt_a ct_a dt_a (Real.sqrt (25 / 148), 0) = (0, 0)) ∧
      (let δ₂ := resMultiplier exampleLambda exampleOmega examplePhase 2
       let υ := 2 * (1 - δ₂) / δ₂
       let h_ex4 : PeriodicWiener 0 :=
         (2 : ℝ) • PeriodicWiener.cosMode 0 2 two_ne_zero -
           (2 : ℝ) • PeriodicWiener.sinMode 0 2 two_ne_zero
       let r₁ := muCoeff h_ex4 2 / δ₂
       let μ₀ := muCoeff h_ex4 0
       let b := -(2 * nuCoeff h_ex4 2 / δ₂ + (1 / 10) * exampleOmega)
       let c := -(2 * nuCoeff h_ex4 2 / δ₂ - (1 / 10) * exampleOmega)
       let bt := b / υ; let ct := c / υ
       let at_ := -(2 / υ) * (r₁ + μ₀); let dt := -(2 / υ) * (-r₁ + μ₀)
       let q := remarkTwoQ2 at_ bt ct dt; let y := remarkTwoY1 ct dt q
       let aMinusLiteral :=
         c * (-bt + (bt + 5 * ct) * q ^ 2 + 3 * ct * q ^ 4) * υ ^ 2 +
           4 * r₁ * (q * (bt + c * (5 + 2 * q ^ 2)) * υ + 4 * r₁)
       (muCoeff h_ex4 1, nuCoeff h_ex4 1) = (0, 0) ∧ μ₀ = 0 ∧
         δ₂ ^ 2 * (4 * μ₀ ^ 2 + (1 / 10) ^ 2 * exampleOmega ^ 2) -
           4 * (muCoeff h_ex4 2 ^ 2 + nuCoeff h_ex4 2 ^ 2) < 0 ∧
         y ^ 2 = (-ct * υ * q - 2 * (r₁ - μ₀)) / (υ * (1 + q ^ 2)) ∧
         planarCubicJacDet at_ bt ct dt (q * y, y) =
           (1 / (υ ^ 2 * (1 + q ^ 2))) *
             (remarkTwoAMinus r₁ q bt ct υ + remarkTwoBMinus r₁ q bt ct υ * μ₀) ∧
         planarCubicJacDet at_ bt ct dt (q * y, y) ≠
           (1 / (υ ^ 2 * (1 + q ^ 2))) *
             (aMinusLiteral + remarkTwoBMinus r₁ q bt ct υ * μ₀)) := by
  have hδ2 : resMultiplier exampleLambda exampleOmega examplePhase 2 = -123 / 25 :=
    remark_two_2_simple.2.2.2.1
  refine ⟨by norm_num, exampleLambda_pos, exampleOmega_pos, examplePhase_ne_zero,
    exampleSimpleResonanceOne, ?_, ?_⟩
  · dsimp only
    let α : ℝ := 2 * ((1 / 2) * (-123 / 25) * (1 / 10) * exampleOmega)
    let h_axis : PeriodicWiener 0 :=
      (2 : ℝ) • PeriodicWiener.cosMode 0 2 two_ne_zero -
        α • PeriodicWiener.sinMode 0 2 two_ne_zero
    have hmu0 : muCoeff h_axis 0 = 0 := by simp [h_axis, muCoeff_def]
    have hmu1 : muCoeff h_axis 1 = 0 := by simp [h_axis, muCoeff_def]
    have hnu1 : nuCoeff h_axis 1 = 0 := by simp [h_axis, nuCoeff_def]
    have hmu2 : muCoeff h_axis 2 = 1 := by simp [h_axis, muCoeff_def]
    have hnu2 : nuCoeff h_axis 2 = -(123 / 500) * exampleOmega := by
      simp only [h_axis, nuCoeff_def, PeriodicWiener.coeff_sub, PeriodicWiener.coeff_smul,
        PeriodicWiener.coeff_cosMode, PeriodicWiener.coeff_sinMode, ↓reduceIte]
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.div_ofNat_im, Complex.one_im, Complex.neg_im, Complex.I_im, α]
      ring
    change (muCoeff h_axis 1, nuCoeff h_axis 1) = (0, 0) ∧ _
    rw [hmu0, hmu1, hnu1, hmu2, hnu2, hδ2]
    have hcon2 : (-123 / 25 : ℝ) ^ 2 * (4 * 0 ^ 2 + (1 / 10) ^ 2 * exampleOmega ^ 2) -
        4 * (1 ^ 2 + (-(123 / 500) * exampleOmega) ^ 2) = -4 := by ring
    have hct0 : -(2 * (-(123 / 500) * exampleOmega) / (-123 / 25) - (1 / 10) * exampleOmega) /
        (2 * (1 - (-123 / 25)) / (-123 / 25)) = 0 := by ring
    have hat : -(2 * ((1 : ℝ) / (-123 / 25) + 0)) /
        (2 * (1 - (-123 / 25)) / (-123 / 25)) = -25 / 148 := by norm_num
    obtain ⟨hsqrt_ne, hroot⟩ := planarCubicMap_axis_x_root
      (bt := -(2 * (-(123 / 500) * exampleOmega) / (-123 / 25) + (1 / 10) * exampleOmega) /
        (2 * (1 - (-123 / 25)) / (-123 / 25)))
      (dt := -(2 * (-(1 : ℝ) / (-123 / 25) + 0)) / (2 * (1 - (-123 / 25)) / (-123 / 25)))
      (at_ := -25 / 148) (by norm_num)
    rw [show -(-25 / 148 : ℝ) = 25 / 148 by norm_num] at hsqrt_ne hroot
    exact ⟨rfl, hcon2, hct0, hat, hsqrt_ne, by rwa [hct0, hat]⟩
  · dsimp only
    let h_ex4 : PeriodicWiener 0 :=
      (2 : ℝ) • PeriodicWiener.cosMode 0 2 two_ne_zero -
        (2 : ℝ) • PeriodicWiener.sinMode 0 2 two_ne_zero
    have hmu0 : muCoeff h_ex4 0 = 0 := by simp [h_ex4, muCoeff_def]
    have hmu1 : muCoeff h_ex4 1 = 0 := by simp [h_ex4, muCoeff_def]
    have hnu1 : nuCoeff h_ex4 1 = 0 := by simp [h_ex4, nuCoeff_def]
    have hmu2 : muCoeff h_ex4 2 = 1 := by simp [h_ex4, muCoeff_def]
    have hnu2 : nuCoeff h_ex4 2 = 1 := by simp [h_ex4, nuCoeff_def]
    change (muCoeff h_ex4 1, nuCoeff h_ex4 1) = (0, 0) ∧ _
    rw [hmu0, hmu1, hnu1, hmu2, hnu2, hδ2]
    exact ⟨rfl, rfl, exampleFour_minus_branch_check⟩

private theorem isSimpleResonance_con3_witness :
    IsSimpleResonance (3 / 8) (2 / Real.sqrt 7) Real.pi 1 := by
  have hs7_pos : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hom_sq : (2 / Real.sqrt 7) ^ 2 = 4 / 7 := by
    rw [div_pow, hsq7]; norm_num
  have hM2 : ∀ x ∈ resCosSetTwo 1, 2 * (3 / 8 : ℝ) * x - 1 ≠ 0 := by
    intro x hx
    rw [mem_resCosSetTwo_iff] at hx
    rcases hx with ⟨k, hk, rfl⟩
    interval_cases k
    · simp; norm_num
    · simp [Real.cos_pi]; norm_num
  have h1_mem : (1 : ℤ) ∈ resonantModes (3 / 8) (2 / Real.sqrt 7) Real.pi := by
    rw [mem_resonantModes_iff]
    refine ⟨one_ne_zero, ?_⟩
    rw [hom_sq]
    simp [Real.cos_pi]; norm_num
  have hres_set : resonantModes (3 / 8) (2 / Real.sqrt 7) Real.pi = {1, -1} := by
    ext k
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hk ↦ ?_, ?_⟩
    · rw [mem_resonantModes_iff] at hk
      rcases hk with ⟨hk0, hkeq⟩
      rw [hom_sq] at hkeq
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exfalso
        have hcos : Real.cos (((m + m : ℤ) : ℝ) * Real.pi) = 1 := by
          rw [show ((m + m : ℤ) : ℝ) * Real.pi = (m : ℝ) * (2 * Real.pi) by push_cast; ring]
          exact Real.cos_int_mul_two_pi m
        rw [hcos] at hkeq
        have hm_ne : m ≠ 0 := fun hm0 ↦ hk0 (by omega)
        have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm_ne
        have hden : ((m + m : ℤ) : ℝ) ^ 2 * (1 - 2 * (3 / 8 : ℝ) * 1) = (m : ℝ) ^ 2 := by
          push_cast; ring
        rw [hden, eq_div_iff (pow_ne_zero 2 hmR)] at hkeq
        have hint : 4 * m ^ 2 = 7 := by
          exact_mod_cast (by linarith : (4 : ℝ) * (m : ℝ) ^ 2 = 7)
        have hdvd : (4 : ℤ) ∣ 7 := ⟨m ^ 2, hint.symm⟩
        norm_num at hdvd
      · have hcos : Real.cos (((2 * m + 1 : ℤ) : ℝ) * Real.pi) = -1 := by
          rw [show ((2 * m + 1 : ℤ) : ℝ) * Real.pi =
            Real.pi + (m : ℝ) * (2 * Real.pi) by push_cast; ring,
            Real.cos_add_int_mul_two_pi, Real.cos_pi]
        rw [hcos] at hkeq
        have hkR : ((2 * m + 1 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk0
        have hden_ne : ((2 * m + 1 : ℤ) : ℝ) ^ 2 * (1 - 2 * (3 / 8 : ℝ) * (-1)) ≠ 0 :=
          mul_ne_zero (pow_ne_zero 2 hkR) (by norm_num)
        rw [eq_div_iff hden_ne] at hkeq
        have hsq1 : ((2 * m + 1 : ℤ) : ℝ) ^ 2 = 1 := by linarith
        have hsqZ : (2 * m + 1) ^ 2 = 1 := by exact_mod_cast hsq1
        have hm_cases : 2 * m + 1 = 1 ∨ 2 * m + 1 = -1 := sq_eq_one_iff.mp hsqZ
        omega
    · rintro (rfl | rfl)
      · exact h1_mem
      · exact neg_mem_resonantModes_iff.mpr h1_mem
  rw [isSimpleResonance_def]
  exact ⟨⟨1, 1, by omega, rfl, by simp, hM2⟩, one_ne_zero, hres_set⟩

/-- Standing-assumption witness on `PeriodicWiener 0` with `IsSimpleResonance` demonstrating that
the unscaled upper bound `0 < thmFourDiscriminant γ la ω p k₀ h < 4 * muCoeff h 0 ^ 2` with
`σ * muCoeff h 0 / υ < 0` does not guarantee real slopes `q₁, q₂` or nontrivial roots of
`planarCubicMap` when `|resMultiplier la ω p (2 * k₀)| < 1`: at `γ = √7 > 0`, `la = 3 / 8 > 0`,
`ω = 2 / √7 > 0`, `p = π ≠ 0`, `k₀ = 1`, `h(z) = 2 + (1 / 2) cos(2z)`, and `σ = -1`, all standing
assumptions and the unscaled discriminant inequalities hold (`thmFourDiscriminant = 671 / 196 ∈
(0, 16)`, `σ * μ₀ / υ = -3 / 4 < 0`), yet `(at_ - dt) ^ 2 + 4 * bt * ct = -671 / 256 < 0` and
`(0, 0)` is the unique root of `planarCubicMap at_ bt ct dt` in `ℝ × ℝ`. -/
theorem erratum_remark_two_con3_unscaled_bound_counterexample :
    let γ : ℝ := Real.sqrt 7
    let la : ℝ := 3 / 8
    let ω : ℝ := 2 / Real.sqrt 7
    let p : ℝ := Real.pi
    let h : PeriodicWiener 0 :=
      PeriodicWiener.constMode 0 2 + (1 / 2 : ℝ) • PeriodicWiener.cosMode 0 2 two_ne_zero
    let σ : ℝ := -1
    let υ := thmFourUpsilon la ω p 1
    let abcd := thmFourCoeffs γ la ω p 1 h
    let at_ := σ * abcd.1 / υ; let bt := σ * abcd.2.1 / υ
    let ct := σ * abcd.2.2.1 / υ; let dt := σ * abcd.2.2.2 / υ
    0 < γ ∧ 0 < la ∧ 0 < ω ∧ p ≠ 0 ∧
      IsSimpleResonance la ω p 1 ∧
      (muCoeff h 1, nuCoeff h 1) = (0, 0) ∧
      0 < thmFourDiscriminant γ la ω p 1 h ∧
      thmFourDiscriminant γ la ω p 1 h < 4 * muCoeff h 0 ^ 2 ∧
      σ * muCoeff h 0 / υ < 0 ∧
      (at_ - dt) ^ 2 + 4 * bt * ct < 0 ∧
      ∀ w : ℝ × ℝ, planarCubicMap at_ bt ct dt w = (0, 0) ↔ w = (0, 0) := by
  dsimp only
  let γ : ℝ := Real.sqrt 7
  let la : ℝ := 3 / 8
  let ω : ℝ := 2 / Real.sqrt 7
  let p : ℝ := Real.pi
  let h : PeriodicWiener 0 :=
    PeriodicWiener.constMode 0 2 + (1 / 2 : ℝ) • PeriodicWiener.cosMode 0 2 two_ne_zero
  have hs7_pos : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hom_sq : ω ^ 2 = 4 / 7 := by dsimp [ω]; rw [div_pow, hsq7]; norm_num
  have hγω : γ * ω = 2 := by dsimp [γ, ω]; field_simp [hs7_pos.ne']
  have hδ2 : resMultiplier la ω p (2 * (1 : ℤ)) = 3 / 7 := by
    rw [resMultiplier_def, hom_sq]
    have hcos : Real.cos (((2 * (1 : ℤ) : ℤ) : ℝ) * p) = 1 := by
      dsimp [p]; simp [two_mul]
    rw [hcos]; dsimp [la]; push_cast; norm_num
  have hυ : thmFourUpsilon la ω p 1 = 8 / 3 := by
    rw [thmFourUpsilon_def, hδ2]; norm_num
  have hmu0 : muCoeff h 0 = 2 := by simp [h, muCoeff_def]
  have hmu1 : muCoeff h 1 = 0 := by simp [h, muCoeff_def]
  have hnu1 : nuCoeff h 1 = 0 := by simp [h, nuCoeff_def]
  have hmu2 : muCoeff h (2 * (1 : ℤ)) = 1 / 4 := by
    change muCoeff h 2 = 1 / 4
    simp [h, muCoeff_def]; norm_num
  have hnu2 : nuCoeff h (2 * (1 : ℤ)) = 0 := by
    change nuCoeff h 2 = 0
    simp [h, nuCoeff_def]
  have hdisc_val : thmFourDiscriminant γ la ω p 1 h = 671 / 196 := by
    rw [thmFourDiscriminant_def, hδ2, hmu0, hmu2, hnu2]
    have hprod : γ ^ 2 * ω ^ 2 * ((1 : ℤ) : ℝ) ^ 2 = 4 := by
      push_cast; linear_combination (γ * ω + 2) * hγω
    rw [hprod]; norm_num
  have hprod1 : γ * ω * ((1 : ℤ) : ℝ) = 2 := by push_cast; linarith
  have habcd : thmFourCoeffs γ la ω p 1 h = (31 / 6, 2, -2, 17 / 6) := by
    rw [thmFourCoeffs_def, hδ2, hmu0, hmu2, hnu2, hprod1]
    refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  have hω_pos : 0 < ω := div_pos zero_lt_two hs7_pos
  refine ⟨hs7_pos, by norm_num, hω_pos, Real.pi_ne_zero,
    isSimpleResonance_con3_witness, by rw [hmu1, hnu1], by rw [hdisc_val]; norm_num,
    by rw [hdisc_val, hmu0]; norm_num, by rw [hmu0, hυ]; norm_num, ?_, ?_⟩
  · rw [habcd, hυ]; norm_num
  · intro w
    rw [habcd, hυ]
    refine ⟨fun hroot ↦ ?_, fun hw ↦ by simp [hw]⟩
    by_contra hw0
    have hquad := planarCubicMap_radius_quad_eq_zero hw0 hroot
    norm_num at hquad
    nlinarith [sq_nonneg (w.1 ^ 2 + w.2 ^ 2 - 3 / 2)]

end FormalizationWitnesses

end Papers.arxiv_2401_14108
