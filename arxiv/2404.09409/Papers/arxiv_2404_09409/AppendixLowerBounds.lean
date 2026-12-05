module

/- Source paper attribution (adapted work):
   Adapted from: Wei-Kuo Chen, Heejune Kim, and Arnab Sen, "Disorder Chaos in Short-Range,
   Diluted, and Lévy Spin Glasses", arXiv:2404.09409v2 (2025-04-09),
   https://arxiv.org/abs/2404.09409v2. Original paper copyright (c) 2025 Wei-Kuo Chen,
   Heejune Kim, and Arnab Sen, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2404_09409.AppendixLowerBoundsSemigroup
public import Papers.arxiv_2404_09409.Defs
public import Papers.arxiv_2404_09409.HermiteSemigroup
public import PaperLib.Probability.Malliavin.DerivativeSkorokhod.Basic
public import PaperLib.Probability.Malliavin.DerivativeSkorokhod.HermiteSobolev
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Probability.StatisticalMechanics.IsingCorrelation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Appendix A Lower Bounds and Errata Analysis for Continuous and Discrete Perturbations

This module completes the formalization of Appendix A of Chen, Kim, and Sen
(`arXiv:2404.09409`, 2025-04-08) under standard Lean axioms, building on
`Papers.«arxiv-2404.09409».AppendixLowerBoundsSemigroup`:

1. **Proposition A.2 errata counterexamples and sharp repaired bounds**:
   - `erratum_propA2_derivative_blowup`: on `N = 2`, `E = {{0, 1}}`, `ρ _ x := x`, the
     third-order derivative energy grows like `b⁵` and exceeds `K * |E|²` as `b → ∞`.
   - `erratum_propA2_additive_error_exceeds_overlap_unit` and
     `erratum_propA2_additive_error_exceeds_overlap_large_edge`: the additive error term in the
     discrete-to-continuous comparison exceeds `e⁻¹ E⟨R²⟩` when `E⟨R²⟩` is small relative to `|E|`.
   - `contPerturbedOverlapSq_lower_bound_repaired_additive`,
     `contPerturbedOverlapSq_lower_bound_repaired_mult`, and
     `exists_threshold_contPerturbedOverlapSq_lower_bound_repaired_mult`: explicit finite-`b`
     additive and multiplicative lower bounds.
2. **Threshold and errata summary**: `AppendixGaussianLowerBound` formalizes Proposition A.3
   (`\label{prop: continuous perturbation: lower bound 2}`) under standard Lean axioms.

## Source correspondence

In `output.tex` (`arXiv:2404.09409`, 2025-04-08), Appendix A:
- Discrete perturbation proposition (`output.tex:1536-1543`):
  `discPerturbedOverlapSq_ge_exp_neg_one` (in `AppendixLowerBoundsSemigroup`).
- `\label{lem: improved Poincare}` (`output.tex:1614-1619`): `improved_poincare_gaussianPi`
  (in `AppendixLowerBoundsSemigroup`).
- `\label{prop: discrete and continuous}` (`output.tex:1561-1612`):
  `discSemigroupSum_le_contSemigroupSum` (in `AppendixLowerBoundsSemigroup`).
- `\label{prop: continuous perturbation: lower bound 1}` (`output.tex:1548-1551, 1620-1627`):
  errata counterexamples and repaired finite-`b` / dominant-overlap bounds below.
- `\label{prop: continuous perturbation: lower bound 2}` (`output.tex:1553-1558, 1632-1657`):
  formalized in `AppendixGaussianLowerBound`.

## Formalization notes

Two genuine mathematical issues in Proposition A.2 (`\label{prop: continuous perturbation:
lower bound 1}` and its proof) are documented and formalized with counterexamples and repaired
statements:
1. Third-order partial derivatives of `φ_{ij}(J) = ⟨σ_i σ_j⟩_{b, H_J}` scale polynomially in
   `b` (for `N = 2, E = {{0, 1}}, ρ(x) = x`, the third-order derivative energy scales like `b⁵`),
   so the constant in the derivative bound cannot be chosen independent of `β`.
2. Summing `e⁻¹ E⟨σ_i σ_j⟩² - o(1)` produces an additive error `C_b |E|^{-ε} + exp(-|E|^ε)`
   rather than a multiplicative constant `c E⟨R²⟩` unless `E⟨R²⟩` dominates the error term.
-/

@[expose] public section

namespace Papers.arxiv_2404_09409

open Finset Filter Hypergraph MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

section PropA2ErrataAndRepaired

private lemma coordPartial_comp_eval_eq {ι : Type*} [DecidableEq ι] (a : ι)
    (F : ℝ → ℝ) (J : ι → ℝ) :
    coordPartial a (fun J' ↦ F (J' a)) J = deriv F (J a) := by
  rw [coordPartial_eq_deriv_update]
  simp_rw [Function.update_self]

private lemma finTwo_sum_eval' (f : (Fin 2 → Bool) → ℝ) :
    ∑ σ : Fin 2 → Bool, f σ =
      f ![true, true] + f ![true, false] + f ![false, true] + f ![false, false] := by
  let e : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun σ ↦ (σ 0, σ 1), invFun := fun p ↦ ![p.1, p.2],
      left_inv := fun σ ↦ by ext i; fin_cases i <;> rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← Equiv.sum_comp e.symm]; simp [e, Fintype.sum_prod_type]; ring

private lemma logistic_third_deriv (u : ℝ) :
    let p : ℝ → ℝ := fun t ↦ Real.exp t / (Real.exp t + 1)
    let g : ℝ → ℝ := fun t ↦ 1 - 2 / (Real.exp t + 1)
    let g1 : ℝ → ℝ := fun t ↦ 2 * p t * (1 - p t)
    let g2 : ℝ → ℝ := fun t ↦ 2 * p t * (1 - p t) * (1 - 2 * p t)
    let g3 : ℝ → ℝ := fun t ↦ 2 * p t * (1 - p t) * (1 - 6 * p t + 6 * p t ^ 2)
    HasDerivAt g (g1 u) u ∧ HasDerivAt g1 (g2 u) u ∧ HasDerivAt g2 (g3 u) u := by
  intro p g g1 g2 g3
  have hexp_pos : ∀ t : ℝ, 0 < Real.exp t + 1 := fun t ↦ by positivity
  have hp : ∀ t : ℝ, HasDerivAt p (p t * (1 - p t)) t := fun t ↦ by
    have hden : Real.exp t + 1 ≠ 0 := (hexp_pos t).ne'
    have hd := (Real.hasDerivAt_exp t).div ((Real.hasDerivAt_exp t).add_const 1) hden
    exact hd.congr_deriv (by dsimp only [p]; field_simp [hden])
  have hg : HasDerivAt g (g1 u) u := by
    have hge : g = fun t ↦ 2 * p t - 1 := funext fun t ↦ by
      dsimp only [g, p]; field_simp [(hexp_pos t).ne']; ring
    rw [hge]
    exact (((hp u).const_mul 2).sub_const 1).congr_deriv (by dsimp only [g1]; ring)
  have hg1 : HasDerivAt g1 (g2 u) u := by
    have hd := ((hp u).const_mul 2).mul ((hp u).const_sub 1)
    exact hd.congr_deriv (by dsimp only [g1, g2]; ring)
  have hg2 : HasDerivAt g2 (g3 u) u := by
    have hp1 := ((hp u).const_mul 2).mul ((hp u).const_sub 1)
    have hp2 : HasDerivAt (fun t ↦ 1 - 2 * p t) (-(2 * (p u * (1 - p u)))) u := by
      simpa using ((hp u).const_mul 2).const_sub 1
    exact (hp1.mul hp2).congr_deriv (by dsimp only [g2, g3, Pi.mul_apply]; ring)
  exact ⟨hg, hg1, hg2⟩

/-- **Proposition A.2 Erratum 1 (`output.tex:1621`)**: on `N = 2` with single edge `E = {{0, 1}}`
and linear disorder function `ρ _ x := x` (`‖ρ'‖_∞ = 1`, `‖ρ''‖_∞ = ‖ρ'''‖_∞ = 0`), the third-order
derivative energy `∑ a, ∑ c, ∫ (∂_c ∂_a² φ₀₁)² dγ^E` grows like `b⁵` and exceeds `K * |E|²` for
every constant `K` as `b → ∞`. Thus no constant independent of `β` controls the third-order
derivative sum. -/
theorem erratum_propA2_derivative_blowup :
    let E : Finset (Finset (Fin 2)) := {({0, 1} : Finset (Fin 2))}
    let ρ : ℕ → ℝ → ℝ := fun _ x ↦ x
    (∀ p, ContDiff ℝ 3 (ρ p)) ∧
      (∀ p x, |deriv (ρ p) x| ≤ 1 ∧ |iteratedDeriv 2 (ρ p) x| ≤ 1 ∧
        |iteratedDeriv 3 (ρ p) x| ≤ 1) ∧
    ∀ K : ℝ, ∃ b : ℝ, 0 < b ∧
      K * (E.card : ℝ) ^ 2 <
        ∑ a : E, ∑ c : E,
          ∫ J, coordPartial c (coordPartial a (coordPartial a
            (fun J' ↦ twoSpinCorr (ENNReal.ofReal b)
              (mixedSpinHamiltonian E ρ J') 0 1))) J ^ 2 ∂gaussianPi E := by
  intro E ρ
  refine ⟨fun _ ↦ contDiff_id, fun _ x ↦ ?_, fun K ↦ ?_⟩
  · have h1 : deriv (fun y : ℝ ↦ y) x = 1 := congrFun deriv_id'' x
    have h2 : iteratedDeriv 2 (fun y : ℝ ↦ y) x = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_id'', deriv_const' (1 : ℝ)]
    have h3 : iteratedDeriv 3 (fun y : ℝ ↦ y) x = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, deriv_id'',
        deriv_const' (1 : ℝ), deriv_const' (0 : ℝ)]
    simp [ρ, h1, h2, h3]
  · let e₀ : E := ⟨{0, 1}, Finset.mem_singleton_self _⟩
    have he₀_uniq : ∀ a : E, a = e₀ := fun a ↦ Subtype.ext (Finset.mem_singleton.mp a.2)
    have hEcard : E.card = 1 := Finset.card_singleton _
    let p : ℝ → ℝ := fun t ↦ Real.exp t / (Real.exp t + 1)
    let g : ℝ → ℝ := fun t ↦ 1 - 2 / (Real.exp t + 1)
    let g3 : ℝ → ℝ := fun t ↦ 2 * p t * (1 - p t) * (1 - 6 * p t + 6 * p t ^ 2)
    let c₀ : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(2⁻¹ : ℝ))
    have hc₀_pos : 0 < c₀ := mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
      (Real.exp_pos _)
    let b : ℝ := max 1 (K * 10 / c₀ + 1)
    have hb1 : 1 ≤ b := le_max_left _ _
    have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb1
    have hb_gt : K * 10 / c₀ < b := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    refine ⟨b, hb_pos, ?_⟩
    have huniv : (Finset.univ : Finset E) = {e₀} := by
      ext a; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact he₀_uniq a
    have hsum_eq :
        (∑ a : E, ∑ c : E,
          ∫ J, coordPartial c (coordPartial a (coordPartial a
            (fun J' ↦ twoSpinCorr (ENNReal.ofReal b)
              (mixedSpinHamiltonian E ρ J') 0 1))) J ^ 2 ∂gaussianPi E) =
          ∫ J, coordPartial e₀ (coordPartial e₀ (coordPartial e₀
            (fun J' ↦ twoSpinCorr (ENNReal.ofReal b)
              (mixedSpinHamiltonian E ρ J') 0 1))) J ^ 2 ∂gaussianPi E := by
      rw [huniv, Finset.sum_singleton, Finset.sum_singleton]
    have hH_eval : ∀ (J' : E → ℝ) (σ : Fin 2 → Bool),
        mixedSpinHamiltonian E ρ J' σ = J' e₀ * (isingSpin (σ 0) * isingSpin (σ 1)) := by
      intro J' σ
      rw [mixedSpinHamiltonian_def, huniv, Finset.sum_singleton]
      simp [ρ, e₀, isingSpinProd_def, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
    have hcorr_eq : ∀ J' : E → ℝ,
        twoSpinCorr (ENNReal.ofReal b) (mixedSpinHamiltonian E ρ J') 0 1 =
          g (2 * b * J' e₀) := by
      intro J'
      rw [twoSpinCorr_def, ← gibbsExpect_def, gibbsExpect_eq_div E ρ hb_pos.le,
        mixedPartition_def, finTwo_sum_eval', finTwo_sum_eval']
      simp only [mixedBoltzmannWeight_def, hH_eval, isingSpin_true, isingSpin_false,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_neg, neg_neg]
      set x : ℝ := J' e₀
      have hexp2 : Real.exp (b * x) = Real.exp (2 * b * x) * Real.exp (-(b * x)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hden_pos : Real.exp (b * x) + Real.exp (-(b * x)) ≠ 0 := by positivity
      have hden2_pos : Real.exp (2 * b * x) + 1 ≠ 0 := by positivity
      have hnum : (Real.exp (b * x) + -Real.exp (-(b * x)) + -Real.exp (-(b * x)) +
            Real.exp (b * x)) =
          2 * (Real.exp (b * x) - Real.exp (-(b * x))) := by ring
      have hden : (Real.exp (b * x) + Real.exp (-(b * x)) + Real.exp (-(b * x)) +
            Real.exp (b * x)) =
          2 * (Real.exp (b * x) + Real.exp (-(b * x))) := by ring
      rw [hnum, hden]
      dsimp only [g]
      rw [hexp2]
      have hexp_ne : Real.exp (-(b * x)) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hden_pos, hden2_pos, hexp_ne]
      ring
    have h3_eq : ∀ J : E → ℝ,
        coordPartial e₀ (coordPartial e₀ (coordPartial e₀
          (fun J' ↦ twoSpinCorr (ENNReal.ofReal b)
            (mixedSpinHamiltonian E ρ J') 0 1))) J =
          8 * b ^ 3 * g3 (2 * b * J e₀) := by
      intro J
      have hfn : (fun J' : E → ℝ ↦ twoSpinCorr (ENNReal.ofReal b)
          (mixedSpinHamiltonian E ρ J') 0 1) = fun J' ↦ g (2 * b * J' e₀) :=
        funext hcorr_eq
      let g1 : ℝ → ℝ := fun t ↦ 2 * p t * (1 - p t)
      let g2 : ℝ → ℝ := fun t ↦ 2 * p t * (1 - p t) * (1 - 2 * p t)
      have hd_g : ∀ x : ℝ, HasDerivAt (fun t ↦ g (2 * b * t)) (2 * b * g1 (2 * b * x)) x :=
        fun x ↦ by
          have hlin : HasDerivAt (fun t : ℝ ↦ 2 * b * t) (2 * b) x := by
            simpa using (hasDerivAt_id x).const_mul (2 * b)
          have hcomp : HasDerivAt (fun t ↦ g (2 * b * t)) (g1 (2 * b * x) * (2 * b)) x :=
            (logistic_third_deriv (2 * b * x)).1.comp x hlin
          exact hcomp.congr_deriv (by ring)
      have hd_g1 : ∀ x : ℝ,
          HasDerivAt (fun t ↦ 2 * b * g1 (2 * b * t)) ((2 * b) ^ 2 * g2 (2 * b * x)) x :=
        fun x ↦ by
          have hlin : HasDerivAt (fun t : ℝ ↦ 2 * b * t) (2 * b) x := by
            simpa using (hasDerivAt_id x).const_mul (2 * b)
          have hcomp : HasDerivAt (fun t ↦ g1 (2 * b * t)) (g2 (2 * b * x) * (2 * b)) x :=
            (logistic_third_deriv (2 * b * x)).2.1.comp x hlin
          exact (hcomp.const_mul (2 * b)).congr_deriv (by ring)
      have hd_g2 : ∀ x : ℝ,
          HasDerivAt (fun t ↦ (2 * b) ^ 2 * g2 (2 * b * t))
            ((2 * b) ^ 3 * g3 (2 * b * x)) x := fun x ↦ by
          have hlin : HasDerivAt (fun t : ℝ ↦ 2 * b * t) (2 * b) x := by
            simpa using (hasDerivAt_id x).const_mul (2 * b)
          have hcomp : HasDerivAt (fun t ↦ g2 (2 * b * t)) (g3 (2 * b * x) * (2 * b)) x :=
            (logistic_third_deriv (2 * b * x)).2.2.comp x hlin
          exact (hcomp.const_mul ((2 * b) ^ 2)).congr_deriv (by ring)
      have hderiv1 : deriv (fun t ↦ g (2 * b * t)) = fun x ↦ 2 * b * g1 (2 * b * x) :=
        funext fun x ↦ (hd_g x).deriv
      have hderiv2 : deriv (fun t ↦ 2 * b * g1 (2 * b * t)) =
          fun x ↦ (2 * b) ^ 2 * g2 (2 * b * x) := funext fun x ↦ (hd_g1 x).deriv
      have hderiv3 : deriv (fun t ↦ (2 * b) ^ 2 * g2 (2 * b * t)) =
          fun x ↦ (2 * b) ^ 3 * g3 (2 * b * x) := funext fun x ↦ (hd_g2 x).deriv
      have hcp1 : coordPartial e₀ (fun J' : E → ℝ ↦ g (2 * b * J' e₀)) =
          fun J' ↦ 2 * b * g1 (2 * b * J' e₀) := funext fun J' ↦ by
        rw [coordPartial_comp_eval_eq e₀ (fun t ↦ g (2 * b * t)) J', hderiv1]
      have hcp2 : coordPartial e₀ (fun J' : E → ℝ ↦ 2 * b * g1 (2 * b * J' e₀)) =
          fun J' ↦ (2 * b) ^ 2 * g2 (2 * b * J' e₀) := funext fun J' ↦ by
        rw [coordPartial_comp_eval_eq e₀ (fun t ↦ 2 * b * g1 (2 * b * t)) J', hderiv2]
      rw [hfn, hcp1, hcp2,
        coordPartial_comp_eval_eq e₀ (fun t ↦ (2 * b) ^ 2 * g2 (2 * b * t)) J, hderiv3]
      dsimp only [g3]; ring
    have hpt_lb : ∀ x : ℝ, |x| ≤ (20 * b)⁻¹ → b ^ 6 ≤ (8 * b ^ 3 * g3 (2 * b * x)) ^ 2 := by
      intro x hx
      set u : ℝ := 2 * b * x
      have hu_abs : |u| ≤ (10 : ℝ)⁻¹ := by
        dsimp only [u]; rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * b)]
        calc 2 * b * |x| ≤ 2 * b * (20 * b)⁻¹ := mul_le_mul_of_nonneg_left hx (by positivity)
          _ = (10 : ℝ)⁻¹ := by
            have h2b : 2 * b ≠ 0 := by positivity
            rw [show (20 * b)⁻¹ = (2 * b)⁻¹ * (10 : ℝ)⁻¹ by field_simp [h2b]; norm_num]
            field_simp [h2b]
      rw [abs_le] at hu_abs
      have hexp_lb : (9 / 10 : ℝ) ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have hexp_neg : (9 / 10 : ℝ) ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
      have hexp_ub : Real.exp u ≤ 10 / 9 := by
        rw [← neg_neg u, Real.exp_neg]
        calc (Real.exp (-u))⁻¹ ≤ (9 / 10 : ℝ)⁻¹ :=
              (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr hexp_neg
          _ = 10 / 9 := by norm_num
      have hp_lb : (9 / 19 : ℝ) ≤ p u := by
        dsimp only [p]
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have hp_ub : p u ≤ 10 / 19 := by
        dsimp only [p]
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hp_prod : (81 / 361 : ℝ) ≤ p u * (1 - p u) := by nlinarith
      have hg3_neg : g3 u ≤ -(2 / 15 : ℝ) := by
        dsimp only [g3]
        have hfac : 1 - 6 * p u + 6 * p u ^ 2 = 1 - 6 * (p u * (1 - p u)) := by ring
        rw [hfac]
        nlinarith
      have habs : b ^ 3 ≤ |8 * b ^ 3 * g3 u| := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 8 * b ^ 3)]
        have h1 : (2 / 15 : ℝ) ≤ |g3 u| := le_trans (by linarith) (neg_le_abs _)
        calc b ^ 3 ≤ (16 / 15 : ℝ) * b ^ 3 := by nlinarith [pow_pos hb_pos 3]
          _ = 8 * b ^ 3 * (2 / 15 : ℝ) := by ring
          _ ≤ 8 * b ^ 3 * |g3 u| := mul_le_mul_of_nonneg_left h1 (by positivity)
      rw [← sq_abs]
      calc b ^ 6 = (b ^ 3) ^ 2 := by ring
        _ ≤ |8 * b ^ 3 * g3 u| ^ 2 := pow_le_pow_left₀ (by positivity) habs 2
    have hcont : Continuous (fun x : ℝ ↦ (8 * b ^ 3 * g3 (2 * b * x)) ^ 2) := by
      have hp_cont : Continuous p := Real.continuous_exp.div
        (Real.continuous_exp.add continuous_const)
        (fun t ↦ (add_pos (Real.exp_pos t) zero_lt_one).ne')
      have hg3_cont : Continuous g3 :=
        ((continuous_const.mul hp_cont).mul (continuous_const.sub hp_cont)).mul
          ((continuous_const.sub (continuous_const.mul hp_cont)).add
            (continuous_const.mul (hp_cont.pow 2)))
      exact (continuous_const.mul (hg3_cont.comp (continuous_const.mul continuous_id))).pow 2
    have hbd_all : ∀ x : ℝ, ‖(8 * b ^ 3 * g3 (2 * b * x)) ^ 2‖ ≤ (208 * b ^ 3) ^ 2 := fun x ↦ by
      have hp0 : 0 ≤ p (2 * b * x) := div_nonneg (Real.exp_pos _).le (by positivity)
      have hp1 : p (2 * b * x) ≤ 1 := div_le_one_of_le₀
        (by linarith [Real.exp_pos (2 * b * x)]) (by positivity)
      have hg3_bd : |g3 (2 * b * x)| ≤ 26 := by
        dsimp only [g3]
        have hq : |1 - 6 * p (2 * b * x) + 6 * p (2 * b * x) ^ 2| ≤ 13 := by
          rw [abs_le]; constructor <;> nlinarith
        have hpprod : |2 * p (2 * b * x) * (1 - p (2 * b * x))| ≤ 2 := by
          rw [abs_le]; constructor <;> nlinarith
        rw [abs_mul]
        exact (mul_le_mul hpprod hq (abs_nonneg _) zero_le_two).trans_eq (by norm_num)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have habs : |8 * b ^ 3 * g3 (2 * b * x)| ≤ 208 * b ^ 3 := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 8 * b ^ 3)]
        calc 8 * b ^ 3 * |g3 (2 * b * x)| ≤ 8 * b ^ 3 * 26 :=
              mul_le_mul_of_nonneg_left hg3_bd (by positivity)
          _ = 208 * b ^ 3 := by ring
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hint_g :
        Integrable (fun x : ℝ ↦ (8 * b ^ 3 * g3 (2 * b * x)) ^ 2) (gaussianReal 0 1) :=
      Integrable.of_bound hcont.aestronglyMeasurable ((208 * b ^ 3) ^ 2)
        (ae_of_all _ hbd_all)
    have hint_vol : Integrable (fun x : ℝ ↦
        gaussianPDFReal 0 1 x * (8 * b ^ 3 * g3 (2 * b * x)) ^ 2) volume := by
      simpa only [smul_eq_mul] using
        (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
          one_ne_zero).1 hint_g
    let s : Set ℝ := Set.Icc (-(20 * b)⁻¹) (20 * b)⁻¹
    have hs_meas : MeasurableSet s := measurableSet_Icc
    have hset_le : ∫ x in s, c₀ * b ^ 6 ∂volume ≤
        ∫ x in s, gaussianPDFReal 0 1 x * (8 * b ^ 3 * g3 (2 * b * x)) ^ 2 ∂volume := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        hint_vol.integrableOn hs_meas fun x hx ↦ ?_
      have hx_abs : |x| ≤ (20 * b)⁻¹ := abs_le.mpr hx
      have hx_le1 : |x| ≤ 1 := hx_abs.trans (by
        have : (1 : ℝ) ≤ 20 * b := by linarith
        exact inv_le_one_of_one_le₀ this)
      have hpdf : c₀ ≤ gaussianPDFReal 0 1 x := by
        rw [TauCeti.Probability.gaussianPDFReal_zero_one]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
          (inv_nonneg.mpr (Real.sqrt_nonneg _))
        have hx2 : x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
        linarith
      exact mul_le_mul hpdf (hpt_lb x hx_abs) (by positivity) (gaussianPDFReal_nonneg 0 1 x)
    have hconst_eval : ∫ x in s, c₀ * b ^ 6 ∂volume = (c₀ / 10) * b ^ 5 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by rw [sub_neg_eq_add]; positivity)]
      calc ((20 * b)⁻¹ - -(20 * b)⁻¹) * (c₀ * b ^ 6)
          = (2 * (20 * b)⁻¹) * (c₀ * b ^ 6) := by ring
        _ = (c₀ / 10) * b ^ 5 := by field_simp [hb_pos.ne']; norm_num
    have heval_int :
        (∫ J, coordPartial e₀ (coordPartial e₀ (coordPartial e₀
            (fun J' ↦ twoSpinCorr (ENNReal.ofReal b)
              (mixedSpinHamiltonian E ρ J') 0 1))) J ^ 2 ∂gaussianPi E) =
          ∫ x : ℝ, gaussianPDFReal 0 1 x * (8 * b ^ 3 * g3 (2 * b * x)) ^ 2 ∂volume := by
      simp_rw [h3_eq]
      have hmp := measurePreserving_eval (fun _ : E ↦ (gaussianReal 0 1 : Measure ℝ)) e₀
      have hint_eq :
          (∫ J : E → ℝ, (8 * b ^ 3 * g3 (2 * b * J e₀)) ^ 2 ∂gaussianPi E) =
            ∫ x : ℝ, (8 * b ^ 3 * g3 (2 * b * x)) ^ 2 ∂(gaussianReal 0 1 : Measure ℝ) := by
        rw [gaussianPi_def, ← integral_map hmp.measurable.aemeasurable hcont.aestronglyMeasurable,
          hmp.map_eq]
      rw [hint_eq, integral_gaussianReal_eq_integral_smul one_ne_zero]
      rfl
    have hvol_nn : 0 ≤ᵐ[volume] fun x : ℝ ↦
        gaussianPDFReal 0 1 x * (8 * b ^ 3 * g3 (2 * b * x)) ^ 2 :=
      ae_of_all _ fun x ↦ mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (sq_nonneg _)
    have hchain : (c₀ / 10) * b ^ 5 ≤
        ∫ J, coordPartial e₀ (coordPartial e₀ (coordPartial e₀
          (fun J' ↦ twoSpinCorr (ENNReal.ofReal b)
            (mixedSpinHamiltonian E ρ J') 0 1))) J ^ 2 ∂gaussianPi E := by
      calc (c₀ / 10) * b ^ 5
          = ∫ x in s, c₀ * b ^ 6 ∂volume := hconst_eval.symm
        _ ≤ ∫ x in s, gaussianPDFReal 0 1 x * (8 * b ^ 3 * g3 (2 * b * x)) ^ 2 ∂volume := hset_le
        _ ≤ ∫ x : ℝ, gaussianPDFReal 0 1 x * (8 * b ^ 3 * g3 (2 * b * x)) ^ 2 ∂volume :=
            setIntegral_le_integral hint_vol hvol_nn
        _ = _ := heval_int.symm
    have hb_le_b5 : b ≤ b ^ 5 := by
      have : b ^ 1 ≤ b ^ 5 := pow_le_pow_right₀ hb1 (by norm_num)
      simpa using this
    have hK_lt : K * (E.card : ℝ) ^ 2 < (c₀ / 10) * b ^ 5 := by
      rw [hEcard]; push_cast
      have h1 : K < (c₀ / 10) * b := by
        calc K = (c₀ / 10) * (K * 10 / c₀) := by field_simp [hc₀_pos.ne']
          _ < (c₀ / 10) * b := mul_lt_mul_of_pos_left hb_gt (by positivity)
      have h2 : (c₀ / 10) * b ≤ (c₀ / 10) * b ^ 5 :=
        mul_le_mul_of_nonneg_left hb_le_b5 (by positivity)
      linarith
    rw [hsum_eq]; exact lt_of_lt_of_le hK_lt hchain

private lemma twoSpinCorr_eq_zero_of_not_mem {N : ℕ} (E : Finset (Finset (Fin N)))
    (ρ : ℕ → ℝ → ℝ) (β : ℝ≥0∞) (J : E → ℝ) {i j : Fin N} (hij : i ≠ j)
    (hi : ∀ e ∈ E, i ∉ e) :
    twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j = 0 := by
  let flip : (Fin N → Bool) → (Fin N → Bool) := fun σ k ↦ if k = i then !σ k else σ k
  have hflip_inv : Function.Involutive flip := fun σ ↦ by
    ext k; by_cases hk : k = i <;> simp [flip, hk]
  let eqv : (Fin N → Bool) ≃ (Fin N → Bool) := hflip_inv.toPerm flip
  have hH_inv :
      ∀ σ, mixedSpinHamiltonian E ρ J (flip σ) = mixedSpinHamiltonian E ρ J σ := fun σ ↦ by
    rw [mixedSpinHamiltonian_def, mixedSpinHamiltonian_def]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    congr 1
    rw [isingSpinProd_def, isingSpinProd_def]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hki : k ≠ i := fun h ↦ hi e.1 e.2 (h ▸ hk)
    simp [flip, hki]
  have hmass : ∀ σ, (mixedGibbsMeasure β (mixedSpinHamiltonian E ρ J)).real {flip σ} =
      (mixedGibbsMeasure β (mixedSpinHamiltonian E ρ J)).real {σ} := fun σ ↦ by
    by_cases hβ : β = ⊤
    · subst hβ
      simp_rw [mixedGibbsMeasure_real_singleton_top]
      have hmem : flip σ ∈ groundStates (mixedSpinHamiltonian E ρ J) ↔
          σ ∈ groundStates (mixedSpinHamiltonian E ρ J) := by
        simp only [mem_groundStates_iff, hH_inv]
      by_cases hs : σ ∈ groundStates (mixedSpinHamiltonian E ρ J)
      · simp [hmem.mpr hs, hs]
      · simp [mt hmem.mp hs, hs]
    · simp_rw [mixedGibbsMeasure_real_singleton_of_ne_top hβ, mixedBoltzmannWeight_def, hH_inv]
  have hspin : ∀ σ, isingSpin (flip σ i) * isingSpin (flip σ j) =
      -(isingSpin (σ i) * isingSpin (σ j)) := fun σ ↦ by
    simp only [flip, ↓reduceIte, hij.symm]
    cases σ i <;> simp
  have hneg : twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j =
      -twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j := by
    have hcoe : ∀ σ, eqv σ = flip σ := fun _ ↦ rfl
    calc twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j
        = ∑ σ : Fin N → Bool, (mixedGibbsMeasure β (mixedSpinHamiltonian E ρ J)).real {σ} *
            (isingSpin (σ i) * isingSpin (σ j)) := by
          rw [twoSpinCorr_def, integral_mixedGibbsMeasure]
      _ = ∑ σ : Fin N → Bool,
            (mixedGibbsMeasure β (mixedSpinHamiltonian E ρ J)).real {flip σ} *
              (isingSpin (flip σ i) * isingSpin (flip σ j)) := by
          rw [← Equiv.sum_comp eqv]; simp_rw [hcoe]
      _ = -∑ σ : Fin N → Bool, (mixedGibbsMeasure β (mixedSpinHamiltonian E ρ J)).real {σ} *
            (isingSpin (σ i) * isingSpin (σ j)) := by
          simp_rw [hmass, hspin, mul_neg, Finset.sum_neg_distrib]
      _ = -twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j := by
          rw [← integral_mixedGibbsMeasure, ← twoSpinCorr_def]
  linarith

private lemma unperturbedOverlapSq_le_of_vertexSupport {N : ℕ} (hN : 0 < N)
    (E : Finset (Finset (Fin N))) (S : Finset (Fin N)) (hS : ∀ e ∈ E, e ⊆ S)
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ p, Measurable (ρ p)) (β : ℝ≥0∞) :
    unperturbedOverlapSq E ρ β ≤ ((N : ℝ) + (S.card : ℝ) ^ 2) / (N : ℝ) ^ 2 := by
  rw [unperturbedOverlapSq_eq_sum_twoSpinCorr E hρ β, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsum_pt : ∀ J : E → ℝ,
      ∑ i : Fin N, ∑ j : Fin N, twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j ^ 2 ≤
        (N : ℝ) + (S.card : ℝ) ^ 2 := fun J ↦ by
    have hsplit : ∀ i j : Fin N,
        twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j ^ 2 ≤
          (if i = j then (1 : ℝ) else 0) + (if i ∈ S ∧ j ∈ S then (1 : ℝ) else 0) := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; rw [twoSpinCorr_self]; simp only [↓reduceIte]; split_ifs <;> norm_num
      · by_cases hiS : i ∈ S
        · by_cases hjS : j ∈ S
          · simp only [hij, ↓reduceIte, hiS, hjS, and_self, zero_add]
            have h1 := abs_twoSpinCorr_le_one β (mixedSpinHamiltonian E ρ J) i j
            rw [← sq_abs]
            nlinarith [abs_nonneg (twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j)]
          · have hzero : twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j = 0 := by
              rw [twoSpinCorr_comm]
              exact twoSpinCorr_eq_zero_of_not_mem E ρ β J (Ne.symm hij)
                (fun e he hmem ↦ hjS (hS e he hmem))
            simp only [hzero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              hij, ↓reduceIte, hjS, and_false, add_zero, le_refl]
        · have hzero : twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j = 0 :=
            twoSpinCorr_eq_zero_of_not_mem E ρ β J hij (fun e he hmem ↦ hiS (hS e he hmem))
          simp only [hzero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            hij, ↓reduceIte, hiS, false_and, add_zero, le_refl]
    calc ∑ i : Fin N, ∑ j : Fin N, twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j ^ 2
        ≤ ∑ i : Fin N, ∑ j : Fin N,
            ((if i = j then (1 : ℝ) else 0) + (if i ∈ S ∧ j ∈ S then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hsplit i j
      _ = (∑ i : Fin N, ∑ j : Fin N, if i = j then (1 : ℝ) else 0) +
            (∑ i : Fin N, ∑ j : Fin N, if i ∈ S ∧ j ∈ S then (1 : ℝ) else 0) := by
          simp_rw [Finset.sum_add_distrib]
      _ = (N : ℝ) + (S.card : ℝ) ^ 2 := by
          congr 1
          · simp
          · simp_rw [Finset.sum_boole]
            have hrow : ∀ i : Fin N,
                ((Finset.univ.filter (fun j : Fin N ↦ i ∈ S ∧ j ∈ S)).card : ℝ) =
                  if i ∈ S then (S.card : ℝ) else 0 := fun i ↦ by
              by_cases hi : i ∈ S
              · simp [hi]
              · simp [hi]
            simp_rw [hrow, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
              sq]
  have hint : ∀ i j : Fin N,
      Integrable (fun J : E → ℝ ↦ twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j ^ 2)
        (gaussianPi E) := fun i j ↦ (memLp_two_twoSpinCorr E hρ β i j).integrable_sq
  calc ∑ i : Fin N, ∑ j : Fin N,
        ∫ J : E → ℝ, twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j ^ 2 ∂gaussianPi E
      = ∫ J : E → ℝ,
          ∑ i : Fin N, ∑ j : Fin N, twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j ^ 2
          ∂gaussianPi E := by
        simp_rw [← integral_finsetSum Finset.univ fun j _ ↦ hint _ j]
        rw [← integral_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
    _ ≤ ∫ _ : E → ℝ, ((N : ℝ) + (S.card : ℝ) ^ 2) ∂gaussianPi E :=
        integral_mono_of_nonneg (ae_of_all _ fun J ↦ Finset.sum_nonneg fun i _ ↦
            Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
          (integrable_const _) (ae_of_all _ hsum_pt)
    _ = (N : ℝ) + (S.card : ℝ) ^ 2 := by simp

/-- **Proposition A.2 Erratum 2 (unit-edge family, `output.tex:1625`)**: on `N ≥ 4` with the
single-edge hypergraph `E = {{0, 1}}`, for ANY measurable `ρ`, ANY `b ≥ 0`, and ANY `ε > 0`, the
unperturbed overlap satisfies `unperturbedOverlapSq ≤ (N + 4) / N² < 1`, so the additive error
`exp(-|E|^ε) = exp(-1)` strictly exceeds `exp(-1) * unperturbedOverlapSq`. -/
theorem erratum_propA2_additive_error_exceeds_overlap_unit {N : ℕ} (hN : 4 ≤ N)
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ p, Measurable (ρ p)) {b : ℝ} (_hb : 0 ≤ b) {ε : ℝ} :
    let i₀ : Fin N := ⟨0, by omega⟩
    let i₁ : Fin N := ⟨1, by omega⟩
    let E : Finset (Finset (Fin N)) := {({i₀, i₁} : Finset (Fin N))}
    unperturbedOverlapSq E ρ (ENNReal.ofReal b) ≤ ((N : ℝ) + 4) / (N : ℝ) ^ 2 ∧
      Real.exp (-1) * unperturbedOverlapSq E ρ (ENNReal.ofReal b) -
        Real.exp (-(E.card : ℝ) ^ ε) < 0 := by
  intro i₀ i₁ E
  let S : Finset (Fin N) := {i₀, i₁}
  have hS : ∀ e ∈ E, e ⊆ S := fun e he ↦ by
    rw [Finset.mem_singleton.mp he]
  have hle : unperturbedOverlapSq E ρ (ENNReal.ofReal b) ≤ ((N : ℝ) + 4) / (N : ℝ) ^ 2 := by
    refine (unperturbedOverlapSq_le_of_vertexSupport (by omega) E S hS hρ _).trans ?_
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hcard : (S.card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
    nlinarith
  have hlt1 : ((N : ℝ) + 4) / (N : ℝ) ^ 2 < 1 := by
    have hNR : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    rw [div_lt_one (by positivity)]
    nlinarith
  have hEcard : E.card = 1 := Finset.card_singleton _
  refine ⟨hle, ?_⟩
  rw [hEcard]; push_cast; rw [Real.one_rpow]
  have hlt_exp : Real.exp (-1) * unperturbedOverlapSq E ρ (ENNReal.ofReal b) < Real.exp (-1) := by
    calc Real.exp (-1) * unperturbedOverlapSq E ρ (ENNReal.ofReal b)
        ≤ Real.exp (-1) * (((N : ℝ) + 4) / (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
      _ < Real.exp (-1) * 1 := mul_lt_mul_of_pos_left hlt1 (Real.exp_pos _)
      _ = Real.exp (-1) := mul_one _
  linarith

/-- **Proposition A.2 Erratum 2 (five-edge family, `output.tex:1625`)**: even with `5 ≤ E.card`,
for any `ε > 0` there exist `N` and a five-edge hypergraph `E` on `Fin N` such that for ALL
measurable `ρ` and ALL `b ≥ 0`, `exp(-1) * unperturbedOverlapSq - exp(-|E|^ε) < 0`. -/
theorem erratum_propA2_additive_error_exceeds_overlap_large_edge {ε : ℝ} :
    ∃ (N : ℕ) (E : Finset (Finset (Fin N))), 5 ≤ E.card ∧
      ∀ (ρ : ℕ → ℝ → ℝ), (∀ p, Measurable (ρ p)) → ∀ b : ℝ, 0 ≤ b →
        Real.exp (-1) * unperturbedOverlapSq E ρ (ENNReal.ofReal b) -
          Real.exp (-(E.card : ℝ) ^ ε) < 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 6 (37 * Real.exp ((5 : ℝ) ^ ε)))
  have hN6 : 6 ≤ N := by
    have h1 : (6 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    exact_mod_cast h1.le
  have hN_exp : 37 * Real.exp ((5 : ℝ) ^ ε) < (N : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hN
  let v : Fin 6 → Fin N := fun k ↦ ⟨k.1, by omega⟩
  have hv_inj : Function.Injective v := fun a b h ↦ Fin.ext (Fin.mk.inj h)
  let e1 : Finset (Fin N) := {v 0, v 1}
  let e2 : Finset (Fin N) := {v 0, v 2}
  let e3 : Finset (Fin N) := {v 0, v 3}
  let e4 : Finset (Fin N) := {v 0, v 4}
  let e5 : Finset (Fin N) := {v 0, v 5}
  let E : Finset (Finset (Fin N)) := {e1, e2, e3, e4, e5}
  have he_inj : ∀ a b : Fin 5, a ≠ b → ({v 0, v ⟨a.1 + 1, by omega⟩} : Finset (Fin N)) ≠
      {v 0, v ⟨b.1 + 1, by omega⟩} := fun a b hab heq ↦ by
    have hmem : v ⟨a.1 + 1, by omega⟩ ∈ ({v 0, v ⟨b.1 + 1, by omega⟩} : Finset (Fin N)) := by
      rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h0 | hb'
    · have hval := Fin.val_eq_of_eq (hv_inj h0)
      simp only [Fin.val_zero] at hval; omega
    · have hval := Fin.val_eq_of_eq (hv_inj hb')
      exact hab (Fin.ext (by simp only at hval; omega))
  have hEcard : E.card = 5 := by
    have h12 : e1 ≠ e2 := he_inj 0 1 (by decide)
    have h13 : e1 ≠ e3 := he_inj 0 2 (by decide)
    have h14 : e1 ≠ e4 := he_inj 0 3 (by decide)
    have h15 : e1 ≠ e5 := he_inj 0 4 (by decide)
    have h23 : e2 ≠ e3 := he_inj 1 2 (by decide)
    have h24 : e2 ≠ e4 := he_inj 1 3 (by decide)
    have h25 : e2 ≠ e5 := he_inj 1 4 (by decide)
    have h34 : e3 ≠ e4 := he_inj 2 3 (by decide)
    have h35 : e3 ≠ e5 := he_inj 2 4 (by decide)
    have h45 : e4 ≠ e5 := he_inj 3 4 (by decide)
    simp [E, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
  refine ⟨N, E, by omega, fun ρ hρ b _ ↦ ?_⟩
  let S : Finset (Fin N) := Finset.univ.image v
  have hS : ∀ e ∈ E, e ⊆ S := fun e he ↦ by
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;>
      intro x hx <;>
      simp only [e1, e2, e3, e4, e5, Finset.mem_insert, Finset.mem_singleton] at hx <;>
      rcases hx with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hle : unperturbedOverlapSq E ρ (ENNReal.ofReal b) ≤ ((N : ℝ) + 36) / (N : ℝ) ^ 2 := by
    refine (unperturbedOverlapSq_le_of_vertexSupport (by omega) E S hS hρ _).trans ?_
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hcard : S.card ≤ 6 := (Finset.card_image_le).trans (by simp)
    have hcardR : (S.card : ℝ) ≤ 6 := by exact_mod_cast hcard
    nlinarith
  have hNR : (6 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN6
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlt_exp : ((N : ℝ) + 36) / (N : ℝ) ^ 2 < Real.exp (-(5 : ℝ) ^ ε) := by
    have h1 : (N : ℝ) + 36 ≤ 37 * (N : ℝ) := by linarith
    have h2 : ((N : ℝ) + 36) / (N : ℝ) ^ 2 ≤ 37 / (N : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hNpos]; nlinarith
    have h3 : 37 / (N : ℝ) < Real.exp (-(5 : ℝ) ^ ε) := by
      rw [div_lt_iff₀ hNpos, Real.exp_neg]
      have hexp_pos : 0 < Real.exp ((5 : ℝ) ^ ε) := Real.exp_pos _
      calc 37 = (37 * Real.exp ((5 : ℝ) ^ ε)) * (Real.exp ((5 : ℝ) ^ ε))⁻¹ := by
            field_simp [hexp_pos.ne']
        _ < (N : ℝ) * (Real.exp ((5 : ℝ) ^ ε))⁻¹ := by
            exact mul_lt_mul_of_pos_right hN_exp (inv_pos.mpr hexp_pos)
        _ = (Real.exp ((5 : ℝ) ^ ε))⁻¹ * (N : ℝ) := mul_comm _ _
    exact lt_of_le_of_lt h2 h3
  have hexp1 : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hnn : 0 ≤ unperturbedOverlapSq E ρ (ENNReal.ofReal b) :=
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  rw [hEcard]; push_cast
  calc Real.exp (-1 : ℝ) * unperturbedOverlapSq E ρ (ENNReal.ofReal b) - Real.exp (-(5 : ℝ) ^ ε)
      ≤ 1 * unperturbedOverlapSq E ρ (ENNReal.ofReal b) - Real.exp (-(5 : ℝ) ^ ε) := by
        linarith [mul_le_mul_of_nonneg_right hexp1 hnn]
    _ ≤ ((N : ℝ) + 36) / (N : ℝ) ^ 2 - Real.exp (-(5 : ℝ) ^ ε) := by linarith
    _ < 0 := sub_neg.mpr hlt_exp

/-- **Repaired Proposition A.2 (explicit finite-`b` additive lower bound)**: for `5 ≤ E.card`,
`0 ≤ b`, `C³` disorder `ρ` with derivatives up to order `3` bounded by `M`, `0 < ε`, and
`0 ≤ t ≤ |E|^{-5/2 - ε}`,
`exp(-1) E⟨R²⟩ - (4 gibbsThirdDerivBound(b * M)² |E|^{-ε} + exp(-|E|^ε)) ≤ E⟨R(σ, τ)²⟩_t`. -/
theorem contPerturbedOverlapSq_lower_bound_repaired_additive {N : ℕ}
    (E : Finset (Finset (Fin N))) {ρ : ℕ → ℝ → ℝ} (hρ_cd : ∀ p, ContDiff ℝ 3 (ρ p))
    {M : ℝ} (hρ_bd : ∀ p x, |deriv (ρ p) x| ≤ M ∧ |iteratedDeriv 2 (ρ p) x| ≤ M ∧
      |iteratedDeriv 3 (ρ p) x| ≤ M)
    (hE5 : 5 ≤ E.card) {b : ℝ} (hb : 0 ≤ b) {ε t : ℝ} (hε : 0 < ε) (ht0 : 0 ≤ t)
    (htE : t ≤ (E.card : ℝ) ^ (-5 / 2 - ε)) :
    Real.exp (-1) * unperturbedOverlapSq E ρ (ENNReal.ofReal b) -
        (4 * gibbsThirdDerivBound (b * M) ^ 2 * (E.card : ℝ) ^ (-ε) +
          Real.exp (-(E.card : ℝ) ^ ε)) ≤
      contPerturbedOverlapSq E ρ (ENNReal.ofReal b) t := by
  have hρ_meas : ∀ p, Measurable (ρ p) := fun p ↦ (hρ_cd p).continuous.measurable
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hρ_bd 0 0).1
  have hC3_nn : 0 ≤ gibbsThirdDerivBound (b * M) := gibbsThirdDerivBound_nonneg (mul_nonneg hb hM0)
  have herr_nn : 0 ≤ 4 * gibbsThirdDerivBound (b * M) ^ 2 * (E.card : ℝ) ^ (-ε) +
      Real.exp (-(E.card : ℝ) ^ ε) := by positivity
  rcases ht0.eq_or_lt with rfl | ht_pos
  · rw [contPerturbedOverlapSq_zero E hρ_meas]
    have hexp1 : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hnn : 0 ≤ unperturbedOverlapSq E ρ (ENNReal.ofReal b) :=
      integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    nlinarith
  · rcases eq_or_ne N 0 with rfl | hN
    · rw [unperturbedOverlapSq_eq_sum_twoSpinCorr E hρ_meas,
        contPerturbedOverlapSq_eq_sum_twoSpinCorr E hρ_meas]
      simp; linarith
    · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      have hER5 : (5 : ℝ) ≤ (E.card : ℝ) := by exact_mod_cast hE5
      have hEpos : (0 : ℝ) < (E.card : ℝ) := by linarith
      have hE1 : (1 : ℝ) ≤ (E.card : ℝ) := by linarith
      let s : ℝ := (E.card : ℝ)⁻¹
      let γ : ℝ := t * (E.card : ℝ)
      let m : ℝ := (E.card : ℝ) ^ (1 + ε)
      have hs0 : 0 ≤ s := inv_nonneg.mpr hEpos.le
      have hγ0 : 0 < γ := mul_pos ht_pos hEpos
      have hm0 : 0 < m := Real.rpow_pos_of_pos hEpos _
      have hE_sqrt : (2 : ℝ) < Real.sqrt (E.card : ℝ) := by
        rw [Real.lt_sqrt (by norm_num)]; linarith
      have hγ_le_rpow : γ ≤ (E.card : ℝ) ^ (-3 / 2 - ε) := by
        dsimp only [γ]
        calc t * (E.card : ℝ) ≤ (E.card : ℝ) ^ (-5 / 2 - ε) * (E.card : ℝ) :=
              mul_le_mul_of_nonneg_right htE hEpos.le
          _ = (E.card : ℝ) ^ (-5 / 2 - ε) * (E.card : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (E.card : ℝ) ^ (-3 / 2 - ε) := by
              rw [← Real.rpow_add hEpos]; congr 1; ring
      have hγ2 : γ < 2⁻¹ := by
        have h1 : (E.card : ℝ) ^ (-3 / 2 - ε) ≤ (E.card : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hE1 (by linarith)
        rw [Real.rpow_neg_one] at h1
        have h2 : (E.card : ℝ)⁻¹ ≤ 5⁻¹ := (inv_le_inv₀ hEpos (by norm_num)).mpr hER5
        linarith
      have h2γm_le : 2 * γ * m ≤ 2 * (Real.sqrt (E.card : ℝ))⁻¹ := by
        have h1 : 2 * γ * m ≤ 2 * (E.card : ℝ) ^ (-3 / 2 - ε) * (E.card : ℝ) ^ (1 + ε) := by
          gcongr
        have h2 : (E.card : ℝ) ^ (-3 / 2 - ε) * (E.card : ℝ) ^ (1 + ε) =
            (Real.sqrt (E.card : ℝ))⁻¹ := by
          rw [← Real.rpow_add hEpos, show (-3 / 2 - ε) + (1 + ε) = -(1 / 2 : ℝ) by ring,
            Real.rpow_neg hEpos.le, Real.sqrt_eq_rpow]
        linarith
      have h2γm : 2 * γ * m < 1 := by
        have hinv : (Real.sqrt (E.card : ℝ))⁻¹ < 2⁻¹ :=
          (inv_lt_inv₀ (Real.sqrt_pos.mpr hEpos) (by norm_num)).mpr hE_sqrt
        linarith
      have hγm_pos : 0 < γ * m := mul_pos hγ0 hm0
      have hden1_ge : ((2 * γ * m)⁻¹ : ℝ) ≤ (γ * m)⁻¹ - 1 := by
        have hlt : 2 * (γ * m) < 1 := by linarith
        have h2 : (2 : ℝ) < (γ * m)⁻¹ := by rw [lt_inv_comm₀ (by norm_num) hγm_pos]; linarith
        have hmul : (2 * γ * m)⁻¹ = (2 : ℝ)⁻¹ * (γ * m)⁻¹ := by
          rw [mul_assoc, mul_inv, mul_comm]
        linarith
      have hden2_ge : ((2 * γ)⁻¹ : ℝ) ≤ γ⁻¹ - 2 := by
        have h4 : (4 : ℝ) < γ⁻¹ := by
          have h1 : γ < 4⁻¹ := by
            have hle : (E.card : ℝ) ^ (-3 / 2 - ε) ≤ (E.card : ℝ) ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hE1 (by linarith)
            rw [Real.rpow_neg_one] at hle
            have h5 : (E.card : ℝ)⁻¹ ≤ 5⁻¹ := (inv_le_inv₀ hEpos (by norm_num)).mpr hER5
            linarith
          rw [lt_inv_comm₀ (by norm_num) hγ0]; exact h1
        have hmul : (2 * γ)⁻¹ = (2 : ℝ)⁻¹ * γ⁻¹ := by rw [mul_inv, mul_comm]
        linarith
      have hcoef_le : (((γ * m)⁻¹ - 1) * (γ⁻¹ - 2))⁻¹ ≤ 4 * γ ^ 2 * m := by
        have hpos1 : (0 : ℝ) < (2 * γ * m)⁻¹ := by positivity
        have hpos2 : (0 : ℝ) < (2 * γ)⁻¹ := by positivity
        have hprod : (2 * γ * m)⁻¹ * (2 * γ)⁻¹ ≤ ((γ * m)⁻¹ - 1) * (γ⁻¹ - 2) :=
          mul_le_mul hden1_ge hden2_ge hpos2.le (hpos1.le.trans hden1_ge)
        have hinv := (inv_le_inv₀
          (mul_pos (hpos1.trans_le hden1_ge) (hpos2.trans_le hden2_ge))
          (mul_pos hpos1 hpos2)).mpr hprod
        refine hinv.trans_eq ?_
        field_simp [hγ0.ne', hm0.ne']; ring
      have h4γ2m_le : 4 * γ ^ 2 * m * (E.card : ℝ) ^ 2 ≤ 4 * (E.card : ℝ) ^ (-ε) := by
        have hγ_sq : γ ^ 2 ≤ ((E.card : ℝ) ^ (-3 / 2 - ε)) ^ 2 :=
          pow_le_pow_left₀ hγ0.le hγ_le_rpow 2
        have hrpow_eq : ((E.card : ℝ) ^ (-3 / 2 - ε)) ^ 2 * m * (E.card : ℝ) ^ 2 =
            (E.card : ℝ) ^ (-ε) := by
          rw [← Real.rpow_two, ← Real.rpow_mul hEpos.le,
            show (-3 / 2 - ε) * 2 = -3 - 2 * ε by ring,
            ← Real.rpow_add hEpos,
            show (-3 - 2 * ε) + (1 + ε) = -2 - ε by ring,
            ← Real.rpow_two, ← Real.rpow_add hEpos]
          congr 1; ring
        calc 4 * γ ^ 2 * m * (E.card : ℝ) ^ 2
            = 4 * (γ ^ 2 * m * (E.card : ℝ) ^ 2) := by ring
          _ ≤ 4 * (((E.card : ℝ) ^ (-3 / 2 - ε)) ^ 2 * m * (E.card : ℝ) ^ 2) := by gcongr
          _ = 4 * (E.card : ℝ) ^ (-ε) := by rw [hrpow_eq]
      have hsm : s * m = (E.card : ℝ) ^ ε := by
        dsimp only [s, m]
        rw [← Real.rpow_neg_one (E.card : ℝ), ← Real.rpow_add hEpos]
        congr 1; ring
      have hγs : γ * s = t := by dsimp only [γ, s]; field_simp [hEpos.ne']
      have hcoord_ij : ∀ i j : Fin N,
          Real.exp (-1) * ∫ J : E → ℝ, twoSpinCorr (ENNReal.ofReal b)
              (mixedSpinHamiltonian E ρ J) i j ^ 2 ∂gaussianPi E -
            (4 * gibbsThirdDerivBound (b * M) ^ 2 * (E.card : ℝ) ^ (-ε) +
              Real.exp (-(E.card : ℝ) ^ ε)) ≤
            ∫ p : (E → ℝ) × (E → ℝ),
              twoSpinCorr (ENNReal.ofReal b) (mixedSpinHamiltonian E ρ p.1) i j *
                twoSpinCorr (ENNReal.ofReal b) (mixedSpinHamiltonian E ρ (contPerturb t p.1 p.2))
                  i j ∂((gaussianPi E).prod (gaussianPi E)) := fun i j ↦ by
        let φ : (E → ℝ) → ℝ :=
          fun J ↦ twoSpinCorr (ENNReal.ofReal b) (mixedSpinHamiltonian E ρ J) i j
        have hφ_eq : φ = gibbsExpect E ρ b (fun σ ↦ isingSpin (σ i) * isingSpin (σ j)) := rfl
        have hf_bd : ∀ σ : Fin N → Bool, |isingSpin (σ i) * isingSpin (σ j)| ≤ 1 := fun σ ↦ by
          rw [abs_mul, abs_isingSpin, abs_isingSpin, mul_one]
        have hφ_cd : ContDiff ℝ 3 φ := by
          rw [hφ_eq]; exact contDiff_gibbsExpect E hρ_cd hb _
        have hcd1 : ∀ a : E, ContDiff ℝ 2 (coordPartial a φ) := fun a ↦
          contDiff_coordPartial_of_succ a (m := 2) (by simpa using hφ_cd)
        have hcd2 : ∀ a : E, ContDiff ℝ 1 (coordPartial a (coordPartial a φ)) := fun a ↦
          contDiff_coordPartial_of_succ a (m := 1) (by simpa using hcd1 a)
        have hcd3 : ∀ a c : E,
            ContDiff ℝ 0 (coordPartial c (coordPartial a (coordPartial a φ))) := fun a c ↦
          contDiff_coordPartial_of_succ c (m := 0) (by simpa using hcd2 a)
        have hφ_lp : MemLp φ 2 (gaussianPi E) := memLp_two_twoSpinCorr E hρ_meas _ i j
        have hd1_lp : ∀ a, MemLp (coordPartial a φ) 2 (gaussianPi E) := fun a ↦
          MemLp.of_bound (hcd1 a).continuous.aestronglyMeasurable
            (2 * (b * M)) (ae_of_all _ fun J ↦ by
              rw [Real.norm_eq_abs]
              exact abs_coordPartial_gibbsExpect_le E (fun p ↦ (hρ_cd p).of_le (by norm_num))
                (fun p x ↦ (hρ_bd p x).1) hb hf_bd a J)
        have hd2_lp : ∀ a, MemLp (coordPartial a (coordPartial a φ)) 2 (gaussianPi E) := fun a ↦
          MemLp.of_bound (hcd2 a).continuous.aestronglyMeasurable
            (2 * (b * M) + 6 * (b * M) ^ 2) (ae_of_all _ fun J ↦ by
              rw [Real.norm_eq_abs]
              exact abs_coordPartial2_gibbsExpect_le E (fun p ↦ (hρ_cd p).of_le (by norm_num))
                (fun p x ↦ (hρ_bd p x).1) (fun p x ↦ (hρ_bd p x).2.1) hb hf_bd a a J)
        have hd3_lp : ∀ a c,
            MemLp (coordPartial c (coordPartial a (coordPartial a φ))) 2 (gaussianPi E) :=
          fun a c ↦ MemLp.of_bound (hcd3 a c).continuous.aestronglyMeasurable
            (gibbsThirdDerivBound (b * M)) (ae_of_all _ fun J ↦ by
              rw [Real.norm_eq_abs]
              exact abs_coordPartial3_gibbsExpect_le E hρ_cd (fun p x ↦ (hρ_bd p x).1)
                (fun p x ↦ (hρ_bd p x).2.1) (fun p x ↦ (hρ_bd p x).2.2) hb hf_bd a c J)
        have hnorm : ∫ x, φ x ^ 2 ∂gaussianPi E ≤ 1 := by
          calc ∫ x, φ x ^ 2 ∂gaussianPi E
              ≤ ∫ _ : E → ℝ, (1 : ℝ) ∂gaussianPi E :=
                integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_const 1)
                  (ae_of_all _ fun J ↦ by
                    dsimp only
                    have h1 := abs_twoSpinCorr_le_one (ENNReal.ofReal b)
                      (mixedSpinHamiltonian E ρ J) i j
                    rw [← sq_abs]; nlinarith [abs_nonneg (φ J)])
            _ = 1 := by simp
        have hcomp := discSemigroupSum_le_contSemigroupSum hφ_cd hφ_lp hd1_lp hd2_lp hd3_lp hnorm
          hγ0 hγ2 hm0 h2γm hs0
        have hφ' : MemLp φ 2 (Measure.pi fun _ : E ↦ (gaussianReal 0 1 : Measure ℝ)) := by
          rwa [← gaussianPi_def]
        have hdisc_lb : Real.exp (-1) * ∫ J : E → ℝ, φ J ^ 2 ∂gaussianPi E ≤
            discSemigroupSum φ s := by
          rw [gaussianPi_def, ← tsum_hermiteCoeff_sq_eq_integral_sq hφ', ← tsum_mul_left,
            discSemigroupSum_def]
          have hsumm : Summable (fun n : E → ℕ ↦
              Real.exp (-((Finset.univ.filter (fun e ↦ 0 < n e)).card : ℝ) * s) *
                hermiteCoeff φ n ^ 2) := by
            refine (summable_hermiteCoeff_sq hφ').of_nonneg_of_le
              (fun n ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (fun n ↦ ?_)
            have hexp : Real.exp (-((Finset.univ.filter (fun e ↦ 0 < n e)).card : ℝ) * s) ≤ 1 := by
              rw [Real.exp_le_one_iff]
              have : 0 ≤ ((Finset.univ.filter (fun e ↦ 0 < n e)).card : ℝ) * s :=
                mul_nonneg (Nat.cast_nonneg _) hs0
              linarith
            exact (mul_le_mul_of_nonneg_right hexp (sq_nonneg _)).trans_eq (one_mul _)
          refine ((summable_hermiteCoeff_sq hφ').mul_left _).tsum_le_tsum (fun n ↦ ?_) hsumm
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
          have hcard : ((Finset.univ.filter (fun e ↦ 0 < n e)).card : ℝ) ≤ (E.card : ℝ) := by
            exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset E) _).trans_eq
              (Fintype.card_coe E)
          have hprod : ((Finset.univ.filter (fun e ↦ 0 < n e)).card : ℝ) * s ≤ 1 :=
            (mul_le_mul_of_nonneg_right hcard hs0).trans_eq (mul_inv_cancel₀ hEpos.ne')
          linarith
        have hcont_eq : contSemigroupSum φ (γ * s) =
            ∫ p : (E → ℝ) × (E → ℝ), φ p.1 * φ (contPerturb t p.1 p.2)
              ∂((gaussianPi E).prod (gaussianPi E)) := by
          rw [hγs, contSemigroupSum_def, ← integral_mul_contPerturb_eq_tsum ht_pos.le hφ',
            ← gaussianPi_def]
          rfl
        have hd3_sum_le :
            ∑ a : E, ∑ c : E, ∫ J, coordPartial c (coordPartial a (coordPartial a φ)) J ^ 2
                ∂gaussianPi E ≤
              (E.card : ℝ) ^ 2 * gibbsThirdDerivBound (b * M) ^ 2 := by
          calc ∑ a : E, ∑ c : E,
                ∫ J, coordPartial c (coordPartial a (coordPartial a φ)) J ^ 2 ∂gaussianPi E
              ≤ ∑ _a : E, ∑ _c : E, gibbsThirdDerivBound (b * M) ^ 2 := by
                refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun c _ ↦ ?_
                calc ∫ J, coordPartial c (coordPartial a (coordPartial a φ)) J ^ 2 ∂gaussianPi E
                    ≤ ∫ _ : E → ℝ, gibbsThirdDerivBound (b * M) ^ 2 ∂gaussianPi E :=
                      integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
                        (integrable_const _) (ae_of_all _ fun J ↦ by
                          dsimp only
                          conv_lhs => rw [← sq_abs]
                          rw [hφ_eq]
                          exact pow_le_pow_left₀ (abs_nonneg _)
                            (abs_coordPartial3_gibbsExpect_le E hρ_cd (fun p x ↦ (hρ_bd p x).1)
                              (fun p x ↦ (hρ_bd p x).2.1) (fun p x ↦ (hρ_bd p x).2.2) hb hf_bd
                              a c J) 2)
                  _ = gibbsThirdDerivBound (b * M) ^ 2 := by simp
            _ = (E.card : ℝ) ^ 2 * gibbsThirdDerivBound (b * M) ^ 2 := by
                simp [sq]; ring
        have hterm_err :
            (((γ * m)⁻¹ - 1) * (γ⁻¹ - 2))⁻¹ *
                ∑ a : E, ∑ c : E, ∫ J, coordPartial c (coordPartial a (coordPartial a φ)) J ^ 2
                  ∂gaussianPi E ≤
              4 * gibbsThirdDerivBound (b * M) ^ 2 * (E.card : ℝ) ^ (-ε) := by
          have h1 : (((γ * m)⁻¹ - 1) * (γ⁻¹ - 2))⁻¹ *
              ∑ a : E, ∑ c : E, ∫ J, coordPartial c (coordPartial a (coordPartial a φ)) J ^ 2
                ∂gaussianPi E ≤
              (4 * γ ^ 2 * m) * ((E.card : ℝ) ^ 2 * gibbsThirdDerivBound (b * M) ^ 2) :=
            mul_le_mul hcoef_le hd3_sum_le
              (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
          have h2 : (4 * γ ^ 2 * m) * ((E.card : ℝ) ^ 2 * gibbsThirdDerivBound (b * M) ^ 2) =
              gibbsThirdDerivBound (b * M) ^ 2 * (4 * γ ^ 2 * m * (E.card : ℝ) ^ 2) := by ring
          have h3 : gibbsThirdDerivBound (b * M) ^ 2 * (4 * γ ^ 2 * m * (E.card : ℝ) ^ 2) ≤
              gibbsThirdDerivBound (b * M) ^ 2 * (4 * (E.card : ℝ) ^ (-ε)) :=
            mul_le_mul_of_nonneg_left h4γ2m_le (sq_nonneg _)
          linarith [show gibbsThirdDerivBound (b * M) ^ 2 * (4 * (E.card : ℝ) ^ (-ε)) =
              4 * gibbsThirdDerivBound (b * M) ^ 2 * (E.card : ℝ) ^ (-ε) by ring]
        rw [hcont_eq, show -s * m = -(E.card : ℝ) ^ ε by linarith [hsm]] at hcomp
        linarith
      rw [unperturbedOverlapSq_eq_sum_twoSpinCorr E hρ_meas,
        contPerturbedOverlapSq_eq_sum_twoSpinCorr E hρ_meas]
      set err : ℝ := 4 * gibbsThirdDerivBound (b * M) ^ 2 * (E.card : ℝ) ^ (-ε) +
        Real.exp (-(E.card : ℝ) ^ ε)
      have havg : ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
          (Real.exp (-1) * ∫ J : E → ℝ, twoSpinCorr (ENNReal.ofReal b)
              (mixedSpinHamiltonian E ρ J) i j ^ 2 ∂gaussianPi E - err) ≤
          ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
            ∫ p : (E → ℝ) × (E → ℝ),
              twoSpinCorr (ENNReal.ofReal b) (mixedSpinHamiltonian E ρ p.1) i j *
                twoSpinCorr (ENNReal.ofReal b)
                  (mixedSpinHamiltonian E ρ (contPerturb t p.1 p.2)) i j
              ∂((gaussianPi E).prod (gaussianPi E)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          hcoord_ij i j) (by positivity)
      have hlhs_eq : ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
          (Real.exp (-1) * ∫ J : E → ℝ, twoSpinCorr (ENNReal.ofReal b)
              (mixedSpinHamiltonian E ρ J) i j ^ 2 ∂gaussianPi E - err) =
          Real.exp (-1) * (((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
            ∫ J : E → ℝ, twoSpinCorr (ENNReal.ofReal b)
              (mixedSpinHamiltonian E ρ J) i j ^ 2 ∂gaussianPi E) - err := by
        simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
        field_simp [hNpos.ne']
      linarith

/-- **Repaired Proposition A.2 (multiplicative lower bound under dominant unperturbed overlap)**:
whenever `0 < η ≤ E⟨R²⟩` and the additive error in
`contPerturbedOverlapSq_lower_bound_repaired_additive` is at most `(2 e)⁻¹ η`, we recover
`(2 e)⁻¹ E⟨R²⟩ ≤ E⟨R(σ, τ)²⟩_t`. -/
theorem contPerturbedOverlapSq_lower_bound_repaired_mult {N : ℕ}
    (E : Finset (Finset (Fin N))) {ρ : ℕ → ℝ → ℝ} (hρ_cd : ∀ p, ContDiff ℝ 3 (ρ p))
    {M : ℝ} (hρ_bd : ∀ p x, |deriv (ρ p) x| ≤ M ∧ |iteratedDeriv 2 (ρ p) x| ≤ M ∧
      |iteratedDeriv 3 (ρ p) x| ≤ M)
    (hE5 : 5 ≤ E.card) {b : ℝ} (hb : 0 ≤ b) {ε t η : ℝ} (hε : 0 < ε) (ht0 : 0 ≤ t)
    (htE : t ≤ (E.card : ℝ) ^ (-5 / 2 - ε))
    (hη_le : η ≤ unperturbedOverlapSq E ρ (ENNReal.ofReal b))
    (herr_le : 4 * gibbsThirdDerivBound (b * M) ^ 2 * (E.card : ℝ) ^ (-ε) +
        Real.exp (-(E.card : ℝ) ^ ε) ≤ (2 * Real.exp 1)⁻¹ * η) :
    (2 * Real.exp 1)⁻¹ * unperturbedOverlapSq E ρ (ENNReal.ofReal b) ≤
      contPerturbedOverlapSq E ρ (ENNReal.ofReal b) t := by
  have hadd := contPerturbedOverlapSq_lower_bound_repaired_additive E hρ_cd hρ_bd hE5 hb hε ht0 htE
  have herr : 4 * gibbsThirdDerivBound (b * M) ^ 2 * (E.card : ℝ) ^ (-ε) +
      Real.exp (-(E.card : ℝ) ^ ε) ≤
      (2 * Real.exp 1)⁻¹ * unperturbedOverlapSq E ρ (ENNReal.ofReal b) :=
    herr_le.trans (mul_le_mul_of_nonneg_left hη_le (by positivity))
  have hexp_inv : (2 * Real.exp 1)⁻¹ + (2 * Real.exp 1)⁻¹ = Real.exp (-1) := by
    rw [Real.exp_neg]; ring
  have hhalf : Real.exp (-1) * unperturbedOverlapSq E ρ (ENNReal.ofReal b) -
      (2 * Real.exp 1)⁻¹ * unperturbedOverlapSq E ρ (ENNReal.ofReal b) =
      (2 * Real.exp 1)⁻¹ * unperturbedOverlapSq E ρ (ENNReal.ofReal b) := by
    linear_combination -unperturbedOverlapSq E ρ (ENNReal.ofReal b) * hexp_inv
  linarith

/-- **Threshold form of Repaired Proposition A.2**: for fixed `b ≥ 0`, `M ≥ 0`, `ε > 0`, and
overlap floor `η > 0`, there exists an explicit edge threshold `E₀ ≥ 5` beyond which every
hypergraph with `E₀ ≤ |E|` and `η ≤ E⟨R²⟩` satisfies `(2 e)⁻¹ E⟨R²⟩ ≤ E⟨R(σ, τ)²⟩_t`
for all `0 ≤ t ≤ |E|^{-5/2 - ε}`. -/
theorem exists_threshold_contPerturbedOverlapSq_lower_bound_repaired_mult
    {b M ε η : ℝ} (hb : 0 ≤ b) (hε : 0 < ε) (hη : 0 < η) :
    ∃ E₀ : ℕ, 5 ≤ E₀ ∧ ∀ {N : ℕ} (E : Finset (Finset (Fin N))) {ρ : ℕ → ℝ → ℝ},
      (∀ p, ContDiff ℝ 3 (ρ p)) →
      (∀ p x, |deriv (ρ p) x| ≤ M ∧ |iteratedDeriv 2 (ρ p) x| ≤ M ∧
        |iteratedDeriv 3 (ρ p) x| ≤ M) →
      E₀ ≤ E.card → η ≤ unperturbedOverlapSq E ρ (ENNReal.ofReal b) →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ (E.card : ℝ) ^ (-5 / 2 - ε) →
        (2 * Real.exp 1)⁻¹ * unperturbedOverlapSq E ρ (ENNReal.ofReal b) ≤
          contPerturbedOverlapSq E ρ (ENNReal.ofReal b) t := by
  have htend1 : Tendsto (fun n : ℕ ↦ 4 * gibbsThirdDerivBound (b * M) ^ 2 * (n : ℝ) ^ (-ε))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop)
  have htend2 : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) ^ ε))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr
      ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop))
  have htend : Tendsto (fun n : ℕ ↦
      4 * gibbsThirdDerivBound (b * M) ^ 2 * (n : ℝ) ^ (-ε) + Real.exp (-((n : ℝ) ^ ε)))
      atTop (𝓝 0) := by simpa using htend1.add htend2
  have hpos : 0 < (2 * Real.exp 1)⁻¹ * η := by positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htend.eventually (Iic_mem_nhds hpos))
  refine ⟨max 5 N₀, le_max_left _ _, fun E ρ hρ_cd hρ_bd hE hη_le t ht0 htE ↦ ?_⟩
  have hE5 : 5 ≤ E.card := (le_max_left 5 N₀).trans hE
  have hEN₀ : N₀ ≤ E.card := (le_max_right 5 N₀).trans hE
  exact contPerturbedOverlapSq_lower_bound_repaired_mult E hρ_cd hρ_bd hE5 hb hε ht0 htE hη_le
    (hN₀ E.card hEN₀)

end PropA2ErrataAndRepaired

end Papers.arxiv_2404_09409
