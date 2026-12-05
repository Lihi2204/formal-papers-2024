module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Jiang, Xiao Li, Andre Milzarek, Junwen
   Qiu, "A Generalized Version of Chung's Lemma and its Applications", arXiv:2406.05637,
   https://arxiv.org/abs/2406.05637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.StepSize
public import Papers.arxiv_2406_05637.ConstStep
public import Papers.arxiv_2406_05637.GeneralizedChung
public import Papers.arxiv_2406_05637.PLRelaxation

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Polynomial Step-Size Recursion Analysis under the $(\theta, \mu)$-PL Condition

This module formalizes all four regimes of the polynomial $(\theta, \mu)$-PL recursion lemma over
canonical `ProbabilityTheory.polyStepSize α γ p k = α / (k + γ) ^ p` (from
`PaperLib.Probability.StochasticApproximation.StepSize`), and a sharp counterexample
demonstrating that the threshold `γ₀` in the `θ ∈ (1/2, 1], p = 1` regime must depend on all
$(\alpha, \theta, l_1, l_2, l_3, \tau)$ rather than only $(\alpha, \theta, l_2)$, in Lean 4 under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_05637.polyRateU₁`, `Papers.arxiv_2406_05637.polyRateU₂`,
  `Papers.arxiv_2406_05637.polyRateU₃`:
  regime-dependent convergence exponents $\mathcal{u}_1$, $\mathcal{u}_2$, $\mathcal{u}_3$.
* `Papers.arxiv_2406_05637.pl_poly_recursion_subcritical`:
  part (a) for $p \in (0, \varrho)$.
* `Papers.arxiv_2406_05637.pl_poly_recursion_critical`:
  part (b) for $p = \varrho$.
* `Papers.arxiv_2406_05637.pl_poly_recursion_supercritical`:
  part (c) for $\theta \in (1/2, 1]$ and $p \in (\varrho, 1)$.
* `Papers.arxiv_2406_05637.pl_poly_recursion_harmonic`:
  repaired part (d) for $\theta \in (1/2, 1]$ and $p = 1$ with an explicit threshold $\gamma_0$
  depending on $(\alpha, \theta, l_1, l_2, l_3, \tau)$.
* `Papers.arxiv_2406_05637.lem_poly_d_gamma0_counterexample`:
  concrete counterexample showing no $\gamma_0(\alpha, \theta, l_2)$ independent of
  $(l_1, l_3, \tau)$ can satisfy the `p = 1` bound across all sequences
  $y : \mathbb{N} \to \mathbb{R}$.

## Source correspondence

From `main.tex`:

* Section 3.5.2 and Appendix D: canonical `ProbabilityTheory.polyStepSize`,
  `polyRateU₁`, `polyRateU₂`, `polyRateU₃`, `pl_poly_recursion_subcritical`,
  `pl_poly_recursion_critical`, `pl_poly_recursion_supercritical`, `pl_poly_recursion_harmonic`.

## Formalization Notes

* `\label{lem:poly}` part (d) (`arXiv:2406.05637`, `main.tex` lines 1774–1776 and 3006–3008): the
  compiled statement asserts `γ₀` depends only on `(α, θ, l₂)`, omitting dependence on
  `(l₁, l₃, τ)`. Counterexample: `lem_poly_d_gamma0_counterexample`; repaired statement:
  `pl_poly_recursion_harmonic`.
-/

@[expose] public section

noncomputable section

open Filter Finset Set Topology

namespace Papers.arxiv_2406_05637

/-! ### Polynomial Rate Exponents and Step-Size Bounds -/

/-- Subcritical polynomial decay exponent `u₁(θ, τ, p) = p * (τ - 1) / (2 * θ)`. -/
def polyRateU₁ (θ τ p : ℝ) : ℝ :=
  p * (τ - 1) / (2 * θ)

/-- Definitional formula for `polyRateU₁`. -/
@[simp, grind =]
theorem polyRateU₁_def (θ τ p : ℝ) :
    polyRateU₁ θ τ p = p * (τ - 1) / (2 * θ) := by
  rfl

/-- Critical polynomial decay exponent `u₂(θ, τ) = (τ - 1) / ((2 * θ - 1) * τ + 1) = plOmega θ τ`.
-/
def polyRateU₂ (θ τ : ℝ) : ℝ :=
  (τ - 1) / ((2 * θ - 1) * τ + 1)

/-- Definitional formula for `polyRateU₂`. -/
@[simp, grind =]
theorem polyRateU₂_def (θ τ : ℝ) :
    polyRateU₂ θ τ = (τ - 1) / ((2 * θ - 1) * τ + 1) := by
  rfl

/-- Equivalence `polyRateU₂ θ τ = plOmega θ τ`. -/
theorem polyRateU₂_eq_plOmega (θ τ : ℝ) : polyRateU₂ θ τ = plOmega θ τ := rfl

/-- Supercritical polynomial decay exponent `u₃(θ, p) = (1 - p) / (2 * θ - 1)`. -/
def polyRateU₃ (θ p : ℝ) : ℝ :=
  (1 - p) / (2 * θ - 1)

/-- Definitional formula for `polyRateU₃`. -/
@[simp, grind =]
theorem polyRateU₃_def (θ p : ℝ) :
    polyRateU₃ θ p = (1 - p) / (2 * θ - 1) := by
  rfl

/-- Positivity and decreasing upper bound `ProbabilityTheory.polyStepSize α γ p k ≤ α / γ ^ p` for
`0 < α, γ`, `0 ≤ p`. -/
theorem polyStepSize_pos_and_le {α γ p : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hp : 0 ≤ p) (k : ℕ) :
    0 < ProbabilityTheory.polyStepSize α γ p k ∧
      ProbabilityTheory.polyStepSize α γ p k ≤ α / γ ^ p := by
  rw [ProbabilityTheory.polyStepSize_apply]
  have hkγ_pos : 0 < (k : ℝ) + γ := by positivity
  refine ⟨div_pos hα (Real.rpow_pos_of_pos hkγ_pos _), ?_⟩
  exact div_le_div_of_nonneg_left hα.le (Real.rpow_pos_of_pos hγ _)
    (Real.rpow_le_rpow hγ.le (by linarith [Nat.cast_nonneg (α := ℝ) k]) hp)

/-- Nonlinear-to-linear step with arbitrary positive auxiliary level `u > 0`:
for any `y ≥ 0`, `α_k > 0`, `l₂ > 0`, `θ ∈ (1 / 2, 1]`,
`y_{k+1} ≤ (1 + l₁ * α_k ^ τ - 2 * θ * l₂ * α_k * u ^ (2 * θ - 1)) * y_k`
`+ ((2 * θ - 1) * l₂ * α_k * u ^ (2 * θ) + l₃ * α_k ^ τ)`. -/
private lemma pl_nonlinear_to_u_step {y₀ y₁ θ τ l₁ l₂ l₃ α u : ℝ}
    (hθ_gt : 1 / 2 < θ) (hl₂ : 0 < l₂) (hα : 0 < α) (hu : 0 < u) (hy₀ : 0 ≤ y₀)
    (hrec : y₁ ≤ (1 + l₁ * α ^ τ) * y₀ - l₂ * α * y₀ ^ (2 * θ) + l₃ * α ^ τ) :
    y₁ ≤ (1 + l₁ * α ^ τ - 2 * θ * l₂ * α * u ^ (2 * θ - 1)) * y₀ +
      ((2 * θ - 1) * l₂ * α * u ^ (2 * θ) + l₃ * α ^ τ) := by
  have hlin := rpow_two_mul_theta_ge_linear hθ_gt hy₀ hu.le
  have hu_mul : u ^ (2 * θ - 1) * u = u ^ (2 * θ) := by
    rw [← Real.rpow_add_one hu.ne']; congr 1; ring
  have htan : (2 * θ) * u ^ (2 * θ - 1) * y₀ - (2 * θ - 1) * u ^ (2 * θ) ≤ y₀ ^ (2 * θ) := by
    calc (2 * θ) * u ^ (2 * θ - 1) * y₀ - (2 * θ - 1) * u ^ (2 * θ)
        = u ^ (2 * θ) + 2 * θ * u ^ (2 * θ - 1) * y₀ - 2 * θ * (u ^ (2 * θ - 1) * u) := by
          rw [hu_mul]; ring
      _ = u ^ (2 * θ) + 2 * θ * u ^ (2 * θ - 1) * (y₀ - u) := by ring
      _ ≤ y₀ ^ (2 * θ) := hlin
  have hmul := mul_le_mul_of_nonneg_left htan (mul_nonneg hl₂.le hα.le)
  linarith

/-- Helper bridge from `(θ, l₁, l₂, l₃, δ)` relaxation bound to the polynomial Step-Size condition
`α / γ ^ p ≤ min ((θ * 𝔭(θ) * l₂ * δ ^ (2 * θ - 1) / l₁) ^ (2 * θ / (τ - 1))) (ξ ^ (-ϱ))`. -/
private lemma satisfiesPLRelaxationBound_of_poly_bound {θ τ δ l₁ l₂ l₃ αbar : ℝ}
    (hθ : θ ∈ Set.Icc (1 / 2 : ℝ) 1) (hτ : 1 < τ) (hδ : 0 < δ) (hl₁ : 0 ≤ l₁)
    (hl₂ : 0 < l₂) (hl₃ : 0 ≤ l₃) (hαbar_pos : 0 < αbar)
    (hmin : αbar ≤
      (if 0 < l₁ then
        min ((θ * plAuxFactor θ * l₂ * δ ^ (2 * θ - 1) / l₁) ^ (2 * θ / (τ - 1)))
          ((plXi θ δ l₂ l₃) ^ (-plVarro θ τ))
      else (plXi θ δ l₂ l₃) ^ (-plVarro θ τ))) :
    SatisfiesPLRelaxationBound θ τ δ l₁ l₂ l₃ αbar := by
  have hp_all := pl_params_pos hθ hτ hδ hl₂ hl₃
  have hϱ_pos : 0 < plVarro θ τ := hp_all.1
  have hξ_pos : 0 < plXi θ δ l₂ l₃ := hp_all.2.2.2
  have hθ_ne : θ ≠ 0 := by linarith [hθ.1]
  have hτ1_pos : 0 < τ - 1 := sub_pos.mpr hτ
  constructor
  · rcases eq_or_lt_of_le hl₁ with rfl | hl₁_pos
    · rw [zero_mul]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith [hθ.1]) (plAuxFactor_pos θ).le)
        hl₂.le) (Real.rpow_nonneg hδ.le _)
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hl₁_pos).elim] at hmin
      have h1 : αbar ≤
          (θ * plAuxFactor θ * l₂ * δ ^ (2 * θ - 1) / l₁) ^ (2 * θ / (τ - 1)) :=
        hmin.trans (min_le_left _ _)
      have hbase_nn : 0 ≤ θ * plAuxFactor θ * l₂ * δ ^ (2 * θ - 1) / l₁ := by
        have : 0 ≤ θ := by linarith [hθ.1]
        have := (plAuxFactor_pos θ).le
        have := Real.rpow_nonneg hδ.le (2 * θ - 1)
        positivity
      have h2θ_pos : 0 < 2 * θ := by linarith [hθ.1]
      have hpow := Real.rpow_le_rpow hαbar_pos.le h1 (div_nonneg hτ1_pos.le h2θ_pos.le)
      rw [← Real.rpow_mul hbase_nn,
        show (2 * θ / (τ - 1)) * ((τ - 1) / (2 * θ)) = 1 by
          field_simp [hθ_ne, hτ1_pos.ne'],
        Real.rpow_one] at hpow
      have hm := mul_le_mul_of_nonneg_left hpow hl₁_pos.le
      rwa [mul_div_cancel₀ _ hl₁_pos.ne'] at hm
  · have h2 : αbar ≤ (plXi θ δ l₂ l₃) ^ (-plVarro θ τ) := by
      split_ifs at hmin
      · exact hmin.trans (min_le_right _ _)
      · exact hmin
    have hpow := Real.rpow_le_rpow hαbar_pos.le h2 (show 0 ≤ 1 / plVarro θ τ by positivity)
    rw [← Real.rpow_mul hξ_pos.le,
      show (-plVarro θ τ) * (1 / plVarro θ τ) = -1 by field_simp [hϱ_pos.ne'],
      Real.rpow_neg_one] at hpow
    have hm := mul_le_mul_of_nonneg_left hpow hξ_pos.le
    rwa [mul_inv_cancel₀ hξ_pos.ne'] at hm

/-! ### Polynomial `(θ, μ)`-PL Recursion Lemma (Parts (a)–(d)) -/

/-- Part (a) of the polynomial `(θ, μ)`-PL recursion lemma (subcritical exponent `0 < p < ϱ`):
under the relaxation condition on `α / γ ^ p` and
`γ ≥ (2 * u₁ / (ξ * α ^ (1 / ϱ))) ^ (1 / (1 - p / ϱ))`,
`y (k + 1) ≤ 4 * ζ * α ^ ((τ - 1) / (2 * θ)) * (k + 1 + γ) ^ (-u₁)`
`  + y 0 * exp (-ξ * α ^ (1 / ϱ) * (k + 1) / (k + 1 + γ) ^ (p / ϱ))`. -/
theorem pl_poly_recursion_subcritical {y : ℕ → ℝ} {θ τ δ l₁ l₂ l₃ α γ p : ℝ} (k : ℕ)
    (hθ : θ ∈ Set.Icc (1 / 2 : ℝ) 1) (hτ : 1 < τ) (hδ : 0 < δ)
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 < l₂) (hl₃ : 0 ≤ l₃)
    (hα : 0 < α) (hγ : 0 < γ) (hp0 : 0 < p) (hp_lt : p < plVarro θ τ)
    (hstep_cond : α / γ ^ p ≤
      (if 0 < l₁ then
        min ((θ * plAuxFactor θ * l₂ * δ ^ (2 * θ - 1) / l₁) ^ (2 * θ / (τ - 1)))
          ((plXi θ δ l₂ l₃) ^ (-plVarro θ τ))
      else (plXi θ δ l₂ l₃) ^ (-plVarro θ τ)))
    (hγ_cond : (2 * polyRateU₁ θ τ p / (plXi θ δ l₂ l₃ * α ^ (1 / plVarro θ τ))) ^
      (1 / (1 - p / plVarro θ τ)) ≤ γ)
    (hy_nn : ∀ i ≤ k, 0 ≤ y i)
    (hrec : ∀ i ≤ k,
      y (i + 1) ≤ (1 + l₁ * (ProbabilityTheory.polyStepSize α γ p i) ^ τ) * y i -
        l₂ * (ProbabilityTheory.polyStepSize α γ p i) * (y i) ^ (2 * θ) +
        l₃ * (ProbabilityTheory.polyStepSize α γ p i) ^ τ) :
    let ϱ := plVarro θ τ
    let u₁ := polyRateU₁ θ τ p
    let ζ := plZeta θ δ l₂ l₃
    let ξ := plXi θ δ l₂ l₃
    y (k + 1) ≤
      4 * ζ * α ^ ((τ - 1) / (2 * θ)) * ((k : ℝ) + 1 + γ) ^ (-u₁) +
        y 0 * Real.exp (-(ξ * α ^ (1 / ϱ) * ((k : ℝ) + 1) / ((k : ℝ) + 1 + γ) ^ (p / ϱ))) := by
  intro ϱ u₁ ζ ξ
  have hp_all := pl_params_pos hθ hτ hδ hl₂ hl₃
  have hϱ_pos : 0 < ϱ := hp_all.1
  have hζ_nn : 0 ≤ ζ := hp_all.2.2.1
  have hξ_pos : 0 < ξ := hp_all.2.2.2
  have h2θ_pos : 0 < 2 * θ := by linarith [hθ.1]
  have hθ_ne : θ ≠ 0 := by linarith [hθ.1]
  have hτ1_pos : 0 < τ - 1 := sub_pos.mpr hτ
  have hu₁_pos : 0 < u₁ := by dsimp [u₁]; rw [polyRateU₁_def]; positivity
  have hαbar_pos : 0 < α / γ ^ p := div_pos hα (Real.rpow_pos_of_pos hγ _)
  have hBar := satisfiesPLRelaxationBound_of_poly_bound hθ hτ hδ hl₁ hl₂ hl₃ hαbar_pos hstep_cond
  have hν_pos : 0 < p / ϱ := div_pos hp0 hϱ_pos
  have hν_lt1 : p / ϱ < 1 := (div_lt_one hϱ_pos).mpr hp_lt
  have h1ν_pos : 0 < 1 - p / ϱ := sub_pos.mpr hν_lt1
  have hlin_rec : ∀ i ≤ k,
      y (i + 1) ≤ (1 - ξ * α ^ (1 / ϱ) / ((i : ℝ) + γ) ^ (p / ϱ)) * y i +
        (2 * ζ * ξ * α ^ τ) / ((i : ℝ) + γ) ^ (p / ϱ + u₁) := by
    intro i hi
    have hbds := polyStepSize_pos_and_le hα hγ hp0.le i
    have hl := pl_nonlinear_to_linear_step hθ hτ hδ hl₁ hl₂ hl₃ hBar
      hbds.1 hbds.2 (hy_nn i hi) (hrec i hi)
    have hiγ_pos : 0 < (i : ℝ) + γ := by positivity
    have hpow1 : (ProbabilityTheory.polyStepSize α γ p i) ^ (1 / ϱ) =
        α ^ (1 / ϱ) / ((i : ℝ) + γ) ^ (p / ϱ) := by
      rw [ProbabilityTheory.polyStepSize_apply, div_eq_mul_inv,
        Real.mul_rpow hα.le (inv_nonneg.mpr (by positivity)),
        Real.inv_rpow (by positivity), ← Real.rpow_mul hiγ_pos.le,
        ← div_eq_mul_inv, show p * (1 / ϱ) = p / ϱ by ring]
    have hpowτ : (ProbabilityTheory.polyStepSize α γ p i) ^ τ =
        α ^ τ / ((i : ℝ) + γ) ^ (p / ϱ + u₁) := by
      have hexp : p * τ = p / ϱ + u₁ := by
        dsimp [u₁, ϱ]
        rw [polyRateU₁_def, plVarro_def]
        have hden : (2 * θ - 1) * τ + 1 ≠ 0 := by nlinarith [hθ.1, hτ]
        field_simp [hθ_ne, hden]; ring
      rw [ProbabilityTheory.polyStepSize_apply, div_eq_mul_inv,
        Real.mul_rpow hα.le (inv_nonneg.mpr (by positivity)),
        Real.inv_rpow (by positivity), ← Real.rpow_mul hiγ_pos.le, ← div_eq_mul_inv, hexp]
    rw [hpow1, hpowτ] at hl
    linarith [show (1 - plXi θ δ l₂ l₃ * (α ^ (1 / ϱ) / ((i : ℝ) + γ) ^ (p / ϱ))) * y i +
        2 * plZeta θ δ l₂ l₃ * plXi θ δ l₂ l₃ * (α ^ τ / ((i : ℝ) + γ) ^ (p / ϱ + u₁)) =
      (1 - ξ * α ^ (1 / ϱ) / ((i : ℝ) + γ) ^ (p / ϱ)) * y i +
        (2 * ζ * ξ * α ^ τ) / ((i : ℝ) + γ) ^ (p / ϱ + u₁) by ring]
  have hc_pos : 0 < ξ * α ^ (1 / ϱ) := by positivity
  have hγ1 : (ξ * α ^ (1 / ϱ)) ^ (1 / (p / ϱ)) ≤ γ := by
    have h2 : α / γ ^ p ≤ ξ ^ (-ϱ) := by
      split_ifs at hstep_cond
      · exact hstep_cond.trans (min_le_right _ _)
      · exact hstep_cond
    have h2' : ξ * α ^ (1 / ϱ) ≤ γ ^ (p / ϱ) := by
      have hp1 := Real.rpow_le_rpow hαbar_pos.le h2 (show 0 ≤ 1 / ϱ by positivity)
      rw [← Real.rpow_mul hξ_pos.le, show -ϱ * (1 / ϱ) = -1 by field_simp [hϱ_pos.ne'],
        Real.rpow_neg_one, div_eq_mul_inv, Real.mul_rpow hα.le (inv_nonneg.mpr (by positivity)),
        Real.inv_rpow (by positivity), ← Real.rpow_mul hγ.le] at hp1
      have hm := mul_le_mul_of_nonneg_left hp1 hξ_pos.le
      rw [mul_inv_cancel₀ hξ_pos.ne'] at hm
      have hpos_γ : 0 < γ ^ (p * (1 / ϱ)) := Real.rpow_pos_of_pos hγ _
      have hm2 := mul_le_mul_of_nonneg_right hm hpos_γ.le
      have hrew : ξ * (α ^ (1 / ϱ) * (γ ^ (p * (1 / ϱ)))⁻¹) * γ ^ (p * (1 / ϱ)) =
          ξ * α ^ (1 / ϱ) := by field_simp [hpos_γ.ne']
      rw [hrew, one_mul, show p * (1 / ϱ) = p / ϱ by ring] at hm2
      exact hm2
    have hp2 := Real.rpow_le_rpow (by positivity) h2' (show 0 ≤ 1 / (p / ϱ) by positivity)
    rwa [← Real.rpow_mul hγ.le, mul_one_div_cancel hν_pos.ne', Real.rpow_one] at hp2
  have hγ2 : ((1 + 1) * u₁ / (ξ * α ^ (1 / ϱ))) ^ (1 / (1 - p / ϱ)) ≤ γ := by
    dsimp only [u₁, ξ, ϱ]
    rw [show (1 + 1 : ℝ) = 2 by norm_num]
    exact hγ_cond
  rcases eq_or_lt_of_le hζ_nn with hζ_zero | hζ_pos
  · -- Noise-free edge case `ζ = 0` (`l₃ = 0`, `θ = 1 / 2`): direct product contraction
    have h0 : 2 * ζ * ξ * α ^ τ = 0 := by rw [← hζ_zero]; ring
    have hind : ∀ n ≤ k + 1,
        y n ≤ y 0 * ∏ i ∈ Finset.range n, (1 - ξ * α ^ (1 / ϱ) / ((i : ℝ) + γ) ^ (p / ϱ)) := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hm_le : m ≤ k := Nat.lt_succ_iff.mp hm
        have hs := hlin_rec m hm_le
        rw [h0, zero_div, add_zero] at hs
        have hpow_le : (ξ * α ^ (1 / ϱ)) ≤ ((m : ℝ) + γ) ^ (p / ϱ) := by
          have hp1 := Real.rpow_le_rpow (by positivity) hγ1 hν_pos.le
          rw [← Real.rpow_mul (by positivity),
            one_div_mul_cancel hν_pos.ne', Real.rpow_one] at hp1
          exact hp1.trans (Real.rpow_le_rpow hγ.le (by linarith [Nat.cast_nonneg (α := ℝ) m])
            hν_pos.le)
        have h1_nn : 0 ≤ 1 - ξ * α ^ (1 / ϱ) / ((m : ℝ) + γ) ^ (p / ϱ) := by
          have : ξ * α ^ (1 / ϱ) / ((m : ℝ) + γ) ^ (p / ϱ) ≤ 1 :=
            (div_le_one (Real.rpow_pos_of_pos (by positivity) _)).mpr hpow_le
          linarith
        calc y (m + 1) ≤ (1 - ξ * α ^ (1 / ϱ) / ((m : ℝ) + γ) ^ (p / ϱ)) * y m := hs
          _ ≤ (1 - ξ * α ^ (1 / ϱ) / ((m : ℝ) + γ) ^ (p / ϱ)) *
                (y 0 * ∏ i ∈ Finset.range m,
                  (1 - ξ * α ^ (1 / ϱ) / ((i : ℝ) + γ) ^ (p / ϱ))) :=
              mul_le_mul_of_nonneg_left (ih (le_trans hm_le (Nat.le_succ k))) h1_nn
          _ = y 0 * ∏ i ∈ Finset.range (m + 1),
                (1 - ξ * α ^ (1 / ϱ) / ((i : ℝ) + γ) ^ (p / ϱ)) := by
              rw [Finset.prod_range_succ]; ring
    have hprod_le : ∏ i ∈ Finset.range (k + 1), (1 - ξ * α ^ (1 / ϱ) / ((i : ℝ) + γ) ^ (p / ϱ)) ≤
        Real.exp (-(ξ * α ^ (1 / ϱ) * ((k : ℝ) + 1) / ((k : ℝ) + 1 + γ) ^ (p / ϱ))) := by
      have hp := tech_prod_one_add_le_exp_sum (Finset.range (k + 1))
        (x := fun i ↦ -(ξ * α ^ (1 / ϱ) / ((i : ℝ) + γ) ^ (p / ϱ))) (fun i _ ↦ by
          have hp1 := Real.rpow_le_rpow (Real.rpow_nonneg hc_pos.le _) hγ1 hν_pos.le
          rw [← Real.rpow_mul hc_pos.le,
            one_div_mul_cancel hν_pos.ne', Real.rpow_one] at hp1
          have h2 := hp1.trans (Real.rpow_le_rpow hγ.le
            (show γ ≤ (i : ℝ) + γ by linarith [Nat.cast_nonneg (α := ℝ) i]) hν_pos.le)
          have : ξ * α ^ (1 / ϱ) / ((i : ℝ) + γ) ^ (p / ϱ) ≤ 1 :=
            (div_le_one (Real.rpow_pos_of_pos (by positivity) _)).mpr h2
          linarith)
      have hpeq : ∏ i ∈ Finset.range (k + 1), (1 - ξ * α ^ (1 / ϱ) / ((i : ℝ) + γ) ^ (p / ϱ)) =
          ∏ i ∈ Finset.range (k + 1), (1 + -(ξ * α ^ (1 / ϱ) / ((i : ℝ) + γ) ^ (p / ϱ))) := by
        simp only [sub_eq_add_neg]
      rw [hpeq]
      refine hp.trans (Real.exp_le_exp.mpr ?_)
      have hsum_ge : (ξ * α ^ (1 / ϱ) * ((k : ℝ) + 1) / ((k : ℝ) + 1 + γ) ^ (p / ϱ)) ≤
          ∑ i ∈ Finset.range (k + 1), (ξ * α ^ (1 / ϱ) / ((i : ℝ) + γ) ^ (p / ϱ)) := by
        have hterm : ∀ i ∈ Finset.range (k + 1),
            ξ * α ^ (1 / ϱ) / ((k : ℝ) + 1 + γ) ^ (p / ϱ) ≤
              ξ * α ^ (1 / ϱ) / ((i : ℝ) + γ) ^ (p / ϱ) := fun i hi ↦ by
          have hik : i < k + 1 := Finset.mem_range.mp hi
          have hikR : (i : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp hik)
          refine div_le_div_of_nonneg_left hc_pos.le (Real.rpow_pos_of_pos (by positivity) _) ?_
          exact Real.rpow_le_rpow (by positivity) (by linarith) hν_pos.le
        have hsum := Finset.sum_le_sum hterm
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum
        linarith [show ((k : ℝ) + 1) * (ξ * α ^ (1 / ϱ) / ((k : ℝ) + 1 + γ) ^ (p / ϱ)) =
          ξ * α ^ (1 / ϱ) * ((k : ℝ) + 1) / ((k : ℝ) + 1 + γ) ^ (p / ϱ) by ring]
      rw [Finset.sum_neg_distrib]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hprod_le (hy_nn 0 (Nat.zero_le _))
    have hbound := (hind (k + 1) le_rfl).trans hmul
    have h0eq : 4 * ζ * α ^ ((τ - 1) / (2 * θ)) * ((k : ℝ) + 1 + γ) ^ (-u₁) = 0 := by
      rw [← hζ_zero]; ring
    linarith
  · have hd_pos : 0 < 2 * ζ * ξ * α ^ τ := by positivity
    have hchung := non_asymptotic_chung_complement hν_pos hν_lt1 hu₁_pos hc_pos hd_pos
      zero_lt_one hγ1 hγ2 hlin_rec
    dsimp only at hchung
    have hpref : (1 + 1) * (2 * ζ * ξ * α ^ τ) / (1 * (ξ * α ^ (1 / ϱ))) =
        4 * ζ * α ^ ((τ - 1) / (2 * θ)) := by
      have hexp : τ - 1 / ϱ = (τ - 1) / (2 * θ) := by
        dsimp [ϱ]; rw [plVarro_def]
        have hθ_ne : θ ≠ 0 := by linarith [hθ.1]
        have hden : (2 * θ - 1) * τ + 1 ≠ 0 := by nlinarith [hθ.1, hτ]
        field_simp [hθ_ne, hden]; ring
      rw [← hexp, Real.rpow_sub hα]
      field_simp [hξ_pos.ne', (Real.rpow_pos_of_pos hα _).ne']
      ring
    have hmax_le : max (y 0 - (ξ * α ^ (1 / ϱ) * γ ^ (1 - p / ϱ) /
          (ξ * α ^ (1 / ϱ) * γ ^ (1 - p / ϱ) - u₁)) *
          (2 * ζ * ξ * α ^ τ) / (ξ * α ^ (1 / ϱ) * γ ^ u₁)) 0 ≤ y 0 := by
      rw [max_le_iff]
      refine ⟨?_, hy_nn 0 (Nat.zero_le _)⟩
      have hqc_lt : u₁ < ξ * α ^ (1 / ϱ) * γ ^ (1 - p / ϱ) := by
        have h2u_le : (1 + 1) * u₁ / (ξ * α ^ (1 / ϱ)) ≤ γ ^ (1 - p / ϱ) := by
          have hp1 := Real.rpow_le_rpow (by positivity) hγ2 h1ν_pos.le
          rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel h1ν_pos.ne',
            Real.rpow_one] at hp1
        have h2u : (1 + 1) * u₁ ≤ ξ * α ^ (1 / ϱ) * γ ^ (1 - p / ϱ) := by
          have hm := (div_le_iff₀ hc_pos).mp h2u_le
          linarith [show γ ^ (1 - p / ϱ) * (ξ * α ^ (1 / ϱ)) =
            ξ * α ^ (1 / ϱ) * γ ^ (1 - p / ϱ) by ring]
        linarith
      have hnn1 : 0 ≤ (ξ * α ^ (1 / ϱ) * γ ^ (1 - p / ϱ) /
          (ξ * α ^ (1 / ϱ) * γ ^ (1 - p / ϱ) - u₁)) *
          (2 * ζ * ξ * α ^ τ) / (ξ * α ^ (1 / ϱ) * γ ^ u₁) :=
        div_nonneg (mul_nonneg (div_nonneg (by positivity) (by linarith)) hd_pos.le) (by positivity)
      linarith
    have hm := mul_le_mul_of_nonneg_right hmax_le
      (Real.exp_nonneg (-(ξ * α ^ (1 / ϱ) * ((k : ℝ) + 1) / ((k : ℝ) + 1 + γ) ^ (p / ϱ))))
    rw [hpref] at hchung
    linarith

/-- Part (b) of the polynomial `(θ, μ)`-PL recursion lemma (critical exponent `p = ϱ`):
under the relaxation condition on `α / γ ^ ϱ` and `α ≥ (2 * u₂ / ξ) ^ ϱ`,
`y (k + 1) ≤ 4 * ζ * α ^ ((τ - 1) / (2 * θ)) * (k + 1 + γ) ^ (-u₂)`
`  + y 0 * (γ⁻¹ * (k + 1 + γ)) ^ (-ξ * α ^ (1 / ϱ))`. -/
theorem pl_poly_recursion_critical {y : ℕ → ℝ} {θ τ δ l₁ l₂ l₃ α γ : ℝ} (k : ℕ)
    (hθ : θ ∈ Set.Icc (1 / 2 : ℝ) 1) (hτ : 1 < τ) (hδ : 0 < δ)
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 < l₂) (hl₃ : 0 ≤ l₃)
    (hα : 0 < α) (hγ : 0 < γ)
    (hstep_cond : α / γ ^ plVarro θ τ ≤
      (if 0 < l₁ then
        min ((θ * plAuxFactor θ * l₂ * δ ^ (2 * θ - 1) / l₁) ^ (2 * θ / (τ - 1)))
          ((plXi θ δ l₂ l₃) ^ (-plVarro θ τ))
      else (plXi θ δ l₂ l₃) ^ (-plVarro θ τ)))
    (hα_cond : (2 * polyRateU₂ θ τ / plXi θ δ l₂ l₃) ^ (plVarro θ τ) ≤ α)
    (hy_nn : ∀ i ≤ k, 0 ≤ y i)
    (hrec : ∀ i ≤ k,
      y (i + 1) ≤ (1 + l₁ * (ProbabilityTheory.polyStepSize α γ (plVarro θ τ) i) ^ τ) * y i -
        l₂ * (ProbabilityTheory.polyStepSize α γ (plVarro θ τ) i) * (y i) ^ (2 * θ) +
        l₃ * (ProbabilityTheory.polyStepSize α γ (plVarro θ τ) i) ^ τ) :
    let ϱ := plVarro θ τ
    let u₂ := polyRateU₂ θ τ
    let ζ := plZeta θ δ l₂ l₃
    let ξ := plXi θ δ l₂ l₃
    y (k + 1) ≤
      4 * ζ * α ^ ((τ - 1) / (2 * θ)) * ((k : ℝ) + 1 + γ) ^ (-u₂) +
        y 0 * (γ⁻¹ * ((k : ℝ) + 1 + γ)) ^ (-(ξ * α ^ (1 / ϱ))) := by
  intro ϱ u₂ ζ ξ
  have hp_all := pl_params_pos hθ hτ hδ hl₂ hl₃
  have hϱ_pos : 0 < ϱ := hp_all.1
  have hζ_nn : 0 ≤ ζ := hp_all.2.2.1
  have hξ_pos : 0 < ξ := hp_all.2.2.2
  have h2θ_pos : 0 < 2 * θ := by linarith [hθ.1]
  have hτ1_pos : 0 < τ - 1 := sub_pos.mpr hτ
  have hu₂_pos : 0 < u₂ := by
    dsimp [u₂]; rw [polyRateU₂_def]
    have hden : 0 < (2 * θ - 1) * τ + 1 := by nlinarith [hθ.1, hτ]
    exact div_pos hτ1_pos hden
  have hαbar_pos : 0 < α / γ ^ ϱ := div_pos hα (Real.rpow_pos_of_pos hγ _)
  have hBar := satisfiesPLRelaxationBound_of_poly_bound hθ hτ hδ hl₁ hl₂ hl₃ hαbar_pos hstep_cond
  have hlin_rec : ∀ i ≤ k,
      y (i + 1) ≤ (1 - ξ * α ^ (1 / ϱ) / ((i : ℝ) + γ)) * y i +
        (2 * ζ * ξ * α ^ τ) / ((i : ℝ) + γ) ^ (1 + u₂) := by
    intro i hi
    have hbds := polyStepSize_pos_and_le hα hγ hϱ_pos.le i
    have hl := pl_nonlinear_to_linear_step hθ hτ hδ hl₁ hl₂ hl₃ hBar
      hbds.1 hbds.2 (hy_nn i hi) (hrec i hi)
    have hiγ_pos : 0 < (i : ℝ) + γ := by positivity
    have hpow1 : (ProbabilityTheory.polyStepSize α γ ϱ i) ^ (1 / ϱ) =
        α ^ (1 / ϱ) / ((i : ℝ) + γ) := by
      rw [ProbabilityTheory.polyStepSize_apply, div_eq_mul_inv,
        Real.mul_rpow hα.le (inv_nonneg.mpr (by positivity)),
        Real.inv_rpow (by positivity), ← Real.rpow_mul hiγ_pos.le,
        mul_one_div_cancel hϱ_pos.ne', Real.rpow_one, ← div_eq_mul_inv]
    have hpowτ : (ProbabilityTheory.polyStepSize α γ ϱ i) ^ τ =
        α ^ τ / ((i : ℝ) + γ) ^ (1 + u₂) := by
      have hexp : ϱ * τ = 1 + u₂ := by
        dsimp [u₂, ϱ]
        rw [polyRateU₂_def, plVarro_def]
        have hden : (2 * θ - 1) * τ + 1 ≠ 0 := by nlinarith [hθ.1, hτ]
        field_simp [hden]; ring
      rw [ProbabilityTheory.polyStepSize_apply, div_eq_mul_inv,
        Real.mul_rpow hα.le (inv_nonneg.mpr (by positivity)),
        Real.inv_rpow (by positivity), ← Real.rpow_mul hiγ_pos.le, ← div_eq_mul_inv, hexp]
    rw [hpow1, hpowτ] at hl
    linarith [show (1 - plXi θ δ l₂ l₃ * (α ^ (1 / ϱ) / ((i : ℝ) + γ))) * y i +
        2 * plZeta θ δ l₂ l₃ * plXi θ δ l₂ l₃ * (α ^ τ / ((i : ℝ) + γ) ^ (1 + u₂)) =
        (1 - ξ * α ^ (1 / ϱ) / ((i : ℝ) + γ)) * y i +
        (2 * ζ * ξ * α ^ τ) / ((i : ℝ) + γ) ^ (1 + u₂) by ring]
  have hc_ge_2u : 2 * u₂ ≤ ξ * α ^ (1 / ϱ) := by
    have hp1 := Real.rpow_le_rpow (by positivity) hα_cond (show 0 ≤ 1 / ϱ by positivity)
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hϱ_pos.ne', Real.rpow_one] at hp1
    have hm := mul_le_mul_of_nonneg_left hp1 hξ_pos.le
    rwa [mul_div_cancel₀ _ hξ_pos.ne'] at hm
  have hc_le_γ : ξ * α ^ (1 / ϱ) ≤ γ := by
    have h2 : α / γ ^ ϱ ≤ ξ ^ (-ϱ) := by
      split_ifs at hstep_cond
      · exact hstep_cond.trans (min_le_right _ _)
      · exact hstep_cond
    have hp1 := Real.rpow_le_rpow hαbar_pos.le h2 (show 0 ≤ 1 / ϱ by positivity)
    rw [← Real.rpow_mul hξ_pos.le, show -ϱ * (1 / ϱ) = -1 by field_simp [hϱ_pos.ne'],
      Real.rpow_neg_one, div_eq_mul_inv, Real.mul_rpow hα.le (inv_nonneg.mpr (by positivity)),
      Real.inv_rpow (by positivity), ← Real.rpow_mul hγ.le,
      mul_one_div_cancel hϱ_pos.ne', Real.rpow_one] at hp1
    have hm := mul_le_mul_of_nonneg_left hp1 hξ_pos.le
    rw [mul_inv_cancel₀ hξ_pos.ne'] at hm
    have hm2 := mul_le_mul_of_nonneg_right hm hγ.le
    have hrew : ξ * (α ^ (1 / ϱ) * γ⁻¹) * γ = ξ * α ^ (1 / ϱ) := by
      field_simp [hγ.ne']
    linarith [hrew]
  have hk1γ_pos : 0 < (k : ℝ) + 1 + γ := by positivity
  have hpow_comb : γ ^ (ξ * α ^ (1 / ϱ)) * ((k : ℝ) + 1 + γ) ^ (-(ξ * α ^ (1 / ϱ))) =
      (γ⁻¹ * ((k : ℝ) + 1 + γ)) ^ (-(ξ * α ^ (1 / ϱ))) := by
    rw [Real.mul_rpow (inv_nonneg.mpr hγ.le) hk1γ_pos.le, Real.inv_rpow hγ.le,
      Real.rpow_neg hγ.le, inv_inv]
  rcases eq_or_lt_of_le hζ_nn with hζ_zero | hζ_pos
  · -- Noise-free edge case `ζ = 0` (`l₃ = 0`, `θ = 1 / 2`)
    have h0 : 2 * ζ * ξ * α ^ τ = 0 := by rw [← hζ_zero]; ring
    have hind : ∀ n ≤ k + 1,
        y n ≤ y 0 * ∏ i ∈ Finset.range n, (1 - ξ * α ^ (1 / ϱ) / ((i : ℝ) + γ)) := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hm_le : m ≤ k := Nat.lt_succ_iff.mp hm
        have hs := hlin_rec m hm_le
        rw [h0, zero_div, add_zero] at hs
        have h1_nn : 0 ≤ 1 - ξ * α ^ (1 / ϱ) / ((m : ℝ) + γ) := by
          have : ξ * α ^ (1 / ϱ) / ((m : ℝ) + γ) ≤ 1 :=
            (div_le_one (by positivity)).mpr
              (hc_le_γ.trans (by linarith [Nat.cast_nonneg (α := ℝ) m]))
          linarith
        calc y (m + 1) ≤ (1 - ξ * α ^ (1 / ϱ) / ((m : ℝ) + γ)) * y m := hs
          _ ≤ (1 - ξ * α ^ (1 / ϱ) / ((m : ℝ) + γ)) *
                (y 0 * ∏ i ∈ Finset.range m, (1 - ξ * α ^ (1 / ϱ) / ((i : ℝ) + γ))) :=
              mul_le_mul_of_nonneg_left (ih (le_trans hm_le (Nat.le_succ k))) h1_nn
          _ = y 0 * ∏ i ∈ Finset.range (m + 1), (1 - ξ * α ^ (1 / ϱ) / ((i : ℝ) + γ)) := by
              rw [Finset.prod_range_succ]; ring
    have hprod_le : ∏ i ∈ Finset.range (k + 1), (1 - ξ * α ^ (1 / ϱ) / ((i : ℝ) + γ)) ≤
        (γ⁻¹ * ((k : ℝ) + 1 + γ)) ^ (-(ξ * α ^ (1 / ϱ))) := by
      have hp := tech_prod_one_add_le_exp_sum (Finset.range (k + 1))
        (x := fun i ↦ -(ξ * α ^ (1 / ϱ) / ((i : ℝ) + γ))) (fun i _ ↦ by
          have : ξ * α ^ (1 / ϱ) / ((i : ℝ) + γ) ≤ 1 :=
            (div_le_one (by positivity)).mpr
              (hc_le_γ.trans (by linarith [Nat.cast_nonneg (α := ℝ) i]))
          linarith)
      have hpeq : ∏ i ∈ Finset.range (k + 1), (1 - ξ * α ^ (1 / ϱ) / ((i : ℝ) + γ)) =
          ∏ i ∈ Finset.range (k + 1), (1 + -(ξ * α ^ (1 / ϱ) / ((i : ℝ) + γ))) := by
        simp only [sub_eq_add_neg]
      rw [hpeq]
      let f : ℝ → ℝ := fun z ↦ (z + γ) ^ (-1 : ℝ)
      have hf_cont : ContinuousOn f (Set.Ici 0) :=
        ContinuousOn.rpow_const (continuousOn_id.add continuousOn_const) fun z hz ↦ Or.inl (by
          have : 0 ≤ z := hz; linarith)
      have hf_anti : AntitoneOn f (Set.Ici 0) := fun x hx y _ hxy ↦
        Real.rpow_le_rpow_of_nonpos (by have : 0 ≤ x := hx; linarith) (by linarith) (by norm_num)
      have hint_le := (integral_test_range hf_cont hf_anti le_rfl k).1
      have hftc : ∫ z in (0 : ℝ)..(k + 1 : ℝ), f z =
          Real.log ((k : ℝ) + 1 + γ) - Real.log γ := by
        have hdF : ∀ z ∈ Set.uIcc (0 : ℝ) (k + 1 : ℝ),
            HasDerivAt (fun w : ℝ ↦ Real.log (w + γ)) (f z) z := by
          intro z hz
          rw [Set.uIcc_of_le (by positivity)] at hz
          have hz0 : 0 ≤ z := hz.1
          simpa [f, Real.rpow_neg_one, one_div] using
            ((hasDerivAt_id z).add_const γ).log (by linarith : z + γ ≠ 0)
        have hintF : IntervalIntegrable f MeasureTheory.volume (0 : ℝ) (k + 1 : ℝ) :=
          (hf_cont.mono (by rw [Set.uIcc_of_le (by positivity)]; exact fun z hz ↦ hz.1)
            ).intervalIntegrable
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdF hintF]
        simp
      rw [hftc] at hint_le
      have hsum_eq : ∑ i ∈ Finset.range (k + 1), -(ξ * α ^ (1 / ϱ) / ((i : ℝ) + γ)) =
          -(ξ * α ^ (1 / ϱ)) * ∑ i ∈ Finset.range (k + 1), f i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [f]
        rw [Real.rpow_neg_one, div_eq_mul_inv]
        ring
      calc ∏ i ∈ Finset.range (k + 1), (1 + -(ξ * α ^ (1 / ϱ) / ((i : ℝ) + γ)))
          ≤ Real.exp (∑ i ∈ Finset.range (k + 1), -(ξ * α ^ (1 / ϱ) / ((i : ℝ) + γ))) := hp
        _ = Real.exp (-(ξ * α ^ (1 / ϱ)) * ∑ i ∈ Finset.range (k + 1), f i) := by rw [hsum_eq]
        _ ≤ Real.exp (-(ξ * α ^ (1 / ϱ)) * (Real.log ((k : ℝ) + 1 + γ) - Real.log γ)) :=
            Real.exp_le_exp.mpr (by nlinarith)
        _ = Real.exp (Real.log γ * (ξ * α ^ (1 / ϱ))) *
              Real.exp (Real.log ((k : ℝ) + 1 + γ) * (-(ξ * α ^ (1 / ϱ)))) := by
            rw [← Real.exp_add]; congr 1; ring
        _ = γ ^ (ξ * α ^ (1 / ϱ)) * ((k : ℝ) + 1 + γ) ^ (-(ξ * α ^ (1 / ϱ))) := by
            rw [← Real.rpow_def_of_pos hγ, ← Real.rpow_def_of_pos hk1γ_pos]
        _ = (γ⁻¹ * ((k : ℝ) + 1 + γ)) ^ (-(ξ * α ^ (1 / ϱ))) := hpow_comb
    have hmul := mul_le_mul_of_nonneg_left hprod_le (hy_nn 0 (Nat.zero_le _))
    have hbound := (hind (k + 1) le_rfl).trans hmul
    have h0eq : 4 * ζ * α ^ ((τ - 1) / (2 * θ)) * ((k : ℝ) + 1 + γ) ^ (-u₂) = 0 := by
      rw [← hζ_zero]; ring
    linarith
  · have hd_pos : 0 < 2 * ζ * ξ * α ^ τ := by positivity
    have hc_pos : 0 < ξ * α ^ (1 / ϱ) := by positivity
    have huc_lt : u₂ < ξ * α ^ (1 / ϱ) := by linarith
    have hchung := non_asymptotic_chung_linear hu₂_pos huc_lt hd_pos hc_le_γ hlin_rec
    have hpref : (2 * ζ * ξ * α ^ τ) / (ξ * α ^ (1 / ϱ) - u₂) ≤
        4 * ζ * α ^ ((τ - 1) / (2 * θ)) := by
      have hden_ge : (ξ * α ^ (1 / ϱ)) / 2 ≤ ξ * α ^ (1 / ϱ) - u₂ := by linarith
      have hdiv := div_le_div_of_nonneg_left hd_pos.le (by positivity) hden_ge
      have heq : (2 * ζ * ξ * α ^ τ) / ((ξ * α ^ (1 / ϱ)) / 2) =
          4 * ζ * α ^ ((τ - 1) / (2 * θ)) := by
        have hexp : τ - 1 / ϱ = (τ - 1) / (2 * θ) := by
          dsimp [ϱ]; rw [plVarro_def]
          have hθ_ne : θ ≠ 0 := by linarith [hθ.1]
          have hden : (2 * θ - 1) * τ + 1 ≠ 0 := by nlinarith [hθ.1, hτ]
          field_simp [hθ_ne, hden]; ring
        rw [← hexp, Real.rpow_sub hα]
        field_simp [hξ_pos.ne', (Real.rpow_pos_of_pos hα _).ne']
        ring
      exact hdiv.trans_eq heq
    have hterm1 : (2 * ζ * ξ * α ^ τ) / (ξ * α ^ (1 / ϱ) - u₂) * ((k : ℝ) + 1 + γ) ^ (-u₂) ≤
        4 * ζ * α ^ ((τ - 1) / (2 * θ)) * ((k : ℝ) + 1 + γ) ^ (-u₂) :=
      mul_le_mul_of_nonneg_right hpref (Real.rpow_nonneg hk1γ_pos.le _)
    have hmax_le : max (y 0 - (2 * ζ * ξ * α ^ τ) /
          ((ξ * α ^ (1 / ϱ) - u₂) * γ ^ u₂)) 0 ≤ y 0 := by
      rw [max_le_iff]
      refine ⟨?_, hy_nn 0 (Nat.zero_le _)⟩
      have hnn1 : 0 ≤ (2 * ζ * ξ * α ^ τ) / ((ξ * α ^ (1 / ϱ) - u₂) * γ ^ u₂) := by positivity
      linarith
    have hterm2 : γ ^ (ξ * α ^ (1 / ϱ)) *
        (max (y 0 - (2 * ζ * ξ * α ^ τ) / ((ξ * α ^ (1 / ϱ) - u₂) * γ ^ u₂)) 0 *
          ((k : ℝ) + 1 + γ) ^ (-(ξ * α ^ (1 / ϱ)))) ≤
        γ ^ (ξ * α ^ (1 / ϱ)) * (y 0 * ((k : ℝ) + 1 + γ) ^ (-(ξ * α ^ (1 / ϱ)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hmax_le (Real.rpow_nonneg hk1γ_pos.le _))
        (Real.rpow_nonneg hγ.le _)
    rw [← mul_assoc] at hterm2
    have heq2 : γ ^ (ξ * α ^ (1 / ϱ)) * y 0 * ((k : ℝ) + 1 + γ) ^ (-(ξ * α ^ (1 / ϱ))) =
        y 0 * (γ⁻¹ * ((k : ℝ) + 1 + γ)) ^ (-(ξ * α ^ (1 / ϱ))) := by
      rw [← hpow_comb]; ring
    linarith

/-- Part (c) of the polynomial `(θ, μ)`-PL recursion lemma (`θ ∈ (1 / 2, 1]`, `p ∈ (ϱ, 1)`):
for `α ≥ 2 * u₃ / (θ * l₂)` and
`γ ≥ max ((α ^ (τ - 1) * l₁ / (θ * l₂)) ^ (1 / (τ * p - 1)))`
`  (max ((α ^ (τ - 1) * l₃ / l₂) ^ (1 / (τ * p - u₃ - 1))) (α * θ * l₂))`,
we have `y (k + 1) ≤ 4 * (k + 1 + γ) ^ (-u₃) + y 0 * (γ⁻¹ * (k + 1 + γ)) ^ (-α * θ * l₂)`. -/
theorem pl_poly_recursion_supercritical {y : ℕ → ℝ} {θ τ l₁ l₂ l₃ α γ p : ℝ} (k : ℕ)
    (hθ_gt : 1 / 2 < θ) (hθ_le : θ ≤ 1) (hτ : 1 < τ)
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 < l₂) (hl₃ : 0 ≤ l₃)
    (hα : 0 < α) (hγ : 0 < γ) (hp_gt : plVarro θ τ < p) (hp_lt : p < 1)
    (hα_cond : 2 * polyRateU₃ θ p / (θ * l₂) ≤ α)
    (hγ_cond1 : (α ^ (τ - 1) * l₁ / (θ * l₂)) ^ (1 / (τ * p - 1)) ≤ γ)
    (hγ_cond2 : (α ^ (τ - 1) * l₃ / l₂) ^ (1 / (τ * p - polyRateU₃ θ p - 1)) ≤ γ)
    (hγ_cond3 : α * θ * l₂ ≤ γ)
    (hy_nn : ∀ i ≤ k, 0 ≤ y i)
    (hrec : ∀ i ≤ k,
      y (i + 1) ≤ (1 + l₁ * (ProbabilityTheory.polyStepSize α γ p i) ^ τ) * y i -
        l₂ * (ProbabilityTheory.polyStepSize α γ p i) * (y i) ^ (2 * θ) +
        l₃ * (ProbabilityTheory.polyStepSize α γ p i) ^ τ) :
    let u₃ := polyRateU₃ θ p
    y (k + 1) ≤
      4 * ((k : ℝ) + 1 + γ) ^ (-u₃) +
        y 0 * (γ⁻¹ * ((k : ℝ) + 1 + γ)) ^ (-(α * θ * l₂)) := by
  intro u₃
  have hθ : θ ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨hθ_gt.le, hθ_le⟩
  have hθ_pos : 0 < θ := by linarith
  have h2θ1_pos : 0 < 2 * θ - 1 := by linarith
  have hτ1_pos : 0 < τ - 1 := sub_pos.mpr hτ
  have hden_pos : 0 < (2 * θ - 1) * τ + 1 := by nlinarith
  have hϱ_pos : 0 < plVarro θ τ := by rw [plVarro_def]; exact div_pos (by linarith) hden_pos
  have hp_pos : 0 < p := lt_trans hϱ_pos hp_gt
  have hu₃_pos : 0 < u₃ := by dsimp [u₃]; rw [polyRateU₃_def]; exact div_pos (by linarith) h2θ1_pos
  have hτp1_pos : 0 < τ * p - 1 := by
    have hp_gt' : 2 * θ / ((2 * θ - 1) * τ + 1) < p := by rwa [plVarro_def] at hp_gt
    have hm := (div_lt_iff₀ hden_pos).mp hp_gt'
    have hlt1 : 1 < τ * p := by nlinarith
    linarith
  have hτpu_pos : 0 < τ * p - u₃ - 1 := by
    have hp_gt' : 2 * θ / ((2 * θ - 1) * τ + 1) < p := by rwa [plVarro_def] at hp_gt
    have hm := (div_lt_iff₀ hden_pos).mp hp_gt'
    have hu₃_eq' : u₃ = (1 - p) / (2 * θ - 1) := by dsimp [u₃]; rw [polyRateU₃_def]
    have hm2 : (2 * θ - 1) * (τ * p - u₃ - 1) =
        p * ((2 * θ - 1) * τ + 1) - 2 * θ := by
      rw [hu₃_eq']; field_simp [h2θ1_pos.ne']; ring
    have hprod_pos : 0 < (2 * θ - 1) * (τ * p - u₃ - 1) := by nlinarith
    exact pos_of_mul_pos_right hprod_pos h2θ1_pos.le
  have hαθl₂_ge : 2 * u₃ ≤ θ * l₂ * α := by
    have hm := mul_le_mul_of_nonneg_right hα_cond (show 0 ≤ θ * l₂ by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at hm
    linarith [show α * (θ * l₂) = θ * l₂ * α by ring]
  have hu₃_eq : p + (2 * θ - 1) * u₃ = 1 := by
    dsimp [u₃]; rw [polyRateU₃_def]
    field_simp [h2θ1_pos.ne']; ring
  have h2θu₃_eq : p + 2 * θ * u₃ = 1 + u₃ := by linarith
  have hlin_rec : ∀ i ≤ k,
      y (i + 1) ≤ (1 - (θ * l₂ * α) / ((i : ℝ) + γ)) * y i +
        (2 * θ * l₂ * α) / ((i : ℝ) + γ) ^ (1 + u₃) := by
    intro i hi
    have hiγ_pos : 0 < (i : ℝ) + γ := by positivity
    have hstep_pos : 0 < ProbabilityTheory.polyStepSize α γ p i :=
      ProbabilityTheory.polyStepSize_pos hα hγ i
    let u_i : ℝ := ((i : ℝ) + γ) ^ (-u₃)
    have hu_pos : 0 < u_i := Real.rpow_pos_of_pos hiγ_pos _
    have hlin := pl_nonlinear_to_u_step hθ_gt hl₂ hstep_pos hu_pos (hy_nn i hi) (hrec i hi)
    have hpu1 : (ProbabilityTheory.polyStepSize α γ p i) * u_i ^ (2 * θ - 1) =
        α / ((i : ℝ) + γ) := by
      rw [ProbabilityTheory.polyStepSize_apply]
      dsimp [u_i]
      rw [← Real.rpow_mul hiγ_pos.le, show -u₃ * (2 * θ - 1) = -((2 * θ - 1) * u₃) by ring,
        div_mul_eq_mul_div, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hiγ_pos.le,
        ← Real.rpow_add hiγ_pos, neg_add_eq_sub, show -p - (2 * θ - 1) * u₃ = -1 by linarith,
        Real.rpow_neg_one, ← div_eq_mul_inv]
    have hpu2 : (ProbabilityTheory.polyStepSize α γ p i) * u_i ^ (2 * θ) =
        α / ((i : ℝ) + γ) ^ (1 + u₃) := by
      rw [ProbabilityTheory.polyStepSize_apply]
      dsimp [u_i]
      rw [← Real.rpow_mul hiγ_pos.le, show -u₃ * (2 * θ) = -(2 * θ * u₃) by ring,
        div_mul_eq_mul_div, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hiγ_pos.le,
        ← Real.rpow_add hiγ_pos, show -(2 * θ * u₃) + -p = -(1 + u₃) by linarith,
        Real.rpow_neg hiγ_pos.le, ← div_eq_mul_inv]
    have hpowτ : (ProbabilityTheory.polyStepSize α γ p i) ^ τ =
        α ^ τ / ((i : ℝ) + γ) ^ (τ * p) := by
      rw [ProbabilityTheory.polyStepSize_apply, div_eq_mul_inv,
        Real.mul_rpow hα.le (inv_nonneg.mpr (by positivity)),
        Real.inv_rpow (by positivity), ← Real.rpow_mul hiγ_pos.le, ← div_eq_mul_inv,
        show p * τ = τ * p by ring]
    have hl₁_le : l₁ * (ProbabilityTheory.polyStepSize α γ p i) ^ τ ≤
        θ * l₂ * α / ((i : ℝ) + γ) := by
      have h1 : α ^ (τ - 1) * l₁ / (θ * l₂) ≤ ((i : ℝ) + γ) ^ (τ * p - 1) := by
        have hp1 := Real.rpow_le_rpow (by positivity) hγ_cond1 hτp1_pos.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hτp1_pos.ne', Real.rpow_one] at hp1
        exact hp1.trans (Real.rpow_le_rpow hγ.le (by linarith [Nat.cast_nonneg (α := ℝ) i])
          hτp1_pos.le)
      have h2 : l₁ * α ^ τ ≤ θ * l₂ * α * ((i : ℝ) + γ) ^ (τ * p - 1) := by
        have hm := mul_le_mul_of_nonneg_right h1 (show 0 ≤ θ * l₂ by positivity)
        rw [div_mul_cancel₀ _ (by positivity)] at hm
        have hm2 := mul_le_mul_of_nonneg_right hm hα.le
        have hα_mul : α ^ (τ - 1) * l₁ * α = l₁ * α ^ τ := by
          have : α ^ (τ - 1) * α = α ^ τ := by
            rw [← Real.rpow_add_one hα.ne']; congr 1; ring
          calc α ^ (τ - 1) * l₁ * α = l₁ * (α ^ (τ - 1) * α) := by ring
            _ = l₁ * α ^ τ := by rw [this]
        linarith [hα_mul]
      rw [hpowτ, ← mul_div_assoc, div_le_div_iff₀ (Real.rpow_pos_of_pos hiγ_pos _) hiγ_pos]
      have hiγ_eq : ((i : ℝ) + γ) ^ (τ * p - 1) * ((i : ℝ) + γ) = ((i : ℝ) + γ) ^ (τ * p) := by
        rw [← Real.rpow_add_one hiγ_pos.ne']; congr 1; ring
      calc l₁ * α ^ τ * ((i : ℝ) + γ) ≤
            (θ * l₂ * α * ((i : ℝ) + γ) ^ (τ * p - 1)) * ((i : ℝ) + γ) :=
          mul_le_mul_of_nonneg_right h2 hiγ_pos.le
        _ = θ * l₂ * α * ((i : ℝ) + γ) ^ (τ * p) := by rw [mul_assoc, hiγ_eq]
    have hl₃_le : l₃ * (ProbabilityTheory.polyStepSize α γ p i) ^ τ ≤
        l₂ * α / ((i : ℝ) + γ) ^ (1 + u₃) := by
      have h1 : α ^ (τ - 1) * l₃ / l₂ ≤ ((i : ℝ) + γ) ^ (τ * p - u₃ - 1) := by
        have hp1 := Real.rpow_le_rpow (by positivity) hγ_cond2 hτpu_pos.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hτpu_pos.ne', Real.rpow_one] at hp1
        exact hp1.trans (Real.rpow_le_rpow hγ.le (by linarith [Nat.cast_nonneg (α := ℝ) i])
          hτpu_pos.le)
      have h2 : l₃ * α ^ τ ≤ l₂ * α * ((i : ℝ) + γ) ^ (τ * p - u₃ - 1) := by
        have hm := mul_le_mul_of_nonneg_right h1 hl₂.le
        rw [div_mul_cancel₀ _ hl₂.ne'] at hm
        have hm2 := mul_le_mul_of_nonneg_right hm hα.le
        have hα_mul : α ^ (τ - 1) * l₃ * α = l₃ * α ^ τ := by
          have : α ^ (τ - 1) * α = α ^ τ := by
            rw [← Real.rpow_add_one hα.ne']; congr 1; ring
          calc α ^ (τ - 1) * l₃ * α = l₃ * (α ^ (τ - 1) * α) := by ring
            _ = l₃ * α ^ τ := by rw [this]
        linarith [hα_mul]
      rw [hpowτ, ← mul_div_assoc, div_le_div_iff₀ (Real.rpow_pos_of_pos hiγ_pos _)
        (Real.rpow_pos_of_pos hiγ_pos _)]
      have hiγ_eq : ((i : ℝ) + γ) ^ (τ * p - u₃ - 1) * ((i : ℝ) + γ) ^ (1 + u₃) =
          ((i : ℝ) + γ) ^ (τ * p) := by
        rw [← Real.rpow_add hiγ_pos]; congr 1; ring
      calc l₃ * α ^ τ * ((i : ℝ) + γ) ^ (1 + u₃) ≤
            (l₂ * α * ((i : ℝ) + γ) ^ (τ * p - u₃ - 1)) * ((i : ℝ) + γ) ^ (1 + u₃) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hiγ_pos.le _)
        _ = l₂ * α * ((i : ℝ) + γ) ^ (τ * p) := by rw [mul_assoc, hiγ_eq]
    have hcoef1 : 1 + l₁ * (ProbabilityTheory.polyStepSize α γ p i) ^ τ -
        2 * θ * l₂ * (ProbabilityTheory.polyStepSize α γ p i) * u_i ^ (2 * θ - 1) ≤
        1 - θ * l₂ * α / ((i : ℝ) + γ) := by
      have hrew : 2 * θ * l₂ * (ProbabilityTheory.polyStepSize α γ p i) * u_i ^ (2 * θ - 1) =
          2 * (θ * l₂ * α / ((i : ℝ) + γ)) := by
        calc 2 * θ * l₂ * (ProbabilityTheory.polyStepSize α γ p i) * u_i ^ (2 * θ - 1)
            = 2 * θ * l₂ *
                ((ProbabilityTheory.polyStepSize α γ p i) * u_i ^ (2 * θ - 1)) := by ring
          _ = 2 * θ * l₂ * (α / ((i : ℝ) + γ)) := by rw [hpu1]
          _ = 2 * (θ * l₂ * α / ((i : ℝ) + γ)) := by ring
      linarith
    have hcoef2 : (2 * θ - 1) * l₂ * (ProbabilityTheory.polyStepSize α γ p i) * u_i ^ (2 * θ) +
        l₃ * (ProbabilityTheory.polyStepSize α γ p i) ^ τ ≤
        2 * θ * l₂ * α / ((i : ℝ) + γ) ^ (1 + u₃) := by
      have hrew : (2 * θ - 1) * l₂ * (ProbabilityTheory.polyStepSize α γ p i) * u_i ^ (2 * θ) =
          (2 * θ - 1) * (l₂ * α / ((i : ℝ) + γ) ^ (1 + u₃)) := by
        calc (2 * θ - 1) * l₂ * (ProbabilityTheory.polyStepSize α γ p i) * u_i ^ (2 * θ)
            = (2 * θ - 1) * l₂ *
                ((ProbabilityTheory.polyStepSize α γ p i) * u_i ^ (2 * θ)) := by ring
          _ = (2 * θ - 1) * l₂ * (α / ((i : ℝ) + γ) ^ (1 + u₃)) := by rw [hpu2]
          _ = (2 * θ - 1) * (l₂ * α / ((i : ℝ) + γ) ^ (1 + u₃)) := by ring
      rw [hrew]
      linarith [show (2 * θ - 1) * (l₂ * α / ((i : ℝ) + γ) ^ (1 + u₃)) +
          l₂ * α / ((i : ℝ) + γ) ^ (1 + u₃) =
        2 * θ * l₂ * α / ((i : ℝ) + γ) ^ (1 + u₃) by ring]
    have hmul_y : (1 + l₁ * (ProbabilityTheory.polyStepSize α γ p i) ^ τ -
        2 * θ * l₂ * (ProbabilityTheory.polyStepSize α γ p i) * u_i ^ (2 * θ - 1)) * y i ≤
        (1 - θ * l₂ * α / ((i : ℝ) + γ)) * y i :=
      mul_le_mul_of_nonneg_right hcoef1 (hy_nn i hi)
    linarith
  have hc_pos : 0 < θ * l₂ * α := by positivity
  have hd_pos : 0 < 2 * θ * l₂ * α := by positivity
  have hγ_ge_c : θ * l₂ * α ≤ γ := by linarith
  have huc_lt : u₃ < θ * l₂ * α := by linarith
  have hchung := non_asymptotic_chung_linear hu₃_pos huc_lt hd_pos hγ_ge_c hlin_rec
  have hpref : (2 * θ * l₂ * α) / (θ * l₂ * α - u₃) ≤ 4 := by
    have hden_ge : θ * l₂ * α / 2 ≤ θ * l₂ * α - u₃ := by linarith
    have hdiv := div_le_div_of_nonneg_left hd_pos.le (by positivity) hden_ge
    have heq : (2 * θ * l₂ * α) / (θ * l₂ * α / 2) = 4 := by
      field_simp [hc_pos.ne']; norm_num
    exact hdiv.trans_eq heq
  have hk1γ_pos : 0 < (k : ℝ) + 1 + γ := by positivity
  have hterm1 : (2 * θ * l₂ * α) / (θ * l₂ * α - u₃) * ((k : ℝ) + 1 + γ) ^ (-u₃) ≤
      4 * ((k : ℝ) + 1 + γ) ^ (-u₃) :=
    mul_le_mul_of_nonneg_right hpref (Real.rpow_nonneg hk1γ_pos.le _)
  have hmax_le : max (y 0 - (2 * θ * l₂ * α) / ((θ * l₂ * α - u₃) * γ ^ u₃)) 0 ≤ y 0 := by
    rw [max_le_iff]
    refine ⟨?_, hy_nn 0 (Nat.zero_le _)⟩
    have hnn1 : 0 ≤ (2 * θ * l₂ * α) / ((θ * l₂ * α - u₃) * γ ^ u₃) := by positivity
    linarith
  have hterm2 : γ ^ (θ * l₂ * α) *
      (max (y 0 - (2 * θ * l₂ * α) / ((θ * l₂ * α - u₃) * γ ^ u₃)) 0 *
        ((k : ℝ) + 1 + γ) ^ (-(θ * l₂ * α))) ≤
      γ ^ (θ * l₂ * α) * (y 0 * ((k : ℝ) + 1 + γ) ^ (-(θ * l₂ * α))) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hmax_le (Real.rpow_nonneg hk1γ_pos.le _))
      (Real.rpow_nonneg hγ.le _)
  rw [← mul_assoc] at hterm2
  have hpow_comb : γ ^ (θ * l₂ * α) * ((k : ℝ) + 1 + γ) ^ (-(θ * l₂ * α)) =
      (γ⁻¹ * ((k : ℝ) + 1 + γ)) ^ (-(θ * l₂ * α)) := by
    rw [Real.mul_rpow (inv_nonneg.mpr hγ.le) hk1γ_pos.le, Real.inv_rpow hγ.le,
      Real.rpow_neg hγ.le, inv_inv]
  have heq2 : γ ^ (θ * l₂ * α) * y 0 * ((k : ℝ) + 1 + γ) ^ (-(θ * l₂ * α)) =
      y 0 * (γ⁻¹ * ((k : ℝ) + 1 + γ)) ^ (-(θ * l₂ * α)) := by
    rw [← hpow_comb]; ring
  rw [show α * θ * l₂ = θ * l₂ * α by ring]
  linarith

private lemma log_rpow_le_div_exp {x r : ℝ} (hx : 1 ≤ x) (hr : 0 < r) :
    Real.log x ≤ x ^ r / (r * Real.exp 1) := by
  have hx_pos : 0 < x := by positivity
  have h1 : Real.log (x ^ r) ≤ x ^ r / Real.exp 1 := by
    have hlog := Real.log_le_sub_one_of_pos (show 0 < x ^ r / Real.exp 1 by positivity)
    rw [Real.log_div (Real.rpow_pos_of_pos hx_pos _).ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog
    linarith
  rw [Real.log_rpow hx_pos] at h1
  have hm : Real.log x ≤ x ^ r / Real.exp 1 / r := (le_div_iff₀ hr).mpr (by linarith [h1])
  rwa [div_div, mul_comm (Real.exp 1) r] at hm

/-- Repaired part (d) of the polynomial `(θ, μ)`-PL recursion lemma (`θ ∈ (1 / 2, 1]`, `p = 1`):
for every `α ≥ 2 / (θ * (2 * θ - 1) * l₂)` there exists an explicit threshold `γ₀` (depending on
`(α, θ, l₁, l₂, l₃, τ)`) such that for all `γ ≥ γ₀`,
`y (k + 1) ≤ 4 * (log (k + 1 + γ)) ^ (-1 / (2 * θ - 1)) +`
`  y 0 * (log (k + 1 + γ) / log γ) ^ (-α * θ * l₂)`. -/
theorem pl_poly_recursion_harmonic {θ τ l₁ l₂ l₃ α : ℝ}
    (hθ_gt : 1 / 2 < θ) (hθ_le : θ ≤ 1) (hτ : 1 < τ)
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 < l₂) (hl₃ : 0 ≤ l₃)
    (hα_cond : 2 / (θ * (2 * θ - 1) * l₂) ≤ α) :
    ∃ γ₀ : ℝ, 1 < γ₀ ∧ ∀ {y : ℕ → ℝ} {γ : ℝ}, γ₀ ≤ γ → ∀ (k : ℕ),
      (∀ i ≤ k, 0 ≤ y i) →
      (∀ i ≤ k,
        y (i + 1) ≤ (1 + l₁ * (ProbabilityTheory.polyStepSize α γ 1 i) ^ τ) * y i -
          l₂ * (ProbabilityTheory.polyStepSize α γ 1 i) * (y i) ^ (2 * θ) +
          l₃ * (ProbabilityTheory.polyStepSize α γ 1 i) ^ τ) →
      y (k + 1) ≤
        4 * (Real.log ((k : ℝ) + 1 + γ)) ^ (-1 / (2 * θ - 1)) +
          y 0 * (Real.log ((k : ℝ) + 1 + γ) / Real.log γ) ^ (-(α * θ * l₂)) := by
  have hθ : θ ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨hθ_gt.le, hθ_le⟩
  have hθ_pos : 0 < θ := by linarith
  have h2θ1_pos : 0 < 2 * θ - 1 := by linarith
  have hτ1_pos : 0 < τ - 1 := sub_pos.mpr hτ
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_cond
  have hαθl₂_ge : 2 / (2 * θ - 1) ≤ α * θ * l₂ := by
    have hm := mul_le_mul_of_nonneg_right hα_cond (show 0 ≤ θ * l₂ by positivity)
    have hrhs : (2 / (θ * (2 * θ - 1) * l₂)) * (θ * l₂) = 2 / (2 * θ - 1) := by
      field_simp [hθ_pos.ne', h2θ1_pos.ne', hl₂.ne']
    linarith
  let r₁ : ℝ := (τ - 1) / 2
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; positivity
  let κ : ℝ := 2 * θ / (2 * θ - 1)
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  let r₂ : ℝ := (τ - 1) / (2 * κ)
  have hr₂_pos : 0 < r₂ := by dsimp [r₂]; positivity
  let B₁ : ℝ := α ^ (τ - 1) * l₁ / (θ * l₂ * r₁ * Real.exp 1)
  let B₂ : ℝ := α ^ (τ - 1) * l₃ / (l₂ * (r₂ * Real.exp 1) ^ κ)
  let γ₀ : ℝ := max (Real.exp 1)
    (max (α * θ * l₂)
      (max (B₁ ^ (1 / r₁)) (B₂ ^ (1 / ((τ - 1) / 2)))))
  have hγ₀_ge_e : Real.exp 1 ≤ γ₀ := le_max_left _ _
  have hγ₀_gt1 : 1 < γ₀ := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one) hγ₀_ge_e
  refine ⟨γ₀, hγ₀_gt1, fun {y γ} hγ k hy_nn hrec ↦ ?_⟩
  have hγ_ge_e : Real.exp 1 ≤ γ := hγ₀_ge_e.trans hγ
  have hγ_pos : 0 < γ := lt_of_lt_of_le (Real.exp_pos 1) hγ_ge_e
  have hγ_gt1 : 1 < γ := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one) hγ_ge_e
  have hlogγ_ge1 : 1 ≤ Real.log γ := by
    have := Real.log_le_log (Real.exp_pos 1) hγ_ge_e
    rwa [Real.log_exp] at this
  have hγ_ge_c : α * θ * l₂ ≤ γ := ((le_max_left _ _).trans (le_max_right _ _)).trans hγ
  have hγ_ge_B₁ : B₁ ^ (1 / r₁) ≤ γ :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hγ
  have hγ_ge_B₂ : B₂ ^ (1 / ((τ - 1) / 2)) ≤ γ :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hγ
  have hlin_rec : ∀ i ≤ k,
      y (i + 1) ≤ (1 - (α * θ * l₂) / (((i : ℝ) + γ) * Real.log ((i : ℝ) + γ))) * y i +
        (2 * α * θ * l₂) / (((i : ℝ) + γ) * (Real.log ((i : ℝ) + γ)) ^ κ) := by
    intro i hi
    let x : ℝ := (i : ℝ) + γ
    have hx_ge_γ : γ ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) i]
    have hx_pos : 0 < x := hγ_pos.trans_le hx_ge_γ
    have hx_gt1 : 1 < x := hγ_gt1.trans_le hx_ge_γ
    have hlogx_ge1 : 1 ≤ Real.log x := hlogγ_ge1.trans (Real.log_le_log hγ_pos hx_ge_γ)
    have hlogx_pos : 0 < Real.log x := by linarith
    have hstep_pos : 0 < ProbabilityTheory.polyStepSize α γ 1 i :=
      ProbabilityTheory.polyStepSize_pos hα_pos hγ_pos i
    have hstep_eq : ProbabilityTheory.polyStepSize α γ 1 i = α / x := by
      dsimp [x]; rw [ProbabilityTheory.polyStepSize_apply, Real.rpow_one]
    let u_i : ℝ := (Real.log x) ^ (-1 / (2 * θ - 1))
    have hu_pos : 0 < u_i := Real.rpow_pos_of_pos hlogx_pos _
    have hlin := pl_nonlinear_to_u_step hθ_gt hl₂ hstep_pos hu_pos (hy_nn i hi) (hrec i hi)
    have hpu1 : (ProbabilityTheory.polyStepSize α γ 1 i) * u_i ^ (2 * θ - 1) =
        α / (x * Real.log x) := by
      rw [hstep_eq]
      dsimp [u_i]
      rw [← Real.rpow_mul hlogx_pos.le, show (-1 / (2 * θ - 1)) * (2 * θ - 1) = -1 by
          field_simp [h2θ1_pos.ne'],
        Real.rpow_neg_one]
      field_simp [hx_pos.ne', hlogx_pos.ne']
    have hpu2 : (ProbabilityTheory.polyStepSize α γ 1 i) * u_i ^ (2 * θ) =
        α / (x * (Real.log x) ^ κ) := by
      rw [hstep_eq]
      dsimp [u_i]
      rw [← Real.rpow_mul hlogx_pos.le,
        show (-1 / (2 * θ - 1)) * (2 * θ) = -κ by dsimp [κ]; ring,
        Real.rpow_neg hlogx_pos.le]
      field_simp [hx_pos.ne', (Real.rpow_pos_of_pos hlogx_pos κ).ne']
    have hl₁_le : l₁ * (ProbabilityTheory.polyStepSize α γ 1 i) ^ τ ≤
        α * θ * l₂ / (x * Real.log x) := by
      rw [hstep_eq, div_eq_mul_inv, Real.mul_rpow hα_pos.le (inv_nonneg.mpr hx_pos.le),
        Real.inv_rpow hx_pos.le, ← div_eq_mul_inv]
      have hlog_bd : Real.log x ≤ x ^ r₁ / (r₁ * Real.exp 1) :=
        log_rpow_le_div_exp hx_gt1.le hr₁_pos
      have hB₁_le : B₁ ≤ x ^ r₁ := by
        have hB₁_nn : 0 ≤ B₁ := by dsimp [B₁]; positivity
        have hp1 := Real.rpow_le_rpow (Real.rpow_nonneg hB₁_nn _) hγ_ge_B₁ hr₁_pos.le
        rw [← Real.rpow_mul hB₁_nn, one_div_mul_cancel hr₁_pos.ne', Real.rpow_one] at hp1
        exact hp1.trans (Real.rpow_le_rpow hγ_pos.le hx_ge_γ hr₁_pos.le)
      have hx_tau : x ^ r₁ * x ^ r₁ = x ^ (τ - 1) := by
        rw [← Real.rpow_add hx_pos]; congr 1; dsimp [r₁]; ring
      have hlog_mul : B₁ * Real.log x ≤ x ^ (τ - 1) / (r₁ * Real.exp 1) := by
        calc B₁ * Real.log x ≤ x ^ r₁ * (x ^ r₁ / (r₁ * Real.exp 1)) :=
              mul_le_mul hB₁_le hlog_bd hlogx_pos.le (Real.rpow_nonneg hx_pos.le _)
          _ = (x ^ r₁ * x ^ r₁) / (r₁ * Real.exp 1) := by ring
          _ = x ^ (τ - 1) / (r₁ * Real.exp 1) := by rw [hx_tau]
      have h_clear : α ^ (τ - 1) * l₁ * Real.log x ≤ θ * l₂ * x ^ (τ - 1) := by
        have hden_pos : 0 < θ * l₂ * (r₁ * Real.exp 1) := by positivity
        have hm := mul_le_mul_of_nonneg_right hlog_mul hden_pos.le
        have hlhs : (B₁ * Real.log x) * (θ * l₂ * (r₁ * Real.exp 1)) =
            α ^ (τ - 1) * l₁ * Real.log x := by
          dsimp [B₁]
          have hne : θ * l₂ * r₁ * Real.exp 1 ≠ 0 := by positivity
          field_simp [hne]
        have hrhs : (x ^ (τ - 1) / (r₁ * Real.exp 1)) * (θ * l₂ * (r₁ * Real.exp 1)) =
            θ * l₂ * x ^ (τ - 1) := by
          have hne : r₁ * Real.exp 1 ≠ 0 := by positivity
          field_simp [hne]
        linarith
      have hm_α := mul_le_mul_of_nonneg_right h_clear hα_pos.le
      have hα_tau : α ^ (τ - 1) * α = α ^ τ := by
        rw [← Real.rpow_add_one hα_pos.ne']; congr 1; ring
      have h1 : l₁ * α ^ τ * (x * Real.log x) ≤ α * θ * l₂ * x ^ τ := by
        have hx_tau1 : x ^ (τ - 1) * x = x ^ τ := by
          rw [← Real.rpow_add_one hx_pos.ne']; congr 1; ring
        have hm_x := mul_le_mul_of_nonneg_right hm_α hx_pos.le
        calc l₁ * α ^ τ * (x * Real.log x)
            = (α ^ (τ - 1) * l₁ * Real.log x * α) * x := by rw [← hα_tau]; ring
          _ ≤ (θ * l₂ * x ^ (τ - 1) * α) * x := hm_x
          _ = α * θ * l₂ * (x ^ (τ - 1) * x) := by ring
          _ = α * θ * l₂ * x ^ τ := by rw [hx_tau1]
      rw [← mul_div_assoc,
        div_le_div_iff₀ (Real.rpow_pos_of_pos hx_pos _) (mul_pos hx_pos hlogx_pos)]
      exact h1
    have hl₃_le : l₃ * (ProbabilityTheory.polyStepSize α γ 1 i) ^ τ ≤
        l₂ * α / (x * (Real.log x) ^ κ) := by
      rw [hstep_eq, div_eq_mul_inv, Real.mul_rpow hα_pos.le (inv_nonneg.mpr hx_pos.le),
        Real.inv_rpow hx_pos.le, ← div_eq_mul_inv]
      have hlog_bd : Real.log x ≤ x ^ r₂ / (r₂ * Real.exp 1) :=
        log_rpow_le_div_exp hx_gt1.le hr₂_pos
      have hlogκ_bd : (Real.log x) ^ κ ≤ x ^ (r₂ * κ) / (r₂ * Real.exp 1) ^ κ := by
        have hp1 := Real.rpow_le_rpow hlogx_pos.le hlog_bd hκ_pos.le
        rwa [div_eq_mul_inv,
          Real.mul_rpow (Real.rpow_nonneg hx_pos.le _) (inv_nonneg.mpr (by positivity)),
          Real.inv_rpow (by positivity), ← Real.rpow_mul hx_pos.le, ← div_eq_mul_inv] at hp1
      have hr₂κ : r₂ * κ = (τ - 1) / 2 := by
        dsimp [r₂]; field_simp [hκ_pos.ne']
      rw [hr₂κ] at hlogκ_bd
      have hB₂_le : B₂ ≤ x ^ ((τ - 1) / 2) := by
        have hB₂_nn : 0 ≤ B₂ := by dsimp [B₂]; positivity
        have hp1 := Real.rpow_le_rpow (Real.rpow_nonneg hB₂_nn _) hγ_ge_B₂
          (show 0 ≤ (τ - 1) / 2 by positivity)
        rw [← Real.rpow_mul hB₂_nn, one_div_mul_cancel (by positivity : (τ - 1) / 2 ≠ 0),
          Real.rpow_one] at hp1
        exact hp1.trans (Real.rpow_le_rpow hγ_pos.le hx_ge_γ (by positivity))
      have hx_tau : x ^ ((τ - 1) / 2) * x ^ ((τ - 1) / 2) = x ^ (τ - 1) := by
        rw [← Real.rpow_add hx_pos]; congr 1; ring
      have hlog_mul : B₂ * (Real.log x) ^ κ ≤ x ^ (τ - 1) / (r₂ * Real.exp 1) ^ κ := by
        calc B₂ * (Real.log x) ^ κ ≤
              x ^ ((τ - 1) / 2) * (x ^ ((τ - 1) / 2) / (r₂ * Real.exp 1) ^ κ) :=
            mul_le_mul hB₂_le hlogκ_bd (Real.rpow_nonneg hlogx_pos.le _)
              (Real.rpow_nonneg hx_pos.le _)
          _ = (x ^ ((τ - 1) / 2) * x ^ ((τ - 1) / 2)) / (r₂ * Real.exp 1) ^ κ := by ring
          _ = x ^ (τ - 1) / (r₂ * Real.exp 1) ^ κ := by rw [hx_tau]
      have h_clear : α ^ (τ - 1) * l₃ * (Real.log x) ^ κ ≤ l₂ * x ^ (τ - 1) := by
        have hden_pos : 0 < l₂ * (r₂ * Real.exp 1) ^ κ := by positivity
        have hm := mul_le_mul_of_nonneg_right hlog_mul hden_pos.le
        have hlhs : (B₂ * (Real.log x) ^ κ) * (l₂ * (r₂ * Real.exp 1) ^ κ) =
            α ^ (τ - 1) * l₃ * (Real.log x) ^ κ := by
          dsimp [B₂]
          have hne : l₂ * (r₂ * Real.exp 1) ^ κ ≠ 0 := by positivity
          field_simp [hne]
        have hrhs : (x ^ (τ - 1) / (r₂ * Real.exp 1) ^ κ) * (l₂ * (r₂ * Real.exp 1) ^ κ) =
            l₂ * x ^ (τ - 1) := by
          have hne : (r₂ * Real.exp 1) ^ κ ≠ 0 := by positivity
          field_simp [hne]
        linarith
      have hm_α := mul_le_mul_of_nonneg_right h_clear hα_pos.le
      have hα_tau : α ^ (τ - 1) * α = α ^ τ := by
        rw [← Real.rpow_add_one hα_pos.ne']; congr 1; ring
      have h1 : l₃ * α ^ τ * (x * (Real.log x) ^ κ) ≤ l₂ * α * x ^ τ := by
        have hx_tau1 : x ^ (τ - 1) * x = x ^ τ := by
          rw [← Real.rpow_add_one hx_pos.ne']; congr 1; ring
        have hm_x := mul_le_mul_of_nonneg_right hm_α hx_pos.le
        calc l₃ * α ^ τ * (x * (Real.log x) ^ κ)
            = (α ^ (τ - 1) * l₃ * (Real.log x) ^ κ * α) * x := by rw [← hα_tau]; ring
          _ ≤ (l₂ * x ^ (τ - 1) * α) * x := hm_x
          _ = l₂ * α * (x ^ (τ - 1) * x) := by ring
          _ = l₂ * α * x ^ τ := by rw [hx_tau1]
      rw [← mul_div_assoc, div_le_div_iff₀ (Real.rpow_pos_of_pos hx_pos _)
        (mul_pos hx_pos (Real.rpow_pos_of_pos hlogx_pos _))]
      exact h1
    have hcoef1 : 1 + l₁ * (ProbabilityTheory.polyStepSize α γ 1 i) ^ τ -
        2 * θ * l₂ * (ProbabilityTheory.polyStepSize α γ 1 i) * u_i ^ (2 * θ - 1) ≤
        1 - (α * θ * l₂) / (x * Real.log x) := by
      have hrew : 2 * θ * l₂ * (ProbabilityTheory.polyStepSize α γ 1 i) * u_i ^ (2 * θ - 1) =
          2 * (α * θ * l₂ / (x * Real.log x)) := by
        calc 2 * θ * l₂ * (ProbabilityTheory.polyStepSize α γ 1 i) * u_i ^ (2 * θ - 1)
            = 2 * θ * l₂ *
                ((ProbabilityTheory.polyStepSize α γ 1 i) * u_i ^ (2 * θ - 1)) := by ring
          _ = 2 * θ * l₂ * (α / (x * Real.log x)) := by rw [hpu1]
          _ = 2 * (α * θ * l₂ / (x * Real.log x)) := by ring
      linarith
    have hcoef2 : (2 * θ - 1) * l₂ * (ProbabilityTheory.polyStepSize α γ 1 i) * u_i ^ (2 * θ) +
        l₃ * (ProbabilityTheory.polyStepSize α γ 1 i) ^ τ ≤
        2 * α * θ * l₂ / (x * (Real.log x) ^ κ) := by
      have hrew : (2 * θ - 1) * l₂ * (ProbabilityTheory.polyStepSize α γ 1 i) * u_i ^ (2 * θ) =
          (2 * θ - 1) * (l₂ * α / (x * (Real.log x) ^ κ)) := by
        calc (2 * θ - 1) * l₂ * (ProbabilityTheory.polyStepSize α γ 1 i) * u_i ^ (2 * θ)
            = (2 * θ - 1) * l₂ *
                ((ProbabilityTheory.polyStepSize α γ 1 i) * u_i ^ (2 * θ)) := by ring
          _ = (2 * θ - 1) * l₂ * (α / (x * (Real.log x) ^ κ)) := by rw [hpu2]
          _ = (2 * θ - 1) * (l₂ * α / (x * (Real.log x) ^ κ)) := by ring
      rw [hrew]
      linarith [show (2 * θ - 1) * (l₂ * α / (x * (Real.log x) ^ κ)) +
          l₂ * α / (x * (Real.log x) ^ κ) = 2 * α * θ * l₂ / (x * (Real.log x) ^ κ) by ring]
    have hmul_y : (1 + l₁ * (ProbabilityTheory.polyStepSize α γ 1 i) ^ τ -
        2 * θ * l₂ * (ProbabilityTheory.polyStepSize α γ 1 i) * u_i ^ (2 * θ - 1)) * y i ≤
        (1 - (α * θ * l₂) / (x * Real.log x)) * y i :=
      mul_le_mul_of_nonneg_right hcoef1 (hy_nn i hi)
    linarith
  let I : Set ℝ := Set.Ici γ
  let c : ℝ := α * θ * l₂
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let s : ℝ → ℝ := fun x ↦ x * Real.log x / c
  let t : ℝ → ℝ := fun x ↦ x * (Real.log x) ^ κ / (2 * c)
  let r' : ℝ → ℝ := fun x ↦ 2 * (-1 / (2 * θ - 1)) * (Real.log x) ^ (-κ) * x⁻¹
  let b : ℕ → ℝ := fun j ↦ (j : ℝ) + γ
  have hI_pos : ∀ x ∈ I, 0 < x := fun x hx ↦ hγ_pos.trans_le hx
  have hI_gt1 : ∀ x ∈ I, 1 < x := fun x hx ↦ hγ_gt1.trans_le hx
  have hI_log_ge1 : ∀ x ∈ I, 1 ≤ Real.log x := fun x hx ↦
    hlogγ_ge1.trans (Real.log_le_log hγ_pos hx)
  have hI_log_pos : ∀ x ∈ I, 0 < Real.log x := fun x hx ↦ by linarith [hI_log_ge1 x hx]
  have hr_eq : Set.EqOn (fun x ↦ 2 * (Real.log x) ^ (-1 / (2 * θ - 1))) (fun x ↦ s x / t x) I := by
    intro x hx
    have hx_pos : 0 < x := hI_pos x hx
    have hlog_pos : 0 < Real.log x := hI_log_pos x hx
    dsimp [s, t]
    have hlog_pow : Real.log x / (Real.log x) ^ κ = (Real.log x) ^ (-1 / (2 * θ - 1)) := by
      have h1 : (Real.log x) ^ (1 : ℝ) / (Real.log x) ^ κ = (Real.log x) ^ (-1 / (2 * θ - 1)) := by
        rw [← Real.rpow_sub hlog_pos]
        congr 1; dsimp [κ]; field_simp [h2θ1_pos.ne']; ring
      simpa [Real.rpow_one] using h1
    have hc_ne : c ≠ 0 := hc_pos.ne'
    have hx_ne : x ≠ 0 := hx_pos.ne'
    have hpow_ne : (Real.log x) ^ κ ≠ 0 := (Real.rpow_pos_of_pos hlog_pos _).ne'
    rw [← hlog_pow]
    field_simp
  have hr_deriv : ∀ x ∈ I, HasDerivWithinAt (fun z ↦ s z / t z) (r' x) I x := by
    intro x hx
    have hx_pos : 0 < x := hI_pos x hx
    have hlog_pos : 0 < Real.log x := hI_log_pos x hx
    have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx_pos.ne'
    have hpow : HasDerivAt (fun z ↦ (Real.log z) ^ (-1 / (2 * θ - 1)))
        (x⁻¹ * (-1 / (2 * θ - 1)) * (Real.log x) ^ (-1 / (2 * θ - 1) - 1)) x :=
      hlog.rpow_const (Or.inl hlog_pos.ne')
    have hmul := hpow.const_mul (2 : ℝ)
    have hr'_eq : 2 * (x⁻¹ * (-1 / (2 * θ - 1)) * (Real.log x) ^ (-1 / (2 * θ - 1) - 1)) =
        r' x := by
      dsimp [r', κ]
      have hexp : -1 / (2 * θ - 1) - 1 = -(2 * θ / (2 * θ - 1)) := by
        field_simp [h2θ1_pos.ne']; ring
      rw [hexp]; ring
    rw [hr'_eq] at hmul
    exact hmul.hasDerivWithinAt.congr (fun z hz ↦ (hr_eq hz).symm) (hr_eq hx).symm
  have hr'_mono : MonotoneOn r' I := by
    intro x hx y hy hxy
    have hx_pos : 0 < x := hI_pos x hx
    have hy_pos : 0 < y := hI_pos y hy
    have hlogx_pos : 0 < Real.log x := hI_log_pos x hx
    have hlogy_pos : 0 < Real.log y := hI_log_pos y hy
    have hlog_le : Real.log x ≤ Real.log y := Real.log_le_log hx_pos hxy
    have hpow_le : (Real.log y) ^ (-κ) ≤ (Real.log x) ^ (-κ) :=
      Real.rpow_le_rpow_of_nonpos hlogx_pos hlog_le (by linarith)
    have hinv_le : y⁻¹ ≤ x⁻¹ := (inv_le_inv₀ hy_pos hx_pos).mpr hxy
    have hprod_le : (Real.log y) ^ (-κ) * y⁻¹ ≤ (Real.log x) ^ (-κ) * x⁻¹ :=
      mul_le_mul hpow_le hinv_le (inv_nonneg.mpr hy_pos.le) (Real.rpow_nonneg hlogx_pos.le _)
    have hneg_pos : 0 ≤ 2 / (2 * θ - 1) := by positivity
    have hm := mul_le_mul_of_nonneg_left hprod_le hneg_pos
    dsimp [r']
    linarith [show 2 * (-1 / (2 * θ - 1)) * (Real.log x) ^ (-κ) * x⁻¹ =
        -(2 / (2 * θ - 1) * ((Real.log x) ^ (-κ) * x⁻¹)) by ring,
      show 2 * (-1 / (2 * θ - 1)) * (Real.log y) ^ (-κ) * y⁻¹ =
        -(2 / (2 * θ - 1) * ((Real.log y) ^ (-κ) * y⁻¹)) by ring]
  have hr_conv : ConvexOn ℝ I (fun x ↦ s x / t x) := by
    let g0 : ℝ → ℝ := fun x ↦ 2 * (Real.log x) ^ (-1 / (2 * θ - 1))
    have hg0_cont : ContinuousOn g0 I := fun x hx ↦
      ((ContinuousAt.rpow (Real.continuousAt_log (hI_pos x hx).ne')
        continuousAt_const (Or.inl (hI_log_pos x hx).ne')).const_mul 2).continuousWithinAt
    have hg0_deriv : ∀ x ∈ interior I, HasDerivAt g0 (r' x) x := by
      intro x hx
      have hxI : x ∈ I := interior_subset hx
      have hx_pos : 0 < x := hI_pos x hxI
      have hlog_pos : 0 < Real.log x := hI_log_pos x hxI
      have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx_pos.ne'
      have hpow : HasDerivAt (fun z ↦ (Real.log z) ^ (-1 / (2 * θ - 1)))
          (x⁻¹ * (-1 / (2 * θ - 1)) * (Real.log x) ^ (-1 / (2 * θ - 1) - 1)) x :=
        hlog.rpow_const (Or.inl hlog_pos.ne')
      have hmul := hpow.const_mul (2 : ℝ)
      have hr'_eq : 2 * (x⁻¹ * (-1 / (2 * θ - 1)) * (Real.log x) ^ (-1 / (2 * θ - 1) - 1)) =
          r' x := by
        dsimp [r', κ]
        have hexp : -1 / (2 * θ - 1) - 1 = -(2 * θ / (2 * θ - 1)) := by
          field_simp [h2θ1_pos.ne']; ring
        rw [hexp]; ring
      rwa [hr'_eq] at hmul
    have hconv0 : ConvexOn ℝ I g0 := by
      refine MonotoneOn.convexOn_of_deriv (convex_Ici γ) hg0_cont
        (fun x hx ↦ (hg0_deriv x hx).differentiableAt.differentiableWithinAt) ?_
      intro x hx y hy hxy
      rw [(hg0_deriv x hx).deriv, (hg0_deriv y hy).deriv]
      exact hr'_mono (interior_subset hx) (interior_subset hy) hxy
    exact hconv0.congr hr_eq
  have hb_mem : ∀ j ≤ k + 1, b j ∈ I := fun j _ ↦ by
    change γ ≤ (j : ℝ) + γ; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hs_ge1 : ∀ x ∈ I, 1 ≤ s x := fun x hx ↦ by
    dsimp [s]
    rw [one_le_div hc_pos]
    have hx_ge : γ ≤ x := hx
    have hlog_ge : 1 ≤ Real.log x := hI_log_ge1 x hx
    calc c ≤ γ := hγ_ge_c
      _ ≤ x := hx_ge
      _ ≤ x * Real.log x := le_mul_of_one_le_right (hI_pos x hx).le hlog_ge
  have ht_pos : ∀ x ∈ I, 0 < t x := fun x hx ↦ by
    dsimp [t]
    exact div_pos (mul_pos (hI_pos x hx) (Real.rpow_pos_of_pos (hI_log_pos x hx) _)) (by positivity)
  have hgc := generalized_chung_deriv
    (a := y) (b := b) (s := s) (t := t) (r' := r') (I := I) (K := k + 1) (lam := fun _ ↦ 2)
    (fun i hi ↦ by
      have hi' : i ≤ k := Nat.lt_succ_iff.mp hi
      rw [show 1 / s (b i) = c / (((i : ℝ) + γ) * Real.log ((i : ℝ) + γ)) by
          dsimp [s, b]; rw [one_div_div],
        show 1 / t (b i) = (2 * c) / (((i : ℝ) + γ) * (Real.log ((i : ℝ) + γ)) ^ κ) by
          dsimp [t, b]; rw [one_div_div]]
      have hlin' := hlin_rec i hi'
      linarith [show 2 * c / (((i : ℝ) + γ) * Real.log ((i : ℝ) + γ) ^ κ) =
        2 * α * θ * l₂ / (((i : ℝ) + γ) * Real.log ((i : ℝ) + γ) ^ κ) by dsimp [c]; ring])
    hb_mem hs_ge1 ht_pos hr_conv hr_deriv
    (fun _ _ ↦ zero_lt_two) monotoneOn_const
    (fun i hi ↦ by
      have hbi_mem : b i ∈ I := hb_mem i hi.le
      have hbi_pos : 0 < b i := hI_pos (b i) hbi_mem
      have hlog_pos : 0 < Real.log (b i) := hI_log_pos (b i) hbi_mem
      have hstep : b (i + 1) - b i = 1 := by dsimp [b]; push_cast; ring
      have hu_eq : r' (b i) * t (b i) = -(1 / ((2 * θ - 1) * c)) := by
        dsimp [r', t]
        have hrpow_canc : (Real.log (b i)) ^ (-κ) * (Real.log (b i)) ^ κ = 1 := by
          rw [← Real.rpow_add hlog_pos, neg_add_cancel, Real.rpow_zero]
        have hbi_ne : b i ≠ 0 := hbi_pos.ne'
        have hc_ne : c ≠ 0 := hc_pos.ne'
        have h2θ1_ne : 2 * θ - 1 ≠ 0 := h2θ1_pos.ne'
        have hleft : 2 * (-1 / (2 * θ - 1)) * (Real.log (b i)) ^ (-κ) * (b i)⁻¹ *
              (b i * (Real.log (b i)) ^ κ / (2 * c)) =
            -(1 / ((2 * θ - 1) * c)) * ((b i)⁻¹ * b i) *
              ((Real.log (b i)) ^ (-κ) * (Real.log (b i)) ^ κ) := by
          field_simp [hbi_ne, hc_ne, h2θ1_ne]
        rw [hleft, inv_mul_cancel₀ hbi_ne, hrpow_canc, mul_one, mul_one]
      rw [hstep, one_mul, hu_eq]
      have h1 : 1 / ((2 * θ - 1) * c) ≤ 1 / 2 := by
        rw [one_div_le_one_div (by positivity) zero_lt_two]
        have h2 : 2 ≤ (2 * θ - 1) * c := by
          have hm := mul_le_mul_of_nonneg_left hαθl₂_ge h2θ1_pos.le
          rwa [mul_div_cancel₀ _ h2θ1_pos.ne'] at hm
        exact h2
      linarith)
    k (Nat.lt_succ_self k)
  have hr_k1 : 2 * (s (b (k + 1)) / t (b (k + 1))) =
      4 * (Real.log ((k : ℝ) + 1 + γ)) ^ (-1 / (2 * θ - 1)) := by
    have hq := (hr_eq (hb_mem (k + 1) le_rfl)).symm
    change s (b (k + 1)) / t (b (k + 1)) =
      2 * (Real.log (b (k + 1))) ^ (-1 / (2 * θ - 1)) at hq
    rw [hq]; dsimp [b]; push_cast; ring_nf
  have hr_0 : 2 * (s (b 0) / t (b 0)) = 4 * (Real.log γ) ^ (-1 / (2 * θ - 1)) := by
    have hq := (hr_eq (hb_mem 0 (Nat.zero_le _))).symm
    change s (b 0) / t (b 0) = 2 * (Real.log (b 0)) ^ (-1 / (2 * θ - 1)) at hq
    rw [hq, show b 0 = γ by simp [b]]; ring
  rw [hr_k1, hr_0] at hgc
  have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.range (k + 1), (1 - 1 / s (b i)) := by
    refine Finset.prod_nonneg fun i hi ↦ ?_
    have h1 : 1 ≤ s (b i) := hs_ge1 (b i) (hb_mem i (Finset.mem_range.mp hi).le)
    have hpos : 0 < s (b i) := by linarith
    have : 1 / s (b i) ≤ 1 := (div_le_one hpos).mpr h1
    linarith
  have hmax0 : (y 0 - 4 * (Real.log γ) ^ (-1 / (2 * θ - 1))) *
      ∏ i ∈ Finset.range (k + 1), (1 - 1 / s (b i)) ≤
      y 0 * ∏ i ∈ Finset.range (k + 1), (1 - 1 / s (b i)) := by
    have hnn : 0 ≤ 4 * (Real.log γ) ^ (-1 / (2 * θ - 1)) := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith) hprod_nonneg
  let g : ℝ → ℝ := fun z ↦ (z * Real.log z)⁻¹
  have hg_cont : ContinuousOn g (Set.Ici γ) := by
    refine ContinuousOn.inv₀ (continuousOn_id.mul (continuousOn_id.log ?_)) ?_
    · intro z hz; exact (hγ_pos.trans_le hz).ne'
    · intro z hz; exact (mul_pos (hγ_pos.trans_le hz) (hI_log_pos z hz)).ne'
  have hg_anti : AntitoneOn g (Set.Ici γ) := by
    intro x hx y hy hxy
    have hx_pos : 0 < x := hI_pos x hx
    have hlogx_pos : 0 < Real.log x := hI_log_pos x hx
    have hlogy_pos : 0 < Real.log y := hI_log_pos y hy
    have hprod_le : x * Real.log x ≤ y * Real.log y :=
      mul_le_mul hxy (Real.log_le_log hx_pos hxy) hlogx_pos.le (hI_pos y hy).le
    exact (inv_le_inv₀ (mul_pos (hI_pos y hy) hlogy_pos) (mul_pos hx_pos hlogx_pos)).mpr hprod_le
  have hg_comp_cont : ContinuousOn (fun z : ℝ ↦ g (z + γ)) (Set.Ici 0) := by
    refine hg_cont.comp (continuousOn_id.add continuousOn_const) fun z hz ↦ ?_
    change γ ≤ z + γ; linarith [show 0 ≤ z from hz]
  have hg_comp_anti : AntitoneOn (fun z : ℝ ↦ g (z + γ)) (Set.Ici 0) := fun x hx y hy hxy ↦
    hg_anti (by change γ ≤ x + γ; linarith [show 0 ≤ x from hx])
      (by change γ ≤ y + γ; linarith [show 0 ≤ y from hy]) (by linarith)
  have hint_le := (integral_test_range hg_comp_cont hg_comp_anti le_rfl k).1
  have hftc : ∫ z in (0 : ℝ)..(k + 1 : ℝ), g (z + γ) =
      Real.log (Real.log ((k : ℝ) + 1 + γ)) - Real.log (Real.log γ) := by
    have hdF : ∀ z ∈ Set.uIcc (0 : ℝ) (k + 1 : ℝ),
        HasDerivAt (fun w : ℝ ↦ Real.log (Real.log (w + γ))) (g (z + γ)) z := by
      intro z hz
      rw [Set.uIcc_of_le (by positivity)] at hz
      have hz0 : 0 ≤ z := hz.1
      have hzγ_gt1 : 1 < z + γ := by linarith
      have hlog_pos : 0 < Real.log (z + γ) := Real.log_pos hzγ_gt1
      have hd1 : HasDerivAt (fun w : ℝ ↦ Real.log (w + γ)) (z + γ)⁻¹ z := by
        simpa using ((hasDerivAt_id z).add_const γ).log (by linarith : z + γ ≠ 0)
      have hd2 : HasDerivAt (fun w : ℝ ↦ Real.log (Real.log (w + γ)))
          ((Real.log (z + γ))⁻¹ * (z + γ)⁻¹) z := by
        refine (HasDerivAt.log hd1 hlog_pos.ne').congr_deriv ?_
        ring
      refine hd2.congr_deriv ?_
      dsimp [g]; rw [mul_inv, mul_comm]
    have hintF : IntervalIntegrable (fun z : ℝ ↦ g (z + γ)) MeasureTheory.volume
        (0 : ℝ) (k + 1 : ℝ) :=
      (hg_comp_cont.mono (by rw [Set.uIcc_of_le (by positivity)]; exact fun z hz ↦ hz.1)
        ).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdF hintF]
    simp
  rw [hftc] at hint_le
  have hprod_exp : ∏ i ∈ Finset.range (k + 1), (1 - 1 / s (b i)) ≤
      (Real.log ((k : ℝ) + 1 + γ) / Real.log γ) ^ (-c) := by
    have hp := tech_prod_one_add_le_exp_sum (Finset.range (k + 1))
      (x := fun i ↦ -(1 / s (b i))) (fun i hi ↦ by
        have h1 : 1 ≤ s (b i) := hs_ge1 (b i) (hb_mem i (Finset.mem_range.mp hi).le)
        have hpos : 0 < s (b i) := by linarith
        have : 1 / s (b i) ≤ 1 := (div_le_one hpos).mpr h1
        linarith)
    have hpeq : ∏ i ∈ Finset.range (k + 1), (1 - 1 / s (b i)) =
        ∏ i ∈ Finset.range (k + 1), (1 + -(1 / s (b i))) := by
      simp only [sub_eq_add_neg]
    rw [hpeq]
    have hsum_eq : ∑ i ∈ Finset.range (k + 1), -(1 / s (b i)) =
        -c * ∑ i ∈ Finset.range (k + 1), g ((i : ℝ) + γ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [s, b, g]
      rw [one_div_div, div_eq_mul_inv]
      ring
    have hlogk1_pos : 0 < Real.log ((k : ℝ) + 1 + γ) :=
      Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) k, hγ_gt1])
    have hlog_div_pos : 0 < Real.log ((k : ℝ) + 1 + γ) / Real.log γ :=
      div_pos hlogk1_pos (by linarith)
    calc ∏ i ∈ Finset.range (k + 1), (1 + -(1 / s (b i)))
        ≤ Real.exp (∑ i ∈ Finset.range (k + 1), -(1 / s (b i))) := hp
      _ = Real.exp (-c * ∑ i ∈ Finset.range (k + 1), g ((i : ℝ) + γ)) := by rw [hsum_eq]
      _ ≤ Real.exp (-c * (Real.log (Real.log ((k : ℝ) + 1 + γ)) - Real.log (Real.log γ))) :=
          Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.exp (Real.log (Real.log ((k : ℝ) + 1 + γ) / Real.log γ) * (-c)) := by
          rw [Real.log_div hlogk1_pos.ne' (by linarith : Real.log γ ≠ 0)]; ring_nf
      _ = (Real.log ((k : ℝ) + 1 + γ) / Real.log γ) ^ (-c) := by
          rw [← Real.rpow_def_of_pos hlog_div_pos]
  have hy0_nn : 0 ≤ y 0 := hy_nn 0 (Nat.zero_le _)
  have hmul := mul_le_mul_of_nonneg_left hprod_exp hy0_nn
  linarith

/-- Counterexample showing that the threshold `γ₀` in the harmonic (`p = 1`, `θ ∈ (1 / 2, 1]`)
polynomial PL recursion lemma cannot depend only on `(α, θ, l₂)`: for fixed `θ = 1`, `l₂ = 1`,
`α = 2` (satisfying `α ≥ 2 / (θ * (2 * θ - 1) * l₂)`), `y 0 = 0`, `y 1 = 5 / log (1 + γ)`,
`y i = 0` (`i ≥ 2`), and any candidate `γ₀ > 0`, choosing `γ = max γ₀ 10`, `τ = 2`, `l₁ = 1`,
and `l₃ = 5 * γ ^ 2 / (4 * log (1 + γ))` satisfies every recursion hypothesis for all `i : ℕ`,
yet `y 1 > 4 * (log (1 + γ)) ^ (-1)`. -/
theorem lem_poly_d_gamma0_counterexample :
    ∃ (θ l₂ α : ℝ), 1 / 2 < θ ∧ θ ≤ 1 ∧ 0 < l₂ ∧ 2 / (θ * (2 * θ - 1) * l₂) ≤ α ∧
      ∀ (γ₀ : ℝ), ∃ (τ l₁ l₃ γ : ℝ) (y : ℕ → ℝ),
        1 < τ ∧ 0 < l₁ ∧ 0 < l₃ ∧ γ₀ ≤ γ ∧ 0 < γ ∧
        (∀ i : ℕ, 0 ≤ y i) ∧
        (∀ i : ℕ,
          y (i + 1) ≤ (1 + l₁ * (ProbabilityTheory.polyStepSize α γ 1 i) ^ τ) * y i -
            l₂ * (ProbabilityTheory.polyStepSize α γ 1 i) * (y i) ^ (2 * θ) +
            l₃ * (ProbabilityTheory.polyStepSize α γ 1 i) ^ τ) ∧
        4 * (Real.log ((0 : ℝ) + 1 + γ)) ^ (-1 / (2 * θ - 1)) +
          y 0 * (Real.log ((0 : ℝ) + 1 + γ) / Real.log γ) ^ (-(α * θ * l₂)) < y 1 := by
  refine ⟨1, 1, 2, by norm_num, le_rfl, zero_lt_one, by norm_num, fun γ₀ ↦ ?_⟩
  let τ : ℝ := 2
  let l₁ : ℝ := 1
  let γ : ℝ := max γ₀ 10
  have hγ_ge10 : 10 ≤ γ := le_max_right _ _
  have hγ_pos : 0 < γ := by linarith
  have h1γ_ge11 : 11 ≤ 1 + γ := by linarith
  have he2_lt : Real.exp 2 < 10 := by
    have hm4 : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4 : ℝ) := by
      linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]
    have hp8 : (3 / 4 : ℝ) ^ 8 ≤ (Real.exp (-1 / 4 : ℝ)) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) hm4 8
    rw [← Real.exp_nat_mul, show ((8 : ℕ) : ℝ) * (-1 / 4 : ℝ) = -2 by norm_num] at hp8
    have hprod : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; simp
    have hm := mul_le_mul_of_nonneg_left hp8 (Real.exp_pos 2).le
    rw [hprod] at hm
    have hnum : (3 / 4 : ℝ) ^ 8 * 10 > 1 := by norm_num
    nlinarith
  have hlog_gt2 : 2 < Real.log (1 + γ) := by
    rw [← Real.exp_lt_exp, Real.exp_log (by linarith)]
    linarith
  have hlog_pos : 0 < Real.log (1 + γ) := by linarith
  let l₃ : ℝ := 5 * γ ^ 2 / (4 * Real.log (1 + γ))
  let y : ℕ → ℝ := fun k ↦ if k = 1 then 5 / Real.log (1 + γ) else 0
  refine ⟨τ, l₁, l₃, γ, y, by norm_num, zero_lt_one, by dsimp [l₃]; positivity,
    le_max_left _ _, hγ_pos, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · dsimp [y]
    split_ifs <;> positivity
  · rcases i with _ | _ | m
    · have hstep_eq : ProbabilityTheory.polyStepSize 2 γ 1 0 = 2 / γ := by
        simp [ProbabilityTheory.polyStepSize_apply]
      have hy0_eq : y 0 = 0 := rfl
      have hy1_eq : y 1 = 5 / Real.log (1 + γ) := rfl
      have hrhs : l₃ * (2 / γ) ^ (2 : ℝ) = 5 / Real.log (1 + γ) := by
        dsimp [l₃]
        rw [show (2 / γ) ^ (2 : ℝ) = (2 / γ) ^ (2 : ℕ) by
          exact_mod_cast Real.rpow_natCast (2 / γ) 2]
        field_simp [hγ_pos.ne', hlog_pos.ne']
        ring
      rw [hy0_eq, hy1_eq, hstep_eq]
      simp only [mul_zero, Real.zero_rpow (by norm_num : (2 * (1 : ℝ)) ≠ 0), sub_zero, zero_add]
      exact hrhs.ge
    · have hy1_eq : y 1 = 5 / Real.log (1 + γ) := rfl
      have hy2_eq : y 2 = 0 := rfl
      have hstep_eq : ProbabilityTheory.polyStepSize 2 γ 1 1 = 2 / (1 + γ) := by
        simp [ProbabilityTheory.polyStepSize_apply]
      rw [hy2_eq, hy1_eq, hstep_eq]
      have hstep_nn : 0 ≤ (2 / (1 + γ)) := by positivity
      have hrem_nn : 0 ≤ l₁ * (2 / (1 + γ)) ^ (2 : ℝ) * (5 / Real.log (1 + γ)) +
          l₃ * (2 / (1 + γ)) ^ (2 : ℝ) := by positivity
      have hquad : 2 / (1 + γ) * (5 / Real.log (1 + γ)) ≤ 1 := by
        have hden : 10 ≤ (1 + γ) * Real.log (1 + γ) := by nlinarith
        have hpos_den : 0 < (1 + γ) * Real.log (1 + γ) := by positivity
        calc 2 / (1 + γ) * (5 / Real.log (1 + γ))
            = 10 / ((1 + γ) * Real.log (1 + γ)) := by rw [div_mul_div_comm]; norm_num
          _ ≤ 1 := (div_le_one hpos_den).mpr hden
      have hmain : 0 ≤ (5 / Real.log (1 + γ)) -
          1 * (2 / (1 + γ)) * (5 / Real.log (1 + γ)) ^ (2 * (1 : ℝ)) := by
        rw [show (2 : ℝ) * (1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hfac : 5 / Real.log (1 + γ) - 1 * (2 / (1 + γ)) * (5 / Real.log (1 + γ)) ^ 2 =
            (5 / Real.log (1 + γ)) * (1 - 2 / (1 + γ) * (5 / Real.log (1 + γ))) := by ring
        rw [hfac]
        exact mul_nonneg (by positivity) (sub_nonneg.mpr hquad)
      linarith
    · have hy_next : y (m + 2 + 1) = 0 := by simp [y]
      have hy_curr : y (m + 2) = 0 := by simp [y]
      rw [hy_next, hy_curr]
      simp only [mul_zero, Real.zero_rpow (by norm_num : (2 * (1 : ℝ)) ≠ 0), sub_zero, zero_add]
      have hstep_pos : 0 < ProbabilityTheory.polyStepSize 2 γ 1 (m + 2) :=
        ProbabilityTheory.polyStepSize_pos (by norm_num) hγ_pos _
      positivity
  · have hy0_eq : y 0 = 0 := rfl
    have hy1_eq : y 1 = 5 / Real.log (1 + γ) := rfl
    rw [hy0_eq, hy1_eq, zero_mul, add_zero, zero_add]
    have hpow : (Real.log (1 + γ)) ^ (-1 / (2 * (1 : ℝ) - 1)) = (Real.log (1 + γ))⁻¹ := by
      norm_num [Real.rpow_neg_one]
    rw [hpow]
    have hlt : 4 * (Real.log (1 + γ))⁻¹ < 5 * (Real.log (1 + γ))⁻¹ := by
      have hinv_pos : 0 < (Real.log (1 + γ))⁻¹ := inv_pos.mpr hlog_pos
      linarith
    simpa [div_eq_mul_inv] using hlt

end Papers.arxiv_2406_05637

end
