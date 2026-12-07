module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Peña, Michael Jauch, "Properties of
   the generalized inverse Gaussian with applications to Monte Carlo simulation and distribution
   function evaluation", arXiv:2401.00749 (v3), https://arxiv.org/abs/2401.00749. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00749.ReparamPropositions
public import Papers.arxiv_2401_00749.ZhangReiterGibbs

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.InverseGaussian.Moments

/-!
# Verified Source Discrepancy Counterexamples

This module formalizes compiling genuine-carrier counterexamples and sharp repairs for five
mathematical discrepancies verified in Peña and Jauch (`arXiv:2401.00749v3`), working under
standard Lean axioms.

## Main declarations

* `erratum_1a_geo_omitted_interval`: witnesses $p = 0 \in (-1/2, 1/2]$ omitted from the proof
  split in `prop:geo` (line 419).
* `erratum_1b_geo_neg_interval_empty`, `erratum_1b_geo_neg_missing_factor_nine`: witnesses that
  the printed $p < -1 / 2$ interval $(\alpha^2 / b, \alpha / (p^2 - 1/4))$ can be empty and that
  the printed conditional expectation omits the factor $9$ (`prop:geo`, lines 456 and 469).
* `erratum_1c_geo_pos_a_squared_omitted`, `erratum_1c_geo_pos_drift_failure`: witnesses that
  replacing $a^2$ by $a$ when $0 < a < 1$ invalidates the $p > -1 / 2$ drift step (`prop:geo`,
  lines 477 and 484).
* `erratum_1d_geo_pos_quadratic_unbounded`: proves that for all valid $p > -1 / 2$, $a > 0$,
  $b > 0$, $\alpha > 0$, and $\beta > \alpha / (p + 1/2)^2$, the quadratic $Q(x)$ in `prop:geo`
  (lines 497--500) is unbounded above on $(0, \infty)$.
* `erratum_2_alg1_neg_one_half_shape`, `erratum_2_alg1_neg_one_half_iff`: witnesses the shape
  parameter swap in Algorithm 1 (`alg:gibbs`, line 611) at $p = -1 / 2$ and proves equality holds
  if and only if $a = b$.
* `erratum_3_alg3_one_half_shape`, `erratum_3_alg3_one_half_cdf_exists`: witnesses the shape
  parameter swap in Algorithm 3 (`alg:CDF`, line 659) at $p = 1 / 2$ at both the law and CDF
  levels.
* `erratum_4_reparam_missing_eta_square_mean`, `erratum_4_reparam_missing_eta_square_mixture`:
  witnesses the missing $\eta^2$ in the $p < -1 / 2$ inverse Gaussian mean in Appendix B.2
  (Section 3.2 in the authors' appendix roadmap, lines 747 and 783).
* `erratum_5_zr_swapped_parameters`, `erratum_5_zr_swapped_conditionals`: witnesses that the
  printed Appendix B.3 (Section 4 in the authors' appendix roadmap) joint density and conditionals
  swap $a$ and $b$, yielding marginal $\mathrm{GIG}(p, b, a)$ rather than $\mathrm{GIG}(p, a, b)$.

## Source correspondence

* `output.tex` (`arXiv:2401.00749v3`), Proposition 3
  (lines 415--508), Algorithm 1 (line 611), Algorithm 3 (line 659), Appendix B.2
  (lines 747, 783; roadmap Section 3.2), and Appendix B.3 (lines 843--866; roadmap Section 4).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2401_00749

/-! ### Verified source discrepancies: genuine-carrier counterexamples -/

private lemma integral_one_add_mul_sub_sq {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) (c θ : ℝ) :
    ∫ z, (1 + c * (z - θ) ^ 2) ∂ν = 1 + c * (Var[id; ν] + ((∫ z, z ∂ν) - θ) ^ 2) := by
  have hint1 : Integrable (fun z : ℝ ↦ z) ν := hν.integrable one_le_two
  have hint2 : Integrable (fun z : ℝ ↦ z ^ 2) ν := hν.integrable_sq
  have hfun : (fun z : ℝ ↦ 1 + c * (z - θ) ^ 2) =
      fun z ↦ (1 + c * θ ^ 2) + (c * z ^ 2 - (2 * c * θ) * z) := by ext z; ring
  have hint_sub : Integrable (fun z : ℝ ↦ c * z ^ 2 - (2 * c * θ) * z) ν :=
    (hint2.const_mul c).sub (hint1.const_mul (2 * c * θ))
  rw [hfun, integral_add (integrable_const _) hint_sub, integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_sub (hint2.const_mul c) (hint1.const_mul (2 * c * θ)),
    integral_const_mul, integral_const_mul, ProbabilityTheory.variance_eq_sub hν]
  simp only [Pi.pow_apply, id_eq]; ring

/-- **Erratum 1a (`prop:geo`, line 419)**: the proof splits at `p < -1 / 2` and `p > 1 / 2`,
omitting the nonempty interval `(-1 / 2, 1 / 2]` (witnessed by `p = 0`). -/
theorem erratum_1a_geo_omitted_interval :
    ∃ p : ℝ, -1 / 2 < p ∧ p ≠ -1 / 2 ∧ ¬ (p < -1 / 2 ∨ 1 / 2 < p) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩

/-- **Erratum 1b (`prop:geo`, line 469)**: in the `p < -1 / 2` case, the printed interval
`(α ^ 2 / b, α / (p ^ 2 - 1 / 4))` can be empty under all standing assumptions (`p = -3 / 2`,
`b = 2`, `α = 1`), whereas the true interval `(α ^ 2 / b ^ 2, α / (p ^ 2 - 1 / 4))` is nonempty
(witnessed by `β = 3 / 8`). -/
theorem erratum_1b_geo_neg_interval_empty :
    let p : ℝ := -3 / 2
    let b : ℝ := 2
    let α : ℝ := 1
    let β : ℝ := 3 / 8
    p < -1 / 2 ∧ 0 < b ∧ 0 < α ∧ α < b ^ 2 / (p ^ 2 - 1 / 4) ∧
      Ioo (α ^ 2 / b) (α / (p ^ 2 - 1 / 4)) = ∅ ∧
      β ∈ Ioo (α ^ 2 / b ^ 2) (α / (p ^ 2 - 1 / 4)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
  ext β; simp only [mem_Ioo, mem_empty_iff_false, iff_false]; intro h; linarith

/-- **Erratum 1b (`prop:geo`, line 456)**: the `p < -1 / 2` conditional expectation identity omits
the factor `9` on `9 * β * (1 / 2 - p) / (4 * b ^ 2)`. At `p = -3 / 2, b = 2, β = 3 / 8, x = 1`,
the genuine Gamma conditional expectation
`∫ y, (1 + β * (y - μ) ^ 2) ∂gammaMeasure (-(p + 1 / 2)) x` strictly disagrees with the printed
line-456 formula. -/
theorem erratum_1b_geo_neg_missing_factor_nine :
    let p : ℝ := -3 / 2
    let b : ℝ := 2
    let β : ℝ := 3 / 8
    let x : ℝ := 1
    let θ : ℝ := 3 / (2 * b)
    let μ : ℝ := 3 * (1 / 2 - p) / (2 * b)
    ∫ y, (1 + β * (y - μ) ^ 2) ∂gammaMeasure (-(p + 1 / 2)) x =
      1 + 9 * β * (1 / 2 - p) / (4 * b ^ 2) + β * (p ^ 2 - 1 / 4) * (x⁻¹ - θ) ^ 2 ∧
    ∫ y, (1 + β * (y - μ) ^ 2) ∂gammaMeasure (-(p + 1 / 2)) x ≠
      1 + β * (1 / 2 - p) / (4 * b ^ 2) + β * (p ^ 2 - 1 / 4) * (x⁻¹ - θ) ^ 2 := by
  intro p b β x θ μ
  have hp : 0 < -(p + 1 / 2) := by norm_num
  have hx : 0 < x := by norm_num
  have _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hp hx
  rw [integral_one_add_mul_sub_sq (memLp_id_gammaMeasure hp hx) β μ,
    variance_id_gammaMeasure hp hx, integral_id_gammaMeasure hp hx]
  norm_num [p, b, β, x, θ, μ]

/-- **Erratum 1c (`prop:geo`, line 477 vs line 486)**: for `0 < a < 1`, the hypothesis
`β > max (α ^ 2 / (γ ^ 2 * a)) (α / (p + 1 / 2) ^ 2)` does not imply `β > α ^ 2 / (γ ^ 2 * a ^ 2)`
(witnessed by `a = 1 / 2, γ = 1 / 2, α = 1, p = 1 / 2, β = 10`). -/
theorem erratum_1c_geo_pos_a_squared_omitted :
    let a : ℝ := 1 / 2
    let γ : ℝ := 1 / 2
    let α : ℝ := 1
    let p : ℝ := 1 / 2
    let β : ℝ := 10
    0 < a ∧ 0 < γ ∧ γ < 1 ∧ 0 < α ∧ -1 / 2 < p ∧
      max (α ^ 2 / (γ ^ 2 * a)) (α / (p + 1 / 2) ^ 2) < β ∧
      β < α ^ 2 / (γ ^ 2 * a ^ 2) := by norm_num

/-- **Erratum 1c (`prop:geo`, line 484)**: at `a = 1 / 2, b = 1, γ = 1 / 2, α = 1, p = 1 / 2,
β = 10` and `y = 7 / 5 > 0`, the genuine inverse Gaussian conditional expectation `E[f(X) | Y = y]`
strictly exceeds `1 + α / (4 * a ^ 2) + α * b / a + 2 * α * μ / a + γ * g(y)`. -/
theorem erratum_1c_geo_pos_drift_failure :
    let a : ℝ := 1 / 2
    let b : ℝ := 1
    let γ : ℝ := 1 / 2
    let α : ℝ := 1
    let p : ℝ := 1 / 2
    let β : ℝ := 10
    let y : ℝ := 7 / 5
    let θ : ℝ := 1 / (2 * a)
    let μ : ℝ := (p + 1 / 2) / (2 * a)
    let f : ℝ → ℝ := fun x ↦ 1 + α * (x - θ) ^ 2
    let g : ℝ → ℝ := fun z ↦ 1 + β * (z - μ) ^ 2
    0 < y ∧ max (α ^ 2 / (γ ^ 2 * a)) (α / (p + 1 / 2) ^ 2) < β ∧
      1 + α / (4 * a ^ 2) + α * b / a + 2 * α * μ / a + γ * g y <
        ∫ x, f x ∂inverseGaussianMeasure (Real.sqrt ((b + 2 * y) / a)) (b + 2 * y) := by
  intro a b γ α p β y θ μ f g
  have hμ : 0 < Real.sqrt ((b + 2 * y) / a) := Real.sqrt_pos.mpr (by norm_num [a, b, y])
  have hlam : 0 < b + 2 * y := by norm_num [b, y]
  have _ := isProbabilityMeasure_inverseGaussianMeasure hμ hlam
  rw [integral_one_add_mul_sub_sq
      (memLp_id_inverseGaussianMeasure (Real.sqrt ((b + 2 * y) / a)) (b + 2 * y) 2) α θ,
    variance_id_inverseGaussianMeasure hμ hlam, integral_id_inverseGaussianMeasure hμ hlam]
  have hsq : Real.sqrt ((b + 2 * y) / a) ^ 2 = (b + 2 * y) / a :=
    Real.sq_sqrt (by norm_num [a, b, y])
  have hsimp : (Real.sqrt ((b + 2 * y) / a)) ^ 3 / (b + 2 * y) +
      (Real.sqrt ((b + 2 * y) / a) - θ) ^ 2 = 1 / (4 * a ^ 2) + (b + 2 * y) / a := by
    rw [pow_succ' (Real.sqrt ((b + 2 * y) / a)) 2, sub_sq, hsq]
    have hθ : θ = 1 / (2 * a) := rfl
    rw [hθ]; field_simp [show a ≠ 0 by norm_num [a], show b + 2 * y ≠ 0 by norm_num [b, y]]; ring
  rw [hsimp]; norm_num [a, b, γ, α, p, β, y, θ, μ, g]

/-- **Erratum 1d (`prop:geo`, lines 497--500)**: in the `p > -1 / 2` case, for any valid
parameters `p > -1 / 2`, `a > 0`, `b > 0`, `α > 0`, `β > α / (p + 1 / 2) ^ 2`, and any `c₀ : ℝ`,
`gigMeasure p a b` is a valid probability law yet the quadratic `Q(x)` is unbounded above on
`(0, ∞)` and the genuine Gamma conditional expectation exceeds `c₀ + f(x)` for large `x > 0`. -/
theorem erratum_1d_geo_pos_quadratic_unbounded {p a b α β : ℝ}
    (hp : -1 / 2 < p) (ha : 0 < a) (hb : 0 < b) (hα : 0 < α)
    (hβ : α / (p + 1 / 2) ^ 2 < β) (c₀ : ℝ) :
    let θ : ℝ := 1 / (2 * a)
    let μ : ℝ := (p + 1 / 2) / (2 * a)
    let f : ℝ → ℝ := fun x ↦ 1 + α * (x - θ) ^ 2
    let g : ℝ → ℝ := fun y ↦ 1 + β * (y - μ) ^ 2
    IsProbabilityMeasure (gigMeasure p a b) ∧
      ∃ x : ℝ, 0 < x ∧
        c₀ < β * (p + 1 / 2) * x ^ 2 + (β * (p + 1 / 2) ^ 2 - α) * (x - θ) ^ 2 ∧
        c₀ + f x < ∫ y, g y ∂gammaMeasure (p + 1 / 2) x⁻¹ := by
  intro θ μ f g
  refine ⟨isProbabilityMeasure_gigMeasure p ha hb, ?_⟩
  have hp0 : 0 < p + 1 / 2 := by linarith
  have hBp : 0 < β * (p + 1 / 2) :=
    mul_pos (lt_trans (div_pos hα (sq_pos_of_pos hp0)) hβ) hp0
  have hcoeff : 0 < β * (p + 1 / 2) ^ 2 - α := sub_pos.mpr ((div_lt_iff₀ (sq_pos_of_pos hp0)).mp hβ)
  let x : ℝ := max 1 (c₀ / (β * (p + 1 / 2)) + 1)
  have hx1 : 1 ≤ x := le_max_left _ _
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hxc : c₀ / (β * (p + 1 / 2)) < x := by
    have hle : c₀ / (β * (p + 1 / 2)) + 1 ≤ x := le_max_right _ _; linarith
  have hQ1 : c₀ < β * (p + 1 / 2) * x ^ 2 :=
    lt_of_lt_of_le ((div_lt_iff₀' hBp).mp hxc)
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hx1 (by omega)) hBp.le)
  have hQ : c₀ < β * (p + 1 / 2) * x ^ 2 + (β * (p + 1 / 2) ^ 2 - α) * (x - θ) ^ 2 := by
    have h2 : 0 ≤ (β * (p + 1 / 2) ^ 2 - α) * (x - θ) ^ 2 := mul_nonneg hcoeff.le (sq_nonneg _)
    linarith
  have _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hp0 (inv_pos.mpr hx0)
  have hint : ∫ y, g y ∂gammaMeasure (p + 1 / 2) x⁻¹ =
      (β * (p + 1 / 2) * x ^ 2 + (β * (p + 1 / 2) ^ 2 - α) * (x - θ) ^ 2) + f x := by
    rw [integral_one_add_mul_sub_sq (memLp_id_gammaMeasure hp0 (inv_pos.mpr hx0)) β μ,
      variance_id_gammaMeasure hp0 (inv_pos.mpr hx0),
      integral_id_gammaMeasure hp0 (inv_pos.mpr hx0)]
    have hμ : μ = (p + 1 / 2) * θ := by dsimp only [μ, θ]; ring
    rw [hμ]; dsimp only [f]; field_simp [hx0.ne']; ring
  exact ⟨x, hx0, hQ, by linarith⟩

/-- **Erratum 2 (`alg:gibbs`, line 611)**: at `p = -1 / 2, a = 1, b = 4`, Algorithm 1 prints
`InvGauss(√(b / a), a)` instead of `InvGauss(√(b / a), b)`, giving variance `8 ≠ 2`. -/
theorem erratum_2_alg1_neg_one_half_shape :
    gigMeasure (-1 / 2) 1 4 ≠ inverseGaussianMeasure (Real.sqrt (4 / 1)) 1 := by
  intro hEq
  have hv := congrArg (variance id) hEq
  rw [gigMeasure_neg_one_half one_pos (by norm_num : (0 : ℝ) < 4),
    variance_id_inverseGaussianMeasure (Real.sqrt_pos.mpr (by norm_num))
      (by norm_num : (0 : ℝ) < 4),
    variance_id_inverseGaussianMeasure (Real.sqrt_pos.mpr (by norm_num)) one_pos] at hv
  have h4 : Real.sqrt (4 / 1) = 2 := by
    rw [show (4 / 1 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [h4] at hv; norm_num at hv

/-- Sharp characterization of Erratum 2: for `0 < a` and `0 < b`,
`gigMeasure (-1 / 2) a b = inverseGaussianMeasure (√(b / a)) a` holds if and only if `a = b`. -/
theorem erratum_2_alg1_neg_one_half_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    gigMeasure (-1 / 2) a b = inverseGaussianMeasure (Real.sqrt (b / a)) a ↔ a = b := by
  constructor
  · intro hEq
    have hv := congrArg (variance id) hEq
    have hμ : 0 < Real.sqrt (b / a) := Real.sqrt_pos.mpr (div_pos hb ha)
    rw [gigMeasure_neg_one_half ha hb, variance_id_inverseGaussianMeasure hμ hb,
      variance_id_inverseGaussianMeasure hμ ha] at hv
    exact (inv_inj.mp (mul_left_cancel₀ (pow_pos hμ 3).ne'
      (by simpa only [div_eq_mul_inv] using hv))).symm
  · rintro rfl; exact gigMeasure_neg_one_half ha ha

/-- **Erratum 3 (`alg:CDF`, line 659)**: at `p = 1 / 2, a = 1, b = 4`, Algorithm 3 uses
`InvGauss(√(a / b), b)` instead of `InvGauss(√(a / b), a)`, giving the wrong reciprocal law. -/
theorem erratum_3_alg3_one_half_shape :
    gigMeasure (1 / 2) 1 4 ≠ (inverseGaussianMeasure (Real.sqrt (1 / 4)) 4).map Inv.inv := by
  intro hEq
  have hinv := congrArg (Measure.map Inv.inv) hEq
  rw [ProbabilityTheory.map_inv_gigMeasure, show -(1 / 2 : ℝ) = -1 / 2 by ring,
    Measure.map_map measurable_inv measurable_inv,
    show Inv.inv ∘ (Inv.inv : ℝ → ℝ) = id from funext inv_inv, Measure.map_id,
    gigMeasure_neg_one_half (by norm_num : (0 : ℝ) < 4) one_pos] at hinv
  have hv := congrArg (variance id) hinv
  have hμ : 0 < Real.sqrt (1 / 4) := Real.sqrt_pos.mpr (by norm_num)
  rw [variance_id_inverseGaussianMeasure hμ one_pos,
    variance_id_inverseGaussianMeasure hμ (by norm_num : (0 : ℝ) < 4)] at hv
  field_simp [(pow_pos hμ 3).ne'] at hv; norm_num at hv

/-- **Erratum 3 (`alg:CDF`, line 659)**: at `a = 1, b = 4`, there exists `x > 0` where the printed
base case `1 - cdf (InvGauss(√(a / b), b)) (1 / x)` disagrees with `cdf (gigMeasure (1 / 2) 1 4) x`.
-/
theorem erratum_3_alg3_one_half_cdf_exists :
    ∃ x : ℝ, 0 < x ∧
      ProbabilityTheory.cdf (gigMeasure (1 / 2) 1 4) x ≠
        1 - ProbabilityTheory.cdf (inverseGaussianMeasure (Real.sqrt (1 / 4)) 4) (1 / x) := by
  by_contra hAll; push Not at hAll
  have hμ : 0 < Real.sqrt (1 / 4) := Real.sqrt_pos.mpr (by norm_num)
  have _ := isProbabilityMeasure_inverseGaussianMeasure hμ (by norm_num : (0 : ℝ) < 4)
  have _ := isProbabilityMeasure_gigMeasure (1 / 2) one_pos (by norm_num : (0 : ℝ) < 4)
  have hcdf : ∀ x : ℝ, ProbabilityTheory.cdf (gigMeasure (1 / 2) 1 4) x =
      ProbabilityTheory.cdf ((inverseGaussianMeasure (Real.sqrt (1 / 4)) 4).map Inv.inv) x := by
    intro x; rcases le_or_gt x 0 with hx | hx
    · rw [cdf_gigMeasure_of_nonpos (1 / 2) one_pos (by norm_num) hx]; symm
      refine Measure.cdf_eq_zero_of_ae_lt _ ?_
      refine (MeasureTheory.ae_map_iff measurable_inv.aemeasurable
        (measurableSet_lt measurable_const measurable_id)).mpr ?_
      filter_upwards [ae_pos_inverseGaussianMeasure (Real.sqrt (1 / 4)) 4] with z hz
      exact lt_of_le_of_lt hx (inv_pos.mpr hz)
    · rw [hAll x hx, Measure.cdf_map _ Inv.inv measurable_inv.aemeasurable x]
      have hpre : Inv.inv ⁻¹' Iic x ∩ Ioi 0 = Ici (1 / x) := by
        ext y; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioi, mem_Ici, one_div]
        exact ⟨fun ⟨hyx, hy0⟩ ↦ (inv_le_comm₀ hy0 hx).mp hyx,
          fun hy ↦ ⟨(inv_le_comm₀ hx (lt_of_lt_of_le (inv_pos.mpr hx) hy)).mp hy,
            lt_of_lt_of_le (inv_pos.mpr hx) hy⟩⟩
      have h1 : (Inv.inv ⁻¹' Iic x : Set ℝ) =ᵐ[inverseGaussianMeasure (Real.sqrt (1 / 4)) 4]
          (Inv.inv ⁻¹' Iic x ∩ Ioi 0 : Set ℝ) := by
        filter_upwards [ae_pos_inverseGaussianMeasure (Real.sqrt (1 / 4)) 4] with y hy
        exact ⟨fun h ↦ ⟨h, hy⟩, fun h ↦ h.1⟩
      rw [measureReal_congr (h1.trans (hpre ▸ Ioi_ae_eq_Ici.symm)),
        Measure.measureReal_Ioi_eq_one_sub_cdf]
  exact erratum_3_alg3_one_half_shape (Measure.eq_of_cdf _ _ (StieltjesFunction.ext hcdf))

/-- **Erratum 4 (Appendix B.2, lines 747 and 783; Section 3.2 in the authors' appendix roadmap)**:
at `p = -3 / 2, ω = 1, η = 4, y = 1`, the printed mean `√(ω * η / (ω + 2 * η * y)) = 2 / 3`
differs from the true mean `4 / 3`, and the corresponding inverse Gaussian measures differ. -/
theorem erratum_4_reparam_missing_eta_square_mean :
    Real.sqrt (1 * 4 / (1 + 2 * 4 * 1)) = 2 / 3 ∧
      Real.sqrt (1 * 4 ^ 2 / (1 + 2 * 4 * 1)) = 4 / 3 ∧
      inverseGaussianMeasure (Real.sqrt (1 * 4 / (1 + 2 * 4 * 1))) (1 * 4) ≠
        inverseGaussianMeasure (Real.sqrt (1 * 4 ^ 2 / (1 + 2 * 4 * 1))) (1 * 4) := by
  have h1 : Real.sqrt (1 * 4 / (1 + 2 * 4 * 1)) = 2 / 3 := by
    have hsq : (1 : ℝ) * 4 / (1 + 2 * 4 * 1) = (2 / 3) ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have h2 : Real.sqrt (1 * 4 ^ 2 / (1 + 2 * 4 * 1)) = 4 / 3 := by
    have hsq : (1 : ℝ) * 4 ^ 2 / (1 + 2 * 4 * 1) = (4 / 3) ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
  refine ⟨h1, h2, fun hEq ↦ ?_⟩
  have hm := congrArg (fun ν : Measure ℝ ↦ ∫ x, x ∂ν) hEq
  rw [h1, h2, integral_id_inverseGaussianMeasure (by norm_num) (by norm_num),
    integral_id_inverseGaussianMeasure (by norm_num) (by norm_num)] at hm
  norm_num at hm

/-- **Erratum 4 (Appendix B.2, line 747; Section 3.2 in the authors' appendix roadmap)**: the
printed `p < -1 / 2` mixture formula with un-squared `η` fails to reproduce
`gigAltPDFReal (-3 / 2) 1 4` (its mixture mean is strictly less than `2`, whereas
`gigAltMeasure (-3 / 2) 1 4` has mean `2`). -/
theorem erratum_4_reparam_missing_eta_square_mixture :
    ∃ x : ℝ, 0 < x ∧
      gigAltPDFReal (-3 / 2) 1 4 x ≠
        ∫ y in Ioi (0 : ℝ),
          inverseGaussianPDFReal (Real.sqrt (1 * 4 / (1 + 2 * 4 * y))) (1 * 4) x *
            mixtAltNegPDFReal (-3 / 2) 1 4 y := by
  by_contra hAll; push Not at hAll
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hmix_eq : mixtAltNegPDFReal (-3 / 2) 1 4 = mixtNegPDFReal (-3 / 2) (1 / 4) 4 := by
    ext y; rw [mixtAltNegPDFReal_eq_mixtNegPDFReal (-3 / 2) one_pos (by norm_num),
      gigParamA_def, gigParamB_def]; norm_num
  have hint_mix : Integrable (mixtAltNegPDFReal (-3 / 2) 1 4) := by
    rw [hmix_eq]; exact integrable_mixtNegPDFReal (by norm_num) (by norm_num) (by norm_num)
  let φ : ℝ → ℝ → ℝ := fun x y ↦
    inverseGaussianPDFReal (Real.sqrt (1 * 4 / (1 + 2 * 4 * y))) (1 * 4) x *
      mixtAltNegPDFReal (-3 / 2) 1 4 y
  have hint_y (x : ℝ) (hx : 0 < x) : IntegrableOn (fun y ↦ x * φ x y) (Ioi 0) := by
    have hmeas : Measurable (fun y ↦ x * φ x y) := measurable_const.mul
      ((measurable_uncurry_inverseGaussianPDFReal.comp
        (((by fun_prop : Measurable fun y : ℝ ↦
          Real.sqrt (1 * 4 / (1 + 2 * 4 * y))).prodMk measurable_const).prodMk
          measurable_const)).mul (measurable_mixtAltNegPDFReal (-3 / 2) 1 4))
    refine (hint_mix.integrableOn.const_mul
      (x * Real.sqrt (4 / (2 * Real.pi * x ^ 3)))).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    have hμ : 0 < Real.sqrt (1 * 4 / (1 + 2 * 4 * y)) := Real.sqrt_pos.mpr (by positivity)
    rw [Real.norm_of_nonneg (mul_nonneg hx.le (mul_nonneg (inverseGaussianPDFReal_nonneg _ _ _)
      (mixtAltNegPDFReal_nonneg _ _ _ _)))]
    change x * (inverseGaussianPDFReal (Real.sqrt (1 * 4 / (1 + 2 * 4 * y))) (1 * 4) x *
      mixtAltNegPDFReal (-3 / 2) 1 4 y) ≤ _
    rw [inverseGaussianPDFReal_of_pos hμ (by norm_num) hx]
    have hexp : Real.exp (-(1 * 4 * (x - Real.sqrt (1 * 4 / (1 + 2 * 4 * y))) ^ 2) /
        (2 * (Real.sqrt (1 * 4 / (1 + 2 * 4 * y))) ^ 2 * x)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_nonneg (by norm_num) (sq_nonneg _))) (by positivity))
    calc
      x * ((Real.sqrt (1 * 4 / (2 * Real.pi * x ^ 3)) * _) * mixtAltNegPDFReal (-3 / 2) 1 4 y)
        ≤ x * ((Real.sqrt (4 / (2 * Real.pi * x ^ 3)) * 1) *
            mixtAltNegPDFReal (-3 / 2) 1 4 y) := by
          gcongr
          · exact mixtAltNegPDFReal_nonneg _ _ _ _
          · rw [one_mul]
      _ = x * Real.sqrt (4 / (2 * Real.pi * x ^ 3)) * mixtAltNegPDFReal (-3 / 2) 1 4 y := by ring
  have hmeas_q : Measurable fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.1 * φ q.1 q.2) :=
    Measurable.ennreal_ofReal (measurable_fst.mul ((measurable_uncurry_inverseGaussianPDFReal.comp
      (((by fun_prop : Measurable fun q : ℝ × ℝ ↦
        Real.sqrt (1 * 4 / (1 + 2 * 4 * q.2))).prodMk measurable_const).prodMk
        measurable_fst)).mul ((measurable_mixtAltNegPDFReal (-3 / 2) 1 4).comp measurable_snd)))
  have hton := (lintegral_prod (μ := volume.restrict (Ioi (0 : ℝ)))
    (ν := volume.restrict (Ioi (0 : ℝ)))
    (fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.1 * φ q.1 q.2)) hmeas_q.aemeasurable).symm.trans
    (lintegral_prod_symm (μ := volume.restrict (Ioi (0 : ℝ)))
      (ν := volume.restrict (Ioi (0 : ℝ)))
      (fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.1 * φ q.1 q.2)) hmeas_q.aemeasurable)
  have hlhs_val :
      (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x * gigAltPDFReal (-3 / 2) 1 4 x)) =
        ENNReal.ofReal 2 := by
    have hmean : ∫ x, x ∂gigMeasure (-3 / 2) (1 / 4) 4 = 2 := by
      rw [integral_id_gigMeasure (-3 / 2) (by norm_num : (0 : ℝ) < 1 / 4)
        (by norm_num : (0 : ℝ) < 4)]
      have h14 : Real.sqrt (4 / (1 / 4)) = 4 := by
        rw [show (4 / (1 / 4) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hK : Real.besselK (-1 / 2) 1 / Real.besselK (-3 / 2) 1 = 1 / 2 := by
        rw [show (-3 / 2 : ℝ) = -(3 / 2) by norm_num, Real.besselK_neg_left,
          besselK_neg_one_half_div_three_halves one_pos]; norm_num
      rw [h14, show Real.sqrt (1 / 4 * 4) = 1 by norm_num,
        show (-3 / 2 + 1 : ℝ) = -1 / 2 by norm_num]
      linear_combination 4 * hK
    have hi := (integrable_gigMeasure_iff (-3 / 2) (1 / 4) 4).mp
      (integrable_rpow_gigMeasure (-3 / 2) (1 / 4) 4 1)
    have hint_gig : IntegrableOn (fun x ↦ x * gigAltPDFReal (-3 / 2) 1 4 x) (Ioi 0) :=
      hi.integrableOn.congr_fun (fun x (hx : 0 < x) ↦ by
        dsimp only; rw [smul_eq_mul, Real.rpow_one, mul_comm, gigAltPDFReal_def]; norm_num)
        measurableSet_Ioi
    have hset : ∫ x in Ioi (0 : ℝ), x * gigAltPDFReal (-3 / 2) 1 4 x = 2 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [gigAltPDFReal_of_nonpos (-3 / 2) 1 4 (not_lt.mp hx), mul_zero]]
      have hcongr : (fun x : ℝ ↦ x * gigAltPDFReal (-3 / 2) 1 4 x) =
          fun x ↦ gigPDFReal (-3 / 2) (1 / 4) 4 x • x := by
        ext x; rw [smul_eq_mul, mul_comm, gigAltPDFReal_def]; norm_num
      rw [hcongr, ← integral_gigMeasure_eq, hmean]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_gig
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx ↦
        mul_nonneg (le_of_lt hx) (gigPDFReal_nonneg _ _ _ _))), hset]
  have hrhs_inner (y : ℝ) (hy : 0 < y) :
      (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x * φ x y)) =
        ENNReal.ofReal (Real.sqrt (4 / (1 + 8 * y)) * mixtAltNegPDFReal (-3 / 2) 1 4 y) := by
    let μy : ℝ := Real.sqrt (4 / (1 + 8 * y))
    have hμy : 0 < μy := Real.sqrt_pos.mpr (by positivity)
    have hint_ig : IntegrableOn (fun x ↦ x * inverseGaussianPDFReal μy 4 x) (Ioi 0) :=
      ((integrable_inverseGaussianMeasure_iff μy 4).mp
        ((memLp_id_inverseGaussianMeasure μy 4 1).integrable le_rfl)).integrableOn.congr_fun
        (fun x _ ↦ by dsimp only; rw [smul_eq_mul, id_eq, mul_comm]) measurableSet_Ioi
    have hset : ∫ x in Ioi (0 : ℝ), x * inverseGaussianPDFReal μy 4 x = μy := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [inverseGaussianPDFReal_of_nonpos (not_lt.mp hx), mul_zero]]
      simpa only [integral_inverseGaussianMeasure_eq, smul_eq_mul, id_eq, mul_comm] using
        integral_id_inverseGaussianMeasure hμy (by norm_num : (0 : ℝ) < 4)
    have hcongr : ∀ x, ENNReal.ofReal (x * φ x y) =
        ENNReal.ofReal (mixtAltNegPDFReal (-3 / 2) 1 4 y) *
          ENNReal.ofReal (x * inverseGaussianPDFReal μy 4 x) := fun x ↦ by
      rw [← ENNReal.ofReal_mul (mixtAltNegPDFReal_nonneg _ _ _ _)]
      congr 1; dsimp only [φ, μy]
      rw [show (1 : ℝ) * 4 / (1 + 2 * 4 * y) = 4 / (1 + 8 * y) by ring, one_mul]
      ring
    simp_rw [hcongr]
    rw [lintegral_const_mul _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal hint_ig
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx ↦
        mul_nonneg (le_of_lt hx) (inverseGaussianPDFReal_nonneg _ _ _))),
      hset, ← ENNReal.ofReal_mul (mixtAltNegPDFReal_nonneg _ _ _ _), mul_comm]
  have hint_bound : IntegrableOn
      (fun y ↦ Real.sqrt (4 / (1 + 8 * y)) * mixtAltNegPDFReal (-3 / 2) 1 4 y) (Ioi 0) := by
    refine (hint_mix.integrableOn.const_mul 2).mono'
      (((by fun_prop : Measurable fun y : ℝ ↦ Real.sqrt (4 / (1 + 8 * y))).mul
        (measurable_mixtAltNegPDFReal (-3 / 2) 1 4)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (mixtAltNegPDFReal_nonneg _ _ _ _))]
    have hle : Real.sqrt (4 / (1 + 8 * y)) ≤ 2 := by
      rw [← hsqrt4]; exact Real.sqrt_le_sqrt (div_le_self (by norm_num) (by linarith))
    exact mul_le_mul_of_nonneg_right hle (mixtAltNegPDFReal_nonneg _ _ _ _)
  have hmean_lt :
      ∫ y in Ioi (0 : ℝ), Real.sqrt (4 / (1 + 8 * y)) * mixtAltNegPDFReal (-3 / 2) 1 4 y < 2 := by
    have htwo : ∫ y in Ioi (0 : ℝ), 2 * mixtAltNegPDFReal (-3 / 2) 1 4 y = 2 := by
      rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        rw [mixtAltNegPDFReal_def, ite_eq_right fun h ↦ hy h.2.2.2], hmix_eq,
        integral_mixtNegPDFReal_eq_one (by norm_num) (by norm_num) (by norm_num), mul_one]
    have hint_sub : IntegrableOn
        (fun y ↦ 2 * mixtAltNegPDFReal (-3 / 2) 1 4 y -
          Real.sqrt (4 / (1 + 8 * y)) * mixtAltNegPDFReal (-3 / 2) 1 4 y) (Ioi 0) :=
      (hint_mix.integrableOn.const_mul 2).sub hint_bound
    have hint_diff : IntegrableOn (fun y ↦
        (2 - Real.sqrt (4 / (1 + 8 * y))) * mixtAltNegPDFReal (-3 / 2) 1 4 y) (Ioi 0) :=
      hint_sub.congr_fun (fun y _ ↦ by ring) measurableSet_Ioi
    have hpos_pt : ∀ y ∈ Ioi (0 : ℝ),
        0 < (2 - Real.sqrt (4 / (1 + 8 * y))) * mixtAltNegPDFReal (-3 / 2) 1 4 y :=
      fun y (hy : 0 < y) ↦ by
        have hlt : Real.sqrt (4 / (1 + 8 * y)) < 2 := by
          rw [← hsqrt4]
          exact Real.sqrt_lt_sqrt (by positivity) (div_lt_self (by norm_num) (by linarith))
        have hZ : 0 < mixtAltNegConst (-3 / 2) 1 4 := by
          rw [mixtAltNegConst_eq_mixtNegConst (-3 / 2) one_pos (by norm_num)]
          exact mixtNegConst_pos (hp := by norm_num)
            (ha := by rw [gigParamA_def]; norm_num)
            (hb := by rw [gigParamB_def]; norm_num)
        have hmix_pos : 0 < mixtAltNegPDFReal (-3 / 2) 1 4 y := by
          rw [mixtAltNegPDFReal_def, ite_eq_left ⟨one_pos, by norm_num, by norm_num, hy⟩]
          exact mul_pos (mul_pos (one_div_pos.mpr hZ) (Real.rpow_pos_of_pos hy _)) (Real.exp_pos _)
        exact mul_pos (sub_pos.mpr hlt) hmix_pos
    have hdiff_pos : 0 < ∫ y in Ioi (0 : ℝ),
        (2 - Real.sqrt (4 / (1 + 8 * y))) * mixtAltNegPDFReal (-3 / 2) 1 4 y := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy ↦ (hpos_pt y hy).le))
        hint_diff,
        show Function.support (fun y ↦
          (2 - Real.sqrt (4 / (1 + 8 * y))) * mixtAltNegPDFReal (-3 / 2) 1 4 y) ∩ Ioi 0 =
          Ioi 0 from by ext y; exact ⟨fun h ↦ h.2, fun hy ↦ ⟨(hpos_pt y hy).ne', hy⟩⟩,
        Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    have hsplit : ∫ y in Ioi (0 : ℝ),
        (2 - Real.sqrt (4 / (1 + 8 * y))) * mixtAltNegPDFReal (-3 / 2) 1 4 y =
        (∫ y in Ioi (0 : ℝ), 2 * mixtAltNegPDFReal (-3 / 2) 1 4 y) -
          ∫ y in Ioi (0 : ℝ), Real.sqrt (4 / (1 + 8 * y)) * mixtAltNegPDFReal (-3 / 2) 1 4 y := by
      rw [← integral_sub (hint_mix.integrableOn.const_mul 2) hint_bound]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by ring
    linarith
  have hton_lhs :
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x * gigAltPDFReal (-3 / 2) 1 4 x) =
        ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (x * φ x y) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [hAll x hx, ← integral_const_mul x, ofReal_integral_eq_lintegral_ofReal (hint_y x hx)
      (ae_of_all _ fun y ↦ mul_nonneg hx.le (mul_nonneg (inverseGaussianPDFReal_nonneg _ _ _)
        (mixtAltNegPDFReal_nonneg _ _ _ _)))]
  have hrhs_val :
      (∫⁻ y in Ioi (0 : ℝ), ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x * φ x y)) =
        ENNReal.ofReal (∫ y in Ioi (0 : ℝ),
          Real.sqrt (4 / (1 + 8 * y)) * mixtAltNegPDFReal (-3 / 2) 1 4 y) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi hrhs_inner,
      ofReal_integral_eq_lintegral_ofReal hint_bound
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y _ ↦
          mul_nonneg (Real.sqrt_nonneg _) (mixtAltNegPDFReal_nonneg _ _ _ _)))]
  have hEq := hlhs_val.symm.trans (hton_lhs.trans (hton.trans hrhs_val))
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hmean_lt |>.ne' hEq

/-- **Erratum 5 (Appendix B.3, line 843; Section 4 in the authors' appendix roadmap)**: at
`p = -1, a = 1, b = 4`, the printed joint formula `zrPaperJointUnnorm` has first marginal
`GIG(-1, 4, 1)` instead of `GIG(-1, 1, 4)`, differing in mean by a factor of `4`. -/
theorem erratum_5_zr_swapped_parameters :
    (zrPaperJointMeasure (-1) 1 4).fst = gigMeasure (-1) 4 1 ∧
      ∫ x, x ∂(zrPaperJointMeasure (-1) 1 4).fst < ∫ x, x ∂gigMeasure (-1) 1 4 ∧
      (zrPaperJointMeasure (-1) 1 4).fst ≠ gigMeasure (-1) 1 4 := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hmarg : (zrPaperJointMeasure (-1) 1 4).fst = gigMeasure (-1) 4 1 :=
    zrPaperJointMeasure_marginal_fst (-1) one_pos (by norm_num)
  have hm1 : ∫ x, x ∂gigMeasure (-1) 4 1 =
      (1 / 2) * (Real.besselK 0 2 / Real.besselK (-1) 2) := by
    rw [integral_id_gigMeasure (-1) (by norm_num : (0 : ℝ) < 4) one_pos,
      show (-1 + 1 : ℝ) = 0 by ring, show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), show (4 : ℝ) * 1 = 4 by norm_num, hsqrt4]
    ring
  have hm2 : ∫ x, x ∂gigMeasure (-1) 1 4 =
      2 * (Real.besselK 0 2 / Real.besselK (-1) 2) := by
    rw [integral_id_gigMeasure (-1) one_pos (by norm_num : (0 : ℝ) < 4),
      show (-1 + 1 : ℝ) = 0 by ring, show (4 : ℝ) / 1 = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two, show (1 : ℝ) * 4 = 4 by norm_num, hsqrt4]
    ring
  have hK : 0 < Real.besselK 0 2 / Real.besselK (-1) 2 :=
    div_pos (Real.besselK_pos 0 two_pos) (Real.besselK_pos (-1) two_pos)
  have hlt : ∫ x, x ∂(zrPaperJointMeasure (-1) 1 4).fst < ∫ x, x ∂gigMeasure (-1) 1 4 := by
    rw [hmarg, hm1, hm2]; linarith
  exact ⟨hmarg, hlt, fun hEq ↦ by rw [hEq] at hlt; exact lt_irrefl _ hlt⟩

/-- **Erratum 5 (Appendix B.3, lines 857 and 865; Section 4 in the authors' appendix roadmap)**:
at `p = -1, a = 1, b = 4`, the printed conditionals `TExp(b / 2, x, ∞)` and
`TInvGamma(-p, a / 2, 0, y)` differ from the true conditionals `TExp(a / 2, x, ∞)` and
`TInvGamma(-p, b / 2, 0, y)`. -/
theorem erratum_5_zr_swapped_conditionals :
    tExpMeasure (4 / 2) 1 ≠ tExpMeasure (1 / 2) 1 ∧
      tInvGammaMeasure (-(-1)) (1 / 2) 0 1 ≠ tInvGammaMeasure (-(-1)) (4 / 2) 0 1 := by
  constructor
  · intro hEq
    have hm := congrArg (fun ν : Measure ℝ ↦ ν (Ioi 2)) hEq
    rw [tExpMeasure_Ioi (by norm_num) (by norm_num : (1 : ℝ) ≤ 2),
      tExpMeasure_Ioi (by norm_num) (by norm_num : (1 : ℝ) ≤ 2)] at hm
    have hlt : Real.exp (-(4 / 2 * (2 - 1))) < Real.exp (-(1 / 2 * (2 - 1))) :=
      Real.exp_lt_exp.mpr (by norm_num)
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr hlt |>.ne hm
  · intro hEq
    have hm := congrArg (fun ν : Measure ℝ ↦ ν (Ioo 0 (1 / 2))) hEq
    have hval (β : ℝ) (hβ : 0 < β) :
        tInvGammaMeasure 1 β 0 1 (Ioo 0 (1 / 2)) = ENNReal.ofReal (Real.exp (-β)) := by
      have hint : IntegrableOn (fun x ↦ tInvGammaKernel 1 β x / tInvGammaNormConst 1 β 0 1)
          (Ioo 0 (1 / 2)) :=
        ((integrableOn_tInvGammaKernel_Ioo_zero 1 hβ (by norm_num)).div_const _)
      have hcongr : ∀ x ∈ Ioo (0 : ℝ) (1 / 2),
          tInvGammaPDF 1 β 0 1 x =
            ENNReal.ofReal (tInvGammaKernel 1 β x / tInvGammaNormConst 1 β 0 1) :=
        fun x hx ↦ by
          rw [tInvGammaPDF_eq_ofReal, tInvGammaPDFReal_of_mem le_rfl one_pos hβ
            ⟨hx.1, hx.2.trans (by norm_num)⟩]
      rw [tInvGammaMeasure_eq_withDensity, withDensity_apply _ measurableSet_Ioo,
        setLIntegral_congr_fun measurableSet_Ioo hcongr,
        ← ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun x ↦ div_nonneg (tInvGammaKernel_nonneg _ _ _)
            (tInvGammaNormConst_pos 1 hβ le_rfl one_pos).le),
        integral_div, ← tInvGammaNormConst_def,
        tInvGammaNormConst_zero_eq 1 hβ (by norm_num),
        tInvGammaNormConst_zero_eq 1 hβ one_pos, div_one,
        Real.upperIncompleteGamma_one_left (by positivity),
        Real.upperIncompleteGamma_one_left hβ.le]
      have hβn : β ^ (-1 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hβ _).ne'
      congr 1
      calc
        β ^ (-1 : ℝ) * Real.exp (-(β / (1 / 2))) / (β ^ (-1 : ℝ) * Real.exp (-β))
          = Real.exp (-(2 * β)) / Real.exp (-β) := by
              rw [show β / (1 / 2) = 2 * β by ring]; field_simp [hβn]
        _ = Real.exp (-β) := by rw [← Real.exp_sub]; congr 1; ring
    rw [show -(-1 : ℝ) = 1 by ring, hval (1 / 2) (by norm_num), hval (4 / 2) (by norm_num)] at hm
    have hlt : Real.exp (-(4 / 2 : ℝ)) < Real.exp (-(1 / 2 : ℝ)) :=
      Real.exp_lt_exp.mpr (by norm_num)
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr hlt |>.ne hm.symm

end Papers.arxiv_2401_00749

end
