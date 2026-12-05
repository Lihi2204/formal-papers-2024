module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qi Zhang, Yi Zhou, Shaofeng Zou,
"Convergence Guarantees for RMSProp and Adam in Generalized-smooth Non-convex Optimization
with Affine Noise Variance", arXiv:2404.01436 (v1), https://arxiv.org/abs/2404.01436v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Papers.arxiv_2404_01436.RMSProp
public import Papers.arxiv_2404_01436.AdamMain
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Tactic

/-!
# Intended-Domain Witnesses and Appendix H Counterexample

This module constructs genuine non-convex stochastic optimization instances on
`EuclideanSpace ℝ (Fin 2)` with unbounded gradients and strictly positive, gradient-dependent
affine noise variance, verifying:

1. Joint intended-domain non-vacuity of the main convergence theorems:
   * `rmsprop_convergence_intended_witness` (Theorem 1 / Theorem 3),
   * `adam_convergence_intended_witness` (Theorem 2 / Theorem 4, with
     `adamC5Repaired`),
   * `adam_convergence_paper_C5_intended_witness` (Theorem 2 / Theorem 4,
     with the paper's verbatim `adamC5Paper` in the regime `1 ≤ 84 D₁ C₁ C₄ (1 - β₁) d`).
2. A compiling counterexample `appendix_H_C5_paper_counterexample` on a genuine non-convex
   stochastic problem satisfying every assumption of Appendix H (`arXiv:2404.01436v1`, Theorem
   4) where the verbatim `adamC5Paper` fails the `≤ 1/2`
   quadratic coefficient bound claimed in Appendix H (evaluating to `> 1 > 1/2`).

## Main declarations

* `Papers.arxiv_2404_01436.witnessObj`: Non-convex, lower-bounded, coordinate-wise
  `(L₀, L₁)`-smooth objective family `f_δ(x) = ∑_{i=1}^2 (δ x_i² / 2 + 2 δ cos(x_i))` on `ℝ²`
  with unbounded gradient.
* `Papers.arxiv_2404_01436.unifHypercube`, `Papers.arxiv_2404_01436.condHypercube`, and
  `Papers.arxiv_2404_01436.witnessGrad`: Filtered Rademacher probability space on `Fin N → Bool`
  and adapted unbiased stochastic gradient oracle with genuinely affine conditional variance
  `≥ 1 + (∂_i f(x_t))² / 4`.
* `Papers.arxiv_2404_01436.rmsprop_convergence_intended_witness`,
  `Papers.arxiv_2404_01436.adam_convergence_intended_witness`, and
  `Papers.arxiv_2404_01436.adam_convergence_paper_C5_intended_witness`: Joint non-vacuity
  witnesses for the main convergence guarantees.
* `Papers.arxiv_2404_01436.appendix_H_C5_paper_counterexample`: Compiling counterexample to the
  `≤ 1/2` quadratic coefficient inequality in Appendix H (`arXiv:2404.01436v1`) under the
  verbatim `C₅ = adamC5Paper`.

## Source correspondence

* Non-vacuity witnesses for Theorem 1 / Theorem 3 and Theorem 2 / Theorem 4
* Counterexample for `README.md#formalization-notes` (Appendix H `\label{proof:theorem2}`
  constant `C₅`)
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2404_01436

/-! ### 1. Non-convex Objective Family on `EuclideanSpace ℝ (Fin 2)` -/

/-- Non-convex, lower-bounded objective family on `ℝ²` with unbounded gradient:
`f_δ(x) = ∑ i : Fin 2, (δ * (x i)^2 / 2 + 2 * δ * cos (x i))`. -/
noncomputable def witnessObj (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin 2, (δ * (x i) ^ 2 / 2 + 2 * δ * Real.cos (x i))

theorem witnessObj_def (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    witnessObj δ x = ∑ i : Fin 2, (δ * (x i) ^ 2 / 2 + 2 * δ * Real.cos (x i)) := rfl

/-- Exact Fréchet gradient of `witnessObj δ`: `∂_i f_δ(x) = δ * x_i - 2 * δ * sin (x_i)`. -/
theorem hasGradientAt_witnessObj (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (witnessObj δ)
      (toEuclid fun i => δ * x i - 2 * δ * Real.sin (x i)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcoord : ∀ i : Fin 2,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) =>
          δ * (y i) ^ 2 / 2 + 2 * δ * Real.cos (y i))
        ((δ * x i - 2 * δ * Real.sin (x i)) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
    intro i
    have h1 : HasDerivAt (fun t : ℝ => δ * t ^ 2 / 2) (δ * x i) (x i) := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x i) (x i) := by
        simpa [pow_one] using hasDerivAt_pow 2 (x i)
      convert ((hsq.const_mul δ).div_const 2) using 1
      ring
    have h2 : HasDerivAt (fun t : ℝ => 2 * δ * Real.cos t) (-(2 * δ * Real.sin (x i))) (x i) := by
      simpa [mul_neg] using (Real.hasDerivAt_cos (x i)).const_mul (2 * δ)
    have hsum : HasDerivAt (fun t : ℝ => δ * t ^ 2 / 2 + 2 * δ * Real.cos t)
        (δ * x i - 2 * δ * Real.sin (x i)) (x i) := by
      simpa [sub_eq_add_neg] using h1.fun_add h2
    exact hsum.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have htot := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 2)))
    (fun i _ => hcoord i)
  have hdual : (∑ i : Fin 2, (δ * x i - 2 * δ * Real.sin (x i)) • EuclideanSpace.proj (𝕜 := ℝ) i) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (toEuclid fun i => δ * x i - 2 * δ * Real.sin (x i)) := by
    ext v
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, inner_eq_sum_mul, toEuclid_apply]
    rfl
  rw [hdual] at htot
  exact htot

theorem gradient_witnessObj (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (witnessObj δ) x = toEuclid fun i => δ * x i - 2 * δ * Real.sin (x i) :=
  (hasGradientAt_witnessObj δ x).gradient

@[simp]
theorem gradient_witnessObj_apply (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    gradient (witnessObj δ) x i = δ * x i - 2 * δ * Real.sin (x i) := by
  rw [gradient_witnessObj, toEuclid_apply]

theorem differentiable_witnessObj (δ : ℝ) : Differentiable ℝ (witnessObj δ) :=
  fun x => (hasGradientAt_witnessObj δ x).differentiableAt

/-- For `δ > 0`, `witnessObj δ` is bounded below by `-4 * δ`. -/
theorem isBoundedBelow_witnessObj {δ : ℝ} (hδ : 0 < δ) : IsBoundedBelow (witnessObj δ) := by
  refine ⟨-4 * δ, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hterm : ∀ i : Fin 2, -2 * δ ≤ δ * (x i) ^ 2 / 2 + 2 * δ * Real.cos (x i) := fun i => by
    have hsq : 0 ≤ δ * (x i) ^ 2 / 2 := by positivity
    have hcos : -1 ≤ Real.cos (x i) := Real.neg_one_le_cos (x i)
    nlinarith
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2))) fun i _ => hterm i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hsum
  rw [witnessObj_def]
  linarith

/-- For `0 < δ`, `3 * √2 * δ ≤ L₀`, and `0 ≤ L₁`, `witnessObj δ` is coordinate-wise
`(L₀, L₁)`-smooth. -/
theorem isCoordGeneralizedSmooth_witnessObj {δ L₀ L₁ : ℝ}
    (hδ : 0 < δ) (hL₀ : 3 * Real.sqrt 2 * δ ≤ L₀) (hL₁ : 0 ≤ L₁) :
    IsCoordGeneralizedSmooth L₀ L₁ (witnessObj δ) := by
  refine ⟨differentiable_witnessObj δ, fun x y i => ?_⟩
  rw [gradient_witnessObj_apply, gradient_witnessObj_apply]
  have hdiff : δ * x i - 2 * δ * Real.sin (x i) - (δ * y i - 2 * δ * Real.sin (y i)) =
      δ * (x i - y i) - 2 * δ * (Real.sin (x i) - Real.sin (y i)) := by ring
  rw [hdiff]
  have htri : |δ * (x i - y i) - 2 * δ * (Real.sin (x i) - Real.sin (y i))| ≤
      |δ * (x i - y i)| + |2 * δ * (Real.sin (x i) - Real.sin (y i))| := abs_sub _ _
  have habs1 : |δ * (x i - y i)| = δ * |x i - y i| := by
    rw [abs_mul, abs_of_pos hδ]
  have habs2 : |2 * δ * (Real.sin (x i) - Real.sin (y i))| ≤ 2 * δ * |x i - y i| := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * δ)]
    exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le (x i) (y i)) (by positivity)
  have hcoord_le : |x i - y i| ≤ ‖x - y‖ := by
    simpa [PiLp.sub_apply] using abs_apply_le_norm (x - y) i
  have h3δ : 3 * δ ≤ L₀ / Real.sqrt (2 : ℝ) := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    linarith
  have hcoeff : 3 * δ ≤ L₀ / Real.sqrt ((2 : ℕ) : ℝ) + L₁ * |δ * x i - 2 * δ * Real.sin (x i)| := by
    have hnn : 0 ≤ L₁ * |δ * x i - 2 * δ * Real.sin (x i)| := mul_nonneg hL₁ (abs_nonneg _)
    norm_num at h3δ ⊢
    linarith
  calc |δ * (x i - y i) - 2 * δ * (Real.sin (x i) - Real.sin (y i))|
      ≤ 3 * δ * |x i - y i| := by linarith
    _ ≤ 3 * δ * ‖x - y‖ := mul_le_mul_of_nonneg_left hcoord_le (by positivity)
    _ ≤ (L₀ / Real.sqrt ((2 : ℕ) : ℝ) + L₁ * |δ * x i - 2 * δ * Real.sin (x i)|) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)

/-- For every `δ > 0`, `witnessObj δ` is strictly non-convex on `ℝ²`. -/
theorem not_convexOn_witnessObj {δ : ℝ} (hδ : 0 < δ) :
    ¬ ConvexOn ℝ Set.univ (witnessObj δ) := by
  intro hconv
  let x₀ : EuclideanSpace ℝ (Fin 2) := toEuclid ![Real.pi / 2, 0]
  let x₁ : EuclideanSpace ℝ (Fin 2) := toEuclid ![-(Real.pi / 2), 0]
  have hineq := hconv.2 (Set.mem_univ x₀) (Set.mem_univ x₁)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hmid : (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • x₁ = 0 := by
    ext i
    fin_cases i <;> simp [x₀, x₁]
  rw [hmid] at hineq
  have hf0 : witnessObj δ 0 = 4 * δ := by
    simp [witnessObj]
    ring
  have hfx₀ : witnessObj δ x₀ = δ * (Real.pi ^ 2 / 8 + 2) := by
    simp [witnessObj, Fin.sum_univ_two, x₀, Real.cos_pi_div_two]
    ring
  have hfx₁ : witnessObj δ x₁ = δ * (Real.pi ^ 2 / 8 + 2) := by
    simp [witnessObj, Fin.sum_univ_two, x₁, Real.cos_neg, Real.cos_pi_div_two]
    ring
  rw [hf0, hfx₀, hfx₁] at hineq
  simp only [smul_eq_mul] at hineq
  have hpi : Real.pi ^ 2 < 16 := by
    nlinarith [Real.pi_pos, Real.pi_lt_four]
  nlinarith

/-- For every `δ > 0`, `witnessObj δ` has unbounded gradient on `ℝ²`. -/
theorem unbounded_gradient_witnessObj {δ : ℝ} (hδ : 0 < δ) (M : ℝ) :
    ∃ x : EuclideanSpace ℝ (Fin 2), M ≤ ‖gradient (witnessObj δ) x‖ := by
  refine ⟨toEuclid ![max M 0 / δ + 2, 0], ?_⟩
  have h0 : |gradient (witnessObj δ) (toEuclid ![max M 0 / δ + 2, 0]) 0| ≤
      ‖gradient (witnessObj δ) (toEuclid ![max M 0 / δ + 2, 0])‖ :=
    abs_apply_le_norm _ 0
  have hval : gradient (witnessObj δ) (toEuclid ![max M 0 / δ + 2, 0]) 0 =
      max M 0 + 2 * δ * (1 - Real.sin (max M 0 / δ + 2)) := by
    simp only [gradient_witnessObj_apply, toEuclid_apply, Matrix.cons_val_zero]
    field_simp [hδ.ne']
    ring
  have hge : M ≤ gradient (witnessObj δ) (toEuclid ![max M 0 / δ + 2, 0]) 0 := by
    rw [hval]
    have hsin : Real.sin (max M 0 / δ + 2) ≤ 1 := Real.sin_le_one _
    have hmax : M ≤ max M 0 := le_max_left M 0
    nlinarith
  exact le_trans hge (le_trans (le_abs_self _) h0)

/-- At the initial point `x₁ = (π, π)`, `witnessObj δ` has strictly nonzero gradient
`‖∇ f_δ(x₁)‖ = √2 * δ * π > 0`. -/
theorem norm_gradient_witnessObj_pi {δ : ℝ} (hδ : 0 < δ) :
    0 < ‖gradient (witnessObj δ) (toEuclid fun _ => Real.pi)‖ := by
  have h0 : gradient (witnessObj δ) (toEuclid fun _ => Real.pi) 0 = δ * Real.pi := by
    simp [Real.sin_pi]
  have hpos : 0 < δ * Real.pi := mul_pos hδ Real.pi_pos
  have hle := abs_apply_le_norm (gradient (witnessObj δ) (toEuclid fun _ => Real.pi)) 0
  rw [h0, abs_of_pos hpos] at hle
  linarith

/-! ### 2. Filtered Rademacher Probability Space and Affine-Variance Gradient Oracle -/

/-- Uniform probability measure on the binary hypercube `Fin N → Bool`. -/
noncomputable def unifHypercube (N : ℕ) : Measure (Fin N → Bool) :=
  ((Fintype.card (Fin N → Bool) : ENNReal)⁻¹) • Measure.count

/-- `unifHypercube N` is a probability measure on `Fin N → Bool`. -/
theorem isProbabilityMeasure_unifHypercube (N : ℕ) :
    IsProbabilityMeasure (unifHypercube N) := by
  constructor
  rw [unifHypercube, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.count_apply_finite _ Set.finite_univ, Set.Finite.toFinset_univ, Finset.card_univ]
  exact ENNReal.inv_mul_cancel
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

/-- Bochner integral against `unifHypercube N` is the uniform average over `Fin N → Bool`. -/
theorem integral_unifHypercube (N : ℕ) (Z : (Fin N → Bool) → ℝ) :
    ∫ ω, Z ω ∂(unifHypercube N) =
      (Fintype.card (Fin N → Bool) : ℝ)⁻¹ * ∑ ω : Fin N → Bool, Z ω := by
  rw [unifHypercube, integral_smul_measure, integral_count, smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Prefix-patching map fixing coordinates `j < t - 1` from `ω` and resampling `j ≥ t - 1` from
`ω'`. -/
def patch (N t : ℕ) (ω ω' : Fin N → Bool) : Fin N → Bool :=
  fun j => if j.1 < t - 1 then ω j else ω' j

/-- Regular conditional distribution given the filtration `ℱ_t = σ(ω_0, ..., ω_{t-2})`. -/
noncomputable def condHypercube (N t : ℕ) (ω : Fin N → Bool) : Measure (Fin N → Bool) :=
  (unifHypercube N).map (patch N t ω)

theorem isProbabilityMeasure_condHypercube (N t : ℕ) (ω : Fin N → Bool) :
    IsProbabilityMeasure (condHypercube N t ω) := by
  constructor
  rw [condHypercube, Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
    Set.preimage_univ]
  exact (isProbabilityMeasure_unifHypercube N).measure_univ

/-- Conditional expectation under `condHypercube N t ω` averages `Z (patch N t ω ω'')`
over `ω''`. -/
theorem integral_condHypercube (N t : ℕ) (ω : Fin N → Bool) (Z : (Fin N → Bool) → ℝ) :
    ∫ ω', Z ω' ∂(condHypercube N t ω) =
      (Fintype.card (Fin N → Bool) : ℝ)⁻¹ * ∑ ω'' : Fin N → Bool, Z (patch N t ω ω'') := by
  rw [condHypercube,
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable Z).aestronglyMeasurable,
    integral_unifHypercube]

/-- Law of total expectation (tower property) for `(unifHypercube N, condHypercube N t)`. -/
theorem tower_condHypercube (N t : ℕ) (Z : (Fin N → Bool) → ℝ) :
    ∫ ω, (∫ ω', Z ω' ∂(condHypercube N t ω)) ∂(unifHypercube N) =
      ∫ ω, Z ω ∂(unifHypercube N) := by
  simp_rw [integral_condHypercube]
  rw [integral_unifHypercube, integral_unifHypercube]
  rw [← Finset.mul_sum]
  set c : ℝ := (Fintype.card (Fin N → Bool) : ℝ)
  have hc_pos : 0 < c := Nat.cast_pos.mpr Fintype.card_pos
  have heq : ∑ ω : Fin N → Bool, ∑ ω' : Fin N → Bool, Z (patch N t ω ω') =
      c * ∑ ω : Fin N → Bool, Z ω := by
    let e : ((Fin N → Bool) × (Fin N → Bool)) ≃ ((Fin N → Bool) × (Fin N → Bool)) :=
      { toFun := fun p => (patch N t p.1 p.2, patch N t p.2 p.1)
        invFun := fun p => (patch N t p.1 p.2, patch N t p.2 p.1)
        left_inv := fun ⟨a, b⟩ => by
          ext j <;> simp only [patch] <;> split_ifs <;> rfl
        right_inv := fun ⟨a, b⟩ => by
          ext j <;> simp only [patch] <;> split_ifs <;> rfl }
    calc ∑ ω : Fin N → Bool, ∑ ω' : Fin N → Bool, Z (patch N t ω ω')
        = ∑ p : (Fin N → Bool) × (Fin N → Bool), Z (e p).1 := by
            rw [Fintype.sum_prod_type]; rfl
      _ = ∑ p : (Fin N → Bool) × (Fin N → Bool), Z p.1 :=
            Equiv.sum_comp e (fun p => Z p.1)
      _ = ∑ ω : Fin N → Bool, ∑ _ : Fin N → Bool, Z ω := by
            rw [Fintype.sum_prod_type]
      _ = c * ∑ ω : Fin N → Bool, Z ω := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c, Finset.mul_sum]
  rw [heq]
  field_simp [hc_pos.ne']

/-- Rademacher sign `{±1}` at coordinate `idx : Fin N`. -/
def rademacherSign {N : ℕ} (idx : Fin N) (ω : Fin N → Bool) : ℝ :=
  if ω idx then 1 else -1

theorem rademacherSign_sq {N : ℕ} (idx : Fin N) (ω : Fin N → Bool) :
    (rademacherSign idx ω) ^ 2 = 1 := by
  unfold rademacherSign
  cases ω idx <;> norm_num

theorem sum_rademacherSign {N : ℕ} (idx : Fin N) :
    ∑ ω : Fin N → Bool, rademacherSign idx ω = 0 := by
  let flip : (Fin N → Bool) ≃ (Fin N → Bool) :=
    { toFun := fun ω => Function.update ω idx (!ω idx)
      invFun := fun ω => Function.update ω idx (!ω idx)
      left_inv := fun ω => by
        ext j
        by_cases h : j = idx
        · subst h; simp
        · simp [Function.update_of_ne h]
      right_inv := fun ω => by
        ext j
        by_cases h : j = idx
        · subst h; simp
        · simp [Function.update_of_ne h] }
  have hneg : ∀ ω : Fin N → Bool, rademacherSign idx (flip ω) = -rademacherSign idx ω := by
    intro ω
    change (if Function.update ω idx (!ω idx) idx = true then (1 : ℝ) else -1) =
      -(if ω idx = true then (1 : ℝ) else -1)
    rw [Function.update_self]
    cases ω idx <;> norm_num
  have hsum : ∑ ω : Fin N → Bool, rademacherSign idx (flip ω) =
      ∑ ω : Fin N → Bool, rademacherSign idx ω :=
    Equiv.sum_comp flip (rademacherSign idx)
  simp_rw [hneg, Finset.sum_neg_distrib] at hsum
  linarith

/-- Recursive prefix construction of an adapted stochastic gradient oracle with genuine
coordinate-wise affine noise variance on `Fin N → Bool`. -/
noncomputable def witnessGradPrefix (N : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (η β₁ β₂ ζ : ℝ) (x₁ v₀ : EuclideanSpace ℝ (Fin 2))
    (ω : Fin N → Bool) : ℕ → ℕ → EuclideanSpace ℝ (Fin 2)
  | 0, _ => 0
  | n + 1, s =>
    if s ≤ n then witnessGradPrefix N f η β₁ β₂ ζ x₁ v₀ ω n s
    else if s = n + 1 then
      let x := adamIter η β₁ β₂ ζ x₁ v₀ (witnessGradPrefix N f η β₁ β₂ ζ x₁ v₀ ω n) (n + 1)
      let grad := gradient f x
      if h : n < N then
        let ξ := rademacherSign ⟨n, h⟩ ω
        toEuclid fun i => grad i + ξ * (1 + (1 / 2) * |grad i|)
      else grad
    else 0

/-- Adapted unbiased stochastic gradient oracle `g_t(ω)` on `Fin N → Bool`, carrying Rademacher
affine noise `ξ_t (1 + |∂_i f(x_t)| / 2)` for steps `1 ≤ t ≤ N` and exact gradients for `t > N`. -/
noncomputable def witnessGrad (N : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (η β₁ β₂ ζ : ℝ) (x₁ v₀ : EuclideanSpace ℝ (Fin 2))
    (t : ℕ) (ω : Fin N → Bool) : EuclideanSpace ℝ (Fin 2) :=
  witnessGradPrefix N f η β₁ β₂ ζ x₁ v₀ ω t t

private theorem witnessGradPrefix_eq {N : ℕ} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {η β₁ β₂ ζ : ℝ} {x₁ v₀ : EuclideanSpace ℝ (Fin 2)} {ω : Fin N → Bool} :
    ∀ {n s : ℕ}, s ≤ n →
      witnessGradPrefix N f η β₁ β₂ ζ x₁ v₀ ω n s =
        witnessGrad N f η β₁ β₂ ζ x₁ v₀ s ω := by
  intro n
  induction n with
  | zero =>
    intro s hs
    have : s = 0 := Nat.le_zero.mp hs
    subst this; rfl
  | succ k ih =>
    intro s hs
    rcases Nat.lt_or_eq_of_le hs with hlt | rfl
    · have hle : s ≤ k := Nat.lt_succ_iff.mp hlt
      simp only [witnessGradPrefix, hle, ↓reduceIte]
      exact ih hle
    · rfl

private theorem witnessGradPrefix_congr {N : ℕ} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {η β₁ β₂ ζ : ℝ} {x₁ v₀ : EuclideanSpace ℝ (Fin 2)} :
    ∀ (k : ℕ) {ω₁ ω₂ : Fin N → Bool},
      (∀ j : Fin N, j.1 < k → ω₁ j = ω₂ j) →
      witnessGradPrefix N f η β₁ β₂ ζ x₁ v₀ ω₁ k =
        witnessGradPrefix N f η β₁ β₂ ζ x₁ v₀ ω₂ k := by
  intro k
  induction k with
  | zero =>
    intro ω₁ ω₂ _; rfl
  | succ n ih =>
    intro ω₁ ω₂ hagree
    have hprev := ih (fun j hj => hagree j (Nat.lt_succ_of_lt hj))
    ext s i
    simp only [witnessGradPrefix]
    split_ifs with h1 h2 h3
    · rw [hprev]
    · have hbit : ω₁ ⟨n, h3⟩ = ω₂ ⟨n, h3⟩ := hagree ⟨n, h3⟩ (Nat.lt_succ_self n)
      simp only [hprev, rademacherSign, hbit]
    · rw [hprev]
    · rfl

private theorem witnessGrad_eq_step {N : ℕ} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {η β₁ β₂ ζ : ℝ} {x₁ v₀ : EuclideanSpace ℝ (Fin 2)}
    {t : ℕ} (ht : 1 ≤ t) (ω : Fin N → Bool) :
    witnessGrad N f η β₁ β₂ ζ x₁ v₀ t ω =
      let grad := gradient f (adamIter η β₁ β₂ ζ x₁ v₀
        (fun s => witnessGrad N f η β₁ β₂ ζ x₁ v₀ s ω) t)
      if h : t - 1 < N then
        toEuclid fun i => grad i + rademacherSign ⟨t - 1, h⟩ ω * (1 + (1 / 2) * |grad i|)
      else grad := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hiter : adamIter η β₁ β₂ ζ x₁ v₀
      (witnessGradPrefix N f η β₁ β₂ ζ x₁ v₀ ω n) (n + 1) =
      adamIter η β₁ β₂ ζ x₁ v₀ (fun s => witnessGrad N f η β₁ β₂ ζ x₁ v₀ s ω) (n + 1) :=
    adamIter_congr η β₁ β₂ ζ x₁ v₀ fun s _ hlt =>
      witnessGradPrefix_eq (Nat.lt_succ_iff.mp hlt)
  simp only [witnessGrad, witnessGradPrefix, Nat.add_one_sub_one, Nat.not_succ_le_self,
    ↓reduceIte, hiter]

/-- `witnessGrad` satisfies `IsCoordAffineNoiseVariance` with `D₀ = 2` and `D₁ = 2` for any
objective `f` and algorithm parameters. -/
theorem witnessGrad_isCoordAffineNoiseVariance (N : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (η β₁ β₂ ζ : ℝ) (x₁ v₀ : EuclideanSpace ℝ (Fin 2)) :
    IsCoordAffineNoiseVariance (unifHypercube N) (condHypercube N) f 2 2 η β₁ β₂ ζ x₁ v₀
      (witnessGrad N f η β₁ β₂ ζ x₁ v₀) := by
  have hpast_pt : ∀ {t : ℕ}, 1 ≤ t → ∀ (ω ω'' : Fin N → Bool) (s : ℕ),
      1 ≤ s → s < t →
      witnessGrad N f η β₁ β₂ ζ x₁ v₀ s (patch N t ω ω'') =
        witnessGrad N f η β₁ β₂ ζ x₁ v₀ s ω := by
    intro t _ ω ω'' s _ hst
    have hpre := witnessGradPrefix_congr s (f := f) (η := η) (β₁ := β₁) (β₂ := β₂) (ζ := ζ)
      (x₁ := x₁) (v₀ := v₀) (ω₁ := patch N t ω ω'') (ω₂ := ω) fun j hj => by
        have hlt : j.1 < t - 1 := by omega
        simp [patch, hlt]
    exact congrFun hpre s
  have hiter_patch : ∀ {t : ℕ}, 1 ≤ t → ∀ (ω ω'' : Fin N → Bool),
      adamIter η β₁ β₂ ζ x₁ v₀
        (fun s => witnessGrad N f η β₁ β₂ ζ x₁ v₀ s (patch N t ω ω'')) t =
      adamIter η β₁ β₂ ζ x₁ v₀
        (fun s => witnessGrad N f η β₁ β₂ ζ x₁ v₀ s ω) t := fun ht ω ω'' =>
    adamIter_congr η β₁ β₂ ζ x₁ v₀ fun s hs hst => hpast_pt ht ω ω'' s hs hst
  refine
    { isProb := fun {t} _ ω => isProbabilityMeasure_condHypercube N t ω
      past_fixed := fun ht ω => by
        rw [condHypercube, ae_map_iff (measurable_of_countable _).aemeasurable
          (DiscreteMeasurableSpace.forall_measurableSet _)]
        exact ae_of_all _ fun ω'' s hs hst => hpast_pt ht ω ω'' s hs hst
      measurable_g := fun _ _ => measurable_of_countable _
      integrable_sq_cond := fun {t} _ ω _ => by
        have := isProbabilityMeasure_condHypercube N t ω
        exact Integrable.of_finite
      integrable_sq := fun _ _ => by
        have := isProbabilityMeasure_unifHypercube N
        exact Integrable.of_finite
      tower := fun _ Z _ _ => by
        have := isProbabilityMeasure_unifHypercube N
        exact ⟨Integrable.of_finite, tower_condHypercube N _ Z⟩
      unbiased := fun {t} ht ω i => by
        rw [integral_condHypercube]
        set grad := gradient f (adamIter η β₁ β₂ ζ x₁ v₀
          (fun s => witnessGrad N f η β₁ β₂ ζ x₁ v₀ s ω) t)
        have hcard : (Fintype.card (Fin N → Bool) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        by_cases hN : t - 1 < N
        · have hpt : ∀ ω'' : Fin N → Bool,
              witnessGrad N f η β₁ β₂ ζ x₁ v₀ t (patch N t ω ω'') i =
                grad i + rademacherSign ⟨t - 1, hN⟩ ω'' * (1 + (1 / 2) * |grad i|) := by
            intro ω''
            rw [witnessGrad_eq_step ht (patch N t ω ω'')]
            simp only [hN, ↓reduceDIte, toEuclid_apply, hiter_patch ht ω ω'']
            have hbit : patch N t ω ω'' ⟨t - 1, hN⟩ = ω'' ⟨t - 1, hN⟩ := by simp [patch]
            simp only [rademacherSign, hbit, grad]
          simp_rw [hpt]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_rademacherSign, zero_mul, add_zero,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [hcard]
        · have hpt : ∀ ω'' : Fin N → Bool,
              witnessGrad N f η β₁ β₂ ζ x₁ v₀ t (patch N t ω ω'') i = grad i := by
            intro ω''
            rw [witnessGrad_eq_step ht (patch N t ω ω'')]
            simp only [hN, ↓reduceDIte, hiter_patch ht ω ω'', grad]
          simp_rw [hpt]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [hcard]
      affine_variance := fun {t} ht ω i => by
        rw [integral_condHypercube]
        set grad := gradient f (adamIter η β₁ β₂ ζ x₁ v₀
          (fun s => witnessGrad N f η β₁ β₂ ζ x₁ v₀ s ω) t)
        have hcard : (Fintype.card (Fin N → Bool) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        by_cases hN : t - 1 < N
        · have hpt : ∀ ω'' : Fin N → Bool,
              (witnessGrad N f η β₁ β₂ ζ x₁ v₀ t (patch N t ω ω'') i) ^ 2 =
                ((grad i) ^ 2 + (1 + (1 / 2) * |grad i|) ^ 2) +
                  rademacherSign ⟨t - 1, hN⟩ ω'' *
                    (2 * grad i * (1 + (1 / 2) * |grad i|)) := by
            intro ω''
            rw [witnessGrad_eq_step ht (patch N t ω ω'')]
            simp only [hN, ↓reduceDIte, toEuclid_apply, hiter_patch ht ω ω'']
            have hbit : patch N t ω ω'' ⟨t - 1, hN⟩ = ω'' ⟨t - 1, hN⟩ := by simp [patch]
            have hsq1 : (rademacherSign ⟨t - 1, hN⟩ ω'') ^ 2 = 1 :=
              rademacherSign_sq ⟨t - 1, hN⟩ ω''
            have hrad : rademacherSign ⟨t - 1, hN⟩ (patch N t ω ω'') =
                rademacherSign ⟨t - 1, hN⟩ ω'' := by simp only [rademacherSign, hbit]
            rw [hrad]
            change (grad i + rademacherSign ⟨t - 1, hN⟩ ω'' * (1 + (1 / 2) * |grad i|)) ^ 2 = _
            nlinarith [hsq1]
          simp_rw [hpt]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_rademacherSign, zero_mul, add_zero,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            show (Fintype.card (Fin N → Bool) : ℝ)⁻¹ *
                ((Fintype.card (Fin N → Bool) : ℝ) *
                  ((grad i) ^ 2 + (1 + (1 / 2) * |grad i|) ^ 2)) =
              (grad i) ^ 2 + (1 + (1 / 2) * |grad i|) ^ 2 by field_simp [hcard]]
          have hsq_abs : |grad i| ^ 2 = (grad i) ^ 2 := sq_abs _
          have ham : (1 + (1 / 2) * |grad i|) ^ 2 ≤ 2 + (1 / 2) * (grad i) ^ 2 := by
            nlinarith [sq_nonneg (1 - (1 / 2) * |grad i|), hsq_abs]
          nlinarith [sq_nonneg (grad i)]
        · have hpt : ∀ ω'' : Fin N → Bool,
              (witnessGrad N f η β₁ β₂ ζ x₁ v₀ t (patch N t ω ω'') i) ^ 2 = (grad i) ^ 2 := by
            intro ω''
            rw [witnessGrad_eq_step ht (patch N t ω ω'')]
            simp only [hN, ↓reduceDIte, hiter_patch ht ω ω'', grad]
          simp_rw [hpt]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            show (Fintype.card (Fin N → Bool) : ℝ)⁻¹ *
                ((Fintype.card (Fin N → Bool) : ℝ) * (grad i) ^ 2) =
              (grad i) ^ 2 by field_simp [hcard]]
          nlinarith [sq_nonneg (grad i)] }

/-- For every active step `1 ≤ t ≤ N`, `witnessGrad` has strictly positive, genuinely
gradient-dependent conditional variance `≥ 1 + (∂_i f(x_t))² / 4`. -/
theorem witnessGrad_cond_variance_ge (N : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (η β₁ β₂ ζ : ℝ) (x₁ v₀ : EuclideanSpace ℝ (Fin 2))
    {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ N) (ω : Fin N → Bool) (i : Fin 2) :
    1 + (1 / 4 : ℝ) *
        (gradient f (adamIter η β₁ β₂ ζ x₁ v₀
          (fun s => witnessGrad N f η β₁ β₂ ζ x₁ v₀ s ω) t) i) ^ 2 ≤
      ∫ ω', (witnessGrad N f η β₁ β₂ ζ x₁ v₀ t ω' i -
          gradient f (adamIter η β₁ β₂ ζ x₁ v₀
            (fun s => witnessGrad N f η β₁ β₂ ζ x₁ v₀ s ω) t) i) ^ 2 ∂(condHypercube N t ω) := by
  have hN : t - 1 < N := by omega
  have hcard : (Fintype.card (Fin N → Bool) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [integral_condHypercube]
  set grad := gradient f (adamIter η β₁ β₂ ζ x₁ v₀
    (fun s => witnessGrad N f η β₁ β₂ ζ x₁ v₀ s ω) t)
  have hpt : ∀ ω'' : Fin N → Bool,
      (witnessGrad N f η β₁ β₂ ζ x₁ v₀ t (patch N t ω ω'') i - grad i) ^ 2 =
        (1 + (1 / 2) * |grad i|) ^ 2 := by
    intro ω''
    have hiter : adamIter η β₁ β₂ ζ x₁ v₀
        (fun s => witnessGrad N f η β₁ β₂ ζ x₁ v₀ s (patch N t ω ω'')) t =
        adamIter η β₁ β₂ ζ x₁ v₀ (fun s => witnessGrad N f η β₁ β₂ ζ x₁ v₀ s ω) t :=
      adamIter_congr η β₁ β₂ ζ x₁ v₀ fun s _ hst => by
        have hpre := witnessGradPrefix_congr s (f := f) (η := η) (β₁ := β₁) (β₂ := β₂) (ζ := ζ)
          (x₁ := x₁) (v₀ := v₀) (ω₁ := patch N t ω ω'') (ω₂ := ω) fun j hj => by
            have hlt : j.1 < t - 1 := by omega
            simp [patch, hlt]
        exact congrFun hpre s
    rw [witnessGrad_eq_step ht1 (patch N t ω ω'')]
    simp only [hN, ↓reduceDIte, toEuclid_apply, hiter]
    have hbit : patch N t ω ω'' ⟨t - 1, hN⟩ = ω'' ⟨t - 1, hN⟩ := by simp [patch]
    have hsq1 : (rademacherSign ⟨t - 1, hN⟩ ω'') ^ 2 = 1 := rademacherSign_sq ⟨t - 1, hN⟩ ω''
    have hrad : rademacherSign ⟨t - 1, hN⟩ (patch N t ω ω'') =
        rademacherSign ⟨t - 1, hN⟩ ω'' := by simp only [rademacherSign, hbit]
    rw [hrad]
    change (grad i + rademacherSign ⟨t - 1, hN⟩ ω'' * (1 + (1 / 2) * |grad i|) - grad i) ^ 2 = _
    have : grad i + rademacherSign ⟨t - 1, hN⟩ ω'' * (1 + (1 / 2) * |grad i|) - grad i =
        rademacherSign ⟨t - 1, hN⟩ ω'' * (1 + (1 / 2) * |grad i|) := by ring
    rw [this, mul_pow, hsq1, one_mul]
  simp_rw [hpt]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    show (Fintype.card (Fin N → Bool) : ℝ)⁻¹ *
        ((Fintype.card (Fin N → Bool) : ℝ) * (1 + (1 / 2) * |grad i|) ^ 2) =
      (1 + (1 / 2) * |grad i|) ^ 2 by field_simp [hcard]]
  have hsq_abs : |grad i| ^ 2 = (grad i) ^ 2 := sq_abs _
  nlinarith [abs_nonneg (grad i), hsq_abs]

/-! ### 3. Elementary Parameter Bounds for `β₁ = 1 / 2` -/

private lemma adam_params_half_bounds {β₂ : ℝ} (hβ₂_lo : (99 / 100 : ℝ) ^ 2 < β₂) (hβ₂1 : β₂ < 1) :
    (1 / 2 : ℝ) < Real.sqrt β₂ ∧
      (49 / 99 : ℝ) < adamC1 (1 / 2) β₂ ∧
      adamC1 (1 / 2) β₂ < 1 / 2 ∧
      (3 / 4 : ℝ) < adamC2 (1 / 2) β₂ ∧
      adamC2 (1 / 2) β₂ < 1 ∧
      (49 / 99 : ℝ) < 1 - (1 / 2 : ℝ) / Real.sqrt (Real.sqrt β₂) ∧
      1 - (1 / 2 : ℝ) / Real.sqrt (Real.sqrt β₂) < 1 / 2 := by
  have hβ₂ : 0 < β₂ := by nlinarith
  have hsβ₂_lo : (99 / 100 : ℝ) < Real.sqrt β₂ := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 99 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) hβ₂_lo
  have hsβ₂_hi : Real.sqrt β₂ < 1 := by
    simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt hβ₂.le hβ₂1
  have h4_lo : Real.sqrt β₂ < Real.sqrt (Real.sqrt β₂) := by
    nlinarith [Real.sq_sqrt (Real.sqrt_nonneg β₂), Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hβ₂)]
  have h4_hi : Real.sqrt (Real.sqrt β₂) < 1 := by
    simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt (Real.sqrt_nonneg β₂) hsβ₂_hi
  have hC₁_lo : (49 / 99 : ℝ) < adamC1 (1 / 2) β₂ := by
    rw [adamC1_def]
    have : (1 / 2 : ℝ) / Real.sqrt β₂ < (1 / 2 : ℝ) / (99 / 100) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hsβ₂_lo
    linarith
  have hC₁_hi : adamC1 (1 / 2) β₂ < 1 / 2 := by
    rw [adamC1_def]
    have : (1 / 2 : ℝ) < (1 / 2 : ℝ) / Real.sqrt β₂ := by
      rw [lt_div_iff₀ (by linarith)]; linarith
    linarith
  have hC₂_lo : (3 / 4 : ℝ) < adamC2 (1 / 2) β₂ := by
    rw [adamC2_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    refine Real.sqrt_lt_sqrt (by norm_num) ?_
    have : (1 / 2 : ℝ) ^ 2 / β₂ < (1 / 2 : ℝ) ^ 2 / (99 / 100) ^ 2 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hβ₂_lo
    linarith
  have hC₂_hi : adamC2 (1 / 2) β₂ < 1 := adamC2_lt_one (by norm_num) hβ₂
  have h4b_lo : (49 / 99 : ℝ) < 1 - (1 / 2 : ℝ) / Real.sqrt (Real.sqrt β₂) := by
    have : (1 / 2 : ℝ) / Real.sqrt (Real.sqrt β₂) < (1 / 2 : ℝ) / Real.sqrt β₂ :=
      div_lt_div_of_pos_left (by norm_num) (by linarith) h4_lo
    rw [adamC1_def] at hC₁_lo; linarith
  have h4b_hi : 1 - (1 / 2 : ℝ) / Real.sqrt (Real.sqrt β₂) < 1 / 2 := by
    have : (1 / 2 : ℝ) < (1 / 2 : ℝ) / Real.sqrt (Real.sqrt β₂) := by
      rw [lt_div_iff₀ (by linarith)]; linarith
    linarith
  exact ⟨by linarith, hC₁_lo, hC₁_hi, hC₂_lo, hC₂_hi, h4b_lo, h4b_hi⟩

private lemma adamLambda4_pos_aux {d : ℕ} {L₁ D₁ β₁ β₂ α₀ : ℝ}
    (hd : 0 < d) (hL₁ : 0 < L₁) (hD₁ : 0 < D₁) (hβ₁ : 0 < β₁)
    (hβ : β₁ < Real.sqrt β₂) (hβ₂1 : β₂ < 1) (hα₀ : 0 < α₀) :
    0 < adamLambda4 d L₁ D₁ β₁ β₂ α₀ := by
  have hβ₂ : 0 < β₂ := Real.sqrt_pos.mp (lt_trans hβ₁ hβ)
  have hC₁ : 0 < adamC1 β₁ β₂ := adamC1_pos hβ₂ hβ
  have h1C₁ : 0 < 1 - adamC1 β₁ β₂ := sub_pos.mpr (adamC1_lt_one hβ₁ hβ₂)
  have hC₂ : 0 < adamC2 β₁ β₂ := adamC2_pos hβ₁.le hβ₂ hβ
  have h1β₁ : 0 < 1 - β₁ := by nlinarith [lt_trans (sq_lt_of_lt_sqrt hβ₁.le hβ) hβ₂1]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [adamLambda4_def]
  exact lt_min (by positivity) (by positivity)

private lemma adam_eps_schedule_aux {β₁ β₂ α₀ D₁ C₆ : ℝ}
    (hα₀ : 0 < α₀) (hD₁ : 0 < D₁)
    (h1β₂ : 0 < 1 - β₂) (hC₆ : 0 < C₆)
    (hbranch : 1 - β₂ ≤ 2 * adamC2 β₁ β₂ / (7 * α₀ * D₁)) :
    let ε := Real.sqrt ((1 - β₂) / C₆)
    0 < ε ∧
      1 - β₂ = min (2 * adamC2 β₁ β₂ / (7 * α₀ * D₁)) (C₆ * ε ^ 2) ∧
      ε ≤ Real.sqrt (2 * adamC2 β₁ β₂) / Real.sqrt (7 * α₀ * C₆ * D₁) := by
  intro ε
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (div_pos h1β₂ hC₆)
  have hC₆ε : C₆ * ε ^ 2 = 1 - β₂ := by
    dsimp only [ε]
    rw [Real.sq_sqrt (div_nonneg h1β₂.le hC₆.le)]
    field_simp [hC₆.ne']
  have hβ₂_eq : 1 - β₂ = min (2 * adamC2 β₁ β₂ / (7 * α₀ * D₁)) (C₆ * ε ^ 2) := by
    rw [hC₆ε, min_eq_right hbranch]
  have hε_small : ε ≤ Real.sqrt (2 * adamC2 β₁ β₂) / Real.sqrt (7 * α₀ * C₆ * D₁) := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    dsimp only [ε]
    rw [← Real.sqrt_mul (div_nonneg h1β₂.le hC₆.le)]
    refine Real.sqrt_le_sqrt ?_
    have heq : (1 - β₂) / C₆ * (7 * α₀ * C₆ * D₁) = (1 - β₂) * (7 * α₀ * D₁) := by
      field_simp [hC₆.ne']
    rw [heq]
    exact (le_div_iff₀ (by positivity : 0 < 7 * α₀ * D₁)).mp hbranch
  exact ⟨hε_pos, hβ₂_eq, hε_small⟩

/-! ### 4. Joint Intended-Domain Witnesses for RMSProp and Adam -/

private noncomputable def witnessX₁ : EuclideanSpace ℝ (Fin 2) := toEuclid fun _ => Real.pi

private noncomputable def witnessV₀ : EuclideanSpace ℝ (Fin 2) := toEuclid fun _ => 1

private lemma witnessObj_one_smooth : IsCoordGeneralizedSmooth 5 1 (witnessObj 1) := by
  have hL₀_sm : 3 * Real.sqrt 2 * 1 ≤ (5 : ℝ) := by
    have h2 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  exact isCoordGeneralizedSmooth_witnessObj (by norm_num : (0 : ℝ) < 1) hL₀_sm (by norm_num)

private noncomputable def stdAlpha0 : ℝ := 21 / (2 * adamC2 (1 / 2) (9999 / 10000))

private noncomputable def stdAlpha1 : ℝ := 21 * stdAlpha0 / (2 * adamC2 (1 / 2) (9999 / 10000))

private noncomputable def stdAlpha3 : ℝ :=
  7 * (1 / 2 : ℝ) * Real.sqrt 1 / (2 * adamC2 (1 / 2) (9999 / 10000))

private noncomputable def stdAlpha4 : ℝ :=
  14 * 1 * Real.sqrt ((2 : ℕ) : ℝ) * (2 - adamC1 (1 / 2) (9999 / 10000)) ^ 2 /
    (adamC1 (1 / 2) (9999 / 10000) * (1 - (1 / 2 : ℝ)))

private lemma stdAlpha4_pos : 0 < stdAlpha4 := by
  obtain ⟨_, hC₁_lo, hC₁_hi, _, _, _, _⟩ :=
    adam_params_half_bounds (β₂ := (9999 / 10000 : ℝ)) (by norm_num) (by norm_num)
  have hC₁ : 0 < adamC1 (1 / 2) (9999 / 10000) := by linarith
  have h2C₁ : 0 < 2 - adamC1 (1 / 2) (9999 / 10000) := by linarith
  have h1β₁ : (0 : ℝ) < 1 - (1 / 2 : ℝ) := by norm_num
  dsimp only [stdAlpha4]; positivity

private lemma adam_std_schedule (C₅ : ℝ) (hC₅_pos : 0 < C₅) :
    let β₁ : ℝ := 1 / 2
    let β₂ : ℝ := 9999 / 10000
    let C₆ : ℝ := adamC6 2 5 1 2 2 β₁ β₂ 1 stdAlpha0 stdAlpha1 stdAlpha3 stdAlpha4 C₅ witnessV₀
    ∃ (ε η : ℝ) (T : ℕ),
      β₁ < Real.sqrt β₂ ∧
      1 ≤ 84 * 2 * adamC1 β₁ β₂ * adamC4 2 1 β₁ β₂ stdAlpha4 * (1 - β₁) * ((2 : ℕ) : ℝ) ∧
      0 < ε ∧ 0 < η ∧ 0 < T ∧
      1 - β₂ = min (2 * adamC2 β₁ β₂ / (7 * stdAlpha0 * 2)) (C₆ * ε ^ 2) ∧
      η ≤ min (adamLambda4 2 1 2 β₁ β₂ stdAlpha0 * Real.sqrt (1 - β₂)) (C₅ * (1 - β₂)) ∧
      max (126 * adamC1 β₁ β₂ * adamDeltaPrime (witnessObj 1) witnessX₁ η 2 2 β₁ β₂ 1 stdAlpha0 /
            (η * (1 - β₁) * ε ^ 2))
        (max (adamLambda5 2 5 2 β₁ β₂ C₅ witnessV₀ / ε ^ 2)
          (adamLambda6 2 1 2 β₁ β₂ stdAlpha4 C₅ witnessV₀ / ε ^ 2)) ≤ (T : ℝ) ∧
      ε ≤ Real.sqrt (2 * adamC2 β₁ β₂) / Real.sqrt (7 * stdAlpha0 * C₆ * 2) := by
  intro β₁ β₂ C₆
  obtain ⟨hβ, hC₁_lo, hC₁_hi, hC₂_lo, hC₂_hi, _, _⟩ :=
    adam_params_half_bounds (β₂ := β₂) (by norm_num [β₂]) (by norm_num [β₂])
  have hC₁ : 0 < adamC1 β₁ β₂ := by dsimp only [β₁]; linarith
  have hC₂ : 0 < adamC2 β₁ β₂ := by dsimp only [β₁]; linarith
  have hα₀_pos : 0 < stdAlpha0 := by dsimp only [stdAlpha0]; positivity
  have hα₁_pos : 0 < stdAlpha1 := by dsimp only [stdAlpha1]; positivity
  have hα₃_pos : 0 < stdAlpha3 := by dsimp only [stdAlpha3]; positivity
  have hα₄_ge : (28 : ℝ) ≤ stdAlpha4 := by
    have hsqrt2 : (1 : ℝ) ≤ Real.sqrt ((2 : ℕ) : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have h2sq : (1 : ℝ) ≤ (2 - adamC1 β₁ β₂) ^ 2 := by dsimp only [β₁]; nlinarith only [hC₁_hi]
    have hnum : (14 : ℝ) ≤ 14 * 1 * Real.sqrt ((2 : ℕ) : ℝ) * (2 - adamC1 β₁ β₂) ^ 2 := by
      nlinarith only [hsqrt2, h2sq]
    have hden : adamC1 β₁ β₂ * (1 - β₁) ≤ 1 / 2 := by dsimp only [β₁]; linarith only [hC₁_hi]
    have hden_pos : 0 < adamC1 β₁ β₂ * (1 - β₁) := by dsimp only [β₁]; positivity
    rw [show stdAlpha4 = 14 * 1 * Real.sqrt ((2 : ℕ) : ℝ) * (2 - adamC1 β₁ β₂) ^ 2 /
      (adamC1 β₁ β₂ * (1 - β₁)) from rfl, le_div_iff₀ hden_pos]
    have hmul : 28 * (adamC1 β₁ β₂ * (1 - β₁)) ≤ 14 := by
      calc 28 * (adamC1 β₁ β₂ * (1 - β₁)) ≤ 28 * (1 / 2) :=
            mul_le_mul_of_nonneg_left hden (by norm_num)
        _ = 14 := by norm_num
    linarith only [hnum, hmul]
  have hC₄_ge : (1 : ℝ) ≤ adamC4 2 1 β₁ β₂ stdAlpha4 := by
    rw [adamC4_def]
    have ht2 : 0 ≤ Real.sqrt ((2 : ℕ) : ℝ) * 1 *
        ((2 + 2 * (2 - adamC1 β₁ β₂) ^ 2) / adamC1 β₁ β₂ ^ 2) *
        (stdAlpha4 * (1 - β₁) ^ 2 / (2 * adamC2 β₁ β₂ ^ 2)) := by
      have h1β₁ : (0 : ℝ) < 1 - β₁ := by norm_num [β₁]
      have hα₄_pos := stdAlpha4_pos
      positivity
    have ht1 : (1 : ℝ) ≤ stdAlpha4 * (1 - β₁) ^ 2 * ((2 : ℕ) : ℝ) * 1 *
        ((1 - adamC1 β₁ β₂) + (1 - adamC1 β₁ β₂) ^ 2) /
        (2 * adamC1 β₁ β₂ ^ 2 * adamC2 β₁ β₂ ^ 2) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * adamC1 β₁ β₂ ^ 2 * adamC2 β₁ β₂ ^ 2)]
      have hden_le : 2 * adamC1 β₁ β₂ ^ 2 * adamC2 β₁ β₂ ^ 2 ≤ 1 := by
        dsimp only [β₁]
        have h1 : adamC1 (1 / 2) β₂ ^ 2 ≤ 1 / 4 := by nlinarith only [hC₁_lo, hC₁_hi]
        have h2 : adamC2 (1 / 2) β₂ ^ 2 ≤ 1 := by nlinarith only [hC₂_lo, hC₂_hi]
        nlinarith only [h1, h2, sq_nonneg (adamC1 (1 / 2) β₂), sq_nonneg (adamC2 (1 / 2) β₂)]
      have hbr : (1 / 2 : ℝ) ≤ (1 - adamC1 β₁ β₂) + (1 - adamC1 β₁ β₂) ^ 2 := by
        dsimp only [β₁]; nlinarith only [hC₁_hi, sq_nonneg (1 - adamC1 (1 / 2) β₂)]
      have hnum_ge : (7 : ℝ) ≤ stdAlpha4 * (1 - β₁) ^ 2 * ((2 : ℕ) : ℝ) * 1 *
          ((1 - adamC1 β₁ β₂) + (1 - adamC1 β₁ β₂) ^ 2) := by
        have hpref : (14 : ℝ) ≤ stdAlpha4 * (1 - β₁) ^ 2 * ((2 : ℕ) : ℝ) * 1 := by
          dsimp only [β₁]; norm_num; linarith only [hα₄_ge]
        nlinarith only [hpref, hbr]
      linarith only [hden_le, hnum_ge]
    linarith only [ht1, ht2]
  have hreg :
      1 ≤ 84 * 2 * adamC1 β₁ β₂ * adamC4 2 1 β₁ β₂ stdAlpha4 * (1 - β₁) * ((2 : ℕ) : ℝ) := by
    have h1 : (84 : ℝ) ≤ 84 * 2 * adamC1 β₁ β₂ * (1 - β₁) * ((2 : ℕ) : ℝ) * 2 := by
      dsimp only [β₁]; norm_num; linarith only [hC₁_lo]
    have heq : 84 * 2 * adamC1 β₁ β₂ * adamC4 2 1 β₁ β₂ stdAlpha4 * (1 - β₁) * ((2 : ℕ) : ℝ) =
        (84 * 2 * adamC1 β₁ β₂ * (1 - β₁) * ((2 : ℕ) : ℝ)) * adamC4 2 1 β₁ β₂ stdAlpha4 := by ring
    rw [heq]; nlinarith only [h1, hC₄_ge]
  have hC₆_pos : 0 < C₆ :=
    adamC6_pos (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hβ (by norm_num) (by norm_num) hα₀_pos hα₁_pos hα₃_pos stdAlpha4_pos hC₅_pos
  have h1β₂ : 0 < 1 - β₂ := by norm_num [β₂]
  have hbranch : 1 - β₂ ≤ 2 * adamC2 β₁ β₂ / (7 * stdAlpha0 * 2) := by
    have hsimp : 2 * adamC2 β₁ β₂ / (7 * stdAlpha0 * 2) = 2 * (adamC2 β₁ β₂) ^ 2 / 147 := by
      dsimp only [stdAlpha0, β₁, β₂]; field_simp [hC₂.ne']; ring
    rw [hsimp]
    have hsq : (9 / 16 : ℝ) < (adamC2 β₁ β₂) ^ 2 := by dsimp only [β₁]; nlinarith only [hC₂_lo]
    dsimp only [β₂]; linarith
  let ε : ℝ := Real.sqrt ((1 - β₂) / C₆)
  obtain ⟨hε_pos, hβ₂_eq, hε_small⟩ :=
    adam_eps_schedule_aux hα₀_pos (by norm_num) h1β₂ hC₆_pos hbranch
  let η : ℝ := min (adamLambda4 2 1 2 β₁ β₂ stdAlpha0 * Real.sqrt (1 - β₂)) (C₅ * (1 - β₂))
  have hη_pos : 0 < η :=
    lt_min (mul_pos (adamLambda4_pos_aux (by omega) (by norm_num) (by norm_num) (by norm_num)
      hβ (by norm_num) hα₀_pos) (Real.sqrt_pos.mpr h1β₂)) (mul_pos hC₅_pos h1β₂)
  let M_T : ℝ := max
    (126 * adamC1 β₁ β₂ * adamDeltaPrime (witnessObj 1) witnessX₁ η 2 2 β₁ β₂ 1 stdAlpha0 /
      (η * (1 - β₁) * ε ^ 2))
    (max (adamLambda5 2 5 2 β₁ β₂ C₅ witnessV₀ / ε ^ 2)
      (adamLambda6 2 1 2 β₁ β₂ stdAlpha4 C₅ witnessV₀ / ε ^ 2))
  let T : ℕ := Nat.ceil M_T + 1
  have hT_ge : M_T ≤ (T : ℝ) := by
    have h1 := Nat.le_ceil M_T
    have h2 : ((Nat.ceil M_T : ℕ) : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
    linarith
  exact ⟨ε, η, T, hβ, hreg, hε_pos, hη_pos, Nat.succ_pos _, hβ₂_eq, le_rfl, hT_ge, hε_small⟩

/-- Joint intended-domain non-vacuity witness for `rmsprop_convergence`: exhibits a non-convex,
unbounded-gradient objective `f` on `ℝ²`, a non-stationary initial point `x₁`, a filtered
Rademacher probability space with genuinely affine conditional variance
`≥ 1 + (∂_i f(x_t))² / 4` at every step `1 ≤ t ≤ T`, and valid RMSProp hyperparameters satisfying
every assumption, schedule bound, and conclusion of `rmsprop_convergence`. -/
theorem rmsprop_convergence_intended_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x₁ v₀ : EuclideanSpace ℝ (Fin 2))
      (L₀ L₁ D₀ D₁ ζ β₂ ε η : ℝ) (T : ℕ),
      ¬ ConvexOn ℝ Set.univ f ∧
      (∀ M : ℝ, ∃ x, M ≤ ‖gradient f x‖) ∧
      0 < ‖gradient f x₁‖ ∧
      IsBoundedBelow f ∧
      IsCoordGeneralizedSmooth L₀ L₁ f ∧
      0 < L₀ ∧ 0 < L₁ ∧ 0 < D₀ ∧ 0 < D₁ ∧
      (∀ j, 0 ≤ v₀ j) ∧ 0 < ζ ∧ 0 < ε ∧ 0 < β₂ ∧ β₂ < 1 ∧ 0 < η ∧ 0 < T ∧
      1 - β₂ = min (1 / (7 * D₁)) (Real.sqrt ζ * ε ^ 2 / (35 * ((2 : ℕ) : ℝ) * D₀)) ∧
      η ≤ min (Real.sqrt ζ / (7 * L₀ * D₁))
        (min (rmspropLambda1 2 L₁ D₁ * Real.sqrt (1 - β₂))
          (min ((1 - β₂) / (7 * Real.sqrt ((2 : ℕ) : ℝ)))
            (min (rmspropLambda2 2 L₀ L₁ D₀ ζ * ε ^ 2)
              (rmspropLambda3 2 L₀ D₁ ζ * (ε * Real.sqrt (1 - β₂)))))) ∧
      70 * rmspropDelta f x₁ η D₀ D₁ ζ / (η * ε ^ 2) ≤ (T : ℝ) ∧
      ε ≤ Real.sqrt (5 * ((2 : ℕ) : ℝ) * D₀) / (Real.sqrt D₁ * Real.sqrt (Real.sqrt ζ)) ∧
      let μ := unifHypercube T
      let κ := condHypercube T
      let g := witnessGrad T f η 0 β₂ ζ x₁ v₀
      IsProbabilityMeasure μ ∧
      IsCoordAffineNoiseVariance μ κ f D₀ D₁ η 0 β₂ ζ x₁ v₀ g ∧
      (∀ t, 1 ≤ t → t ≤ T → ∀ ω i,
        1 + (1 / 4 : ℝ) * (gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 ≤
          ∫ ω', (g t ω' i - gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2
            ∂(κ t ω)) ∧
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, ‖gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ∂μ ≤
        (2 * ((2 : ℕ) : ℝ) * Real.sqrt (35 * D₀ * D₁) / Real.sqrt (Real.sqrt ζ) +
          Real.sqrt (rmspropAdamConst 2 ζ D₀ v₀)) * ε := by
  let β₂ : ℝ := 999 / 1000
  let ε : ℝ := Real.sqrt (7 / 50)
  let η : ℝ := min (Real.sqrt 1 / (7 * 5 * 2))
    (min (rmspropLambda1 2 1 2 * Real.sqrt (1 - β₂))
      (min ((1 - β₂) / (7 * Real.sqrt ((2 : ℕ) : ℝ)))
        (min (rmspropLambda2 2 5 1 2 1 * ε ^ 2)
          (rmspropLambda3 2 5 2 1 * (ε * Real.sqrt (1 - β₂))))))
  let T : ℕ := Nat.ceil (70 * rmspropDelta (witnessObj 1) witnessX₁ η 2 2 1 / (η * ε ^ 2)) + 1
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (by norm_num)
  have h1β₂ : 0 < 1 - β₂ := by norm_num [β₂]
  have hη_pos : 0 < η := by
    have h1 : 0 < Real.sqrt 1 / (7 * 5 * 2) := by positivity
    have h2 : 0 < rmspropLambda1 2 1 2 * Real.sqrt (1 - β₂) := by
      rw [rmspropLambda1_def]
      exact mul_pos (div_pos one_pos (lt_max_of_lt_left (by positivity))) (Real.sqrt_pos.mpr h1β₂)
    have h3 : 0 < (1 - β₂) / (7 * Real.sqrt ((2 : ℕ) : ℝ)) := by positivity
    have h4 : 0 < rmspropLambda2 2 5 1 2 1 * ε ^ 2 := by
      rw [rmspropLambda2_def]
      exact mul_pos (lt_min (by positivity) (by positivity)) (sq_pos_of_pos hε_pos)
    have h5 : 0 < rmspropLambda3 2 5 2 1 * (ε * Real.sqrt (1 - β₂)) := by
      rw [rmspropLambda3_def]
      exact mul_pos (by positivity) (mul_pos hε_pos (Real.sqrt_pos.mpr h1β₂))
    exact lt_min h1 (lt_min h2 (lt_min h3 (lt_min h4 h5)))
  have hT_pos : 0 < T := Nat.succ_pos _
  have hT_ge : 70 * rmspropDelta (witnessObj 1) witnessX₁ η 2 2 1 / (η * ε ^ 2) ≤ (T : ℝ) := by
    have hceil := Nat.le_ceil (70 * rmspropDelta (witnessObj 1) witnessX₁ η 2 2 1 / (η * ε ^ 2))
    have hcast :
        ((Nat.ceil (70 * rmspropDelta (witnessObj 1) witnessX₁ η 2 2 1 / (η * ε ^ 2)) : ℕ) : ℝ) ≤
          (T : ℝ) :=
      Nat.cast_le.mpr (Nat.le_succ _)
    linarith
  have hβ₂_eq : 1 - β₂ = min (1 / (7 * 2)) (Real.sqrt 1 * ε ^ 2 / (35 * ((2 : ℕ) : ℝ) * 2)) := by
    have hsq : ε ^ 2 = 7 / 50 := Real.sq_sqrt (by norm_num)
    rw [hsq]; dsimp only [β₂]; norm_num
  have hε_small : ε ≤ Real.sqrt (5 * ((2 : ℕ) : ℝ) * 2) /
      (Real.sqrt 2 * Real.sqrt (Real.sqrt 1)) := by
    dsimp only [ε]
    rw [Real.sqrt_one, Real.sqrt_one, mul_one,
      le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)),
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 7 / 50)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have : IsProbabilityMeasure (unifHypercube T) := isProbabilityMeasure_unifHypercube T
  have hvar := witnessGrad_isCoordAffineNoiseVariance T (witnessObj 1) η 0 β₂ 1 witnessX₁ witnessV₀
  have hbd := isBoundedBelow_witnessObj (by norm_num : (0 : ℝ) < 1)
  have hconv := hvar.rmsprop_convergence (by omega) hbd witnessObj_one_smooth (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fun _ => by norm_num [witnessV₀]) (by norm_num)
    hε_pos (by norm_num [β₂]) (by norm_num [β₂]) hβ₂_eq hη_pos le_rfl hT_pos hT_ge hε_small
  exact ⟨witnessObj 1, witnessX₁, witnessV₀, 5, 1, 2, 2, 1, β₂, ε, η, T,
    not_convexOn_witnessObj (by norm_num),
    unbounded_gradient_witnessObj (by norm_num),
    norm_gradient_witnessObj_pi (by norm_num),
    hbd, witnessObj_one_smooth, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ => by norm_num [witnessV₀], by norm_num, hε_pos, by norm_num [β₂], by norm_num [β₂],
    hη_pos, hT_pos, hβ₂_eq, le_rfl, hT_ge, hε_small,
    isProbabilityMeasure_unifHypercube T, hvar,
    fun t ht1 htN ω i => witnessGrad_cond_variance_ge T (witnessObj 1) η 0 β₂ 1
      witnessX₁ witnessV₀ ht1 htN ω i,
    hconv⟩

/-- Joint intended-domain non-vacuity witness for `adam_convergence` (with `adamC5Repaired`) on a
non-convex, unbounded-gradient objective on `ℝ²` with strictly positive affine conditional variance
and explicit schedule verification. -/
theorem adam_convergence_intended_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x₁ v₀ : EuclideanSpace ℝ (Fin 2))
      (L₀ L₁ D₀ D₁ ζ β₁ β₂ α₀ α₁ α₃ α₄ ε η : ℝ) (T : ℕ),
      ¬ ConvexOn ℝ Set.univ f ∧
      (∀ M : ℝ, ∃ x, M ≤ ‖gradient f x‖) ∧
      0 < ‖gradient f x₁‖ ∧
      IsBoundedBelow f ∧
      IsCoordGeneralizedSmooth L₀ L₁ f ∧
      0 < L₀ ∧ 0 < L₁ ∧ 0 < D₀ ∧ 0 < D₁ ∧
      (∀ j, 0 < v₀ j) ∧ 0 < ζ ∧ 0 < β₁ ∧ β₁ < Real.sqrt β₂ ∧ β₂ < 1 ∧
      21 / (2 * adamC2 β₁ β₂) ≤ α₀ ∧
      21 * α₀ / (2 * adamC2 β₁ β₂) ≤ α₁ ∧
      7 * β₁ * Real.sqrt ζ / (2 * adamC2 β₁ β₂) ≤ α₃ ∧
      14 * L₁ * Real.sqrt ((2 : ℕ) : ℝ) * (2 - adamC1 β₁ β₂) ^ 2 /
        (adamC1 β₁ β₂ * (1 - β₁)) ≤ α₄ ∧
      0 < ε ∧ 0 < η ∧ 0 < T ∧
      let C₅ := adamC5Repaired 2 L₀ L₁ D₁ β₁ β₂ α₄
      let C₆ := adamC6 2 L₀ L₁ D₀ D₁ β₁ β₂ ζ α₀ α₁ α₃ α₄ C₅ v₀
      ε ≤ Real.sqrt (2 * adamC2 β₁ β₂) / Real.sqrt (7 * α₀ * C₆ * D₁) ∧
      1 - β₂ = min (2 * adamC2 β₁ β₂ / (7 * α₀ * D₁)) (C₆ * ε ^ 2) ∧
      η ≤ min (adamLambda4 2 L₁ D₁ β₁ β₂ α₀ * Real.sqrt (1 - β₂)) (C₅ * (1 - β₂)) ∧
      max (126 * adamC1 β₁ β₂ * adamDeltaPrime f x₁ η D₀ D₁ β₁ β₂ ζ α₀ /
            (η * (1 - β₁) * ε ^ 2))
        (max (adamLambda5 2 L₀ D₀ β₁ β₂ C₅ v₀ / ε ^ 2)
          (adamLambda6 2 L₁ D₀ β₁ β₂ α₄ C₅ v₀ / ε ^ 2)) ≤ (T : ℝ) ∧
      let μ := unifHypercube T
      let κ := condHypercube T
      let g := witnessGrad T f η β₁ β₂ ζ x₁ v₀
      IsProbabilityMeasure μ ∧
      IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g ∧
      (∀ t, 1 ≤ t → t ≤ T → ∀ ω i,
        1 + (1 / 4 : ℝ) * (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 ≤
          ∫ ω', (g t ω' i - gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2
            ∂(κ t ω)) ∧
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ∂μ ≤
        (2 * rmspropAdamConst 2 ζ D₀ v₀ + Real.sqrt (2 * rmspropAdamConst 2 ζ D₀ v₀) +
          4 * Real.sqrt (((2 : ℕ) : ℝ) * D₁) / Real.sqrt C₆) * ε := by
  have hβ : (1 / 2 : ℝ) < Real.sqrt (9999 / 10000) :=
    (adam_params_half_bounds (β₂ := (9999 / 10000 : ℝ)) (by norm_num) (by norm_num)).1
  have hC₅_pos : 0 < adamC5Repaired 2 5 1 2 (1 / 2) (9999 / 10000) stdAlpha4 :=
    adamC5Repaired_pos (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hβ (by norm_num) stdAlpha4_pos
  obtain ⟨ε, η, T, _, _, hε_pos, hη_pos, hT_pos, hβ₂_eq, hη_le, hT_ge, hε_small⟩ :=
    adam_std_schedule (adamC5Repaired 2 5 1 2 (1 / 2) (9999 / 10000) stdAlpha4) hC₅_pos
  have : IsProbabilityMeasure (unifHypercube T) := isProbabilityMeasure_unifHypercube T
  have hvar :=
    witnessGrad_isCoordAffineNoiseVariance T (witnessObj 1) η (1 / 2) (9999 / 10000) 1
      witnessX₁ witnessV₀
  have hbd := isBoundedBelow_witnessObj (by norm_num : (0 : ℝ) < 1)
  have hconv := hvar.adam_convergence (by omega) hbd witnessObj_one_smooth (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hη_pos (fun _ => by norm_num [witnessV₀])
    (by norm_num) (by norm_num) hβ (by norm_num) le_rfl le_rfl le_rfl le_rfl hε_pos hβ₂_eq hη_le
    hT_pos hT_ge hε_small
  exact ⟨witnessObj 1, witnessX₁, witnessV₀, 5, 1, 2, 2, 1, 1 / 2, 9999 / 10000,
    stdAlpha0, stdAlpha1, stdAlpha3, stdAlpha4, ε, η, T,
    not_convexOn_witnessObj (by norm_num),
    unbounded_gradient_witnessObj (by norm_num),
    norm_gradient_witnessObj_pi (by norm_num),
    hbd, witnessObj_one_smooth, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ => by norm_num [witnessV₀], by norm_num, by norm_num, hβ, by norm_num,
    le_rfl, le_rfl, le_rfl, le_rfl, hε_pos, hη_pos, hT_pos, hε_small, hβ₂_eq, hη_le, hT_ge,
    isProbabilityMeasure_unifHypercube T, hvar,
    fun t ht1 htN ω i => witnessGrad_cond_variance_ge T (witnessObj 1) η (1 / 2) (9999 / 10000) 1
      witnessX₁ witnessV₀ ht1 htN ω i,
    hconv⟩

/-- Joint intended-domain non-vacuity witness for `adam_convergence_paper_C5` (using the linear
second branch `adamC5Paper` in the regime `1 ≤ 84 D₁ C₁ C₄ (1 - β₁) d`) with explicit schedule
verification. -/
theorem adam_convergence_paper_C5_intended_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x₁ v₀ : EuclideanSpace ℝ (Fin 2))
      (L₀ L₁ D₀ D₁ ζ β₁ β₂ α₀ α₁ α₃ α₄ ε η : ℝ) (T : ℕ),
      ¬ ConvexOn ℝ Set.univ f ∧
      (∀ M : ℝ, ∃ x, M ≤ ‖gradient f x‖) ∧
      0 < ‖gradient f x₁‖ ∧
      IsBoundedBelow f ∧
      IsCoordGeneralizedSmooth L₀ L₁ f ∧
      1 ≤ 84 * D₁ * adamC1 β₁ β₂ * adamC4 2 L₁ β₁ β₂ α₄ * (1 - β₁) * ((2 : ℕ) : ℝ) ∧
      0 < T ∧
      let C₅ := adamC5Paper 2 L₀ L₁ D₁ β₁ β₂ α₄
      let C₆ := adamC6 2 L₀ L₁ D₀ D₁ β₁ β₂ ζ α₀ α₁ α₃ α₄ C₅ v₀
      η ≤ min (adamLambda4 2 L₁ D₁ β₁ β₂ α₀ * Real.sqrt (1 - β₂)) (C₅ * (1 - β₂)) ∧
      ε ≤ Real.sqrt (2 * adamC2 β₁ β₂) / Real.sqrt (7 * α₀ * C₆ * D₁) ∧
      1 - β₂ = min (2 * adamC2 β₁ β₂ / (7 * α₀ * D₁)) (C₆ * ε ^ 2) ∧
      max (126 * adamC1 β₁ β₂ * adamDeltaPrime f x₁ η D₀ D₁ β₁ β₂ ζ α₀ /
            (η * (1 - β₁) * ε ^ 2))
        (max (adamLambda5 2 L₀ D₀ β₁ β₂ C₅ v₀ / ε ^ 2)
          (adamLambda6 2 L₁ D₀ β₁ β₂ α₄ C₅ v₀ / ε ^ 2)) ≤ (T : ℝ) ∧
      let μ := unifHypercube T
      let κ := condHypercube T
      let g := witnessGrad T f η β₁ β₂ ζ x₁ v₀
      IsProbabilityMeasure μ ∧
      IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g ∧
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ∂μ ≤
        (2 * rmspropAdamConst 2 ζ D₀ v₀ + Real.sqrt (2 * rmspropAdamConst 2 ζ D₀ v₀) +
          4 * Real.sqrt (((2 : ℕ) : ℝ) * D₁) / Real.sqrt C₆) * ε := by
  have hβ : (1 / 2 : ℝ) < Real.sqrt (9999 / 10000) :=
    (adam_params_half_bounds (β₂ := (9999 / 10000 : ℝ)) (by norm_num) (by norm_num)).1
  have hC₅_pos : 0 < adamC5Paper 2 5 1 2 (1 / 2) (9999 / 10000) stdAlpha4 :=
    adamC5Paper_pos (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hβ (by norm_num) stdAlpha4_pos
  obtain ⟨ε, η, T, _, hreg, hε_pos, hη_pos, hT_pos, hβ₂_eq, hη_le, hT_ge, hε_small⟩ :=
    adam_std_schedule (adamC5Paper 2 5 1 2 (1 / 2) (9999 / 10000) stdAlpha4) hC₅_pos
  have : IsProbabilityMeasure (unifHypercube T) := isProbabilityMeasure_unifHypercube T
  have hvar :=
    witnessGrad_isCoordAffineNoiseVariance T (witnessObj 1) η (1 / 2) (9999 / 10000) 1
      witnessX₁ witnessV₀
  have hbd := isBoundedBelow_witnessObj (by norm_num : (0 : ℝ) < 1)
  have hconv := hvar.adam_convergence_paper_C5 (by omega) hbd witnessObj_one_smooth (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hη_pos (fun _ => by norm_num [witnessV₀])
    (by norm_num) (by norm_num) hβ (by norm_num) le_rfl le_rfl le_rfl le_rfl hreg hε_pos hβ₂_eq
    hη_le hT_pos hT_ge hε_small
  exact ⟨witnessObj 1, witnessX₁, witnessV₀, 5, 1, 2, 2, 1, 1 / 2, 9999 / 10000,
    stdAlpha0, stdAlpha1, stdAlpha3, stdAlpha4, ε, η, T,
    not_convexOn_witnessObj (by norm_num),
    unbounded_gradient_witnessObj (by norm_num),
    norm_gradient_witnessObj_pi (by norm_num),
    hbd, witnessObj_one_smooth, hreg, hT_pos, hη_le, hε_small, hβ₂_eq, hT_ge,
    isProbabilityMeasure_unifHypercube T, hvar, hconv⟩

/-! ### 5. Compiling Counterexample to the Appendix H Verbatim `C₅` Inequality -/

private lemma counterexample_const_bounds {L₀ L₁ β₂ : ℝ}
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁)
    (hβ₂_lo : (99 / 100 : ℝ) ^ 2 < β₂) (hβ₂1 : β₂ < 1) :
    let β₁ : ℝ := 1 / 2
    let α₄ : ℝ := 14 * L₁ * Real.sqrt ((2 : ℕ) : ℝ) * (2 - adamC1 β₁ β₂) ^ 2 /
      (adamC1 β₁ β₂ * (1 - β₁))
    adamC3 2 L₀ β₁ β₂ ≤ 30 * L₀ ∧
      (250 : ℝ) * L₁ ^ 2 ≤ 2 * adamC1 β₁ β₂ * adamC4 2 L₁ β₁ β₂ α₄ ∧
      2 * adamC1 β₁ β₂ * adamC4 2 L₁ β₁ β₂ α₄ ≤ 5000 * L₁ ^ 2 := by
  intro β₁ α₄
  obtain ⟨hβ, hC₁_lo, hC₁_hi, hC₂_lo, hC₂_hi, _, _⟩ := adam_params_half_bounds hβ₂_lo hβ₂1
  have hC₁ : 0 < adamC1 β₁ β₂ := by dsimp only [β₁]; linarith only [hC₁_lo]
  have hC₂ : 0 < adamC2 β₁ β₂ := by dsimp only [β₁]; linarith only [hC₂_lo]
  have hs2_lo : (1 : ℝ) ≤ Real.sqrt ((2 : ℕ) : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hs2_hi : Real.sqrt ((2 : ℕ) : ℝ) ≤ 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hden_pos : 0 < adamC1 β₁ β₂ * (1 - β₁) := by
    have : (0 : ℝ) < 1 - β₁ := by norm_num [β₁]
    positivity
  have hα₄_lo : (100 : ℝ) * L₁ ≤ α₄ := by
    have h2sq : (9 / 4 : ℝ) ≤ (2 - adamC1 β₁ β₂) ^ 2 := by
      dsimp only [β₁]; nlinarith only [hC₁_hi]
    have hprod : (31 : ℝ) * L₁ ≤ 14 * L₁ * Real.sqrt ((2 : ℕ) : ℝ) * (2 - adamC1 β₁ β₂) ^ 2 := by
      have ha : (14 : ℝ) * L₁ ≤ 14 * L₁ * Real.sqrt ((2 : ℕ) : ℝ) := by
        have := mul_le_mul_of_nonneg_left hs2_lo (by positivity : 0 ≤ 14 * L₁)
        linarith only [this]
      nlinarith only [ha, h2sq, hL₁]
    have hden_hi : adamC1 β₁ β₂ * (1 - β₁) ≤ 1 / 4 := by dsimp only [β₁]; linarith only [hC₁_hi]
    rw [show α₄ = 14 * L₁ * Real.sqrt ((2 : ℕ) : ℝ) * (2 - adamC1 β₁ β₂) ^ 2 /
      (adamC1 β₁ β₂ * (1 - β₁)) from rfl, le_div_iff₀ hden_pos]
    have hm := mul_le_mul_of_nonneg_left hden_hi (by positivity : 0 ≤ 100 * L₁)
    rw [show 100 * L₁ * (1 / 4) = 25 * L₁ by ring] at hm
    linarith only [hprod, hm, hL₁]
  have hα₄_hi : α₄ ≤ 250 * L₁ := by
    have h2sq : (2 - adamC1 β₁ β₂) ^ 2 ≤ (149 / 99 : ℝ) ^ 2 := by
      dsimp only [β₁]; nlinarith only [hC₁_lo, hC₁_hi]
    have hprod : 14 * L₁ * Real.sqrt ((2 : ℕ) : ℝ) * (2 - adamC1 β₁ β₂) ^ 2 ≤ 50 * L₁ := by
      have ha : 14 * L₁ * Real.sqrt ((2 : ℕ) : ℝ) ≤ 21 * L₁ := by
        have := mul_le_mul_of_nonneg_left hs2_hi (by positivity : 0 ≤ 14 * L₁)
        rw [show 14 * L₁ * (3 / 2) = 21 * L₁ by ring] at this
        linarith only [this]
      have hb : 0 ≤ 14 * L₁ * Real.sqrt ((2 : ℕ) : ℝ) := by positivity
      nlinarith only [ha, hb, h2sq, hL₁]
    have hden_lo : (49 / 198 : ℝ) ≤ adamC1 β₁ β₂ * (1 - β₁) := by
      dsimp only [β₁]; linarith only [hC₁_lo]
    rw [show α₄ = 14 * L₁ * Real.sqrt ((2 : ℕ) : ℝ) * (2 - adamC1 β₁ β₂) ^ 2 /
      (adamC1 β₁ β₂ * (1 - β₁)) from rfl, div_le_iff₀ hden_pos]
    have hm := mul_le_mul_of_nonneg_left hden_lo (by positivity : 0 ≤ 250 * L₁)
    rw [show 250 * L₁ * (49 / 198) = (6125 / 99) * L₁ by ring] at hm
    exact le_trans hprod (le_trans (mul_le_mul_of_nonneg_right (by norm_num) hL₁.le) hm)
  have hC₁_sq_lo : (49 / 99 : ℝ) ^ 2 ≤ adamC1 β₁ β₂ ^ 2 := by
    dsimp only [β₁]; nlinarith only [hC₁_lo]
  have hC₁_sq_hi : adamC1 β₁ β₂ ^ 2 ≤ 1 / 4 := by
    dsimp only [β₁]; nlinarith only [hC₁_lo, hC₁_hi]
  have hC₂_sq_lo : (9 / 16 : ℝ) ≤ adamC2 β₁ β₂ ^ 2 := by
    dsimp only [β₁]; nlinarith only [hC₂_lo]
  have hC₂_sq_hi : adamC2 β₁ β₂ ^ 2 ≤ 1 := by
    dsimp only [β₁]; nlinarith only [hC₂_lo, hC₂_hi]
  have hC₃_hi : adamC3 2 L₀ β₁ β₂ ≤ 30 * L₀ := by
    rw [adamC3_def]
    have hcomb : 2 * (1 - adamC1 β₁ β₂) ^ 2 * Real.sqrt ((2 : ℕ) : ℝ) * L₀ / adamC1 β₁ β₂ ^ 2 +
        (2 - adamC1 β₁ β₂) * Real.sqrt ((2 : ℕ) : ℝ) * L₀ / adamC1 β₁ β₂ ^ 2 +
        Real.sqrt ((2 : ℕ) : ℝ) * L₀ * (((1 - adamC1 β₁ β₂) ^ 2 + 1) / adamC1 β₁ β₂ ^ 2) =
        (2 * (1 - adamC1 β₁ β₂) ^ 2 + (2 - adamC1 β₁ β₂) + ((1 - adamC1 β₁ β₂) ^ 2 + 1)) *
          (Real.sqrt ((2 : ℕ) : ℝ) * L₀) / adamC1 β₁ β₂ ^ 2 := by ring
    rw [hcomb, div_le_iff₀ (sq_pos_of_pos hC₁)]
    have hnum_le : 2 * (1 - adamC1 β₁ β₂) ^ 2 + (2 - adamC1 β₁ β₂) +
        ((1 - adamC1 β₁ β₂) ^ 2 + 1) ≤ 4 := by
      dsimp only [β₁]; nlinarith only [hC₁_lo, hC₁_hi]
    have hmul_le : (2 * (1 - adamC1 β₁ β₂) ^ 2 + (2 - adamC1 β₁ β₂) +
        ((1 - adamC1 β₁ β₂) ^ 2 + 1)) * (Real.sqrt ((2 : ℕ) : ℝ) * L₀) ≤ 6 * L₀ := by
      have ha : Real.sqrt ((2 : ℕ) : ℝ) * L₀ ≤ (3 / 2) * L₀ :=
        mul_le_mul_of_nonneg_right hs2_hi hL₀.le
      have hprod := mul_le_mul hnum_le ha (by positivity) (by norm_num)
      rw [show (4 : ℝ) * ((3 / 2) * L₀) = 6 * L₀ by ring] at hprod
      linarith only [hprod]
    have hrhs := mul_le_mul_of_nonneg_left hC₁_sq_lo (by positivity : 0 ≤ 30 * L₀)
    linarith only [hmul_le, hrhs, hL₀]
  have hden2_lo : (1 / 4 : ℝ) ≤ 2 * adamC1 β₁ β₂ ^ 2 * adamC2 β₁ β₂ ^ 2 := by
    nlinarith only [hC₁_sq_lo, hC₂_sq_lo]
  have hden2_hi : 2 * adamC1 β₁ β₂ ^ 2 * adamC2 β₁ β₂ ^ 2 ≤ 1 / 2 := by
    nlinarith only [hC₁_sq_hi, hC₂_sq_hi, sq_nonneg (adamC1 β₁ β₂), sq_nonneg (adamC2 β₁ β₂)]
  have hC₄_lo : (300 : ℝ) * L₁ ^ 2 ≤ adamC4 2 L₁ β₁ β₂ α₄ := by
    rw [adamC4_def]
    have ht1_nn : 0 ≤ α₄ * (1 - β₁) ^ 2 * ((2 : ℕ) : ℝ) * L₁ *
        ((1 - adamC1 β₁ β₂) + (1 - adamC1 β₁ β₂) ^ 2) /
        (2 * adamC1 β₁ β₂ ^ 2 * adamC2 β₁ β₂ ^ 2) := by
      have h1C₁ : 0 ≤ 1 - adamC1 β₁ β₂ := by dsimp only [β₁]; linarith only [hC₁_hi]
      have hα₄_nn : 0 ≤ α₄ := by nlinarith only [hα₄_lo, hL₁]
      positivity
    have ht2_ge : (300 : ℝ) * L₁ ^ 2 ≤ Real.sqrt ((2 : ℕ) : ℝ) * L₁ *
        ((2 + 2 * (2 - adamC1 β₁ β₂) ^ 2) / adamC1 β₁ β₂ ^ 2) *
        (α₄ * (1 - β₁) ^ 2 / (2 * adamC2 β₁ β₂ ^ 2)) := by
      have heq : Real.sqrt ((2 : ℕ) : ℝ) * L₁ *
          ((2 + 2 * (2 - adamC1 β₁ β₂) ^ 2) / adamC1 β₁ β₂ ^ 2) *
          (α₄ * (1 - β₁) ^ 2 / (2 * adamC2 β₁ β₂ ^ 2)) =
          (Real.sqrt ((2 : ℕ) : ℝ) * L₁ * (2 + 2 * (2 - adamC1 β₁ β₂) ^ 2) *
            (α₄ * (1 - β₁) ^ 2)) / (2 * adamC1 β₁ β₂ ^ 2 * adamC2 β₁ β₂ ^ 2) := by ring
      rw [heq, le_div_iff₀ (by positivity)]
      have hbr : (6 : ℝ) ≤ 2 + 2 * (2 - adamC1 β₁ β₂) ^ 2 := by
        dsimp only [β₁]; nlinarith only [hC₁_hi]
      have ha : 6 * L₁ ≤ Real.sqrt ((2 : ℕ) : ℝ) * L₁ * (2 + 2 * (2 - adamC1 β₁ β₂) ^ 2) := by
        have hs : L₁ ≤ Real.sqrt ((2 : ℕ) : ℝ) * L₁ := by
          have := mul_le_mul_of_nonneg_right hs2_lo hL₁.le; linarith only [this]
        nlinarith only [hs, hbr, hL₁]
      have hb : 25 * L₁ ≤ α₄ * (1 - β₁) ^ 2 := by
        dsimp only [β₁]; norm_num; linarith only [hα₄_lo]
      have hab : (6 * L₁) * (25 * L₁) ≤
          (Real.sqrt ((2 : ℕ) : ℝ) * L₁ * (2 + 2 * (2 - adamC1 β₁ β₂) ^ 2)) *
            (α₄ * (1 - β₁) ^ 2) :=
        mul_le_mul ha hb (by positivity) (by positivity)
      have hrhs : (300 : ℝ) * L₁ ^ 2 * (2 * adamC1 β₁ β₂ ^ 2 * adamC2 β₁ β₂ ^ 2) ≤
          150 * L₁ ^ 2 := by nlinarith only [hden2_hi, sq_nonneg L₁]
      linarith only [hab, hrhs, show (6 * L₁) * (25 * L₁) = 150 * L₁ ^ 2 by ring]
    linarith only [ht1_nn, ht2_ge]
  have hC₄_hi : adamC4 2 L₁ β₁ β₂ α₄ ≤ 5000 * L₁ ^ 2 := by
    rw [adamC4_def]
    have ht1 : α₄ * (1 - β₁) ^ 2 * ((2 : ℕ) : ℝ) * L₁ *
        ((1 - adamC1 β₁ β₂) + (1 - adamC1 β₁ β₂) ^ 2) /
        (2 * adamC1 β₁ β₂ ^ 2 * adamC2 β₁ β₂ ^ 2) ≤ 500 * L₁ ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hbr : (1 - adamC1 β₁ β₂) + (1 - adamC1 β₁ β₂) ^ 2 ≤ 1 := by
        dsimp only [β₁]; nlinarith only [hC₁_lo, hC₁_hi]
      have ha : α₄ * (1 - β₁) ^ 2 * ((2 : ℕ) : ℝ) * L₁ ≤ 125 * L₁ ^ 2 := by
        have h1 : α₄ * (1 - β₁) ^ 2 * ((2 : ℕ) : ℝ) ≤ 125 * L₁ := by
          dsimp only [β₁]; norm_num; linarith only [hα₄_hi]
        nlinarith only [h1, hL₁]
      have hbr_nn : 0 ≤ (1 - adamC1 β₁ β₂) + (1 - adamC1 β₁ β₂) ^ 2 := by
        have : 0 ≤ 1 - adamC1 β₁ β₂ := by dsimp only [β₁]; linarith only [hC₁_hi]
        positivity
      have ha_nn : 0 ≤ α₄ * (1 - β₁) ^ 2 * ((2 : ℕ) : ℝ) * L₁ := by
        have : 0 ≤ α₄ := by nlinarith only [hα₄_lo, hL₁]
        positivity
      have hnum : α₄ * (1 - β₁) ^ 2 * ((2 : ℕ) : ℝ) * L₁ *
          ((1 - adamC1 β₁ β₂) + (1 - adamC1 β₁ β₂) ^ 2) ≤ 125 * L₁ ^ 2 := by
        nlinarith only [ha, hbr, hbr_nn, ha_nn]
      nlinarith only [hnum, hden2_lo, sq_nonneg L₁]
    have ht2 : Real.sqrt ((2 : ℕ) : ℝ) * L₁ *
        ((2 + 2 * (2 - adamC1 β₁ β₂) ^ 2) / adamC1 β₁ β₂ ^ 2) *
        (α₄ * (1 - β₁) ^ 2 / (2 * adamC2 β₁ β₂ ^ 2)) ≤ 4500 * L₁ ^ 2 := by
      have heq : Real.sqrt ((2 : ℕ) : ℝ) * L₁ *
          ((2 + 2 * (2 - adamC1 β₁ β₂) ^ 2) / adamC1 β₁ β₂ ^ 2) *
          (α₄ * (1 - β₁) ^ 2 / (2 * adamC2 β₁ β₂ ^ 2)) =
          (Real.sqrt ((2 : ℕ) : ℝ) * L₁ * (2 + 2 * (2 - adamC1 β₁ β₂) ^ 2) *
            (α₄ * (1 - β₁) ^ 2)) / (2 * adamC1 β₁ β₂ ^ 2 * adamC2 β₁ β₂ ^ 2) := by ring
      rw [heq, div_le_iff₀ (by positivity)]
      have hbr : 2 + 2 * (2 - adamC1 β₁ β₂) ^ 2 ≤ 7 := by
        dsimp only [β₁]; nlinarith only [hC₁_lo, hC₁_hi]
      have ha : Real.sqrt ((2 : ℕ) : ℝ) * L₁ * (2 + 2 * (2 - adamC1 β₁ β₂) ^ 2) ≤
          (21 / 2) * L₁ := by
        have hs : Real.sqrt ((2 : ℕ) : ℝ) * L₁ ≤ (3 / 2) * L₁ :=
          mul_le_mul_of_nonneg_right hs2_hi hL₁.le
        have hprod := mul_le_mul hs hbr (by positivity) (by positivity)
        rw [show (3 / 2) * L₁ * 7 = (21 / 2) * L₁ by ring] at hprod
        linarith only [hprod]
      have hb : α₄ * (1 - β₁) ^ 2 ≤ (125 / 2) * L₁ := by
        dsimp only [β₁]; norm_num; linarith only [hα₄_hi]
      have hab : (Real.sqrt ((2 : ℕ) : ℝ) * L₁ * (2 + 2 * (2 - adamC1 β₁ β₂) ^ 2)) *
            (α₄ * (1 - β₁) ^ 2) ≤ ((21 / 2) * L₁) * ((125 / 2) * L₁) := by
        have hα₄_nn : 0 ≤ α₄ := by nlinarith only [hα₄_lo, hL₁]
        exact mul_le_mul ha hb (by positivity) (by positivity)
      have hnum : (Real.sqrt ((2 : ℕ) : ℝ) * L₁ * (2 + 2 * (2 - adamC1 β₁ β₂) ^ 2)) *
            (α₄ * (1 - β₁) ^ 2) ≤ 1000 * L₁ ^ 2 := by
        rw [show ((21 / 2) * L₁) * ((125 / 2) * L₁) = (2625 / 4) * L₁ ^ 2 by ring] at hab
        exact le_trans hab (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg L₁))
      nlinarith only [hnum, hden2_lo, sq_nonneg L₁]
    linarith only [ht1, ht2]
  have hK_lo : (250 : ℝ) * L₁ ^ 2 ≤ 2 * adamC1 β₁ β₂ * adamC4 2 L₁ β₁ β₂ α₄ := by
    have ha : (98 / 99 : ℝ) ≤ 2 * adamC1 β₁ β₂ := by dsimp only [β₁]; linarith only [hC₁_lo]
    have hab : (98 / 99 : ℝ) * (300 * L₁ ^ 2) ≤ 2 * adamC1 β₁ β₂ * adamC4 2 L₁ β₁ β₂ α₄ :=
      mul_le_mul ha hC₄_lo (by positivity) (by positivity)
    nlinarith only [hab, sq_nonneg L₁]
  have hK_hi : 2 * adamC1 β₁ β₂ * adamC4 2 L₁ β₁ β₂ α₄ ≤ 5000 * L₁ ^ 2 := by
    have ha : 2 * adamC1 β₁ β₂ ≤ 1 := by dsimp only [β₁]; linarith only [hC₁_hi]
    have hC₄_nn : 0 ≤ adamC4 2 L₁ β₁ β₂ α₄ := by nlinarith only [hC₄_lo, sq_nonneg L₁]
    nlinarith only [ha, hC₄_hi, hC₄_nn]
  exact ⟨hC₃_hi, hK_lo, hK_hi⟩

/-- Counterexample showing that the linear second branch `C₅ = adamC5Paper` does not imply the
quadratic-coefficient bound `≤ 1 / 2` across all positive parameters: on a concrete non-convex,
unbounded-gradient stochastic optimization problem on `ℝ²` satisfying lower boundedness,
coordinate-wise affine noise variance, coordinate-wise `(L₀, L₁)`-smoothness, and all Adam
hyperparameter schedule constraints (`1 - β₂ = C₆ ε²`,
`η = C₅ (1 - β₂) ≤ min(Λ₄ √(1 - β₂), C₅ (1 - β₂))`, `T ≥ max(...)`, and the small-`ε` bound),
the Stage III quadratic `e²` coefficient strictly exceeds `1`. -/
theorem appendix_H_C5_paper_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x₁ v₀ : EuclideanSpace ℝ (Fin 2))
      (L₀ L₁ D₀ D₁ ζ β₁ β₂ α₀ α₁ α₃ α₄ ε η : ℝ) (T : ℕ),
      ¬ ConvexOn ℝ Set.univ f ∧
      (∀ M : ℝ, ∃ x, M ≤ ‖gradient f x‖) ∧
      0 < ‖gradient f x₁‖ ∧
      IsBoundedBelow f ∧
      IsCoordGeneralizedSmooth L₀ L₁ f ∧
      0 < L₀ ∧ 0 < L₁ ∧ 0 < D₀ ∧ 0 < D₁ ∧
      (∀ j, 0 < v₀ j) ∧ 0 < ζ ∧ 0 < β₁ ∧ β₁ < Real.sqrt β₂ ∧ β₂ < 1 ∧
      21 / (2 * adamC2 β₁ β₂) ≤ α₀ ∧
      21 * α₀ / (2 * adamC2 β₁ β₂) ≤ α₁ ∧
      7 * β₁ * Real.sqrt ζ / (2 * adamC2 β₁ β₂) ≤ α₃ ∧
      14 * L₁ * Real.sqrt ((2 : ℕ) : ℝ) * (2 - adamC1 β₁ β₂) ^ 2 /
        (adamC1 β₁ β₂ * (1 - β₁)) ≤ α₄ ∧
      0 < ε ∧ 0 < η ∧ 0 < T ∧
      let C₅ := adamC5Paper 2 L₀ L₁ D₁ β₁ β₂ α₄
      let C₆ := adamC6 2 L₀ L₁ D₀ D₁ β₁ β₂ ζ α₀ α₁ α₃ α₄ C₅ v₀
      1 - β₂ = min (2 * adamC2 β₁ β₂ / (7 * α₀ * D₁)) (C₆ * ε ^ 2) ∧
      η ≤ min (adamLambda4 2 L₁ D₁ β₁ β₂ α₀ * Real.sqrt (1 - β₂)) (C₅ * (1 - β₂)) ∧
      max (126 * adamC1 β₁ β₂ * adamDeltaPrime f x₁ η D₀ D₁ β₁ β₂ ζ α₀ /
          (η * (1 - β₁) * ε ^ 2))
        (max (adamLambda5 2 L₀ D₀ β₁ β₂ C₅ v₀ / ε ^ 2)
          (adamLambda6 2 L₁ D₀ β₁ β₂ α₄ C₅ v₀ / ε ^ 2)) ≤ (T : ℝ) ∧
      ε ≤ Real.sqrt (2 * adamC2 β₁ β₂) / Real.sqrt (7 * α₀ * C₆ * D₁) ∧
      IsProbabilityMeasure (unifHypercube T) ∧
      IsCoordAffineNoiseVariance (unifHypercube T) (condHypercube T) f D₀ D₁ η β₁ β₂ ζ x₁ v₀
        (witnessGrad T f η β₁ β₂ ζ x₁ v₀) ∧
      (1 : ℝ) <
        (14 * η * adamC3 2 L₀ β₁ β₂ * (1 - β₁) * Real.sqrt (((2 : ℕ) : ℝ) * D₁) /
            (adamC1 β₁ β₂ * Real.sqrt (1 - β₂)) +
          42 * η ^ 2 * adamC1 β₁ β₂ * adamC4 2 L₁ β₁ β₂ α₄ * (1 - β₁) *
              Real.sqrt (((2 : ℕ) : ℝ) * D₁) /
            ((1 - β₂) * Real.sqrt (1 - β₂) *
              (1 - β₁ / Real.sqrt (Real.sqrt β₂)) ^ 2)) *
          (2 * Real.sqrt (((2 : ℕ) : ℝ) * D₁) / Real.sqrt (1 - β₂)) := by
  let δ : ℝ := 1 / 10 ^ 9
  let f := witnessObj δ
  let x₁ : EuclideanSpace ℝ (Fin 2) := toEuclid fun _ => Real.pi
  let v₀ : EuclideanSpace ℝ (Fin 2) := toEuclid fun _ => 1
  let L₀ : ℝ := 1 / 10 ^ 8
  let L₁ : ℝ := 1 / 10 ^ 4
  let D₀ : ℝ := 2
  let D₁ : ℝ := 2
  let ζ : ℝ := 1
  let β₁ : ℝ := 1 / 2
  let β₂ : ℝ := 999999 / 1000000
  obtain ⟨hβ, hC₁_lo, hC₁_hi, hC₂_lo, hC₂_hi, h4_lo, h4_hi⟩ :=
    adam_params_half_bounds (β₂ := β₂) (by norm_num [β₂]) (by norm_num [β₂])
  have hC₁ : 0 < adamC1 β₁ β₂ := by dsimp only [β₁]; linarith only [hC₁_lo]
  have h2C₁ : 0 < 2 - adamC1 β₁ β₂ := by dsimp only [β₁]; linarith only [hC₁_hi]
  have hC₂ : 0 < adamC2 β₁ β₂ := by dsimp only [β₁]; linarith only [hC₂_lo]
  have h4 : 0 < 1 - β₁ / Real.sqrt (Real.sqrt β₂) := by dsimp only [β₁]; linarith only [h4_lo]
  have h1β₂ : 0 < 1 - β₂ := by norm_num [β₂]
  have hs2_hi : Real.sqrt ((2 : ℕ) : ℝ) ≤ 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  let α₀ : ℝ := 21 / (2 * adamC2 β₁ β₂)
  let α₁ : ℝ := 21 * α₀ / (2 * adamC2 β₁ β₂)
  let α₃ : ℝ := 7 * β₁ * Real.sqrt ζ / (2 * adamC2 β₁ β₂)
  let α₄ : ℝ := 14 * L₁ * Real.sqrt ((2 : ℕ) : ℝ) * (2 - adamC1 β₁ β₂) ^ 2 /
    (adamC1 β₁ β₂ * (1 - β₁))
  have hα₀_pos : 0 < α₀ := by dsimp only [α₀]; positivity
  have hα₁_pos : 0 < α₁ := by dsimp only [α₁]; positivity
  have hα₃_pos : 0 < α₃ := by dsimp only [α₃, β₁, ζ]; positivity
  have hα₄_pos : 0 < α₄ := by
    have h1β₁ : (0 : ℝ) < 1 - β₁ := by norm_num [β₁]
    dsimp only [α₄, L₁]; positivity
  obtain ⟨hC₃_hi, hK_lo_raw, hK_hi_raw⟩ :=
    counterexample_const_bounds (L₀ := L₀) (L₁ := L₁) (β₂ := β₂)
      (by norm_num [L₀]) (by norm_num [L₁]) (by norm_num [β₂]) (by norm_num [β₂])
  set K : ℝ := D₁ * adamC1 β₁ β₂ * adamC4 2 L₁ β₁ β₂ α₄ * (1 - β₁) * ((2 : ℕ) : ℝ)
  have hK_eq : K = 2 * adamC1 β₁ β₂ * adamC4 2 L₁ β₁ β₂ α₄ := by
    dsimp only [K, D₁, β₁]; norm_num; ring
  have hK_lo : (250 : ℝ) * L₁ ^ 2 ≤ K := by rw [hK_eq]; exact hK_lo_raw
  have hK_hi : K ≤ 5000 * L₁ ^ 2 := by rw [hK_eq]; exact hK_hi_raw
  have hK_pos : 0 < K := by dsimp only [L₁] at hK_lo; linarith only [hK_lo]
  have h336K_lt : 336 * K < 1 := by dsimp only [L₁] at hK_hi; linarith only [hK_hi]
  -- Branch 2 of adamC5Paper is strictly smaller than Branch 1, so C₅ = Branch 2
  set B₁ : ℝ := adamC1 β₁ β₂ / (112 * adamC3 2 L₀ β₁ β₂ * (1 - β₁) * ((2 : ℕ) : ℝ) * D₁)
  set B₂ : ℝ := (1 - β₁ / Real.sqrt (Real.sqrt β₂)) / (168 * K)
  have hB₂_hi : B₂ ≤ 2000 := by
    dsimp only [B₂]
    rw [div_le_iff₀ (by positivity)]
    dsimp only [L₁] at hK_lo; dsimp only [β₁] at *; linarith only [h4_hi, hK_lo]
  have hB₁_lo : (2000 : ℝ) ≤ B₁ := by
    dsimp only [B₁]
    have hC₃_pos : 0 < adamC3 2 L₀ β₁ β₂ :=
      adamC3_pos (by omega) (by norm_num [L₀]) (by norm_num [β₁]) hβ
    rw [le_div_iff₀ (by dsimp only [β₁, D₁]; positivity)]
    have hden : 112 * adamC3 2 L₀ β₁ β₂ * (1 - β₁) * ((2 : ℕ) : ℝ) * D₁ ≤
        112 * (30 * L₀) * 2 := by
      dsimp only [β₁, D₁]; norm_num; linarith only [hC₃_hi]
    dsimp only [L₀] at hden; dsimp only [β₁] at *; linarith only [hden, hC₁_lo]
  let C₅ := adamC5Paper 2 L₀ L₁ D₁ β₁ β₂ α₄
  have hC₅_eq : C₅ = B₂ := by
    have hassoc : 168 * D₁ * adamC1 β₁ β₂ * adamC4 2 L₁ β₁ β₂ α₄ * (1 - β₁) * ((2 : ℕ) : ℝ) =
        168 * K := by dsimp only [K]; ring
    dsimp only [C₅]
    rw [adamC5Paper_def, hassoc]
    exact min_eq_right (le_trans hB₂_hi hB₁_lo)
  have hC₅_pos : 0 < C₅ := by rw [hC₅_eq]; dsimp only [B₂]; positivity
  -- Verify C₅ * (1 - β₂) ≤ Λ₄ * √(1 - β₂)
  have hB₂_le_L4 : C₅ * (1 - β₂) ≤ adamLambda4 2 L₁ D₁ β₁ β₂ α₀ * Real.sqrt (1 - β₂) := by
    have hs1β₂ : Real.sqrt (1 - β₂) = 1 / 1000 := by
      have : 1 - β₂ = (1 / 1000 : ℝ) ^ 2 := by dsimp only [β₂]; norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    have hL4_lo : (2 : ℝ) ≤ adamLambda4 2 L₁ D₁ β₁ β₂ α₀ := by
      rw [adamLambda4_def]
      refine le_min ?_ ?_
      · rw [le_div_iff₀ (by dsimp only [D₁, L₁, β₁]; positivity)]
        have hα₀_hi : α₀ ≤ 14 := by
          dsimp only [α₀]; rw [div_le_iff₀ (by positivity)]
          dsimp only [β₁] at *; linarith only [hC₂_lo]
        have hC₂_sq : (9 / 16 : ℝ) ≤ adamC2 β₁ β₂ ^ 2 := by
          dsimp only [β₁]; nlinarith only [hC₂_lo]
        have hden : 21 * α₀ * Real.sqrt ((2 : ℕ) : ℝ) * D₁ * L₁ * (1 - β₁) ≤
            21 * 14 * (3 / 2) * L₁ := by
          have h1 : 21 * α₀ ≤ 21 * 14 := by linarith only [hα₀_hi]
          have h2 : 21 * α₀ * Real.sqrt ((2 : ℕ) : ℝ) ≤ 21 * 14 * (3 / 2) :=
            mul_le_mul h1 hs2_hi (Real.sqrt_nonneg _) (by norm_num)
          dsimp only [D₁, β₁, L₁] at *; linarith only [h2]
        dsimp only [L₁] at hden ⊢; linarith only [hden, hC₂_sq]
      · have h1C₁_pos : 0 < 1 - adamC1 β₁ β₂ := by dsimp only [β₁]; linarith only [hC₁_hi]
        rw [le_div_iff₀ (by dsimp only [L₁, β₁]; positivity)]
        have hprod : (1 / 3 : ℝ) ≤ adamC1 β₁ β₂ * adamC2 β₁ β₂ := by
          dsimp only [β₁] at *
          have hmul := mul_le_mul hC₁_lo.le hC₂_lo.le (by norm_num) hC₁.le
          linarith only [hmul]
        have hden : Real.sqrt ((2 : ℕ) : ℝ) * L₁ * (1 - adamC1 β₁ β₂) * (1 - β₁) ≤ L₁ := by
          have h1 : 1 - adamC1 β₁ β₂ ≤ 1 := by dsimp only [β₁]; linarith only [hC₁_lo]
          have h2 : Real.sqrt ((2 : ℕ) : ℝ) * (1 - adamC1 β₁ β₂) ≤ (3 / 2 : ℝ) * 1 :=
            mul_le_mul hs2_hi h1 h1C₁_pos.le (by norm_num)
          dsimp only [β₁, L₁] at *; linarith only [h2]
        dsimp only [L₁] at hden ⊢; linarith only [hden, hprod]
    have hmul : C₅ * (1 - β₂) ≤ 2 * (1 / 1000) := by
      have : 1 - β₂ = 1 / 1000000 := by dsimp only [β₂]; norm_num
      rw [this, hC₅_eq]; linarith only [hB₂_hi]
    have hrhs : (2 : ℝ) * (1 / 1000) ≤ adamLambda4 2 L₁ D₁ β₁ β₂ α₀ * (1 / 1000) :=
      mul_le_mul_of_nonneg_right hL4_lo (by norm_num)
    rw [hs1β₂]
    linarith only [hmul, hrhs]
  -- Construct remaining Appendix H schedule parameters
  let C₆ := adamC6 2 L₀ L₁ D₀ D₁ β₁ β₂ ζ α₀ α₁ α₃ α₄ C₅ v₀
  have hC₆_pos : 0 < C₆ :=
    adamC6_pos (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hβ (by norm_num) (by norm_num) hα₀_pos hα₁_pos hα₃_pos hα₄_pos hC₅_pos
  have hbranch : 1 - β₂ ≤ 2 * adamC2 β₁ β₂ / (7 * α₀ * D₁) := by
    have hsimp : 2 * adamC2 β₁ β₂ / (7 * α₀ * D₁) = 2 * (adamC2 β₁ β₂) ^ 2 / 147 := by
      dsimp only [α₀, D₁]; field_simp [hC₂.ne']; ring
    rw [hsimp]
    have hsq : (9 / 16 : ℝ) < (adamC2 β₁ β₂) ^ 2 := by dsimp only [β₁]; nlinarith only [hC₂_lo]
    dsimp only [β₂]; linarith only [hsq]
  let ε : ℝ := Real.sqrt ((1 - β₂) / C₆)
  obtain ⟨hε_pos, hβ₂_eq, hε_small⟩ :=
    adam_eps_schedule_aux hα₀_pos (by norm_num [D₁]) h1β₂ hC₆_pos hbranch
  let η : ℝ := C₅ * (1 - β₂)
  have hη_pos : 0 < η := mul_pos hC₅_pos h1β₂
  have hη_le : η ≤ min (adamLambda4 2 L₁ D₁ β₁ β₂ α₀ * Real.sqrt (1 - β₂)) (C₅ * (1 - β₂)) :=
    le_min hB₂_le_L4 le_rfl
  let M_T : ℝ := max
    (126 * adamC1 β₁ β₂ * adamDeltaPrime f x₁ η D₀ D₁ β₁ β₂ ζ α₀ / (η * (1 - β₁) * ε ^ 2))
    (max (adamLambda5 2 L₀ D₀ β₁ β₂ C₅ v₀ / ε ^ 2)
      (adamLambda6 2 L₁ D₀ β₁ β₂ α₄ C₅ v₀ / ε ^ 2))
  let T : ℕ := Nat.ceil M_T + 1
  have hT_pos : 0 < T := Nat.succ_pos _
  have hT_ge : M_T ≤ (T : ℝ) := by
    have h1 := Nat.le_ceil M_T
    have h2 : ((Nat.ceil M_T : ℕ) : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
    linarith only [h1, h2]
  have hL₀_sm : 3 * Real.sqrt 2 * δ ≤ L₀ := by
    have h2 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    dsimp only [δ, L₀]; linarith only [h2]
  -- Refute the claimed ≤ 1/2 bound: the second summand alone equals 1 / (336 * K) > 1
  have hrefute : (1 : ℝ) <
      (14 * η * adamC3 2 L₀ β₁ β₂ * (1 - β₁) * Real.sqrt (((2 : ℕ) : ℝ) * D₁) /
          (adamC1 β₁ β₂ * Real.sqrt (1 - β₂)) +
        42 * η ^ 2 * adamC1 β₁ β₂ * adamC4 2 L₁ β₁ β₂ α₄ * (1 - β₁) *
            Real.sqrt (((2 : ℕ) : ℝ) * D₁) /
          ((1 - β₂) * Real.sqrt (1 - β₂) *
            (1 - β₁ / Real.sqrt (Real.sqrt β₂)) ^ 2)) *
        (2 * Real.sqrt (((2 : ℕ) : ℝ) * D₁) / Real.sqrt (1 - β₂)) := by
    have hC₃_pos : 0 < adamC3 2 L₀ β₁ β₂ :=
      adamC3_pos (by omega) (by norm_num [L₀]) (by norm_num [β₁]) hβ
    have h1_nn : 0 ≤ 14 * η * adamC3 2 L₀ β₁ β₂ * (1 - β₁) * Real.sqrt (((2 : ℕ) : ℝ) * D₁) /
        (adamC1 β₁ β₂ * Real.sqrt (1 - β₂)) *
        (2 * Real.sqrt (((2 : ℕ) : ℝ) * D₁) / Real.sqrt (1 - β₂)) := by
      have h1β₁ : (0 : ℝ) < 1 - β₁ := by norm_num [β₁]
      dsimp only [D₁]; positivity
    have h2_eq : 42 * η ^ 2 * adamC1 β₁ β₂ * adamC4 2 L₁ β₁ β₂ α₄ * (1 - β₁) *
          Real.sqrt (((2 : ℕ) : ℝ) * D₁) /
          ((1 - β₂) * Real.sqrt (1 - β₂) * (1 - β₁ / Real.sqrt (Real.sqrt β₂)) ^ 2) *
          (2 * Real.sqrt (((2 : ℕ) : ℝ) * D₁) / Real.sqrt (1 - β₂)) =
        1 / (336 * K) := by
      set u : ℝ := 1 - β₁ / Real.sqrt (Real.sqrt β₂)
      have hu : u ≠ 0 := h4.ne'
      have hη_eq : η = u / (168 * K) * (1 - β₂) := by
        dsimp only [η]; rw [hC₅_eq]
      rw [hη_eq]
      have hsq_dD₁ : Real.sqrt (((2 : ℕ) : ℝ) * D₁) ^ 2 = ((2 : ℕ) : ℝ) * D₁ :=
        Real.sq_sqrt (by dsimp only [D₁]; positivity)
      have hsq_1β₂ : Real.sqrt (1 - β₂) ^ 2 = 1 - β₂ := Real.sq_sqrt h1β₂.le
      have hsr : Real.sqrt (1 - β₂) ≠ 0 := (Real.sqrt_pos.mpr h1β₂).ne'
      have hnum : 42 * (u / (168 * K) * (1 - β₂)) ^ 2 * adamC1 β₁ β₂ *
            adamC4 2 L₁ β₁ β₂ α₄ * (1 - β₁) * Real.sqrt (((2 : ℕ) : ℝ) * D₁) /
            ((1 - β₂) * Real.sqrt (1 - β₂) * u ^ 2) *
            (2 * Real.sqrt (((2 : ℕ) : ℝ) * D₁) / Real.sqrt (1 - β₂)) =
          84 * (u / (168 * K) * (1 - β₂)) ^ 2 *
            (adamC1 β₁ β₂ * adamC4 2 L₁ β₁ β₂ α₄ * (1 - β₁) *
              Real.sqrt (((2 : ℕ) : ℝ) * D₁) ^ 2) /
            ((1 - β₂) * Real.sqrt (1 - β₂) ^ 2 * u ^ 2) := by
        field_simp [h1β₂.ne', hsr, hu]; ring
      rw [hnum, hsq_dD₁, hsq_1β₂]
      have hK_fac : adamC1 β₁ β₂ * adamC4 2 L₁ β₁ β₂ α₄ * (1 - β₁) * (((2 : ℕ) : ℝ) * D₁) = K := by
        dsimp only [K]; ring
      rw [hK_fac]
      field_simp [hK_pos.ne', h1β₂.ne', hu]
      ring
    have hgt : (1 : ℝ) < 1 / (336 * K) := by
      rw [one_lt_div (by positivity : 0 < 336 * K)]; exact h336K_lt
    rw [add_mul, h2_eq]
    linarith only [h1_nn, hgt]
  exact ⟨f, x₁, v₀, L₀, L₁, D₀, D₁, ζ, β₁, β₂, α₀, α₁, α₃, α₄, ε, η, T,
    not_convexOn_witnessObj (by norm_num [δ]),
    unbounded_gradient_witnessObj (by norm_num [δ]),
    norm_gradient_witnessObj_pi (by norm_num [δ]),
    isBoundedBelow_witnessObj (by norm_num [δ]),
    isCoordGeneralizedSmooth_witnessObj (by norm_num [δ]) hL₀_sm (by norm_num [L₁]),
    by norm_num [L₀], by norm_num [L₁], by norm_num [D₀], by norm_num [D₁],
    fun _ => by norm_num [v₀], by norm_num [ζ], by norm_num [β₁], hβ, by norm_num [β₂],
    le_rfl, le_rfl, le_rfl, le_rfl,
    hε_pos, hη_pos, hT_pos,
    hβ₂_eq, hη_le, hT_ge, hε_small,
    isProbabilityMeasure_unifHypercube T,
    witnessGrad_isCoordAffineNoiseVariance T f η β₁ β₂ ζ x₁ v₀,
    hrefute⟩

end Papers.arxiv_2404_01436
