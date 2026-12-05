module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Khalkhali, Nathan Pagliaroli, Luuk
   S. Verhoeven, "Large N limit of fuzzy geometries coupled to fermions", arXiv:2405.05056,
   https://arxiv.org/abs/2405.05056, DOI: https://doi.org/10.1063/5.0220645. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2405_05056.FermionicInteraction
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Fredholm Equilibrium Equations and Branch-Cut Asymptotics

Formalization of `subsec:computation_of_eq_measure` of Khalkhali, Pagliaroli, and Verhoeven,
*Large N limit of fuzzy geometries coupled to fermions* (`arXiv:2405.05056`), under standard
Lean axioms: expanded energy, variational differentiation and Case-1 sign repair, branch-cut square
roots and kernels, one-cut/two-cut Fredholm systems, `m → 0+` limits, and `m = 0` witnesses.
-/

public section
noncomputable section
namespace Papers.arxiv_2405_05056
open Complex Filter MeasureTheory Set
open scoped Topology

section ExpandedEnergy

/-- Expanded two-variable energy integrand matching `eq:energy_functional_expanded`. -/
def expandedEnergyIntegrand (β g4 g2' β2 m a : ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * g4 * (p.1 - p.2) ^ 4 + 2 * g2' * (p.1 - p.2) ^ 2 - (β2 / 4) *
    Real.log (m ^ 2 + (p.1 - p.2) ^ 2) - (β / 4) * Real.log ((p.1 - p.2) ^ 2) + a * p.1 * p.2
theorem expandedEnergyIntegrand_def : expandedEnergyIntegrand = fun (β g4 g2' β2 m a : ℝ)
    (p : ℝ × ℝ) ↦ 2 * g4 * (p.1 - p.2) ^ 4 + 2 * g2' * (p.1 - p.2) ^ 2 - (β2 / 4) *
      Real.log (m ^ 2 + (p.1 - p.2) ^ 2) - (β / 4) * Real.log ((p.1 - p.2) ^ 2) +
      a * p.1 * p.2 := by rfl
@[simp] theorem expandedEnergyIntegrand_apply (β g4 g2' β2 m a : ℝ) (p : ℝ × ℝ) :
    expandedEnergyIntegrand β g4 g2' β2 m a p = 2 * g4 * (p.1 - p.2) ^ 4 +
      2 * g2' * (p.1 - p.2) ^ 2 - (β2 / 4) * Real.log (m ^ 2 + (p.1 - p.2) ^ 2) -
      (β / 4) * Real.log ((p.1 - p.2) ^ 2) + a * p.1 * p.2 := by rfl

/-- Exact algebraic shift `fermionicInteractionSourceLit - uVdm` to `expandedEnergyIntegrand`. -/
theorem fermionicInteractionSourceLit_sub_vdm_eq_expanded (β g4 g2 β2 m a x y : ℝ) :
    fermionicInteractionSourceLit g4 g2 β2 m a ![x, y] - uVdm β ![x, y] =
      expandedEnergyIntegrand β g4 (g2 + 2 * m ^ 2 * g4) β2 m (a / 2) (x, y) +
        (2 * g4 * m ^ 4 + 2 * g2 * m ^ 2) := by
  simp only [fermionicInteractionSourceLit_apply, uVdm_apply, expandedEnergyIntegrand_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Product-measure integrability of `expandedEnergyIntegrand`. -/
theorem integrable_expandedEnergyIntegrand (β g4 g2' β2 m a : ℝ) {μ : ProbabilityMeasure ℝ}
    (h4 : Integrable (fun x : ℝ ↦ x ^ 4) (μ : Measure ℝ))
    (hlogm : Integrable (fun p : ℝ × ℝ ↦ Real.log (m ^ 2 + (p.1 - p.2) ^ 2))
      ((μ : Measure ℝ).prod (μ : Measure ℝ)))
    (hlog0 : Integrable (fun p : ℝ × ℝ ↦ Real.log ((p.1 - p.2) ^ 2))
      ((μ : Measure ℝ).prod (μ : Measure ℝ))) :
    Integrable (expandedEnergyIntegrand β g4 g2' β2 m a)
      ((μ : Measure ℝ).prod (μ : Measure ℝ)) := by
  have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (μ : Measure ℝ) := integrable_const 1
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (μ : Measure ℝ) := (h1.add h4).mono'
    (by fun_prop : Continuous fun x : ℝ ↦ _).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg x), Pi.add_apply]; nlinarith [sq_nonneg (x ^ 2 - 1)])
  have hp : ∀ (C : ℝ) (f : ℝ × ℝ → ℝ) (g : ℝ → ℝ), Integrable g (μ : Measure ℝ) →
      Continuous f → (∀ p : ℝ × ℝ, ‖f p‖ ≤ C * (g p.1 + g p.2)) →
      Integrable f ((μ : Measure ℝ).prod (μ : Measure ℝ)) := fun C f g hg hfc hle ↦
    ((((hg.mul_prod h1).add (h1.mul_prod hg)).congr (Eventually.of_forall fun _ ↦ by
      simp)).const_mul C).mono' hfc.aestronglyMeasurable (Eventually.of_forall hle)
  rw [expandedEnergyIntegrand_def]
  refine (((((hp 8 (fun p ↦ (p.1 - p.2) ^ 4) _ h4 (by fun_prop) fun p ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [sq_nonneg ((p.1 + p.2) ^ 2), sq_nonneg (p.1 ^ 2 - p.2 ^ 2)]).const_mul
      (2 * g4)).add ((hp 2 (fun p ↦ (p.1 - p.2) ^ 2) _ h2 (by fun_prop) fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg (p.1 + p.2)]).const_mul
        (2 * g2'))).sub (hlogm.const_mul (β2 / 4))).sub (hlog0.const_mul (β / 4))).add
    (hp |a| (fun p ↦ a * p.1 * p.2) _ h2 (by fun_prop) fun p ↦ by
      simp only [Real.norm_eq_abs, abs_mul]
      nlinarith [sq_nonneg (|p.1| - |p.2|), sq_abs p.1, sq_abs p.2, abs_nonneg a]) |>.congr
    (Eventually.of_forall fun p ↦ by simp)

/-- Exact shift identity for `multiTraceEnergy` of `fermionicInteractionSourceLit`. -/
theorem multiTraceEnergy_fermionicInteractionSourceLit_eq_expanded (β g4 g2 β2 m a : ℝ)
    {μ : ProbabilityMeasure ℝ}
    (hdiag : ((μ : Measure ℝ).prod (μ : Measure ℝ)) {p : ℝ × ℝ | p.1 = p.2} = 0)
    (h4 : Integrable (fun x : ℝ ↦ x ^ 4) (μ : Measure ℝ))
    (hlogm : Integrable (fun p : ℝ × ℝ ↦ Real.log (m ^ 2 + (p.1 - p.2) ^ 2))
      ((μ : Measure ℝ).prod (μ : Measure ℝ)))
    (hlog0 : Integrable (fun p : ℝ × ℝ ↦ Real.log ((p.1 - p.2) ^ 2))
      ((μ : Measure ℝ).prod (μ : Measure ℝ))) :
    multiTraceEnergy β 2 (fermionicInteractionSourceLit g4 g2 β2 m a) μ =
      ((∫ p : ℝ × ℝ, expandedEnergyIntegrand β g4 (g2 + 2 * m ^ 2 * g4) β2 m (a / 2) p
          ∂((μ : Measure ℝ).prod (μ : Measure ℝ)) + (2 * g4 * m ^ 4 + 2 * g2 * m ^ 2) : ℝ) :
        EReal) := by
  let μ2 : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ (μ : Measure ℝ)
  have hmp : MeasurePreserving (fun x : Fin 2 → ℝ ↦ (x 0, x 1)) μ2
      ((μ : Measure ℝ).prod (μ : Measure ℝ)) :=
    TauCeti.measurePreserving_eval_pair _ (by decide : (0 : Fin 2) ≠ 1)
  have hdiag2 : μ2 (diagonalPairSet 2) = 0 := by
    rw [← show (fun x : Fin 2 → ℝ ↦ (x 0, x 1)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} =
      diagonalPairSet 2 by ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq,
        mem_diagonalPairSet_iff]; exact ⟨fun h ↦ ⟨0, 1, by decide, h⟩,
          fun ⟨i, j, hij, h⟩ ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩,
      hmp.measure_preimage (measurableSet_eq_fun measurable_fst measurable_snd).nullMeasurableSet]
    exact hdiag
  let gProd : ℝ × ℝ → ℝ := fun p ↦ expandedEnergyIntegrand β g4 (g2 + 2 * m ^ 2 * g4) β2 m
    (a / 2) p + (2 * g4 * m ^ 4 + 2 * g2 * m ^ 2)
  have hg : Integrable gProd ((μ : Measure ℝ).prod (μ : Measure ℝ)) :=
    (integrable_expandedEnergyIntegrand _ _ _ _ _ _ h4 hlogm hlog0).add (integrable_const _)
  have hW : (fun x : Fin 2 → ℝ ↦ fermionicInteractionSourceLit g4 g2 β2 m a x -
      permAvg 2 2 (uVdm β) x) = fun x : Fin 2 → ℝ ↦ gProd (x 0, x 1) := by
    ext x; have hpv : permAvg 2 2 (uVdm β) x = uVdm β ![x 0, x 1] := by
      rw [permAvg_two_apply, show Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 ≠ p.2) =
        {(0, 1), (1, 0)} by decide, Finset.sum_pair (by decide)]
      simp only [Nat.reduceSub, Nat.mul_one, Nat.cast_ofNat]; rw [uVdm_symm]; ring
    rw [hpv, show fermionicInteractionSourceLit g4 g2 β2 m a x =
      fermionicInteractionSourceLit g4 g2 β2 m a ![x 0, x 1] by congr 1; ext i; fin_cases i <;>
        rfl]
    exact fermionicInteractionSourceLit_sub_vdm_eq_expanded β g4 g2 β2 m a (x 0) (x 1)
  rw [multiTraceEnergy_eq_integral_sub μ (Or.inr hdiag2) (hW ▸ hmp.integrable_comp_of_integrable
    hg), hW, ← integral_map hmp.measurable.aemeasurable (hmp.map_eq ▸ hg.aestronglyMeasurable),
    hmp.map_eq, integral_add (integrable_expandedEnergyIntegrand _ _ _ _ _ _ h4 hlogm hlog0)
      (integrable_const _), integral_const]; simp [probReal_univ]

end ExpandedEnergy
section Variational

/-- Kernel inside the `x`-differentiated variational integral. -/
def variationalPotentialKernel (g4 g2 β2 m a x y : ℝ) : ℝ :=
  2 * g4 * (x - y) ^ 4 + 2 * g2 * (x - y) ^ 2 - (β2 / 4) * Real.log (m ^ 2 + (x - y) ^ 2) +
    (a / 2) * x * y
theorem variationalPotentialKernel_def : variationalPotentialKernel = fun (g4 g2 β2 m a x y : ℝ) ↦
    2 * g4 * (x - y) ^ 4 + 2 * g2 * (x - y) ^ 2 - (β2 / 4) * Real.log (m ^ 2 + (x - y) ^ 2) +
      (a / 2) * x * y := by rfl
@[simp] theorem variationalPotentialKernel_apply (g4 g2 β2 m a x y : ℝ) :
    variationalPotentialKernel g4 g2 β2 m a x y = 2 * g4 * (x - y) ^ 4 + 2 * g2 * (x - y) ^ 2 -
      (β2 / 4) * Real.log (m ^ 2 + (x - y) ^ 2) + (a / 2) * x * y := by rfl

/-- Partial `x`-derivative of `variationalPotentialKernel`. -/
def variationalForceKernel (g4 g2 β2 m a x y : ℝ) : ℝ :=
  8 * g4 * (x - y) ^ 3 + 4 * g2 * (x - y) - (β2 / 2) * (x - y) / (m ^ 2 + (x - y) ^ 2) +
    (a / 2) * y
theorem variationalForceKernel_def : variationalForceKernel = fun (g4 g2 β2 m a x y : ℝ) ↦
    8 * g4 * (x - y) ^ 3 + 4 * g2 * (x - y) - (β2 / 2) * (x - y) / (m ^ 2 + (x - y) ^ 2) +
      (a / 2) * y := by rfl
@[simp] theorem variationalForceKernel_apply (g4 g2 β2 m a x y : ℝ) :
    variationalForceKernel g4 g2 β2 m a x y = 8 * g4 * (x - y) ^ 3 + 4 * g2 * (x - y) -
      (β2 / 2) * (x - y) / (m ^ 2 + (x - y) ^ 2) + (a / 2) * y := by rfl

private theorem hasDerivAt_variationalPotentialKernel (g4 g2 β2 a : ℝ) {m : ℝ} (hm : m ≠ 0)
    (x y : ℝ) : HasDerivAt (fun t : ℝ ↦ variationalPotentialKernel g4 g2 β2 m a t y)
      (variationalForceKernel g4 g2 β2 m a x y) x := by
  have hs : HasDerivAt (fun t : ℝ ↦ t - y) 1 x := (hasDerivAt_id x).sub_const y
  have hsq : HasDerivAt (fun t ↦ m ^ 2 + (t - y) ^ 2) (2 * (x - y)) x := by
    convert ((hs.pow 2).const_add (m ^ 2)) using 1; ring
  have hlog : HasDerivAt (fun t ↦ (β2 / 4) * Real.log (m ^ 2 + (t - y) ^ 2))
      ((β2 / 2) * (x - y) / (m ^ 2 + (x - y) ^ 2)) x := by
    convert ((hsq.log (by linarith [sq_pos_of_ne_zero hm, sq_nonneg (x - y)])).const_mul
      (β2 / 4)) using 1; ring
  refine ((((((hs.pow 4).const_mul (2 * g4)).add ((hs.pow 2).const_mul (2 * g2))).sub hlog).add
    (((hasDerivAt_id x).mul_const y).const_mul (a / 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ ?_)).congr_deriv ?_ <;>
    [(simp [variationalPotentialKernel_apply]; ring); (simp [variationalForceKernel_apply]; ring)]

/-- Differentiation under the integral sign on compact `[-R, R]` for `m ≠ 0` and continuous
`ρ`. -/
theorem hasDerivAt_integral_variationalPotential (g4 g2 β2 a : ℝ) {m : ℝ} (hm : m ≠ 0)
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) (R x₀ : ℝ) : HasDerivAt
      (fun x : ℝ ↦ ∫ y in Set.Icc (-R) R, variationalPotentialKernel g4 g2 β2 m a x y * ρ y)
      (∫ y in Set.Icc (-R) R, variationalForceKernel g4 g2 β2 m a x₀ y * ρ y) x₀ := by
  have hm2 : ∀ u v : ℝ, m ^ 2 + (u - v) ^ 2 ≠ 0 := fun u v ↦ by
    linarith [sq_pos_of_ne_zero hm, sq_nonneg (u - v)]
  have hF : ∀ x : ℝ, Continuous fun y ↦ variationalPotentialKernel g4 g2 β2 m a x y * ρ y :=
    fun x ↦ by
      have : Continuous fun y ↦ Real.log (m ^ 2 + (x - y) ^ 2) :=
        Continuous.log (by fun_prop) (hm2 x)
      simp only [variationalPotentialKernel_apply]; fun_prop
  have hF'p : Continuous fun p : ℝ × ℝ ↦
      ‖variationalForceKernel g4 g2 β2 m a p.1 p.2 * ρ p.2‖ := by
    have : Continuous fun p : ℝ × ℝ ↦ (m ^ 2 + (p.1 - p.2) ^ 2)⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun p ↦ hm2 p.1 p.2
    simp only [variationalForceKernel_apply, div_eq_mul_inv]; fun_prop
  have hF'0 : Continuous fun y ↦ variationalForceKernel g4 g2 β2 m a x₀ y * ρ y := by
    have : Continuous fun y ↦ (m ^ 2 + (x₀ - y) ^ 2)⁻¹ := Continuous.inv₀ (by fun_prop) (hm2 x₀)
    simp only [variationalForceKernel_apply, div_eq_mul_inv]; fun_prop
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall x₀ 1).prod isCompact_Icc).bddAbove_image hF'p.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x₀ one_pos)
    (Eventually.of_forall fun x ↦ (hF x).aestronglyMeasurable)
    ((hF x₀).continuousOn.integrableOn_Icc) hF'0.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Icc).mono fun y hy x hx ↦
      (hC ⟨(x, y), ⟨Metric.ball_subset_closedBall hx, hy⟩, rfl⟩).trans (le_max_left C 0))
    (integrable_const (max C 0)) (Eventually.of_forall fun y x _ ↦
      (hasDerivAt_variationalPotentialKernel g4 g2 β2 a hm x y).mul_const (ρ y))).2

/-- Exact moment expansion of the variational force integral over `[-R, R]`, exposing the
non-symmetric `μ_1, μ_3` terms and the `+(β_2 / β)` sign. -/
theorem variational_force_integral_eq_moments (β g4 g2 β2 a : ℝ) {m : ℝ} (hm : m ≠ 0)
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) (R x : ℝ) :
    -(2 / β) * ∫ y in Set.Icc (-R) R, variationalForceKernel g4 g2 β2 m a x y * ρ y =
      -(2 / β) * ((8 * g4 * x ^ 3 + 4 * g2 * x) * (∫ y in Set.Icc (-R) R, ρ y) +
          (24 * g4 * (∫ y in Set.Icc (-R) R, y ^ 2 * ρ y)) * x -
          24 * g4 * (∫ y in Set.Icc (-R) R, y * ρ y) * x ^ 2 -
          (8 * g4 * (∫ y in Set.Icc (-R) R, y ^ 3 * ρ y) +
            4 * g2 * (∫ y in Set.Icc (-R) R, y * ρ y)) +
          (a / 2) * (∫ y in Set.Icc (-R) R, y * ρ y)) +
        (β2 / β) * ∫ y in Set.Icc (-R) R, ((x - y) / (m ^ 2 + (x - y) ^ 2)) * ρ y := by
  have hinv : Continuous fun y : ℝ ↦ (m ^ 2 + (x - y) ^ 2)⁻¹ := Continuous.inv₀ (by fun_prop)
    fun y ↦ by linarith [sq_pos_of_ne_zero hm, sq_nonneg (x - y)]
  have hi : ∀ {f : ℝ → ℝ}, Continuous f → IntegrableOn f (Set.Icc (-R) R) :=
    fun hf ↦ hf.continuousOn.integrableOn_Icc
  rw [show (fun y : ℝ ↦ variationalForceKernel g4 g2 β2 m a x y * ρ y) = fun y : ℝ ↦
      (8 * g4 * x ^ 3 + 4 * g2 * x) * (y ^ 0 * ρ y) + (-24 * g4 * x ^ 2 - 4 * g2 + a / 2) *
        (y ^ 1 * ρ y) + (24 * g4 * x) * (y ^ 2 * ρ y) + (-8 * g4) * (y ^ 3 * ρ y) -
        (β2 / 2) * (((x - y) / (m ^ 2 + (x - y) ^ 2)) * ρ y) by
      ext y; simp only [variationalForceKernel_apply, pow_zero, one_mul, pow_one]; ring,
    integral_sub (hi (by fun_prop)) (by simp only [div_eq_mul_inv]; exact hi (by fun_prop)),
    integral_add (hi (by fun_prop)) (hi (by fun_prop)), integral_add (hi (by fun_prop))
      (hi (by fun_prop)), integral_add (hi (by fun_prop)) (hi (by fun_prop))]
  simp only [integral_const_mul, pow_zero, one_mul, pow_one]
  by_cases hβ : β = 0 <;> [simp [hβ]; (field_simp [hβ]; ring)]

private theorem setIntegral_Icc_symm_odd {f : ℝ → ℝ} (hf : ∀ y, f (-y) = -f y) (R : ℝ) :
    ∫ y in Set.Icc (-R) R, f y = 0 := by
  rcases lt_or_ge R 0 with hR | hR
  · rw [Set.Icc_eq_empty (by linarith), setIntegral_empty]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hc := intervalIntegral.integral_comp_neg (a := -R) (b := R) (f := f); rw [neg_neg] at hc
    linarith [show (∫ y in (-R)..R, f (-y)) = -∫ y in (-R)..R, f y by
      simp_rw [hf, intervalIntegral.integral_neg]]

/-- Symmetric normalized specialization (`μ_0 = 1`, `μ_1 = μ_3 = 0`) of
`variational_force_integral_eq_moments`. -/
theorem variational_force_integral_eq_of_symm (β g4 g2 β2 a : ℝ) {m : ℝ} (hm : m ≠ 0)
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) (hsymm : ∀ y : ℝ, ρ (-y) = ρ y) (R : ℝ)
    (hnorm : ∫ y in Set.Icc (-R) R, ρ y = 1) (x : ℝ) :
    -(2 / β) * ∫ y in Set.Icc (-R) R, variationalForceKernel g4 g2 β2 m a x y * ρ y =
      -(2 / β) * (8 * g4 * x ^ 3 +
        (24 * g4 * (∫ y in Set.Icc (-R) R, y ^ 2 * ρ y) + 4 * g2) * x) +
        (β2 / β) * ∫ y in Set.Icc (-R) R, ((x - y) / (m ^ 2 + (x - y) ^ 2)) * ρ y := by
  have h1 : ∫ y in Set.Icc (-R) R, y * ρ y = 0 :=
    setIntegral_Icc_symm_odd (fun y ↦ by rw [hsymm]; ring) R
  have h3 : ∫ y in Set.Icc (-R) R, y ^ 3 * ρ y = 0 :=
    setIntegral_Icc_symm_odd (fun y ↦ by rw [hsymm]; ring) R
  rw [variational_force_integral_eq_moments β g4 g2 β2 a hm hρ R x, hnorm, h1, h3]; ring

/-- Case-1 sign and prefactor counterexample for the variational `β_2` term: on the smooth
symmetric uniform density on `[-1, 1]` (`ρ = 1/2`), `g4 = 1, g2 = 1, β = 2, β2 = 2, m = 1, a = 1,`
`x = 1`, the true RHS (`+(β_2 / β) * ∫ ...`) is `-20 + (1 / 4) * log 5`, strictly disagreeing
with literal `-(β_2 / 2) * ∫ ... = -20 - (1 / 4) * log 5`. -/
theorem erratum_variational_eq_beta2_sign :
    let ρ : ℝ → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let μ₂ : ℝ := ∫ y in Set.Icc (-1 : ℝ) 1, y ^ 2 * ρ y
    let lhs : ℝ := -(2 / (2 : ℝ)) *
      ∫ y in Set.Icc (-1 : ℝ) 1, variationalForceKernel 1 1 2 1 1 1 y * ρ y
    let trueRhs : ℝ := -(2 / (2 : ℝ)) * (8 * 1 * 1 ^ 3 + (24 * 1 * μ₂ + 4 * 1) * 1) +
      (2 / (2 : ℝ)) * ∫ y in Set.Icc (-1 : ℝ) 1, ((1 - y) / (1 ^ 2 + (1 - y) ^ 2)) * ρ y
    let litRhs : ℝ := -(2 / (2 : ℝ)) * (8 * 1 * 1 ^ 3 + (24 * 1 * μ₂ + 4 * 1) * 1) -
      (2 / (2 : ℝ)) * ∫ y in Set.Icc (-1 : ℝ) 1, ((1 - y) / (1 ^ 2 + (1 - y) ^ 2)) * ρ y
    ContDiff ℝ ⊤ ρ ∧ (∀ y : ℝ, ρ (-y) = ρ y) ∧ (∀ y : ℝ, 0 ≤ ρ y) ∧
      (∀ y ∈ Set.Icc (-1 : ℝ) 1,
        ρ y = Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ ↦ (1 / 2 : ℝ)) y) ∧
      (∫ y in Set.Icc (-1 : ℝ) 1, ρ y = 1) ∧ μ₂ = 1 / 3 ∧ lhs = trueRhs ∧
      trueRhs = -20 + (1 / 4) * Real.log 5 ∧ litRhs = -20 - (1 / 4) * Real.log 5 ∧
      lhs ≠ litRhs := by
  intro ρ μ₂ lhs trueRhs litRhs
  have hnorm : ∫ y in Set.Icc (-1 : ℝ) 1, ρ y = 1 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    simp [ρ]; norm_num
  have hmu2 : μ₂ = 1 / 3 := by
    dsimp [μ₂, ρ]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ by convert ((hasDerivAt_pow 3 y).div_const 3) using 1; ring)
        ((continuous_pow 2).intervalIntegrable _ _)]; norm_num
  have hker : ∫ y in Set.Icc (-1 : ℝ) 1, ((1 - y) / (1 ^ 2 + (1 - y) ^ 2)) * ρ y =
      (1 / 4) * Real.log 5 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    have hinv : Continuous fun y : ℝ ↦ (1 ^ 2 + (1 - y) ^ 2)⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun y ↦ by positivity
    have hcont : Continuous fun y : ℝ ↦ ((1 - y) / (1 ^ 2 + (1 - y) ^ 2)) * ρ y := by
      dsimp [ρ]; simp only [div_eq_mul_inv]; fun_prop
    have hd : ∀ y ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt
        (fun t ↦ -(1 / 4 : ℝ) * Real.log (1 + (1 - t) ^ 2))
        (((1 - y) / (1 ^ 2 + (1 - y) ^ 2)) * ρ y) y := fun y _ ↦ by
      have hne : 1 + (1 - y) ^ 2 ≠ 0 := by positivity
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) y := (hasDerivAt_id y).const_sub 1
      have hsq : HasDerivAt (fun t : ℝ ↦ 1 + (1 - t) ^ 2) (-(2 * (1 - y))) y := by
        convert ((hsub.pow 2).const_add 1) using 1; ring
      convert ((hsq.log hne).const_mul (-(1 / 4 : ℝ))) using 1; dsimp [ρ]; field_simp [hne]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]; norm_num
  have heq : lhs = trueRhs := variational_force_integral_eq_of_symm 2 1 1 2 1 one_ne_zero
    continuous_const (fun _ ↦ rfl) 1 hnorm 1
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  refine ⟨contDiff_const, fun _ ↦ rfl, fun _ ↦ by norm_num,
    fun y hy ↦ (Set.indicator_of_mem hy _).symm, hnorm, hmu2, heq,
    by dsimp [trueRhs]; rw [hmu2, hker]; norm_num,
    by dsimp [litRhs]; rw [hmu2, hker]; norm_num, ?_⟩
  rw [heq]; dsimp [trueRhs, litRhs]; rw [hmu2, hker]; linarith

end Variational
section BranchCuts

/-- One-cut square root `√s(z) = (z - a) √((z + a) / (z - a))` with branch cut `[-a, a]`. -/
def sqrtSOneCut (a : ℝ) (z : ℂ) : ℂ := (z - a) * Complex.sqrt ((z + a) / (z - a))
theorem sqrtSOneCut_def :
    sqrtSOneCut = fun (a : ℝ) (z : ℂ) ↦ (z - a) * Complex.sqrt ((z + a) / (z - a)) := by rfl
@[simp] theorem sqrtSOneCut_apply (a : ℝ) (z : ℂ) :
    sqrtSOneCut a z = (z - a) * Complex.sqrt ((z + a) / (z - a)) := by rfl

/-- Two-cut square root `(z^2 - b^2) √((z^2 - a^2) / (z^2 - b^2))` with cut `[-a,-b] ∪ [b,a]`.
-/
def sqrtSTwoCut (a b : ℝ) (z : ℂ) : ℂ :=
  (z ^ 2 - b ^ 2) * Complex.sqrt ((z ^ 2 - a ^ 2) / (z ^ 2 - b ^ 2))
theorem sqrtSTwoCut_def : sqrtSTwoCut = fun (a b : ℝ) (z : ℂ) ↦
    (z ^ 2 - b ^ 2) * Complex.sqrt ((z ^ 2 - a ^ 2) / (z ^ 2 - b ^ 2)) := by rfl
@[simp] theorem sqrtSTwoCut_apply (a b : ℝ) (z : ℂ) :
    sqrtSTwoCut a b z = (z ^ 2 - b ^ 2) * Complex.sqrt ((z ^ 2 - a ^ 2) / (z ^ 2 - b ^ 2)) := by
  rfl

private theorem complex_sq_sqrt (w : ℂ) : (Complex.sqrt w) ^ 2 = w := by
  rw [Complex.sqrt]; by_cases hw : w = 0
  · subst hw; norm_num
  · rw [Complex.cpow_def_of_ne_zero hw, ← Complex.exp_nat_mul,
      show (↑(2 : ℕ) : ℂ) * (Complex.log w * 2⁻¹) = Complex.log w by ring, Complex.exp_log hw]

theorem sqrtSOneCut_sq (a : ℝ) (z : ℂ) :
    (sqrtSOneCut a z) ^ 2 = z ^ 2 - (a : ℂ) ^ 2 := by
  by_cases hz : z = a
  · subst hz; simp [sqrtSOneCut_apply]
  · rw [sqrtSOneCut_apply, mul_pow, complex_sq_sqrt]; field_simp [sub_ne_zero.mpr hz]; ring

theorem sqrtSTwoCut_sq (a b : ℝ) {z : ℂ} (hz : z ^ 2 ≠ (b : ℂ) ^ 2) :
    (sqrtSTwoCut a b z) ^ 2 = (z ^ 2 - (a : ℂ) ^ 2) * (z ^ 2 - (b : ℂ) ^ 2) := by
  rw [sqrtSTwoCut_apply, mul_pow, complex_sq_sqrt]; field_simp [sub_ne_zero.mpr hz]

private theorem real_mul_sqrt_div {n d : ℝ} (hn : 0 ≤ n) (hd : 0 < d) :
    d * Real.sqrt (n / d) = Real.sqrt (n * d) := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ d * Real.sqrt (n / d)), mul_pow,
    Real.sq_sqrt (div_nonneg hn hd.le)]; field_simp [hd.ne']

private theorem ofReal_mul_sqrt_div {n d : ℝ} (hn : 0 ≤ n) (hd : 0 < d) :
    (d : ℂ) * Complex.sqrt ((n : ℂ) / (d : ℂ)) = (Real.sqrt (n * d) : ℂ) := by
  have hcs : Complex.sqrt (((n / d : ℝ) : ℂ)) = (Real.sqrt (n / d) : ℂ) := by
    simpa only [Complex.ofReal_re] using
      Complex.sqrt_of_nonneg (a := (((n / d : ℝ) : ℂ))) (by exact_mod_cast div_nonneg hn hd.le)
  rw [← Complex.ofReal_div, hcs, ← Complex.ofReal_mul, real_mul_sqrt_div hn hd]

theorem sqrtSOneCut_ofReal_of_gt {a x : ℝ} (ha : 0 ≤ a) (hx : a < x) :
    (sqrtSOneCut a x).re = Real.sqrt (x ^ 2 - a ^ 2) ∧ (sqrtSOneCut a x).im = 0 ∧
      0 < (sqrtSOneCut a x).re := by
  rw [show sqrtSOneCut a x = (Real.sqrt (x ^ 2 - a ^ 2) : ℂ) by
    rw [sqrtSOneCut_apply, ← Complex.ofReal_add, ← Complex.ofReal_sub,
      ofReal_mul_sqrt_div (by linarith) (by linarith)]; congr 2; ring]
  exact ⟨by simp, by simp, Real.sqrt_pos.mpr (by nlinarith)⟩

theorem sqrtSTwoCut_ofReal_of_gt {a b x : ℝ} (hb : 0 ≤ b) (hba : b < a) (hx : a < x) :
    (sqrtSTwoCut a b x).re = Real.sqrt ((x ^ 2 - a ^ 2) * (x ^ 2 - b ^ 2)) ∧
      (sqrtSTwoCut a b x).im = 0 ∧ 0 < (sqrtSTwoCut a b x).re := by
  rw [show sqrtSTwoCut a b x = (Real.sqrt ((x ^ 2 - a ^ 2) * (x ^ 2 - b ^ 2)) : ℂ) by
    rw [sqrtSTwoCut_apply, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      ofReal_mul_sqrt_div (by nlinarith) (by nlinarith)]]
  exact ⟨by simp, by simp, Real.sqrt_pos.mpr (mul_pos (by nlinarith) (by nlinarith))⟩

private theorem im_eq_zero_of_sq_eq_ofReal {z : ℂ} {r : ℝ} (h : z ^ 2 = (r : ℂ) ^ 2) :
    z.im = 0 := by rw [sq_eq_sq_iff_eq_or_eq_neg] at h; rcases h with rfl | rfl <;> simp

private theorem div_add_sub_im (a : ℝ) (z : ℂ) :
    ((z + a) / (z - a)).im = (-2 * a * z.im) / Complex.normSq (z - a) := by
  rw [Complex.div_im, ← sub_div]; congr 1; simp; ring

private theorem div_sq_sub_im (a b : ℝ) (z : ℂ) :
    ((z ^ 2 - (a : ℂ) ^ 2) / (z ^ 2 - (b : ℂ) ^ 2)).im =
      ((a ^ 2 - b ^ 2) * (2 * z.re * z.im)) / Complex.normSq (z ^ 2 - (b : ℂ) ^ 2) := by
  rw [Complex.div_im, ← sub_div]; congr 1; simp [sq]; ring

theorem div_add_sub_mem_slitPlane_of_im_pos (a : ℝ) {z : ℂ} (hz : 0 < z.im) :
    (z + a) / (z - a) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; by_cases ha : a = 0
  · subst ha; simp [show z ≠ 0 from fun h ↦ by simp [h] at hz]
  · right; rw [div_add_sub_im]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha) hz.ne')
      (Complex.normSq_pos.mpr fun h ↦ by
        have := congrArg Complex.im h; simp at this; linarith).ne'

theorem sqrtSOneCut_ne_zero_of_im_pos (a : ℝ) {z : ℂ} (hz : 0 < z.im) : sqrtSOneCut a z ≠ 0 := by
  intro h0; have hsq := congrArg (· ^ 2) h0
  rw [sqrtSOneCut_sq a z, zero_pow (by decide : 2 ≠ 0), sub_eq_zero] at hsq
  linarith [im_eq_zero_of_sq_eq_ofReal hsq]

theorem continuousOn_sqrtSOneCut_upperHalfPlane (a : ℝ) :
    ContinuousOn (sqrtSOneCut a) {z : ℂ | 0 < z.im} := fun z hz ↦
  ((continuousAt_id.sub continuousAt_const).mul
    (ContinuousAt.comp (f := fun w : ℂ ↦ (w + a) / (w - a))
      (Complex.continuousAt_sqrt ((div_add_sub_mem_slitPlane_of_im_pos a hz).imp le_of_lt id))
      ((continuousAt_id.add continuousAt_const).div (continuousAt_id.sub continuousAt_const)
        fun h ↦ by
          have := congrArg Complex.im h; simp at this; linarith [show 0 < z.im from hz]))
    ).continuousWithinAt

theorem div_sq_sub_mem_slitPlane_of_im_pos {a b : ℝ} (hba : b ^ 2 < a ^ 2) {z : ℂ}
    (hz : 0 < z.im) : (z ^ 2 - (a : ℂ) ^ 2) / (z ^ 2 - (b : ℂ) ^ 2) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  have hzb : z ^ 2 - (b : ℂ) ^ 2 ≠ 0 := fun h ↦ by
    linarith [im_eq_zero_of_sq_eq_ofReal (sub_eq_zero.mp h)]
  by_cases hre : z.re = 0
  · left
    have hq : (z ^ 2 - (a : ℂ) ^ 2) / (z ^ 2 - (b : ℂ) ^ 2) =
        (((z.im ^ 2 + a ^ 2) / (z.im ^ 2 + b ^ 2) : ℝ) : ℂ) := by
      have hden : (-z.im ^ 2 - b ^ 2 : ℝ) ≠ 0 := by nlinarith [sq_pos_of_pos hz]
      rw [show z ^ 2 = ((-z.im ^ 2 : ℝ) : ℂ) by apply Complex.ext <;> simp [sq, hre],
        ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
        ← Complex.ofReal_div, Complex.ofReal_inj]; field_simp [hden]; ring
    rw [hq, Complex.ofReal_re]
    exact div_pos (by nlinarith [sq_pos_of_pos hz]) (by nlinarith [sq_pos_of_pos hz])
  · right; rw [div_sq_sub_im]
    exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hba.ne')
      (mul_ne_zero (mul_ne_zero (by norm_num) hre) hz.ne')) (Complex.normSq_pos.mpr hzb).ne'

theorem sqrtSTwoCut_ne_zero_of_im_pos (a b : ℝ) {z : ℂ} (hz : 0 < z.im) :
    sqrtSTwoCut a b z ≠ 0 := by
  intro h0; have hsq := congrArg (· ^ 2) h0
  rw [sqrtSTwoCut_sq a b (fun h ↦ by linarith [im_eq_zero_of_sq_eq_ofReal h]),
    zero_pow (by decide : 2 ≠ 0), mul_eq_zero, sub_eq_zero, sub_eq_zero] at hsq
  rcases hsq with h | h <;> linarith [im_eq_zero_of_sq_eq_ofReal h]

theorem continuousOn_sqrtSTwoCut_upperHalfPlane {a b : ℝ} (hba : b ^ 2 < a ^ 2) :
    ContinuousOn (sqrtSTwoCut a b) {z : ℂ | 0 < z.im} := fun z hz ↦
  (((continuousAt_id.pow 2).sub continuousAt_const).mul
    (ContinuousAt.comp (f := fun w : ℂ ↦ (w ^ 2 - (a : ℂ) ^ 2) / (w ^ 2 - (b : ℂ) ^ 2))
      (Complex.continuousAt_sqrt ((div_sq_sub_mem_slitPlane_of_im_pos hba hz).imp le_of_lt id))
      (((continuousAt_id.pow 2).sub continuousAt_const).div
        ((continuousAt_id.pow 2).sub continuousAt_const) fun h ↦ by
          linarith [im_eq_zero_of_sq_eq_ofReal (sub_eq_zero.mp h),
            show 0 < z.im from hz]))).continuousWithinAt

private theorem tendsto_real_add_mul_I (y : ℝ) :
    Tendsto (fun m : ℝ ↦ (y : ℂ) + m * Complex.I) (𝓝[>] 0) (𝓝 (y : ℂ)) := by
  simpa using ((by fun_prop : Continuous fun m : ℝ ↦ (y : ℂ) + m * Complex.I).continuousAt.tendsto
    (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds

private theorem tendsto_sqrt_neg_of_im {w : ℝ → ℂ} {r : ℝ} (hr : 0 < r)
    (hw : Tendsto w (𝓝[>] 0) (𝓝 (-(r : ℂ)))) (posSign : Bool)
    (him : ∀ᶠ m in 𝓝[>] 0, if posSign then 0 ≤ (w m).im else (w m).im < 0) :
    Tendsto (fun m : ℝ ↦ Complex.sqrt (w m)) (𝓝[>] 0)
      (𝓝 ((if posSign then Complex.I else -Complex.I) * Real.sqrt r)) := by
  have hnorm : Tendsto (fun m ↦ ‖w m‖) (𝓝[>] 0) (𝓝 r) := by
    simpa [norm_neg, Complex.norm_real, abs_of_pos hr] using hw.norm
  have hre : Tendsto (fun m ↦ (w m).re) (𝓝[>] 0) (𝓝 (-r)) := by
    simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp hw
  have h1 : Tendsto (fun m ↦ (Real.sqrt ((‖w m‖ + (w m).re) / 2) : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (by
      simpa using ((hnorm.add hre).div_const 2).sqrt)).congr fun _ ↦ rfl
  have h2 : Tendsto (fun m ↦ (Real.sqrt ((‖w m‖ - (w m).re) / 2) : ℂ)) (𝓝[>] 0)
      (𝓝 (Real.sqrt r : ℂ)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (by
      simpa [show (r - -r) / 2 = r by ring] using ((hnorm.sub hre).div_const 2).sqrt)).congr
      fun _ ↦ rfl
  cases posSign
  · have hlim : Tendsto (fun m ↦ (Real.sqrt ((‖w m‖ + (w m).re) / 2) : ℂ) + (-1 : ℂ) *
        (Real.sqrt ((‖w m‖ - (w m).re) / 2) : ℂ) * Complex.I) (𝓝[>] 0)
        (𝓝 (-Complex.I * Real.sqrt r)) := by
      simpa [neg_mul, mul_comm Complex.I] using
        h1.add ((h2.const_mul (-1 : ℂ)).mul_const Complex.I)
    refine hlim.congr' (him.mono fun m hm ↦ ?_); dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte] at hm
    rw [Complex.sqrt_eq_real_add_ite, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hm)]
  · have hlim : Tendsto (fun m ↦ (Real.sqrt ((‖w m‖ + (w m).re) / 2) : ℂ) + (1 : ℂ) *
        (Real.sqrt ((‖w m‖ - (w m).re) / 2) : ℂ) * Complex.I) (𝓝[>] 0)
        (𝓝 (Complex.I * Real.sqrt r)) := by
      simpa [mul_comm Complex.I] using h1.add ((h2.const_mul (1 : ℂ)).mul_const Complex.I)
    refine hlim.congr' (him.mono fun m hm ↦ ?_); dsimp only; simp only [↓reduceIte] at hm
    rw [Complex.sqrt_eq_real_add_ite, ite_eq_left_iff.mpr fun h ↦ absurd hm h]

private theorem tendsto_mul_sqrt_div_neg {N D : ℝ → ℂ} {rN rD : ℝ}
    (hD : Tendsto D (𝓝[>] 0) (𝓝 (rD : ℂ))) (hN : Tendsto N (𝓝[>] 0) (𝓝 (rN : ℂ)))
    (hrD : rD ≠ 0) (hr : 0 < -(rN / rD)) (posIm : Bool)
    (him : ∀ᶠ m in 𝓝[>] 0, if posIm then 0 ≤ (N m / D m).im else (N m / D m).im < 0) :
    Tendsto (fun m ↦ D m * Complex.sqrt (N m / D m)) (𝓝[>] 0)
      (𝓝 ((rD : ℂ) * ((if posIm then Complex.I else -Complex.I) * Real.sqrt (-(rN / rD))))) := by
  have hw : Tendsto (fun m ↦ N m / D m) (𝓝[>] 0) (𝓝 (-((-(rN / rD) : ℝ) : ℂ))) := by
    have ht := hN.div hD (by exact_mod_cast hrD)
    rw [show (rN : ℂ) / (rD : ℂ) = -((-(rN / rD) : ℝ) : ℂ) by push_cast; ring] at ht
    exact ht.congr fun _ ↦ rfl
  exact hD.mul (tendsto_sqrt_neg_of_im hr hw posIm him)

/-- Boundary limit `sqrtSOneCut a (y + m * I) → I * √(a^2 - y^2)` as `m → 0+` on `(-a, a)`. -/
theorem tendsto_sqrtSOneCut_nhdsGT {a y : ℝ} (ha : 0 < a) (hy : y ∈ Set.Ioo (-a) a) :
    Tendsto (fun m : ℝ ↦ sqrtSOneCut a (y + m * Complex.I)) (𝓝[>] 0)
      (𝓝 (Complex.I * Real.sqrt (a ^ 2 - y ^ 2))) := by
  let z : ℝ → ℂ := fun m ↦ (y : ℂ) + m * Complex.I
  have hsub : Tendsto (fun m ↦ z m - a) (𝓝[>] 0) (𝓝 ((y - a : ℝ) : ℂ)) := by
    simpa using (tendsto_real_add_mul_I y).sub (tendsto_const_nhds (x := (a : ℂ)))
  have hadd : Tendsto (fun m ↦ z m + a) (𝓝[>] 0) (𝓝 ((y + a : ℝ) : ℂ)) := by
    simpa using (tendsto_real_add_mul_I y).add (tendsto_const_nhds (x := (a : ℂ)))
  have hay : 0 < a - y := by linarith [hy.2]
  have hneg : -((y + a) / (y - a)) = (a + y) / (a - y) := by
    field_simp [hay.ne', sub_ne_zero.mpr hy.2.ne]; ring
  have him : ∀ᶠ m in 𝓝[>] 0, if false then 0 ≤ ((z m + a) / (z m - a)).im
      else ((z m + a) / (z m - a)).im < 0 := by
    filter_upwards [self_mem_nhdsWithin] with m (hm : 0 < m)
    simp only [Bool.false_eq_true, ↓reduceIte, div_add_sub_im]
    have hns : 0 < Complex.normSq (z m - a) := Complex.normSq_pos.mpr fun h ↦ by
      have := congrArg Complex.im h; simp [z] at this; linarith
    rw [show (z m).im = m by simp [z]]; exact div_neg_of_neg_of_pos (by nlinarith) hns
  have hmul := tendsto_mul_sqrt_div_neg hsub hadd (sub_ne_zero.mpr hy.2.ne)
    (by rw [hneg]; exact div_pos (by linarith [hy.1]) hay) false him
  rw [show ((y - a : ℝ) : ℂ) * ((if false then Complex.I else -Complex.I) *
      Real.sqrt (-((y + a) / (y - a)))) = Complex.I * Real.sqrt (a ^ 2 - y ^ 2) by
    simp only [Bool.false_eq_true, ↓reduceIte, neg_mul]
    rw [show ((y - a : ℝ) : ℂ) * -(Complex.I * (Real.sqrt (-((y + a) / (y - a))) : ℂ)) =
        Complex.I * (((a - y) * Real.sqrt ((a + y) / (a - y)) : ℝ) : ℂ) by
          rw [hneg]; push_cast; ring,
      real_mul_sqrt_div (by linarith [hy.1]) hay, show (a + y) * (a - y) = a ^ 2 - y ^ 2 by ring]
  ] at hmul; exact hmul.congr fun m ↦ (sqrtSOneCut_apply a (y + m * Complex.I)).symm

private theorem tendsto_sqrtSTwoCut_nhdsGT_aux {a b y : ℝ} (hyb : b ^ 2 < y ^ 2)
    (hya : y ^ 2 < a ^ 2) (posSign : Bool) (hsgn : if posSign then 0 < y else y < 0) :
    Tendsto (fun m : ℝ ↦ sqrtSTwoCut a b (y + m * Complex.I)) (𝓝[>] 0)
      (𝓝 ((if posSign then Complex.I else -Complex.I) *
        Real.sqrt ((a ^ 2 - y ^ 2) * (y ^ 2 - b ^ 2)))) := by
  let z : ℝ → ℂ := fun m ↦ (y : ℂ) + m * Complex.I
  have hsub : Tendsto (fun m ↦ z m ^ 2 - (b : ℂ) ^ 2) (𝓝[>] 0)
      (𝓝 ((y ^ 2 - b ^ 2 : ℝ) : ℂ)) := by
    simpa using ((tendsto_real_add_mul_I y).pow 2).sub (tendsto_const_nhds (x := (b : ℂ) ^ 2))
  have hadd : Tendsto (fun m ↦ z m ^ 2 - (a : ℂ) ^ 2) (𝓝[>] 0)
      (𝓝 ((y ^ 2 - a ^ 2 : ℝ) : ℂ)) := by
    simpa using ((tendsto_real_add_mul_I y).pow 2).sub (tendsto_const_nhds (x := (a : ℂ) ^ 2))
  have hyb_pos : 0 < y ^ 2 - b ^ 2 := by linarith
  have hneg : -((y ^ 2 - a ^ 2) / (y ^ 2 - b ^ 2)) = (a ^ 2 - y ^ 2) / (y ^ 2 - b ^ 2) := by ring
  have him : ∀ᶠ m in 𝓝[>] 0, if posSign
      then 0 ≤ ((z m ^ 2 - (a : ℂ) ^ 2) / (z m ^ 2 - (b : ℂ) ^ 2)).im
      else ((z m ^ 2 - (a : ℂ) ^ 2) / (z m ^ 2 - (b : ℂ) ^ 2)).im < 0 := by
    filter_upwards [self_mem_nhdsWithin] with m (hm : 0 < m)
    have hns : 0 < Complex.normSq (z m ^ 2 - (b : ℂ) ^ 2) := Complex.normSq_pos.mpr fun h ↦ by
      linarith [im_eq_zero_of_sq_eq_ofReal (sub_eq_zero.mp h), show (z m).im = m by simp [z]]
    cases posSign <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsgn ⊢ <;>
      rw [div_sq_sub_im, show (z m).re = y by simp [z], show (z m).im = m by simp [z]]
    · exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by nlinarith)) hns
    · exact div_nonneg (mul_nonneg (by linarith) (by nlinarith)) hns.le
  have hmul := tendsto_mul_sqrt_div_neg hsub hadd hyb_pos.ne'
    (by rw [hneg]; exact div_pos (by linarith) hyb_pos) posSign him
  rw [show ((y ^ 2 - b ^ 2 : ℝ) : ℂ) * ((if posSign then Complex.I else -Complex.I) *
      Real.sqrt (-((y ^ 2 - a ^ 2) / (y ^ 2 - b ^ 2)))) = (if posSign then Complex.I else
        -Complex.I) * Real.sqrt ((a ^ 2 - y ^ 2) * (y ^ 2 - b ^ 2)) by
    rw [hneg, ← mul_assoc, mul_comm ((y ^ 2 - b ^ 2 : ℝ) : ℂ), mul_assoc, ← Complex.ofReal_mul,
      real_mul_sqrt_div (by linarith) hyb_pos]] at hmul
  exact hmul.congr fun m ↦ (sqrtSTwoCut_apply a b (y + m * Complex.I)).symm

/-- Boundary limit `sqrtSTwoCut a b (y + m * I) → I * √((a^2 - y^2)(y^2 - b^2))` on `(b, a)`. -/
theorem tendsto_sqrtSTwoCut_nhdsGT_pos {a b y : ℝ} (hb : 0 ≤ b) (hy : y ∈ Set.Ioo b a) :
    Tendsto (fun m : ℝ ↦ sqrtSTwoCut a b (y + m * Complex.I)) (𝓝[>] 0)
      (𝓝 (Complex.I * Real.sqrt ((a ^ 2 - y ^ 2) * (y ^ 2 - b ^ 2)))) := by
  simpa using tendsto_sqrtSTwoCut_nhdsGT_aux (a := a) (b := b) (y := y)
    (by nlinarith [hy.1]) (by nlinarith [hy.1, hy.2]) true (by simp; linarith [hy.1])

/-- Boundary limit `sqrtSTwoCut a b (y + m * I) → -I * √((a^2 - y^2)(y^2 - b^2))` on
`(-a, -b)`. -/
theorem tendsto_sqrtSTwoCut_nhdsGT_neg {a b y : ℝ} (hb : 0 ≤ b) (hy : y ∈ Set.Ioo (-a) (-b)) :
    Tendsto (fun m : ℝ ↦ sqrtSTwoCut a b (y + m * Complex.I)) (𝓝[>] 0)
      (𝓝 (-Complex.I * Real.sqrt ((a ^ 2 - y ^ 2) * (y ^ 2 - b ^ 2)))) := by
  simpa using tendsto_sqrtSTwoCut_nhdsGT_aux (a := a) (b := b) (y := y)
    (by nlinarith [hy.2]) (by nlinarith [hy.1, hy.2]) false (by simp; linarith [hy.2])

/-- Fredholm integral kernel `K_{Σ, m}(x, y) = Re(1 / (√s(y + i m) (y + i m - x)))`. -/
def kernelKSigma (sqrtS : ℂ → ℂ) (m x y : ℝ) : ℝ :=
  ((sqrtS (y + m * Complex.I) * (y + m * Complex.I - x))⁻¹).re
theorem kernelKSigma_def : kernelKSigma = fun (sqrtS : ℂ → ℂ) (m x y : ℝ) ↦
    ((sqrtS (y + m * Complex.I) * (y + m * Complex.I - x))⁻¹).re := by rfl
@[simp] theorem kernelKSigma_apply (sqrtS : ℂ → ℂ) (m x y : ℝ) : kernelKSigma sqrtS m x y =
    ((sqrtS (y + m * Complex.I) * (y + m * Complex.I - x))⁻¹).re := by rfl

/-- Resolvent moment kernel `R_{Σ, m}^n(y) = Re((y + i m)^n / √s(y + i m))`. -/
def resRSigma (sqrtS : ℂ → ℂ) (m : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  ((y + m * Complex.I) ^ n / sqrtS (y + m * Complex.I)).re
theorem resRSigma_def : resRSigma = fun (sqrtS : ℂ → ℂ) (m : ℝ) (n : ℕ) (y : ℝ) ↦
    ((y + m * Complex.I) ^ n / sqrtS (y + m * Complex.I)).re := by rfl
@[simp] theorem resRSigma_apply (sqrtS : ℂ → ℂ) (m : ℝ) (n : ℕ) (y : ℝ) :
    resRSigma sqrtS m n y = ((y + m * Complex.I) ^ n / sqrtS (y + m * Complex.I)).re := by rfl

/-- Exact Poisson decomposition of `kernelKSigma`. -/
theorem kernelKSigma_eq_poisson (sqrtS : ℂ → ℂ) (m x y : ℝ) :
    kernelKSigma sqrtS m x y =
      ((sqrtS (y + m * Complex.I))⁻¹).re * ((y - x) / ((y - x) ^ 2 + m ^ 2)) +
        ((sqrtS (y + m * Complex.I))⁻¹).im * (m / ((y - x) ^ 2 + m ^ 2)) := by
  let z : ℂ := ((y - x : ℝ) : ℂ) + m * Complex.I
  rw [kernelKSigma_apply, mul_inv, show (y : ℂ) + m * Complex.I - x = z by
      simp only [z, Complex.ofReal_sub]; ring, Complex.inv_def z,
    show Complex.normSq z = (y - x) ^ 2 + m ^ 2 by simp [z, Complex.normSq_apply]; ring,
    mul_left_comm, ← mul_assoc, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, show z.re = y - x by simp [z], show z.im = m by simp [z]]
  ring

end BranchCuts
section FredholmSystems

/-- One-cut Fredholm integral system (`eq:one_cut_problem`) on `[-a, a]`. -/
def OneCutFredholmSystem (β β2 g4 g2' a μ₂ m : ℝ) (ρ : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc (-a) a, ρ x = (Real.sqrt (a ^ 2 - x ^ 2) / Real.pi) *
    ((2 / β) * (8 * g4 * x ^ 2 + (4 * g4 * a ^ 2 + 24 * g4 * μ₂ + 4 * g2')) +
      (β2 / β) * ∫ y in Set.Icc (-a) a, kernelKSigma (sqrtSOneCut a) m x y * ρ y)) ∧
  β + β2 * (1 - ∫ y in Set.Icc (-a) a, resRSigma (sqrtSOneCut a) m 1 y * ρ y) =
    6 * g4 * a ^ 4 + (24 * g4 * μ₂ + 4 * g2') * a ^ 2 ∧ μ₂ = ∫ x in Set.Icc (-a) a, x ^ 2 * ρ x
theorem oneCutFredholmSystem_def : OneCutFredholmSystem = fun (β β2 g4 g2' a μ₂ m : ℝ)
    (ρ : ℝ → ℝ) ↦ (∀ x ∈ Set.Icc (-a) a, ρ x = (Real.sqrt (a ^ 2 - x ^ 2) / Real.pi) *
      ((2 / β) * (8 * g4 * x ^ 2 + (4 * g4 * a ^ 2 + 24 * g4 * μ₂ + 4 * g2')) +
        (β2 / β) * ∫ y in Set.Icc (-a) a, kernelKSigma (sqrtSOneCut a) m x y * ρ y)) ∧
    β + β2 * (1 - ∫ y in Set.Icc (-a) a, resRSigma (sqrtSOneCut a) m 1 y * ρ y) =
      6 * g4 * a ^ 4 + (24 * g4 * μ₂ + 4 * g2') * a ^ 2 ∧
    μ₂ = ∫ x in Set.Icc (-a) a, x ^ 2 * ρ x := by rfl
theorem oneCutFredholmSystem_iff (β β2 g4 g2' a μ₂ m : ℝ) (ρ : ℝ → ℝ) :
    OneCutFredholmSystem β β2 g4 g2' a μ₂ m ρ ↔ (∀ x ∈ Set.Icc (-a) a, ρ x =
      (Real.sqrt (a ^ 2 - x ^ 2) / Real.pi) * ((2 / β) * (8 * g4 * x ^ 2 +
        (4 * g4 * a ^ 2 + 24 * g4 * μ₂ + 4 * g2')) +
          (β2 / β) * ∫ y in Set.Icc (-a) a, kernelKSigma (sqrtSOneCut a) m x y * ρ y)) ∧
      β + β2 * (1 - ∫ y in Set.Icc (-a) a, resRSigma (sqrtSOneCut a) m 1 y * ρ y) =
        6 * g4 * a ^ 4 + (24 * g4 * μ₂ + 4 * g2') * a ^ 2 ∧
      μ₂ = ∫ x in Set.Icc (-a) a, x ^ 2 * ρ x := by rfl

/-- Two-cut Fredholm integral system (`eq:two_cut_problem`) on `[-a, -b] ∪ [b, a]`. -/
def TwoCutFredholmSystem (β β2 g4 g2' a b μ₂ m : ℝ) (ρ : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc (-a) (-b) ∪ Set.Icc b a, ρ x = (Real.sqrt ((x ^ 2 - b ^ 2) * (a ^ 2 - x ^ 2)) /
    Real.pi) * ((2 / β) * (8 * g4 * |x|) + (β2 / β) * ∫ y in Set.Icc (-a) (-b) ∪ Set.Icc b a,
      kernelKSigma (sqrtSTwoCut a b) m x y * ρ y)) ∧
  0 = β2 * (∫ y in Set.Icc (-a) (-b) ∪ Set.Icc b a, resRSigma (sqrtSTwoCut a b) m 0 y * ρ y) +
    8 * g4 * (a ^ 2 + b ^ 2) + (48 * g4 * μ₂ + 8 * g2') ∧
  β + β2 * (1 - ∫ y in Set.Icc (-a) (-b) ∪ Set.Icc b a, resRSigma (sqrtSTwoCut a b) m 2 y *
    ρ y) = 2 * g4 * (3 * a ^ 4 + 2 * a ^ 2 * b ^ 2 + 3 * b ^ 4) +
      (24 * g4 * μ₂ + 4 * g2') * (a ^ 2 + b ^ 2) ∧
  μ₂ = ∫ x in Set.Icc (-a) (-b) ∪ Set.Icc b a, x ^ 2 * ρ x
theorem twoCutFredholmSystem_def : TwoCutFredholmSystem = fun (β β2 g4 g2' a b μ₂ m : ℝ)
    (ρ : ℝ → ℝ) ↦ (∀ x ∈ Set.Icc (-a) (-b) ∪ Set.Icc b a, ρ x =
      (Real.sqrt ((x ^ 2 - b ^ 2) * (a ^ 2 - x ^ 2)) / Real.pi) * ((2 / β) * (8 * g4 * |x|) +
        (β2 / β) * ∫ y in Set.Icc (-a) (-b) ∪ Set.Icc b a,
          kernelKSigma (sqrtSTwoCut a b) m x y * ρ y)) ∧
    0 = β2 * (∫ y in Set.Icc (-a) (-b) ∪ Set.Icc b a, resRSigma (sqrtSTwoCut a b) m 0 y * ρ y) +
      8 * g4 * (a ^ 2 + b ^ 2) + (48 * g4 * μ₂ + 8 * g2') ∧
    β + β2 * (1 - ∫ y in Set.Icc (-a) (-b) ∪ Set.Icc b a, resRSigma (sqrtSTwoCut a b) m 2 y *
      ρ y) = 2 * g4 * (3 * a ^ 4 + 2 * a ^ 2 * b ^ 2 + 3 * b ^ 4) +
        (24 * g4 * μ₂ + 4 * g2') * (a ^ 2 + b ^ 2) ∧
    μ₂ = ∫ x in Set.Icc (-a) (-b) ∪ Set.Icc b a, x ^ 2 * ρ x := by rfl
theorem twoCutFredholmSystem_iff (β β2 g4 g2' a b μ₂ m : ℝ) (ρ : ℝ → ℝ) :
    TwoCutFredholmSystem β β2 g4 g2' a b μ₂ m ρ ↔
      (∀ x ∈ Set.Icc (-a) (-b) ∪ Set.Icc b a, ρ x = (Real.sqrt ((x ^ 2 - b ^ 2) * (a ^ 2 - x ^ 2))
        / Real.pi) * ((2 / β) * (8 * g4 * |x|) + (β2 / β) *
          ∫ y in Set.Icc (-a) (-b) ∪ Set.Icc b a, kernelKSigma (sqrtSTwoCut a b) m x y * ρ y)) ∧
      0 = β2 * (∫ y in Set.Icc (-a) (-b) ∪ Set.Icc b a, resRSigma (sqrtSTwoCut a b) m 0 y * ρ y) +
        8 * g4 * (a ^ 2 + b ^ 2) + (48 * g4 * μ₂ + 8 * g2') ∧
      β + β2 * (1 - ∫ y in Set.Icc (-a) (-b) ∪ Set.Icc b a, resRSigma (sqrtSTwoCut a b) m 2 y *
        ρ y) = 2 * g4 * (3 * a ^ 4 + 2 * a ^ 2 * b ^ 2 + 3 * b ^ 4) +
          (24 * g4 * μ₂ + 4 * g2') * (a ^ 2 + b ^ 2) ∧
      μ₂ = ∫ x in Set.Icc (-a) (-b) ∪ Set.Icc b a, x ^ 2 * ρ x := by rfl

private theorem re_ofReal_div_sgn_mul {sgn : ℂ} (hs : sgn = Complex.I ∨ sgn = -Complex.I)
    (a b : ℝ) : ((a : ℂ) / (sgn * b)).re = 0 := by
  rw [div_eq_mul_inv, mul_inv, Complex.mul_re]
  rcases hs with rfl | rfl <;> simp [← Complex.ofReal_inv, Complex.inv_I]

private theorem tendsto_kernelKSigma_of_imag_limit {sqrtS : ℂ → ℂ} {sgn : ℂ} {r x y : ℝ}
    (hsgn : sgn = Complex.I ∨ sgn = -Complex.I) (hr : 0 < r) (hyx : y ≠ x)
    (hlim : Tendsto (fun m : ℝ ↦ sqrtS (y + m * Complex.I)) (𝓝[>] 0) (𝓝 (sgn * r))) :
    Tendsto (fun m : ℝ ↦ kernelKSigma sqrtS m x y) (𝓝[>] 0) (𝓝 0) := by
  have hsgn0 : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> simp
  have h0 := Complex.continuous_re.continuousAt.tendsto.comp ((hlim.mul
    ((tendsto_real_add_mul_I y).sub (tendsto_const_nhds (x := (x : ℂ))))).inv₀ (mul_ne_zero
    (mul_ne_zero hsgn0 (by exact_mod_cast hr.ne')) (by exact_mod_cast sub_ne_zero.mpr hyx)))
  rw [show ((sgn * r * ((y : ℂ) - x))⁻¹).re = 0 by
    rw [show (sgn * r * ((y : ℂ) - x))⁻¹ = ((1 : ℝ) : ℂ) / (sgn * ↑(r * (y - x))) by
      push_cast; ring, re_ofReal_div_sgn_mul hsgn]] at h0
  exact h0.congr fun m ↦ (kernelKSigma_apply sqrtS m x y).symm

private theorem tendsto_resRSigma_of_imag_limit {sqrtS : ℂ → ℂ} {sgn : ℂ} {r y : ℝ}
    (hsgn : sgn = Complex.I ∨ sgn = -Complex.I) (hr : 0 < r) (n : ℕ)
    (hlim : Tendsto (fun m : ℝ ↦ sqrtS (y + m * Complex.I)) (𝓝[>] 0) (𝓝 (sgn * r))) :
    Tendsto (fun m : ℝ ↦ resRSigma sqrtS m n y) (𝓝[>] 0) (𝓝 0) := by
  have hsgn0 : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> simp
  have h0 := Complex.continuous_re.continuousAt.tendsto.comp
    (((tendsto_real_add_mul_I y).pow n).div hlim (mul_ne_zero hsgn0 (by exact_mod_cast hr.ne')))
  rw [show ((y : ℂ) ^ n / (sgn * r)).re = 0 by
    simpa [Complex.ofReal_pow] using re_ofReal_div_sgn_mul hsgn (y ^ n) r] at h0
  exact h0.congr fun m ↦ (resRSigma_apply sqrtS m n y).symm

private theorem tendsto_inv_sqrtSOneCut_nhdsGT {a y : ℝ} (ha : 0 < a) (hy : y ∈ Set.Ioo (-a) a) :
    Tendsto (fun m : ℝ ↦ ((sqrtSOneCut a (y + m * Complex.I))⁻¹).re) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun m : ℝ ↦ ((sqrtSOneCut a (y + m * Complex.I))⁻¹).im) (𝓝[>] 0)
      (𝓝 (-(1 / Real.sqrt (a ^ 2 - y ^ 2)))) := by
  have hinv := (tendsto_sqrtSOneCut_nhdsGT ha hy).inv₀ (mul_ne_zero Complex.I_ne_zero
    (by exact_mod_cast (Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2])).ne'))
  refine ⟨?_, ?_⟩
  · have h := Complex.continuous_re.continuousAt.tendsto.comp hinv
    rwa [show (Complex.I * Real.sqrt (a ^ 2 - y ^ 2))⁻¹.re = 0 by
      rw [inv_eq_one_div, Complex.div_re]; simp] at h
  · have h := Complex.continuous_im.continuousAt.tendsto.comp hinv
    rwa [show (Complex.I * Real.sqrt (a ^ 2 - y ^ 2))⁻¹.im = -(1 / Real.sqrt (a ^ 2 - y ^ 2)) by
      rw [inv_eq_one_div, Complex.div_im]; simp [Complex.normSq_apply]] at h

/-- Pointwise vanishing of `kernelKSigma (sqrtSOneCut a) m x y` as `m → 0+` on `(-a, a)` for
`y ≠ x`. -/
theorem tendsto_kernelKSigma_oneCut_nhdsGT {a x y : ℝ} (ha : 0 < a) (hy : y ∈ Set.Ioo (-a) a)
    (hyx : y ≠ x) : Tendsto (fun m : ℝ ↦ kernelKSigma (sqrtSOneCut a) m x y) (𝓝[>] 0) (𝓝 0) :=
  tendsto_kernelKSigma_of_imag_limit (Or.inl rfl)
    (Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2])) hyx (tendsto_sqrtSOneCut_nhdsGT ha hy)

/-- Diagonal Poisson scaling `m * kernelKSigma (sqrtSOneCut a) m x x → -1 / √(a^2 - x^2)`. -/
theorem tendsto_mul_kernelKSigma_oneCut_diag_nhdsGT {a x : ℝ} (ha : 0 < a)
    (hx : x ∈ Set.Ioo (-a) a) :
    Tendsto (fun m : ℝ ↦ m * kernelKSigma (sqrtSOneCut a) m x x) (𝓝[>] 0)
      (𝓝 (-(1 / Real.sqrt (a ^ 2 - x ^ 2)))) := by
  refine (tendsto_inv_sqrtSOneCut_nhdsGT ha hx).2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with m (hm : 0 < m)
  rw [kernelKSigma_eq_poisson]; field_simp [hm.ne']; ring

/-- Poisson kernel scaling on `(-a, a)` as `m → 0+`. -/
theorem tendsto_poisson_rescaled_kernelKSigma_oneCut_nhdsGT {a x y : ℝ} (ha : 0 < a)
    (hy : y ∈ Set.Ioo (-a) a) :
    Tendsto (fun m : ℝ ↦ ((y - x) ^ 2 + m ^ 2) * kernelKSigma (sqrtSOneCut a) m x y -
      (-(1 / Real.sqrt (a ^ 2 - y ^ 2))) * m) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hre, him⟩ := tendsto_inv_sqrtSOneCut_nhdsGT ha hy
  have h0 := (hre.mul_const (y - x)).add ((him.sub (tendsto_const_nhds (x :=
    -(1 / Real.sqrt (a ^ 2 - y ^ 2))))).mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))
  rw [zero_mul, sub_self, zero_mul, add_zero] at h0
  refine h0.congr' (eventually_nhdsWithin_of_forall fun m hm ↦ ?_)
  have hpos : (y - x) ^ 2 + m ^ 2 ≠ 0 := by have : 0 < m := hm; positivity
  dsimp only [id_eq]; rw [kernelKSigma_eq_poisson]; field_simp [hpos]; ring

/-- Vanishing of `resRSigma (sqrtSOneCut a) m n y → 0` as `m → 0+` on `(-a, a)`. -/
theorem tendsto_resRSigma_oneCut_nhdsGT {a y : ℝ} (ha : 0 < a) (hy : y ∈ Set.Ioo (-a) a)
    (n : ℕ) : Tendsto (fun m : ℝ ↦ resRSigma (sqrtSOneCut a) m n y) (𝓝[>] 0) (𝓝 0) :=
  tendsto_resRSigma_of_imag_limit (Or.inl rfl)
    (Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2])) n (tendsto_sqrtSOneCut_nhdsGT ha hy)

private theorem tendsto_sqrtSTwoCut_branch {a b y : ℝ} (hb : 0 ≤ b)
    (hy : y ∈ Set.Ioo b a ∪ Set.Ioo (-a) (-b)) :
    ∃ sgn : ℂ, (sgn = Complex.I ∨ sgn = -Complex.I) ∧
      0 < (a ^ 2 - y ^ 2) * (y ^ 2 - b ^ 2) ∧
      Tendsto (fun m : ℝ ↦ sqrtSTwoCut a b (y + m * Complex.I)) (𝓝[>] 0)
        (𝓝 (sgn * Real.sqrt ((a ^ 2 - y ^ 2) * (y ^ 2 - b ^ 2)))) := by
  rcases hy with hy1 | hy2
  · exact ⟨Complex.I, Or.inl rfl, mul_pos (by nlinarith [hy1.1, hy1.2]) (by nlinarith [hy1.1]),
      tendsto_sqrtSTwoCut_nhdsGT_pos hb hy1⟩
  · exact ⟨-Complex.I, Or.inr rfl, mul_pos (by nlinarith [hy2.1, hy2.2]) (by nlinarith [hy2.2]),
      tendsto_sqrtSTwoCut_nhdsGT_neg hb hy2⟩

/-- Pointwise vanishing of `kernelKSigma (sqrtSTwoCut a b) m x y` as `m → 0+` on
`(-a, -b) ∪ (b, a)` with `y ≠ x`. -/
theorem tendsto_kernelKSigma_twoCut_nhdsGT {a b x y : ℝ} (hb : 0 ≤ b)
    (hy : y ∈ Set.Ioo b a ∪ Set.Ioo (-a) (-b)) (hyx : y ≠ x) :
    Tendsto (fun m : ℝ ↦ kernelKSigma (sqrtSTwoCut a b) m x y) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨_, hsgn, hpos, hlim⟩ := tendsto_sqrtSTwoCut_branch hb hy
  exact tendsto_kernelKSigma_of_imag_limit hsgn (Real.sqrt_pos.mpr hpos) hyx hlim

/-- Vanishing of `resRSigma (sqrtSTwoCut a b) m n y → 0` as `m → 0+` on `(-a, -b) ∪ (b, a)`. -/
theorem tendsto_resRSigma_twoCut_nhdsGT {a b y : ℝ} (hb : 0 ≤ b)
    (hy : y ∈ Set.Ioo b a ∪ Set.Ioo (-a) (-b)) (n : ℕ) :
    Tendsto (fun m : ℝ ↦ resRSigma (sqrtSTwoCut a b) m n y) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨_, hsgn, hpos, hlim⟩ := tendsto_sqrtSTwoCut_branch hb hy
  exact tendsto_resRSigma_of_imag_limit hsgn (Real.sqrt_pos.mpr hpos) n hlim

/-- Reduced `m = 0` one-cut system from the nascent-delta `m → 0+` limit. -/
def OneCutMasslessSystem (β β2 g4 g2' a μ₂ : ℝ) (ρ : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc (-a) a, (1 + β2 / β) * ρ x = (Real.sqrt (a ^ 2 - x ^ 2) / Real.pi) *
    ((2 / β) * (8 * g4 * x ^ 2 + (4 * g4 * a ^ 2 + 24 * g4 * μ₂ + 4 * g2')))) ∧
  β + β2 = 6 * g4 * a ^ 4 + (24 * g4 * μ₂ + 4 * g2') * a ^ 2 ∧
  μ₂ = ∫ x in Set.Icc (-a) a, x ^ 2 * ρ x
theorem oneCutMasslessSystem_def : OneCutMasslessSystem = fun (β β2 g4 g2' a μ₂ : ℝ)
    (ρ : ℝ → ℝ) ↦ (∀ x ∈ Set.Icc (-a) a, (1 + β2 / β) * ρ x =
      (Real.sqrt (a ^ 2 - x ^ 2) / Real.pi) *
        ((2 / β) * (8 * g4 * x ^ 2 + (4 * g4 * a ^ 2 + 24 * g4 * μ₂ + 4 * g2')))) ∧
    β + β2 = 6 * g4 * a ^ 4 + (24 * g4 * μ₂ + 4 * g2') * a ^ 2 ∧
    μ₂ = ∫ x in Set.Icc (-a) a, x ^ 2 * ρ x := by rfl
theorem oneCutMasslessSystem_iff (β β2 g4 g2' a μ₂ : ℝ) (ρ : ℝ → ℝ) :
    OneCutMasslessSystem β β2 g4 g2' a μ₂ ρ ↔ (∀ x ∈ Set.Icc (-a) a, (1 + β2 / β) * ρ x =
      (Real.sqrt (a ^ 2 - x ^ 2) / Real.pi) *
        ((2 / β) * (8 * g4 * x ^ 2 + (4 * g4 * a ^ 2 + 24 * g4 * μ₂ + 4 * g2')))) ∧
      β + β2 = 6 * g4 * a ^ 4 + (24 * g4 * μ₂ + 4 * g2') * a ^ 2 ∧
      μ₂ = ∫ x in Set.Icc (-a) a, x ^ 2 * ρ x := by rfl

/-- Reduced `m = 0` two-cut system from the nascent-delta `m → 0+` limit. -/
def TwoCutMasslessSystem (β β2 g4 g2' a b μ₂ : ℝ) (ρ : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc (-a) (-b) ∪ Set.Icc b a, (1 + β2 / β) * ρ x =
    (Real.sqrt ((x ^ 2 - b ^ 2) * (a ^ 2 - x ^ 2)) / Real.pi) * ((2 / β) * (8 * g4 * |x|))) ∧
  0 = 8 * g4 * (a ^ 2 + b ^ 2) + (48 * g4 * μ₂ + 8 * g2') ∧
  β + β2 = 2 * g4 * (3 * a ^ 4 + 2 * a ^ 2 * b ^ 2 + 3 * b ^ 4) +
    (24 * g4 * μ₂ + 4 * g2') * (a ^ 2 + b ^ 2) ∧
  μ₂ = ∫ x in Set.Icc (-a) (-b) ∪ Set.Icc b a, x ^ 2 * ρ x
theorem twoCutMasslessSystem_def : TwoCutMasslessSystem = fun (β β2 g4 g2' a b μ₂ : ℝ)
    (ρ : ℝ → ℝ) ↦ (∀ x ∈ Set.Icc (-a) (-b) ∪ Set.Icc b a, (1 + β2 / β) * ρ x =
      (Real.sqrt ((x ^ 2 - b ^ 2) * (a ^ 2 - x ^ 2)) / Real.pi) * ((2 / β) * (8 * g4 * |x|))) ∧
    0 = 8 * g4 * (a ^ 2 + b ^ 2) + (48 * g4 * μ₂ + 8 * g2') ∧
    β + β2 = 2 * g4 * (3 * a ^ 4 + 2 * a ^ 2 * b ^ 2 + 3 * b ^ 4) +
      (24 * g4 * μ₂ + 4 * g2') * (a ^ 2 + b ^ 2) ∧
    μ₂ = ∫ x in Set.Icc (-a) (-b) ∪ Set.Icc b a, x ^ 2 * ρ x := by rfl
theorem twoCutMasslessSystem_iff (β β2 g4 g2' a b μ₂ : ℝ) (ρ : ℝ → ℝ) :
    TwoCutMasslessSystem β β2 g4 g2' a b μ₂ ρ ↔
      (∀ x ∈ Set.Icc (-a) (-b) ∪ Set.Icc b a, (1 + β2 / β) * ρ x =
        (Real.sqrt ((x ^ 2 - b ^ 2) * (a ^ 2 - x ^ 2)) / Real.pi) *
          ((2 / β) * (8 * g4 * |x|))) ∧
      0 = 8 * g4 * (a ^ 2 + b ^ 2) + (48 * g4 * μ₂ + 8 * g2') ∧
      β + β2 = 2 * g4 * (3 * a ^ 4 + 2 * a ^ 2 * b ^ 2 + 3 * b ^ 4) +
        (24 * g4 * μ₂ + 4 * g2') * (a ^ 2 + b ^ 2) ∧
      μ₂ = ∫ x in Set.Icc (-a) (-b) ∪ Set.Icc b a, x ^ 2 * ρ x := by rfl

private theorem mul_massless_iff_fermionless {β β2 : ℝ} (hβ : β ≠ 0) (hβs : β + β2 ≠ 0)
    (r c q : ℝ) : (1 + β2 / β) * r = c * ((2 / β) * q) ↔ r = c * ((2 / (β + β2)) * q) := by
  constructor <;> intro h
  · calc r = (β / (β + β2)) * ((1 + β2 / β) * r) := by field_simp [hβ, hβs]
      _ = (β / (β + β2)) * (c * ((2 / β) * q)) := by rw [h]
      _ = c * ((2 / (β + β2)) * q) := by field_simp [hβ, hβs]
  · rw [h]; field_simp [hβ, hβs]

/-- Equivalence of `OneCutMasslessSystem` with fermionless `OneCutFredholmSystem`. -/
theorem oneCutMasslessSystem_iff_fermionless {β β2 : ℝ} (hβ : β ≠ 0) (hβs : β + β2 ≠ 0)
    (g4 g2' a μ₂ m : ℝ) (ρ : ℝ → ℝ) :
    OneCutMasslessSystem β β2 g4 g2' a μ₂ ρ ↔
      OneCutFredholmSystem (β + β2) 0 g4 g2' a μ₂ m ρ := by
  rw [oneCutMasslessSystem_iff, oneCutFredholmSystem_iff]
  simp only [zero_div, zero_mul, add_zero]
  exact and_congr (forall₂_congr fun _ _ ↦ mul_massless_iff_fermionless hβ hβs _ _ _) Iff.rfl

/-- Equivalence of `TwoCutMasslessSystem` with fermionless `TwoCutFredholmSystem`. -/
theorem twoCutMasslessSystem_iff_fermionless {β β2 : ℝ} (hβ : β ≠ 0) (hβs : β + β2 ≠ 0)
    (g4 g2' a b μ₂ m : ℝ) (ρ : ℝ → ℝ) :
    TwoCutMasslessSystem β β2 g4 g2' a b μ₂ ρ ↔
      TwoCutFredholmSystem (β + β2) 0 g4 g2' a b μ₂ m ρ := by
  rw [twoCutMasslessSystem_iff, twoCutFredholmSystem_iff]
  simp only [zero_div, zero_mul, add_zero, zero_add]
  exact and_congr (forall₂_congr fun _ _ ↦ mul_massless_iff_fermionless hβ hβs _ _ _) Iff.rfl

private theorem integral_unit_semicircle_moments :
    (∫ x in Set.Icc (-1 : ℝ) 1, Real.sqrt (1 - x ^ 2) = Real.pi / 2) ∧
    (∫ x in Set.Icc (-1 : ℝ) 1, x ^ 2 * Real.sqrt (1 - x ^ 2) = Real.pi / 8) ∧
    (∫ x in Set.Icc (-1 : ℝ) 1, x ^ 4 * Real.sqrt (1 - x ^ 2) = Real.pi / 16) := by
  have hsub : ∀ p : ℕ, ∫ x in Set.Icc (-1 : ℝ) 1, x ^ p * Real.sqrt (1 - x ^ 2) =
      ∫ θ in (0 : ℝ)..Real.pi, (-Real.cos θ) ^ p * Real.sin θ ^ 2 := fun p ↦ by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t : ℝ ↦ -Real.cos t) (Real.sin θ) θ := fun θ _ ↦ by
      convert ((Real.hasDerivAt_cos θ).const_mul (-1 : ℝ)) using 1 <;> [ext t; skip] <;> ring
    have hs := intervalIntegral.integral_comp_mul_deriv hd Real.continuous_sin.continuousOn
      (by fun_prop : Continuous fun x : ℝ ↦ x ^ p * Real.sqrt (1 - x ^ 2))
    rw [show -Real.cos 0 = -1 by simp, show -Real.cos Real.pi = 1 by simp] at hs; rw [← hs]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ; dsimp only [Function.comp_def]
    rw [show 1 - (-Real.cos θ) ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
      Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)]; ring
  have hsm : ∀ (k θ : ℝ), HasDerivAt (fun t ↦ Real.sin (k * t)) (k * Real.cos (k * θ)) θ :=
    fun k θ ↦ by convert (Real.hasDerivAt_sin (k * θ)).comp θ ((hasDerivAt_id θ).const_mul k)
      using 1 <;> [rfl; ring]
  have hc4 : ∀ θ : ℝ, Real.cos (4 * θ) = 1 - 2 * Real.sin (2 * θ) ^ 2 := fun θ ↦ by
    rw [show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (2 * θ)]
  have hs4 : Real.sin (4 * Real.pi) = 0 := by
    rw [show (4 : ℝ) * Real.pi = ↑(4 : ℕ) * Real.pi by norm_num]; exact Real.sin_nat_mul_pi 4
  refine ⟨?_, ?_, ?_⟩
  · have h0 := hsub 0; simp only [pow_zero, one_mul] at h0
    rw [h0, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦
      (((hasDerivAt_id θ).div_const 2).sub ((hsm 2 θ).div_const 4)).congr_deriv (by
        rw [Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq θ]))
      ((by fun_prop : Continuous fun θ : ℝ ↦ Real.sin θ ^ 2).intervalIntegrable _ _)]; simp
  · rw [hsub 2, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦
      (((hasDerivAt_id θ).div_const 8).sub ((hsm 4 θ).div_const 32)).congr_deriv (by
        rw [hc4, Real.sin_two_mul]; ring))
      ((by fun_prop : Continuous fun θ : ℝ ↦ _).intervalIntegrable _ _)]; simp [hs4]
  · rw [hsub 4, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦
      ((((hasDerivAt_id θ).div_const 16).sub ((hsm 4 θ).div_const 64)).add
        (((hsm 2 θ).pow 3).div_const 48)).congr_deriv (by
        rw [hc4, Real.cos_two_mul, Real.sin_two_mul]; nlinarith [Real.sin_sq_add_cos_sq θ]))
      ((by fun_prop : Continuous fun θ : ℝ ↦ _).intervalIntegrable _ _)]; simp [hs4]

/-- Non-vacuity witness at `m = 0` for `OneCutMasslessSystem` and `OneCutFredholmSystem`. -/
theorem oneCut_massless_witness :
    let ρ : ℝ → ℝ := fun x ↦ (Real.sqrt (1 ^ 2 - x ^ 2) / Real.pi) *
      ((2 / (4 : ℝ)) * (8 * (1 / 3) * x ^ 2 +
        (4 * (1 / 3) * 1 ^ 2 + 24 * (1 / 3) * (7 / 24) + 4 * (-1 / 12))))
    (∀ x : ℝ, 0 ≤ ρ x) ∧ (∫ x in Set.Icc (-1 : ℝ) 1, ρ x = 1) ∧
      OneCutMasslessSystem 2 2 (1 / 3) (-1 / 12) 1 (7 / 24) ρ ∧
      OneCutFredholmSystem 4 0 (1 / 3) (-1 / 12) 1 (7 / 24) 0 ρ := by
  intro ρ
  have hρ_eq : ρ = fun x : ℝ ↦ (4 / (3 * Real.pi)) * (x ^ 2 * Real.sqrt (1 - x ^ 2)) +
      (5 / (3 * Real.pi)) * Real.sqrt (1 - x ^ 2) := by
    ext x; dsimp [ρ]; simp only [one_pow]; ring
  obtain ⟨hm0, hm2, hm4⟩ := integral_unit_semicircle_moments
  have hi : ∀ {f : ℝ → ℝ}, Continuous f → IntegrableOn f (Set.Icc (-1 : ℝ) 1) :=
    fun hf ↦ hf.continuousOn.integrableOn_Icc
  have hmu2 : (7 / 24 : ℝ) = ∫ x in Set.Icc (-1 : ℝ) 1, x ^ 2 * ρ x := by
    rw [show (fun x : ℝ ↦ x ^ 2 * ρ x) = fun x : ℝ ↦ (4 / (3 * Real.pi)) *
        (x ^ 4 * Real.sqrt (1 - x ^ 2)) + (5 / (3 * Real.pi)) *
          (x ^ 2 * Real.sqrt (1 - x ^ 2)) by rw [hρ_eq]; ext x; ring,
      integral_add ((hi (by fun_prop)).const_mul _) ((hi (by fun_prop)).const_mul _),
      integral_const_mul, integral_const_mul, hm4, hm2]; field_simp [Real.pi_ne_zero]; ring
  have hF : OneCutFredholmSystem 4 0 (1 / 3) (-1 / 12) 1 (7 / 24) 0 ρ := by
    rw [oneCutFredholmSystem_iff]; refine ⟨fun x _ ↦ ?_, by norm_num, hmu2⟩; dsimp [ρ]; simp
  refine ⟨fun x ↦ by rw [hρ_eq]; positivity, ?_, (oneCutMasslessSystem_iff_fermionless
    (by norm_num) (by norm_num) _ _ _ _ 0 ρ).mpr (by convert hF using 1; norm_num), hF⟩
  rw [hρ_eq, integral_add ((hi (by fun_prop)).const_mul _) ((hi (by fun_prop)).const_mul _),
    integral_const_mul, integral_const_mul, hm2, hm0]; field_simp [Real.pi_ne_zero]; ring

private theorem integral_twoCut_quartic_moments :
    (∫ x in Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc 1 2,
        |x| * Real.sqrt ((x ^ 2 - 1) * (4 - x ^ 2)) = 9 * Real.pi / 8) ∧
    (∫ x in Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc 1 2,
        x ^ 2 * (|x| * Real.sqrt ((x ^ 2 - 1) * (4 - x ^ 2))) = 45 * Real.pi / 16) := by
  have hpos : ∀ (g : ℝ → ℝ), (∀ x, g (-x) = g x) → Continuous g →
      ∫ x in Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc 1 2, g x = 2 * ∫ x in (1 : ℝ)..2, g x :=
    fun g hge hgc ↦ by
      rw [setIntegral_union (Set.disjoint_iff.mpr fun x ⟨h1, h2⟩ ↦ by linarith [h1.2, h2.1])
          measurableSet_Icc hgc.continuousOn.integrableOn_Icc hgc.continuousOn.integrableOn_Icc,
        integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ -1),
        ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
      have hc := intervalIntegral.integral_comp_neg (a := -2) (b := -1) (f := g)
      simp only [neg_neg, hge] at hc; rw [← hc, intervalIntegral.integral_symm, two_mul]
  let φ : ℝ → ℝ := fun u ↦ Real.sqrt ((u - 1) * (4 - u))
  have hφc : Continuous φ := by dsimp [φ]; fun_prop
  have hu_eq : ∀ g : ℝ → ℝ, Continuous g → ∫ u in (1 : ℝ)..4, g u * φ u =
      (9 / 4 : ℝ) * ∫ s in (-1 : ℝ)..1, g (5 / 2 + 3 / 2 * s) * Real.sqrt (1 - s ^ 2) :=
    fun g hg ↦ by
      have hd := intervalIntegral.integral_comp_mul_deriv (a := -1) (b := 1)
        (f := fun s : ℝ ↦ 5 / 2 + 3 / 2 * s) (f' := fun _ ↦ (3 / 2 : ℝ))
        (fun s _ ↦ by simpa using ((hasDerivAt_id s).const_mul (3 / 2 : ℝ)).const_add (5 / 2))
        continuous_const.continuousOn (hg.mul hφc)
      norm_num at hd; rw [← hd, show ∫ s in (-1 : ℝ)..1, g (5 / 2 + 3 / 2 * s) *
        φ (5 / 2 + 3 / 2 * s) = (3 / 2 : ℝ) * ∫ s in (-1 : ℝ)..1, g (5 / 2 + 3 / 2 * s) *
          Real.sqrt (1 - s ^ 2) from by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ ↦ by
          dsimp [φ]; rw [show (5 / 2 + 3 / 2 * s - 1) * (4 - (5 / 2 + 3 / 2 * s)) =
            (3 / 2 : ℝ) ^ 2 * (1 - s ^ 2) by ring, Real.sqrt_mul (by positivity),
            Real.sqrt_sq (by norm_num)]; ring]; ring
  have hs0 : ∫ s in (-1 : ℝ)..1, Real.sqrt (1 - s ^ 2) = Real.pi / 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc]; exact integral_unit_semicircle_moments.1
  have hsub_u : ∀ h : ℝ → ℝ, Continuous h →
      ∫ x in (1 : ℝ)..2, x * h (x ^ 2) = (1 / 2 : ℝ) * ∫ u in (1 : ℝ)..4, h u := fun h hh ↦ by
    have hd := intervalIntegral.integral_comp_mul_deriv (a := 1) (b := 2)
      (f := fun x : ℝ ↦ x ^ 2) (f' := fun x : ℝ ↦ 2 * x)
      (fun x _ ↦ by simpa using hasDerivAt_pow 2 x) (by fun_prop) hh
    norm_num at hd; rw [← hd, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  refine ⟨?_, ?_⟩
  · rw [hpos _ (fun _ ↦ by simp) (by fun_prop), show ∫ x in (1 : ℝ)..2, |x| * Real.sqrt
        ((x ^ 2 - 1) * (4 - x ^ 2)) = ∫ x in (1 : ℝ)..2, x * φ (x ^ 2) from
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx
        rw [abs_of_nonneg (by linarith [hx.1])], hsub_u φ hφc]
    have h := hu_eq (fun _ ↦ 1) continuous_const; simp only [one_mul] at h; rw [h, hs0]; ring
  · have hodd : ∫ s in (-1 : ℝ)..1, s * Real.sqrt (1 - s ^ 2) = 0 := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        ← integral_Icc_eq_integral_Ioc]; exact setIntegral_Icc_symm_odd (fun _ ↦ by simp) 1
    rw [hpos _ (fun _ ↦ by simp) (by fun_prop), show ∫ x in (1 : ℝ)..2, x ^ 2 * (|x| *
        Real.sqrt ((x ^ 2 - 1) * (4 - x ^ 2))) = ∫ x in (1 : ℝ)..2, x * (x ^ 2 * φ (x ^ 2)) from
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx
        rw [abs_of_nonneg (by linarith [hx.1])]; ring,
      hsub_u (fun u ↦ u * φ u) (continuous_id.mul hφc), show (∫ u in (1 : ℝ)..4, u * φ u) =
        ∫ u in (1 : ℝ)..4, id u * φ u from rfl, hu_eq id continuous_id,
      show (fun s : ℝ ↦ id (5 / 2 + 3 / 2 * s) * Real.sqrt (1 - s ^ 2)) = fun s ↦ (5 / 2) *
        Real.sqrt (1 - s ^ 2) + (3 / 2) * (s * Real.sqrt (1 - s ^ 2)) by
          ext s; simp only [id_eq]; ring,
      intervalIntegral.integral_add ((by fun_prop : Continuous fun _ ↦ _).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun _ ↦ _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hs0, hodd]; ring

/-- Non-vacuity witness at `m = 0` for `TwoCutMasslessSystem` and `TwoCutFredholmSystem`. -/
theorem twoCut_massless_witness :
    let S : Set ℝ := Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc 1 2
    let ρ : ℝ → ℝ := fun x ↦ (Real.sqrt ((x ^ 2 - 1 ^ 2) * (2 ^ 2 - x ^ 2)) / Real.pi) *
      ((2 / (4 : ℝ)) * (8 * (2 / 9) * |x|))
    (∀ x : ℝ, 0 ≤ ρ x) ∧ (∫ x in S, ρ x = 1) ∧
      TwoCutMasslessSystem 2 2 (2 / 9) (-40 / 9) 2 1 (5 / 2) ρ ∧
      TwoCutFredholmSystem 4 0 (2 / 9) (-40 / 9) 2 1 (5 / 2) 0 ρ := by
  intro S ρ
  have hρ_eq : ρ = fun x : ℝ ↦
      (8 / (9 * Real.pi)) * (|x| * Real.sqrt ((x ^ 2 - 1) * (4 - x ^ 2))) := by
    ext x; dsimp [ρ]; ring_nf
  obtain ⟨hm0, hm2⟩ := integral_twoCut_quartic_moments
  have hmu2 : (5 / 2 : ℝ) = ∫ x in S, x ^ 2 * ρ x := by
    rw [show (fun x : ℝ ↦ x ^ 2 * ρ x) = fun x : ℝ ↦ (8 / (9 * Real.pi)) * (x ^ 2 *
        (|x| * Real.sqrt ((x ^ 2 - 1) * (4 - x ^ 2)))) by rw [hρ_eq]; ext x; ring,
      integral_const_mul, hm2]; field_simp [Real.pi_ne_zero]; ring
  have hF : TwoCutFredholmSystem 4 0 (2 / 9) (-40 / 9) 2 1 (5 / 2) 0 ρ := by
    rw [twoCutFredholmSystem_iff]
    refine ⟨fun x _ ↦ ?_, by norm_num, by norm_num, hmu2⟩; dsimp [ρ]; simp
  refine ⟨fun x ↦ by rw [hρ_eq]; positivity, ?_, (twoCutMasslessSystem_iff_fermionless
    (by norm_num) (by norm_num) _ _ _ _ _ 0 ρ).mpr (by convert hF using 1; norm_num), hF⟩
  rw [hρ_eq, integral_const_mul, hm0]; field_simp [Real.pi_ne_zero]

end FredholmSystems
end Papers.arxiv_2405_05056
