module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadim Gorin, Richard Kenyon, "Six-vertex
   model with rare corners and random restricted permutations", arXiv:2408.14446,
   https://arxiv.org/abs/2408.14446. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2408_14446.HeightFun

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Permuton Energy, Cell-Continuous Densities, and Smooth Euler–Lagrange Solutions

This module defines in Lean with standard axioms the variational energy functional and the
piecewise-continuous Euler–Lagrange solution predicates for restricted Mallows permutons:

1. **Permuton energy `𝔈(h)`**: quadratic interaction integral `heightQuadTerm`, total energy
   `permutonEnergy`, boundedness above by `|r|`, `-∞` outside absolute continuity, and the
   explicit density integral formula `permutonEnergy_eq_of_withDensity`.
2. **Piecewise-continuous cell densities and smooth Euler–Lagrange solutions**:
   `UnitGrid.leftCellIdx`, `UnitGrid.rightCellIdx`, quadrant limits `quadLimLL`/`RR`/`LR`/`RL`,
   `IsCellContinuousDensity` together with quadrant-limit evaluation lemmas,
   `IsLiteralSmoothELSolution`, `IsSmoothELSolution`, and `HasAdditiveELPotential`.

## Main declarations

* `Papers.arxiv_2408_14446.heightQuadTerm`, `Papers.arxiv_2408_14446.permutonEnergy`,
  `Papers.arxiv_2408_14446.permutonEnergy_eq_of_withDensity`,
  `Papers.arxiv_2408_14446.heightQuadTerm_eq_half_sub_integral`,
  `Papers.arxiv_2408_14446.continuous_heightQuadTerm`,
  `Papers.arxiv_2408_14446.upperSemicontinuous_permutonEnergy`,
  `Papers.arxiv_2408_14446.heightQuadTerm_permHeightFun`: variational energy functional,
  topological continuity/semicontinuity, and empirical permutation inversion identity.
* `Papers.arxiv_2408_14446.UnitGrid.leftCellIdx`,
  `Papers.arxiv_2408_14446.UnitGrid.rightCellIdx`, `Papers.arxiv_2408_14446.quadLimLL`,
  `Papers.arxiv_2408_14446.quadLimRR`, `Papers.arxiv_2408_14446.quadLimLR`,
  `Papers.arxiv_2408_14446.quadLimRL`: cell index lookup and quadrant limits.
* `Papers.arxiv_2408_14446.IsCellContinuousDensity`,
  `Papers.arxiv_2408_14446.IsLiteralSmoothELSolution`,
  `Papers.arxiv_2408_14446.IsSmoothELSolution`,
  `Papers.arxiv_2408_14446.HasAdditiveELPotential`: smooth Euler–Lagrange solution predicates.

## Source correspondence

Corresponds to `6v_perm4.tex` (`arXiv:2408.14446v1`):
* `\label{eq_energy}`: `heightQuadTerm`, `permutonEnergy`, `heightQuadTerm_permHeightFun`.
* `\label{Definition_smooth_solution}` and `\label{eq_rectangle_condition_2}`:
  `IsCellContinuousDensity`, `quadLimLL`, `quadLimRR`, `quadLimLR`, `quadLimRL`,
  `IsLiteralSmoothELSolution`, `IsSmoothELSolution`, `HasAdditiveELPotential`.

## Formalization Notes

In `Definition_smooth_solution` (`eq_rectangle_condition_2`), requiring the logarithmic four-point
relation for every `0 < x₁ ≤ x₂ < 1` and `0 < y₁ ≤ y₂ < 1` evaluates `Real.log` at `0` whenever any
corner falls in a cell with `I u v = false`; `IsLiteralSmoothELSolution` records the literal
condition while `IsSmoothELSolution` restricts it to rectangles whose four quadrant limits are
strictly positive, and `HasAdditiveELPotential` records the additive potential condition needed when
`I` is non-convex (for convex `I`, `IsSmoothELSolution` implies `HasAdditiveELPotential`).
-/

@[expose] public section

noncomputable section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal

namespace Papers.arxiv_2408_14446

/-! ### 1. Permuton Energy `𝔈(h)` and Density Formula -/

/-- Quadratic interaction integral `∫₀¹ ∫₀¹ -h_x(x, y) h_y(x, y) dx dy` of a normalized height
function `h : HeightFun`. -/
def heightQuadTerm (h : HeightFun) : ℝ :=
  ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, -deriv (fun s ↦ h s y) x * deriv (fun t ↦ h x t) y

/-- Definitional unfolding of `heightQuadTerm`. -/
theorem heightQuadTerm_def (h : HeightFun) :
    heightQuadTerm h =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, -deriv (fun s ↦ h s y) x * deriv (fun t ↦ h x t) y :=
  rfl

private lemma deriv_fst_bounds (h : HeightFun) (x y : ℝ) :
    -1 ≤ deriv (fun s ↦ h s y) x ∧ deriv (fun s ↦ h s y) x ≤ 0 := by
  have hnorm : ‖deriv (fun s ↦ h s y) x‖ ≤ (1 : NNReal) :=
    norm_deriv_le_of_lipschitz (h.lipschitz_fst y)
  rw [Real.norm_eq_abs, NNReal.coe_one] at hnorm
  exact ⟨(abs_le.mp hnorm).1, (h.antitone_fst y).deriv_nonpos⟩

private lemma deriv_snd_bounds (h : HeightFun) (x y : ℝ) :
    0 ≤ deriv (fun t ↦ h x t) y ∧ deriv (fun t ↦ h x t) y ≤ 1 := by
  have hnorm : ‖deriv (fun t ↦ h x t) y‖ ≤ (1 : NNReal) :=
    norm_deriv_le_of_lipschitz (h.lipschitz_snd x)
  rw [Real.norm_eq_abs, NNReal.coe_one] at hnorm
  exact ⟨(h.monotone_snd x).deriv_nonneg, (abs_le.mp hnorm).2⟩

/-- For every `h : HeightFun`, `0 ≤ heightQuadTerm h ≤ 1`. -/
theorem heightQuadTerm_mem_Icc (h : HeightFun) : heightQuadTerm h ∈ Set.Icc (0 : ℝ) 1 := by
  have hmeas_x : Measurable (fun p : ℝ × ℝ ↦ deriv (fun s ↦ h s p.2) p.1) := by
    have hf : Continuous (Function.uncurry fun y x ↦ h x y) :=
      h.continuous_uncurry.comp continuous_swap
    exact (measurable_deriv_with_param hf).comp measurable_swap
  have hmeas_y : Measurable (fun p : ℝ × ℝ ↦ deriv (fun t ↦ h p.1 t) p.2) :=
    measurable_deriv_with_param h.continuous_uncurry
  have hmeas : Measurable (fun p : ℝ × ℝ ↦
      -deriv (fun s ↦ h s p.2) p.1 * deriv (fun t ↦ h p.1 t) p.2) :=
    hmeas_x.neg.mul hmeas_y
  have hbound : ∀ x y : ℝ,
      0 ≤ -deriv (fun s ↦ h s y) x * deriv (fun t ↦ h x t) y ∧
      -deriv (fun s ↦ h s y) x * deriv (fun t ↦ h x t) y ≤ 1 := fun x y ↦ by
    obtain ⟨hx1, hx2⟩ := deriv_fst_bounds h x y
    obtain ⟨hy1, hy2⟩ := deriv_snd_bounds h x y
    exact ⟨mul_nonneg (by linarith) hy1, by nlinarith⟩
  have hint_inner : ∀ y : ℝ, IntervalIntegrable
      (fun x ↦ -deriv (fun s ↦ h s y) x * deriv (fun t ↦ h x t) y) volume 0 1 := fun y ↦ by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    refine IntegrableOn.of_bound (by simp)
      (hmeas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1 ?_
    exact ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hbound x y).1]; exact (hbound x y).2
  have dinner_bounds : ∀ y : ℝ,
      0 ≤ (∫ x in (0 : ℝ)..1, -deriv (fun s ↦ h s y) x * deriv (fun t ↦ h x t) y) ∧
      (∫ x in (0 : ℝ)..1, -deriv (fun s ↦ h s y) x * deriv (fun t ↦ h x t) y) ≤ 1 := fun y ↦ by
    refine ⟨intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ (hbound x y).1, ?_⟩
    calc (∫ x in (0 : ℝ)..1, -deriv (fun s ↦ h s y) x * deriv (fun t ↦ h x t) y)
        ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
          intervalIntegral.integral_mono_on zero_le_one (hint_inner y)
            intervalIntegrable_const fun x _ ↦ (hbound x y).2
      _ = 1 := by simp
  have hint_prod : Integrable
      (fun p : ℝ × ℝ ↦ -deriv (fun s ↦ h s p.2) p.1 * deriv (fun t ↦ h p.1 t) p.2)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]; simp⟩
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hbound p.1 p.2).1]; exact (hbound p.1 p.2).2
  have hmeas_outer : AEStronglyMeasurable
      (fun y ↦ ∫ x in (0 : ℝ)..1, -deriv (fun s ↦ h s y) x * deriv (fun t ↦ h x t) y)
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    have hswap := hint_prod.swap
    have hleft := hswap.integral_prod_left.aestronglyMeasurable
    simpa only [Function.comp_def, Prod.swap_prod_mk,
      intervalIntegral.integral_of_le zero_le_one] using hleft
  have hint_outer : IntervalIntegrable
      (fun y ↦ ∫ x in (0 : ℝ)..1, -deriv (fun s ↦ h s y) x * deriv (fun t ↦ h x t) y)
      volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine IntegrableOn.of_bound (by simp) hmeas_outer 1 (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (dinner_bounds y).1]; exact (dinner_bounds y).2
  rw [heightQuadTerm_def]
  refine ⟨intervalIntegral.integral_nonneg zero_le_one fun y _ ↦ (dinner_bounds y).1, ?_⟩
  calc (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
          -deriv (fun s ↦ h s y) x * deriv (fun t ↦ h x t) y)
      ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
        intervalIntegral.integral_mono_on zero_le_one hint_outer intervalIntegrable_const
          fun y _ ↦ (dinner_bounds y).2
    _ = 1 := by simp

/-- Magnitude bound `|r * heightQuadTerm h| ≤ |r|` on the quadratic Mallows energy term. -/
theorem abs_mul_heightQuadTerm_le (r : ℝ) (h : HeightFun) :
    |r * heightQuadTerm h| ≤ |r| := by
  obtain ⟨h0, h1⟩ := heightQuadTerm_mem_Icc h
  rw [abs_mul, abs_of_nonneg h0]
  exact mul_le_of_le_one_right (abs_nonneg r) h1

/-- **Permuton energy** `𝔈(h) = -D_KL(μ_h ‖ Permuton.indep) + r * heightQuadTerm h ∈ EReal` of a
normalized height function `h` at Mallows parameter `r ∈ ℝ` (taking value `⊥ = -∞` whenever `μ_h` is
not absolutely continuous with respect to Lebesgue measure on `[0, 1]²` or has infinite differential
entropy). -/
def permutonEnergy (r : ℝ) (h : HeightFun) : EReal :=
  -((klDiv h.toPermuton.toMeasure Permuton.indep.toMeasure : EReal)) +
    ((r * heightQuadTerm h : ℝ) : EReal)

/-- Definitional unfolding of `permutonEnergy`. -/
theorem permutonEnergy_def (r : ℝ) (h : HeightFun) :
    permutonEnergy r h =
      -((klDiv h.toPermuton.toMeasure Permuton.indep.toMeasure : EReal)) +
        ((r * heightQuadTerm h : ℝ) : EReal) := rfl

/-- `permutonEnergy r h` is bounded above by `|r|` and hence never equals `⊤`. -/
theorem permutonEnergy_le_abs (r : ℝ) (h : HeightFun) :
    permutonEnergy r h ≤ ((|r| : ℝ) : EReal) := by
  rw [permutonEnergy_def]
  have hkl : -(klDiv h.toPermuton.toMeasure Permuton.indep.toMeasure : EReal) ≤ 0 := by
    rw [← neg_zero]
    exact EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_nonneg _)
  have hquad : ((r * heightQuadTerm h : ℝ) : EReal) ≤ ((|r| : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr ((le_abs_self _).trans (abs_mul_heightQuadTerm_le r h))
  calc -((klDiv h.toPermuton.toMeasure Permuton.indep.toMeasure : EReal)) +
          ((r * heightQuadTerm h : ℝ) : EReal)
      ≤ 0 + ((|r| : ℝ) : EReal) := add_le_add hkl hquad
    _ = ((|r| : ℝ) : EReal) := zero_add _

/-- `permutonEnergy r h < ⊤` for all `r : ℝ` and `h : HeightFun`. -/
theorem permutonEnergy_lt_top (r : ℝ) (h : HeightFun) : permutonEnergy r h < ⊤ :=
  (permutonEnergy_le_abs r h).trans_lt (EReal.coe_lt_top |r|)

/-- `permutonEnergy r h ≠ ⊤` for all `r : ℝ` and `h : HeightFun`. -/
theorem permutonEnergy_ne_top (r : ℝ) (h : HeightFun) : permutonEnergy r h ≠ ⊤ :=
  (permutonEnergy_lt_top r h).ne

/-- When `μ_h` is not absolutely continuous with respect to `Permuton.indep.toMeasure`,
`permutonEnergy r h = ⊥`. -/
theorem permutonEnergy_of_not_ac (r : ℝ) {h : HeightFun}
    (hac : ¬ h.toPermuton.toMeasure ≪ Permuton.indep.toMeasure) :
    permutonEnergy r h = ⊥ := by
  rw [permutonEnergy_def, klDiv_of_not_ac hac, EReal.coe_ennreal_top, EReal.neg_top,
    EReal.bot_add]

/-- Explicit double-integral formula for `permutonEnergy r h` when `μ_h` has Lebesgue density `g` on
`[0, 1]²` (`h.toPermuton.toMeasure = Permuton.indep.toMeasure.withDensity (ENNReal.ofReal ∘ g)`)
with `g * log g` integrable. -/
theorem permutonEnergy_eq_of_withDensity (r : ℝ) (h : HeightFun) {g : ℝ × ℝ → ℝ}
    (hg_meas : Measurable g) (hg_nonneg : ∀ p, 0 ≤ g p)
    (hdens : h.toPermuton.toMeasure =
      Permuton.indep.toMeasure.withDensity (fun p ↦ ENNReal.ofReal (g p)))
    (hint : Integrable (fun p ↦ g p * Real.log (g p)) Permuton.indep.toMeasure) :
    permutonEnergy r h =
      ((-(∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, g (x, y) * Real.log (g (x, y))) +
        r * heightQuadTerm h : ℝ) : EReal) := by
  let lam2 := Permuton.indep.toMeasure
  let μ := h.toPermuton.toMeasure
  have hac : μ ≪ lam2 := by
    change h.toPermuton.toMeasure ≪ lam2
    rw [hdens]
    exact withDensity_absolutelyContinuous lam2 _
  have hrn : ∀ᵐ p ∂lam2, (μ.rnDeriv lam2 p).toReal = g p := by
    have h1 := Measure.rnDeriv_withDensity lam2 (ENNReal.measurable_ofReal.comp hg_meas)
    have h1' : (μ.rnDeriv lam2) =ᵐ[lam2] (ENNReal.ofReal ∘ g) := by
      change (h.toPermuton.toMeasure.rnDeriv lam2) =ᵐ[lam2] (ENNReal.ofReal ∘ g)
      rw [hdens]
      exact h1
    filter_upwards [h1'] with p hp
    rw [hp, Function.comp_apply, ENNReal.toReal_ofReal (hg_nonneg p)]
  have hg_int : Integrable g lam2 :=
    (Measure.integrable_toReal_rnDeriv (μ := μ) (ν := lam2)).congr hrn
  have hmass : ∫ p, g p ∂lam2 = 1 := by
    rw [← integral_congr_ae hrn, Measure.integral_toReal_rnDeriv hac]
    simp [μ]
  have hkl_int : Integrable (fun p ↦ klFun (μ.rnDeriv lam2 p).toReal) lam2 := by
    have hcongr : (fun p ↦ klFun (μ.rnDeriv lam2 p).toReal) =ᵐ[lam2]
        fun p ↦ g p * Real.log (g p) + 1 - g p := by
      filter_upwards [hrn] with p hp; rw [hp, klFun_apply]
    exact ((hint.add (integrable_const 1)).sub hg_int).congr hcongr.symm
  have hllr_int : Integrable (llr μ lam2) μ :=
    (integrable_klFun_rnDeriv_iff hac).mp hkl_int
  have hkl_ne_top : klDiv μ lam2 ≠ ⊤ := klDiv_ne_top hac hllr_int
  have hkl_val : (klDiv μ lam2).toReal =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, g (x, y) * Real.log (g (x, y)) := by
    rw [toReal_klDiv_eq_integral_klFun hac]
    have hcongr : (fun p ↦ klFun (μ.rnDeriv lam2 p).toReal) =ᵐ[lam2]
        fun p ↦ (fun q ↦ g q * Real.log (g q) + 1) p - g p := by
      filter_upwards [hrn] with p hp; rw [hp, klFun_apply]
    have hint1 : Integrable (fun q ↦ g q * Real.log (g q) + 1) lam2 :=
      hint.add (integrable_const 1)
    rw [integral_congr_ae hcongr, integral_sub hint1 hg_int,
      integral_add hint (integrable_const 1), integral_const, hmass]
    have huniv : lam2.real Set.univ = 1 := by simp [lam2]
    rw [huniv, smul_eq_mul, mul_one, add_sub_cancel_right]
    have hint' : Integrable (fun p ↦ g p * Real.log (g p))
        (unitUniformMeasure.prod unitUniformMeasure) := Permuton.indep_def ▸ hint
    rw [Permuton.indep_def, integral_prod_symm _ hint']
    simp_rw [integral_unitUniformMeasure]
  have hkl_ereal : (klDiv μ lam2 : EReal) = ((klDiv μ lam2).toReal : EReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hkl_ne_top]
    rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
  rw [permutonEnergy_def]
  change -((klDiv μ lam2 : EReal)) + ((r * heightQuadTerm h : ℝ) : EReal) = _
  rw [hkl_ereal, hkl_val, ← EReal.coe_neg, ← EReal.coe_add]

/-- Universal integration-by-parts identity expressing `heightQuadTerm h` in terms of the integral
of `h` against its own permuton `μ_h`:
`heightQuadTerm h = 1 / 2 - ∫ p, h p.1 p.2 ∂h.toPermuton.toMeasure`. -/
theorem heightQuadTerm_eq_half_sub_integral (h : HeightFun) :
    heightQuadTerm h = 1 / 2 - ∫ p, h p.1 p.2 ∂h.toPermuton.toMeasure := by
  let μ := h.toPermuton.toMeasure
  let lam1 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hlam1_prob : IsProbabilityMeasure lam1 :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]; simp⟩
  have hmeas_x : Measurable (fun p : ℝ × ℝ ↦ deriv (fun s ↦ h s p.2) p.1) := by
    have hf : Continuous (Function.uncurry fun y x ↦ h x y) :=
      h.continuous_uncurry.comp continuous_swap
    exact (measurable_deriv_with_param hf).comp measurable_swap
  have hmeas_y : Measurable (fun p : ℝ × ℝ ↦ deriv (fun t ↦ h p.1 t) p.2) :=
    measurable_deriv_with_param h.continuous_uncurry
  -- Step 1: For each `x ∈ [0, 1]`, identify the pushforward of `μ|_{[x, ∞) × ℝ}` to the second
  -- coordinate with `(volume.restrict [0, 1]).withDensity (ENNReal.ofReal ∘ h_y(x, ·))`.
  have hnu_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (μ.restrict (Set.Ici x ×ˢ Set.univ)).map Prod.snd =
        lam1.withDensity (fun y ↦ ENNReal.ofReal (deriv (fun v ↦ h x v) y)) := fun x hx ↦ by
    let νx := (μ.restrict (Set.Ici x ×ˢ Set.univ)).map Prod.snd
    let σx := lam1.withDensity (fun y ↦ ENNReal.ofReal (deriv (fun v ↦ h x v) y))
    have hd_meas : Measurable (fun y ↦ deriv (fun v ↦ h x v) y) :=
      hmeas_y.comp (measurable_const.prodMk measurable_id)
    have hν_fin : IsFiniteMeasure νx := Measure.isFiniteMeasure_map _ _
    have hσ_fin : IsFiniteMeasure σx := by
      refine ⟨?_⟩
      calc σx Set.univ
          = ∫⁻ y, ENNReal.ofReal (deriv (fun v ↦ h x v) y) ∂lam1 :=
            withDensity_apply _ MeasurableSet.univ |>.trans (by rw [Measure.restrict_univ])
        _ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂lam1 :=
            lintegral_mono fun y ↦ by
              simpa using ENNReal.ofReal_le_ofReal (deriv_snd_bounds h x y).2
        _ = 1 := by simp
        _ < ⊤ := ENNReal.one_lt_top
    refine Measure.ext_of_Iic νx σx fun y₀ ↦ ?_
    have hν_apply : ∀ c : ℝ, νx (Set.Iic c) = μ (Set.Ici x ×ˢ Set.Iic c) := fun c ↦ by
      rw [Measure.map_apply measurable_snd measurableSet_Iic,
        Measure.restrict_apply (measurableSet_Iic.preimage measurable_snd)]
      congr 1; ext ⟨a, b⟩; simp [and_comm]
    by_cases hy0 : y₀ < 0
    · have h1 : νx (Set.Iic y₀) = 0 := by
        rw [hν_apply y₀]
        refine measure_mono_null (fun p hp ↦ ?_) h.toPermuton.isPermuton.measure_compl_Icc_prod_Icc
        intro hmem
        simp only [Set.mem_prod, Set.mem_Ici, Set.mem_Iic, Set.mem_Icc] at hp hmem
        linarith
      have h2 : σx (Set.Iic y₀) = 0 := by
        rw [withDensity_apply _ measurableSet_Iic]
        have hemp : Set.Icc (0 : ℝ) 1 ∩ Set.Iic y₀ = ∅ :=
          Set.eq_empty_of_forall_notMem fun t ⟨ht0, hty⟩ ↦ by
            linarith [(Set.mem_Icc.mp ht0).1, Set.mem_Iic.mp hty]
        have hres : lam1.restrict (Set.Iic y₀) = 0 := by
          rw [Measure.restrict_restrict measurableSet_Iic, Set.inter_comm, hemp,
            Measure.restrict_empty]
        simp [hres]
      rw [h1, h2]
    · push Not at hy0
      have hclamp : ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
          νx.real (Set.Iic b) = h x b ∧
          σx.real (Set.Iic b) = h x b := fun b hb0 hb1 ↦ by
        have hν_b : νx.real (Set.Iic b) = h x b := by
          have heq_meas : μ (Set.Ici x ×ˢ Set.Iic b) = μ (Set.Icc x 1 ×ˢ Set.Icc 0 b) := by
            have hsub : Set.Icc x 1 ×ˢ Set.Icc 0 b ⊆ Set.Ici x ×ˢ Set.Iic b :=
              Set.prod_mono (fun _ ha ↦ (Set.mem_Icc.mp ha).1) (fun _ ht ↦ (Set.mem_Icc.mp ht).2)
            have hdiff : (Set.Ici x ×ˢ Set.Iic b) \ (Set.Icc x 1 ×ˢ Set.Icc 0 b) ⊆
                (Set.Icc 0 1 ×ˢ Set.Icc 0 1)ᶜ := by
              rintro p ⟨hp1, hp2⟩ hmem
              simp only [Set.mem_prod, Set.mem_Ici, Set.mem_Iic, Set.mem_Icc] at hp1 hp2 hmem
              exact hp2 ⟨⟨hp1.1, hmem.1.2⟩, ⟨hmem.2.1, hp1.2⟩⟩
            have hnull :=
              measure_mono_null hdiff h.toPermuton.isPermuton.measure_compl_Icc_prod_Icc
            rw [← Set.union_sdiff_cancel hsub,
              measure_union disjoint_sdiff_self_right
                ((measurableSet_Ici.prod measurableSet_Iic).diff
                  (measurableSet_Icc.prod measurableSet_Icc)), hnull, add_zero]
          rw [measureReal_def, hν_apply b, heq_meas, ← measureReal_def]
          exact h.measureReal_Icc_one_prod_zero_toPermuton hx ⟨hb0, hb1⟩
        have hσ_b : σx.real (Set.Iic b) = h x b := by
          have hinter : Set.Iic b ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 b := by
            ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
            exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hb1⟩⟩
          have hac_y : AbsolutelyContinuousOnInterval (fun v ↦ h x v) 0 b :=
            ((h.lipschitz_snd x).lipschitzOnWith).absolutelyContinuousOnInterval
          have hftc := hac_y.integral_deriv_eq_sub
          rw [h.apply_zero_right x, sub_zero, intervalIntegral.integral_of_le hb0,
            ← integral_Icc_eq_integral_Ioc] at hftc
          have hint_d : IntegrableOn (deriv (fun v ↦ h x v)) (Set.Icc 0 b) volume := by
            refine IntegrableOn.of_bound (by simp) hd_meas.aestronglyMeasurable 1
              (ae_of_all _ fun t ↦ ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (deriv_snd_bounds h x t).1]
            exact (deriv_snd_bounds h x t).2
          rw [measureReal_def, withDensity_apply _ measurableSet_Iic,
            Measure.restrict_restrict measurableSet_Iic, hinter,
            ← ofReal_integral_eq_lintegral_ofReal hint_d
              (ae_of_all _ fun t ↦ (deriv_snd_bounds h x t).1),
            hftc, ENNReal.toReal_ofReal (h.mem_Icc_zero_one x b).1]
        exact ⟨hν_b, hσ_b⟩
      by_cases hy1 : y₀ ≤ 1
      · obtain ⟨h1, h2⟩ := hclamp y₀ hy0 hy1
        rw [← ENNReal.ofReal_toReal (measure_ne_top νx _),
          ← ENNReal.ofReal_toReal (measure_ne_top σx _)]
        exact congrArg ENNReal.ofReal (h1.trans h2.symm)
      · push Not at hy1
        have hν1 : νx (Set.Iic y₀) = νx (Set.Iic 1) := by
          rw [hν_apply y₀, hν_apply 1]
          have hsub : Set.Ici x ×ˢ Set.Iic 1 ⊆ Set.Ici x ×ˢ Set.Iic y₀ :=
            Set.prod_mono Subset.rfl (Set.Iic_subset_Iic.mpr hy1.le)
          have hdiff : (Set.Ici x ×ˢ Set.Iic y₀) \ (Set.Ici x ×ˢ Set.Iic 1) ⊆
              (Set.Icc 0 1 ×ˢ Set.Icc 0 1)ᶜ := by
            rintro p ⟨hp1, hp2⟩ hmem
            simp only [Set.mem_prod, Set.mem_Ici, Set.mem_Iic, Set.mem_Icc] at hp1 hp2 hmem
            exact hp2 ⟨hp1.1, hmem.2.2⟩
          have hnull := measure_mono_null hdiff h.toPermuton.isPermuton.measure_compl_Icc_prod_Icc
          rw [← Set.union_sdiff_cancel hsub,
            measure_union disjoint_sdiff_self_right
              ((measurableSet_Ici.prod measurableSet_Iic).diff
                (measurableSet_Ici.prod measurableSet_Iic)), hnull, add_zero]
        have hσ1 : σx (Set.Iic y₀) = σx (Set.Iic 1) := by
          rw [withDensity_apply _ measurableSet_Iic, withDensity_apply _ measurableSet_Iic,
            Measure.restrict_restrict measurableSet_Iic,
            Measure.restrict_restrict measurableSet_Iic]
          have hi1 : Set.Iic y₀ ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 1 :=
            Set.inter_eq_right.mpr fun t ht ↦ (Set.mem_Icc.mp ht).2.trans hy1.le
          have hi2 : Set.Iic 1 ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 1 :=
            Set.inter_eq_right.mpr fun t ht ↦ (Set.mem_Icc.mp ht).2
          rw [hi1, hi2]
        obtain ⟨h1, h2⟩ := hclamp 1 zero_le_one le_rfl
        rw [hν1, hσ1, ← ENNReal.ofReal_toReal (measure_ne_top νx _),
          ← ENNReal.ofReal_toReal (measure_ne_top σx _)]
        exact congrArg ENNReal.ofReal (h1.trans h2.symm)
  -- Step 2: Apply Fubini to `F(p, x) = 1_{x ≤ p.1} (-h_x(x, p.2))` on `μ.prod lam1`.
  let F : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
    if q.2 ≤ q.1.1 then -deriv (fun u ↦ h u q.1.2) q.2 else 0
  have hF_meas : Measurable F := by
    refine Measurable.ite (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
      ?_ measurable_const
    exact (hmeas_x.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).neg
  have hF_bnd : ∀ q, 0 ≤ F q ∧ F q ≤ 1 := fun q ↦ by
    dsimp only [F]
    split_ifs
    · obtain ⟨h1, h2⟩ := deriv_fst_bounds h q.2 q.1.2; exact ⟨by linarith, by linarith⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hF_int : Integrable F (μ.prod lam1) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable 1 (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hF_bnd q).1]; exact (hF_bnd q).2
  -- Evaluate `∫ p, (∫ x, F (p, x) ∂lam1) ∂μ`.
  have h_lhs : ∫ p, (∫ x, F (p, x) ∂lam1) ∂μ = 1 / 2 - ∫ p, h p.1 p.2 ∂μ := by
    have hae : ∀ᵐ p ∂μ, ∫ x, F (p, x) ∂lam1 = p.2 - h p.1 p.2 := by
      filter_upwards [h.toPermuton.ae_mem_Icc] with p ⟨hp1, hp2⟩
      have h_ind : ∀ x : ℝ, F (p, x) =
          (Set.Iic p.1).indicator (fun x ↦ -deriv (fun u ↦ h u p.2) x) x := fun x ↦ by
        simp [F, Set.indicator]
      simp_rw [h_ind]
      rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
      have hinter : Set.Iic p.1 ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 p.1 := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hp1.2⟩⟩
      rw [hinter, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hp1.1,
        intervalIntegral.integral_neg]
      have hac_x : AbsolutelyContinuousOnInterval (fun u ↦ h u p.2) 0 p.1 :=
        ((h.lipschitz_fst p.2).lipschitzOnWith).absolutelyContinuousOnInterval
      rw [hac_x.integral_deriv_eq_sub, h.zero_left p.2 hp2]
      ring
    rw [integral_congr_ae hae]
    have hp2_int : Integrable Prod.snd μ := by
      refine Integrable.of_bound measurable_snd.aestronglyMeasurable 1 ?_
      filter_upwards [h.toPermuton.ae_mem_Icc] with p ⟨_, hp2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg hp2.1]; exact hp2.2
    have hh_int : Integrable (fun p : ℝ × ℝ ↦ h p.1 p.2) μ := by
      refine Integrable.of_bound h.continuous_uncurry.aestronglyMeasurable 1
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (h.mem_Icc_zero_one p.1 p.2).1]
      exact (h.mem_Icc_zero_one p.1 p.2).2
    rw [integral_sub hp2_int hh_int]
    have hsnd : ∫ p, p.2 ∂μ = 1 / 2 := by
      have hmap : ∫ p, p.2 ∂μ = ∫ y, y ∂(μ.map Prod.snd) :=
        (integral_map measurable_snd.aemeasurable measurable_id.aestronglyMeasurable).symm
      rw [hmap, show μ.map Prod.snd = unitUniformMeasure from h.toPermuton.snd_toMeasure,
        integral_unitUniformMeasure]
      norm_num
    rw [hsnd]
  -- Evaluate `∫ x, (∫ p, F (p, x) ∂μ) ∂lam1`.
  have h_rhs : ∫ x, (∫ p, F (p, x) ∂μ) ∂lam1 = heightQuadTerm h := by
    have hx_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        ∫ p, F (p, x) ∂μ =
          ∫ y in (0 : ℝ)..1, -deriv (fun u ↦ h u y) x * deriv (fun v ↦ h x v) y := fun x hx ↦ by
      have h_ind : (fun p : ℝ × ℝ ↦ F (p, x)) =
          (Set.Ici x ×ˢ Set.univ).indicator (fun p : ℝ × ℝ ↦ -deriv (fun u ↦ h u p.2) x) := by
        ext ⟨s, t⟩; simp [F, Set.indicator]
      rw [h_ind, integral_indicator (measurableSet_Ici.prod MeasurableSet.univ)]
      have hfx_meas : Measurable (fun y : ℝ ↦ -deriv (fun u ↦ h u y) x) :=
        (hmeas_x.comp (measurable_const.prodMk measurable_id)).neg
      rw [← integral_map measurable_snd.aemeasurable hfx_meas.aestronglyMeasurable,
        hnu_eq x hx]
      have hd_meas : Measurable (fun y ↦ deriv (fun v ↦ h x v) y) :=
        hmeas_y.comp (measurable_const.prodMk measurable_id)
      have hwd := integral_withDensity_eq_integral_toReal_smul (μ := lam1)
        (f := fun y ↦ ENNReal.ofReal (deriv (fun v ↦ h x v) y))
        (ENNReal.measurable_ofReal.comp hd_meas) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)
        (fun y ↦ -deriv (fun u ↦ h u y) x)
      rw [hwd]
      have hcongr_y : ∀ y : ℝ,
          (ENNReal.ofReal (deriv (fun v ↦ h x v) y)).toReal • (-deriv (fun u ↦ h u y) x) =
            -deriv (fun u ↦ h u y) x * deriv (fun v ↦ h x v) y := fun y ↦ by
        rw [ENNReal.toReal_ofReal (deriv_snd_bounds h x y).1, smul_eq_mul, mul_comm]
      simp_rw [hcongr_y]
      rw [show lam1 = volume.restrict (Set.Icc (0 : ℝ) 1) from rfl,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    rw [show lam1 = volume.restrict (Set.Icc (0 : ℝ) 1) from rfl,
      setIntegral_congr_fun measurableSet_Icc hx_eq,
      integral_Icc_eq_integral_Ioc,
      heightQuadTerm_def]
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    refine integral_integral_swap ?_
    have : IsFiniteMeasure ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
        (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
      have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
        ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]; simp⟩
      infer_instance
    refine Integrable.of_bound (hmeas_x.neg.mul hmeas_y).aestronglyMeasurable
      1 (ae_of_all _ fun p ↦ ?_)
    obtain ⟨hx1, hx2⟩ := deriv_fst_bounds h p.1 p.2
    obtain ⟨hy1, hy2⟩ := deriv_snd_bounds h p.1 p.2
    have h0 : 0 ≤ -deriv (fun s ↦ h s p.2) p.1 * deriv (fun t ↦ h p.1 t) p.2 :=
      mul_nonneg (by linarith) hy1
    have h1 : -deriv (fun s ↦ h s p.2) p.1 * deriv (fun t ↦ h p.1 t) p.2 ≤ 1 := by nlinarith
    change ‖-deriv (fun s ↦ h s p.2) p.1 * deriv (fun t ↦ h p.1 t) p.2‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  exact h_rhs.symm.trans ((integral_prod_symm F hF_int).symm.trans
    ((integral_prod F hF_int).trans h_lhs))

/-- Continuity of `heightQuadTerm : HeightFun → ℝ` with respect to the uniform metric on
`HeightFun`. -/
theorem continuous_heightQuadTerm : Continuous heightQuadTerm := by
  have hcont_int : Continuous (fun h : HeightFun ↦ ∫ p, h p.1 p.2 ∂h.toPermuton.toMeasure) := by
    refine continuous_iff_continuousAt.mpr fun h₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    let f₀ : (ℝ × ℝ) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨Function.uncurry h₀, h₀.continuous_uncurry⟩ 1 fun p q ↦ by
        obtain ⟨hp0, hp1⟩ := Set.mem_Icc.mp (h₀.mem_Icc_zero_one p.1 p.2)
        obtain ⟨hq0, hq1⟩ := Set.mem_Icc.mp (h₀.mem_Icc_zero_one q.1 q.2)
        rw [Real.dist_eq]
        change |h₀ p.1 p.2 - h₀ q.1 q.2| ≤ 1
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hweak : Tendsto (fun h : HeightFun ↦ ∫ p, f₀ p ∂h.toPermuton.toMeasure)
        (𝓝 h₀) (𝓝 (∫ p, f₀ p ∂h₀.toPermuton.toMeasure)) :=
      (Permuton.tendsto_iff_forall_integral_tendsto.mp
        HeightFun.homeomorphPermuton.continuous.continuousAt) f₀
    obtain ⟨δ₁, hδ₁, H₁⟩ := Metric.tendsto_nhds_nhds.mp hweak (ε / 2) (half_pos hε)
    refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (half_pos hε), fun h hh ↦ ?_⟩
    have hh1 : dist h h₀ < δ₁ := hh.trans_le (min_le_left _ _)
    have hh2 : dist h h₀ < ε / 2 := hh.trans_le (min_le_right _ _)
    have h_int_h : Integrable (fun p : ℝ × ℝ ↦ h p.1 p.2) h.toPermuton.toMeasure := by
      refine Integrable.of_bound h.continuous_uncurry.aestronglyMeasurable 1
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (h.mem_Icc_zero_one p.1 p.2).1]
      exact (h.mem_Icc_zero_one p.1 p.2).2
    have h_int_f0 : Integrable (fun p : ℝ × ℝ ↦ (f₀ p : ℝ)) h.toPermuton.toMeasure :=
      f₀.integrable _
    have hdiff1 : |(∫ p, h p.1 p.2 ∂h.toPermuton.toMeasure) -
        ∫ p, f₀ p ∂h.toPermuton.toMeasure| ≤ dist h h₀ := by
      rw [← integral_sub h_int_h h_int_f0, ← Real.norm_eq_abs]
      calc ‖∫ p, (h p.1 p.2 - f₀ p) ∂h.toPermuton.toMeasure‖
          ≤ ∫ p, ‖h p.1 p.2 - h₀ p.1 p.2‖ ∂h.toPermuton.toMeasure :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _, dist h h₀ ∂h.toPermuton.toMeasure := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (integrable_const _) (ae_of_all _ fun p ↦ ?_)
            dsimp only
            rw [Real.norm_eq_abs]; exact HeightFun.abs_sub_le_dist h h₀ p.1 p.2
        _ = dist h h₀ := by simp
    have hdiff2 : |(∫ p, f₀ p ∂h.toPermuton.toMeasure) -
        ∫ p, h₀ p.1 p.2 ∂h₀.toPermuton.toMeasure| < ε / 2 := by
      have hf0_eq : ∀ p : ℝ × ℝ, (f₀ p : ℝ) = h₀ p.1 p.2 := fun _ ↦ rfl
      have h_temp := H₁ hh1
      rw [Real.dist_eq] at h_temp
      simpa only [hf0_eq] using h_temp
    rw [Real.dist_eq]
    calc |(∫ p, h p.1 p.2 ∂h.toPermuton.toMeasure) -
            ∫ p, h₀ p.1 p.2 ∂h₀.toPermuton.toMeasure|
        = |((∫ p, h p.1 p.2 ∂h.toPermuton.toMeasure) - ∫ p, f₀ p ∂h.toPermuton.toMeasure) +
            ((∫ p, f₀ p ∂h.toPermuton.toMeasure) -
              ∫ p, h₀ p.1 p.2 ∂h₀.toPermuton.toMeasure)| := by ring_nf
      _ ≤ |(∫ p, h p.1 p.2 ∂h.toPermuton.toMeasure) - ∫ p, f₀ p ∂h.toPermuton.toMeasure| +
          |(∫ p, f₀ p ∂h.toPermuton.toMeasure) -
            ∫ p, h₀ p.1 p.2 ∂h₀.toPermuton.toMeasure| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (hdiff1.trans hh2.le) hdiff2
      _ = ε := add_halves ε
  have heq : heightQuadTerm = fun h : HeightFun ↦ 1 / 2 - ∫ p, h p.1 p.2 ∂h.toPermuton.toMeasure :=
    funext heightQuadTerm_eq_half_sub_integral
  rw [heq]
  exact continuous_const.sub hcont_int

/-- Upper semicontinuity of `permutonEnergy r : HeightFun → EReal` in the uniform topology on
`HeightFun` for every `r : ℝ`. -/
theorem upperSemicontinuous_permutonEnergy (r : ℝ) : UpperSemicontinuous (permutonEnergy r) := by
  have hkl_lsc : LowerSemicontinuous
      (fun h : HeightFun ↦ klDiv h.toPermuton.toMeasure Permuton.indep.toMeasure) := by
    have hmap_cont : Continuous (fun h : HeightFun ↦
        (h.toPermuton.toProbMeasure, Permuton.indep.toProbMeasure)) :=
      (Permuton.isClosedEmbedding_toProbMeasure.continuous.comp
        HeightFun.homeomorphPermuton.continuous).prodMk continuous_const
    have hcomp := TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp hmap_cont
    simpa only [Function.comp_def, Permuton.toMeasure_toProbMeasure] using hcomp
  have hq_cont : Continuous (fun h : HeightFun ↦ r * heightQuadTerm h) :=
    continuous_const.mul continuous_heightQuadTerm
  intro h₀ y hy
  by_cases hy_top : y = ⊤
  · subst hy_top
    exact Filter.Eventually.of_forall fun h ↦ permutonEnergy_lt_top r h
  by_cases hy_bot : y = ⊥
  · subst hy_bot; exact absurd hy not_lt_bot
  lift y to ℝ using ⟨hy_top, hy_bot⟩
  rw [permutonEnergy_def] at hy
  set q₀ : ℝ := r * heightQuadTerm h₀
  by_cases hkl0 : klDiv h₀.toPermuton.toMeasure Permuton.indep.toMeasure = 0
  · have hq_lt : q₀ < y := by
      rw [hkl0] at hy
      simpa using hy
    filter_upwards [hq_cont.continuousAt (Iio_mem_nhds hq_lt)] with h hh
    rw [permutonEnergy_def]
    have hneg : -(klDiv h.toPermuton.toMeasure Permuton.indep.toMeasure : EReal) ≤ 0 := by
      rw [← neg_zero]
      exact EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_nonneg _)
    calc -((klDiv h.toPermuton.toMeasure Permuton.indep.toMeasure : EReal)) +
            ((r * heightQuadTerm h : ℝ) : EReal)
        ≤ 0 + ((r * heightQuadTerm h : ℝ) : EReal) := add_le_add_left hneg _
      _ = ((r * heightQuadTerm h : ℝ) : EReal) := zero_add _
      _ < (y : EReal) := EReal.coe_lt_coe_iff.mpr hh
  · have hkl_pos : 0 < klDiv h₀.toPermuton.toMeasure Permuton.indep.toMeasure :=
      pos_iff_ne_zero.mpr hkl0
    have hex : ∃ c : ℝ, 0 < c ∧
        ENNReal.ofReal c < klDiv h₀.toPermuton.toMeasure Permuton.indep.toMeasure ∧
        -c + q₀ < y := by
      by_cases htop : klDiv h₀.toPermuton.toMeasure Permuton.indep.toMeasure = ⊤
      · refine ⟨max 1 (q₀ - y + 1), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
          by rw [htop]; exact ENNReal.ofReal_lt_top, ?_⟩
        linarith [le_max_right (1 : ℝ) (q₀ - y + 1)]
      · set k₀ := (klDiv h₀.toPermuton.toMeasure Permuton.indep.toMeasure).toReal
        have hk0_pos : 0 < k₀ := ENNReal.toReal_pos hkl0 htop
        have hreal : (klDiv h₀.toPermuton.toMeasure Permuton.indep.toMeasure : EReal) =
            (k₀ : EReal) := by
          conv_lhs => rw [← ENNReal.ofReal_toReal htop]
          rw [EReal.coe_ennreal_ofReal, max_eq_left hk0_pos.le]
        rw [hreal, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hy
        let δ := min (k₀ / 2) ((y - (-k₀ + q₀)) / 2)
        have hδ_pos : 0 < δ := lt_min (half_pos hk0_pos) (by linarith)
        refine ⟨k₀ - δ, by linarith [min_le_left (k₀ / 2) ((y - (-k₀ + q₀)) / 2)], ?_, ?_⟩
        · rw [← ENNReal.ofReal_toReal htop]
          exact (ENNReal.ofReal_lt_ofReal_iff hk0_pos).mpr (by linarith)
        · linarith [min_le_right (k₀ / 2) ((y - (-k₀ + q₀)) / 2)]
    rcases hex with ⟨c, hc0, hc_kl, hc_sum⟩
    have h_ev_kl := hkl_lsc h₀ (ENNReal.ofReal c) hc_kl
    have h_ev_q := hq_cont.continuousAt (Iio_mem_nhds (show q₀ < y + c by linarith))
    filter_upwards [h_ev_kl, h_ev_q] with h hh_kl hh_q
    rw [permutonEnergy_def]
    have hneg_le : -(klDiv h.toPermuton.toMeasure Permuton.indep.toMeasure : EReal) ≤
        ((-c : ℝ) : EReal) := by
      have hle : ((c : ℝ) : EReal) ≤
          (klDiv h.toPermuton.toMeasure Permuton.indep.toMeasure : EReal) := by
        calc ((c : ℝ) : EReal)
            = (ENNReal.ofReal c : EReal) := by
              rw [EReal.coe_ennreal_ofReal, max_eq_left hc0.le]
          _ ≤ (klDiv h.toPermuton.toMeasure Permuton.indep.toMeasure : EReal) :=
              EReal.coe_ennreal_le_coe_ennreal_iff.mpr hh_kl.le
      rw [EReal.coe_neg]
      exact EReal.neg_le_neg_iff.mpr hle
    calc -((klDiv h.toPermuton.toMeasure Permuton.indep.toMeasure : EReal)) +
            ((r * heightQuadTerm h : ℝ) : EReal)
        ≤ ((-c : ℝ) : EReal) + ((r * heightQuadTerm h : ℝ) : EReal) :=
          add_le_add_left hneg_le _
      _ = ((-c + r * heightQuadTerm h : ℝ) : EReal) := (EReal.coe_add _ _).symm
      _ < (y : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith [ Set.mem_Iio.mp hh_q ])

/-- Exact discrete-to-continuous identity for the quadratic energy term of an empirical height
function `permHeightFun σ` (`σ : Equiv.Perm (Fin N)`, `N ≥ 1`):
`heightQuadTerm (permHeightFun σ) = 1 / 2 - permInversions σ / N² - 1 / (4 N)`. -/
theorem heightQuadTerm_permHeightFun {N : ℕ} [NeZero N] (σ : Equiv.Perm (Fin N)) :
    heightQuadTerm (permHeightFun σ) =
      1 / 2 - (permInversions σ : ℝ) / (N : ℝ) ^ 2 - 1 / (4 * (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  rw [heightQuadTerm_eq_half_sub_integral, toPermuton_permHeightFun]
  suffices hint_eq : ∫ p, permHeightFun σ p.1 p.2 ∂(permPermuton σ).toMeasure =
      (permInversions σ : ℝ) / (N : ℝ) ^ 2 + 1 / (4 * (N : ℝ)) by
    rw [hint_eq]; ring
  -- Expand `(permPermuton σ).toMeasure` as a finite sum over `j : Fin N`.
  have hmeas_sum : (permPermuton σ).toMeasure =
      ∑ j : Fin N, ENNReal.ofReal (N : ℝ) • volume.restrict (empiricalCell N (σ j) j) := by
    rw [permPermuton_eq_empiricalPermuton_symm, toMeasure_empiricalPermuton,
      empiricalPermutonMeasure_def]
    rw [← Equiv.sum_comp σ (fun i ↦
      ENNReal.ofReal (N : ℝ) • volume.restrict (empiricalCell N i (σ.symm i)))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  have hint_cell : ∀ j : Fin N, Integrable (fun p : ℝ × ℝ ↦ permHeightFun σ p.1 p.2)
      (ENNReal.ofReal (N : ℝ) • volume.restrict (empiricalCell N (σ j) j)) := fun j ↦ by
    have : IsFiniteMeasure
        (ENNReal.ofReal (N : ℝ) • volume.restrict (empiricalCell N (σ j) j)) := by
      refine ⟨?_⟩
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
        volume_empiricalCell]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    refine Integrable.of_bound (permHeightFun σ).continuous_uncurry.aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ((permHeightFun σ).mem_Icc_zero_one p.1 p.2).1]
    exact ((permHeightFun σ).mem_Icc_zero_one p.1 p.2).2
  have hsum_int : ∀ (s : Finset (Fin N)),
      Integrable (fun p : ℝ × ℝ ↦ permHeightFun σ p.1 p.2)
        (∑ j ∈ s, ENNReal.ofReal (N : ℝ) • volume.restrict (empiricalCell N (σ j) j)) ∧
      ∫ p, permHeightFun σ p.1 p.2 ∂(∑ j ∈ s,
        ENNReal.ofReal (N : ℝ) • volume.restrict (empiricalCell N (σ j) j)) =
      ∑ j ∈ s, ∫ p, permHeightFun σ p.1 p.2 ∂(ENNReal.ofReal (N : ℝ) •
        volume.restrict (empiricalCell N (σ j) j)) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp [integrable_zero_measure]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact ⟨(hint_cell a).add_measure ih.1,
        by rw [integral_add_measure (hint_cell a) ih.1, ih.2]⟩
  rw [hmeas_sum, (hsum_int Finset.univ).2]
  -- Evaluate `permHeightFun σ x y` on each `empiricalCell N (σ j) j` as a sum over `i : Fin N`.
  have hcell_sub : ∀ k : Fin N,
      Set.Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N) ⊆ Set.Icc (0 : ℝ) 1 := fun k ↦ by
    refine Set.Icc_subset_Icc (div_nonneg (Nat.cast_nonneg _) hN_pos.le) ?_
    rw [div_le_one hN_pos]; exact_mod_cast Nat.succ_le_of_lt k.isLt
  have hj_val : ∀ j : Fin N,
      ∫ p, permHeightFun σ p.1 p.2 ∂(ENNReal.ofReal (N : ℝ) •
        volume.restrict (empiricalCell N (σ j) j)) =
      ∑ i : Fin N, if (i < j ∧ σ j < σ i) then (1 : ℝ) / (N : ℝ) ^ 2
        else if i = j then 1 / (4 * (N : ℝ) ^ 2) else 0 := fun j ↦ by
    rw [integral_smul_measure, ENNReal.toReal_ofReal hN_pos.le, smul_eq_mul]
    have hpoint : ∀ p ∈ empiricalCell N (σ j) j,
        permHeightFun σ p.1 p.2 =
          ∑ i : Fin N, (N : ℝ) * volume.real
            (empiricalCell N (σ i) i ∩ (Set.Icc p.1 1 ×ˢ Set.Icc 0 p.2)) := fun p hp ↦ by
      rw [empiricalCell_def] at hp
      rw [permHeightFun_apply_of_mem σ (hcell_sub (σ j) hp.1) (hcell_sub j hp.2),
        measureReal_def, hmeas_sum]
      have hfin_sum : ∀ (s : Finset (Fin N)) (A : Set (ℝ × ℝ)),
          (∑ i ∈ s, ENNReal.ofReal (N : ℝ) • volume.restrict (empiricalCell N (σ i) i)) A =
            ∑ i ∈ s, (ENNReal.ofReal (N : ℝ) • volume.restrict (empiricalCell N (σ i) i)) A := by
        intro s A
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
      have hne_top : ∀ i ∈ (Finset.univ : Finset (Fin N)),
          (ENNReal.ofReal (N : ℝ) • volume.restrict (empiricalCell N (σ i) i))
            (Set.Icc p.1 1 ×ˢ Set.Icc 0 p.2) ≠ ⊤ := fun i _ ↦ by
        rw [smul_apply, smul_eq_mul,
          Measure.restrict_apply (measurableSet_Icc.prod measurableSet_Icc)]
        refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
        refine ((measure_mono Set.inter_subset_right).trans_lt ?_).ne
        rw [volume_empiricalCell]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      rw [hfin_sum, ENNReal.toReal_sum hne_top]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_apply, smul_eq_mul,
        Measure.restrict_apply (measurableSet_Icc.prod measurableSet_Icc), Set.inter_comm,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hN_pos.le, ← measureReal_def]
    rw [setIntegral_congr_fun (measurableSet_empiricalCell N (σ j) j) hpoint]
    have hint_i : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        IntegrableOn (fun p : ℝ × ℝ ↦ (N : ℝ) * volume.real
          (empiricalCell N (σ i) i ∩ (Set.Icc p.1 1 ×ˢ Set.Icc 0 p.2)))
          (empiricalCell N (σ j) j) volume := fun i _ ↦ by
      have hsimp_form : ∀ p : ℝ × ℝ,
          volume.real (empiricalCell N (σ i) i ∩ (Set.Icc p.1 1 ×ˢ Set.Icc 0 p.2)) =
            max 0 ((((σ i : ℝ) + 1) / N) - max ((σ i : ℝ) / N) p.1) *
            max 0 (min (((i : ℝ) + 1) / N) p.2 - (i : ℝ) / N) := fun p ↦ by
        rw [empiricalCell_def, Set.prod_inter_prod, Measure.volume_eq_prod, measureReal_def,
          Measure.prod_prod, ENNReal.toReal_mul, Set.Icc_inter_Icc, Set.Icc_inter_Icc,
          Real.volume_Icc, Real.volume_Icc]
        have h1 : min (((σ i : ℝ) + 1) / N) 1 = ((σ i : ℝ) + 1) / N :=
          min_eq_left ((div_le_one hN_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt (σ i).isLt))
        have h2 : max ((i : ℝ) / N) 0 = (i : ℝ) / N :=
          max_eq_left (div_nonneg (Nat.cast_nonneg _) hN_pos.le)
        rw [h1, h2, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', max_comm _ 0,
          max_comm (min (((i : ℝ) + 1) / N) p.2 - (i : ℝ) / N) 0]
      simp_rw [hsimp_form]
      have hcont : Continuous (fun p : ℝ × ℝ ↦ (N : ℝ) *
          (max 0 ((((σ i : ℝ) + 1) / N) - max ((σ i : ℝ) / N) p.1) *
           max 0 (min (((i : ℝ) + 1) / N) p.2 - (i : ℝ) / N))) := by fun_prop
      rw [empiricalCell_def]
      exact hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hsum_int : ∀ s : Finset (Fin N),
        IntegrableOn (fun p : ℝ × ℝ ↦ ∑ i ∈ s, (N : ℝ) * volume.real
          (empiricalCell N (σ i) i ∩ (Set.Icc p.1 1 ×ˢ Set.Icc 0 p.2)))
          (empiricalCell N (σ j) j) volume ∧
        (∫ p in empiricalCell N (σ j) j,
          ∑ i ∈ s, (N : ℝ) * volume.real
            (empiricalCell N (σ i) i ∩ (Set.Icc p.1 1 ×ˢ Set.Icc 0 p.2))) =
          ∑ i ∈ s, ∫ p in empiricalCell N (σ j) j,
            (N : ℝ) * volume.real
              (empiricalCell N (σ i) i ∩ (Set.Icc p.1 1 ×ˢ Set.Icc 0 p.2)) := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ⟨(hint_i a (Finset.mem_univ a)).add ih.1,
          by rw [integral_add (hint_i a (Finset.mem_univ a)) ih.1, ih.2]⟩
    rw [(hsum_int Finset.univ).2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [lt_irrefl, false_and, ↓reduceIte]
      have hdiag : ∀ p ∈ empiricalCell N (σ i) i,
          (N : ℝ) * volume.real (empiricalCell N (σ i) i ∩ (Set.Icc p.1 1 ×ˢ Set.Icc 0 p.2)) =
            (N : ℝ) * ((((σ i : ℝ) + 1) / N - p.1) * (p.2 - (i : ℝ) / N)) := fun p hp ↦ by
        rw [empiricalCell_def] at hp
        obtain ⟨hp1, hp2⟩ := hp
        rw [empiricalCell_def, Set.prod_inter_prod, Measure.volume_eq_prod, measureReal_def,
          Measure.prod_prod, ENNReal.toReal_mul, Set.Icc_inter_Icc, Set.Icc_inter_Icc,
          Real.volume_Icc, Real.volume_Icc,
          max_eq_right hp1.1,
          min_eq_left ((div_le_one hN_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt (σ i).isLt)),
          max_eq_left (div_nonneg (Nat.cast_nonneg _) hN_pos.le),
          min_eq_right hp2.2,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hp1.2),
          ENNReal.toReal_ofReal (sub_nonneg.mpr hp2.1)]
      rw [setIntegral_congr_fun (measurableSet_empiricalCell N (σ i) i) hdiag,
        empiricalCell_def, Measure.volume_eq_prod]
      set a := ((σ i : ℝ) / N)
      set b := ((i : ℝ) / N)
      have ha1 : (((σ i : ℝ) + 1) / N) = a + (N : ℝ)⁻¹ := by dsimp [a]; field_simp [hN_ne]
      have hb1 : (((i : ℝ) + 1) / N) = b + (N : ℝ)⁻¹ := by dsimp [b]; field_simp [hN_ne]
      rw [ha1, hb1]
      have hprod_int : ∫ p in Set.Icc a (a + (N : ℝ)⁻¹) ×ˢ Set.Icc b (b + (N : ℝ)⁻¹),
          (N : ℝ) * ((a + (N : ℝ)⁻¹ - p.1) * (p.2 - b)) ∂(volume.prod volume) =
          (N : ℝ) * ((∫ x in a..(a + (N : ℝ)⁻¹), (a + (N : ℝ)⁻¹ - x)) *
            (∫ y in b..(b + (N : ℝ)⁻¹), (y - b))) := by
        simp_rw [← mul_assoc]
        rw [← Measure.prod_restrict,
          integral_prod_mul (f := fun x ↦ (N : ℝ) * (a + (N : ℝ)⁻¹ - x))
            (g := fun y ↦ y - b),
          integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith [inv_pos.mpr hN_pos]),
          ← intervalIntegral.integral_of_le (by linarith [inv_pos.mpr hN_pos]),
          intervalIntegral.integral_const_mul, mul_assoc]
      rw [hprod_int]
      have h_ix : ∫ x in a..(a + (N : ℝ)⁻¹), (a + (N : ℝ)⁻¹ - x) = 1 / (2 * (N : ℝ) ^ 2) := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const
            (continuous_id'.intervalIntegrable _ _),
          intervalIntegral.integral_const, integral_id]
        simp only [smul_eq_mul, inv_eq_one_div]; field_simp [hN_ne]; ring
      have h_iy : ∫ y in b..(b + (N : ℝ)⁻¹), (y - b) = 1 / (2 * (N : ℝ) ^ 2) := by
        rw [intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
            intervalIntegrable_const,
          integral_id, intervalIntegral.integral_const]
        simp only [smul_eq_mul, inv_eq_one_div]; field_simp [hN_ne]; ring
      rw [h_ix, h_iy]
      field_simp [hN_ne]; ring
    · by_cases hinv : i < j ∧ σ j < σ i
      · simp only [hinv, and_self, ↓reduceIte]
        have hconst : ∀ p ∈ empiricalCell N (σ j) j,
            (N : ℝ) * volume.real (empiricalCell N (σ i) i ∩ (Set.Icc p.1 1 ×ˢ Set.Icc 0 p.2)) =
              (N : ℝ)⁻¹ := fun p hp ↦ by
          rw [empiricalCell_def] at hp
          have hsub : empiricalCell N (σ i) i ⊆ Set.Icc p.1 1 ×ˢ Set.Icc 0 p.2 := by
            rw [empiricalCell_def]
            refine Set.prod_mono (Set.Icc_subset_Icc ?_ ?_) (Set.Icc_subset_Icc ?_ ?_)
            · refine hp.1.2.trans ?_
              exact div_le_div_of_nonneg_right
                (by exact_mod_cast Nat.succ_le_of_lt hinv.2) hN_pos.le
            · exact (div_le_one hN_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt (σ i).isLt)
            · exact div_nonneg (Nat.cast_nonneg _) hN_pos.le
            · refine (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hinv.1)
                hN_pos.le).trans hp.2.1
          rw [Set.inter_eq_left.mpr hsub, measureReal_def, volume_empiricalCell,
            ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hN_pos.le)]
          field_simp [hN_ne]
        rw [setIntegral_congr_fun (measurableSet_empiricalCell N (σ j) j) hconst,
          setIntegral_const, smul_eq_mul, measureReal_def, volume_empiricalCell,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hN_pos.le)]
        field_simp [hN_ne]
      · simp only [hinv, hij, ↓reduceIte]
        have hzero : ∀ p ∈ empiricalCell N (σ j) j,
            (N : ℝ) * volume.real (empiricalCell N (σ i) i ∩ (Set.Icc p.1 1 ×ˢ Set.Icc 0 p.2)) =
              0 := fun p hp ↦ by
          rw [empiricalCell_def] at hp
          have hdisj : volume (empiricalCell N (σ i) i ∩ (Set.Icc p.1 1 ×ˢ Set.Icc 0 p.2)) = 0 := by
            rw [empiricalCell_def, Set.prod_inter_prod, Measure.volume_eq_prod, Measure.prod_prod]
            rcases lt_or_gt_of_ne hij with hlt | hgt
            · have hσ_le : σ i ≤ σ j := le_of_not_gt fun hgt_s ↦ hinv ⟨hlt, hgt_s⟩
              have hσ_lt : σ i < σ j := lt_of_le_of_ne hσ_le fun heq ↦ hij (σ.injective heq)
              have hx0 : volume (Set.Icc ((σ i : ℝ) / N) (((σ i : ℝ) + 1) / N) ∩
                  Set.Icc p.1 1) = 0 := by
                rw [Set.Icc_inter_Icc, Real.volume_Icc, ENNReal.ofReal_eq_zero, sub_nonpos]
                have hle : ((σ i : ℝ) + 1) / N ≤ p.1 :=
                  (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hσ_lt)
                    hN_pos.le).trans hp.1.1
                exact (min_le_left _ _).trans (hle.trans (le_max_right _ _))
              rw [hx0, zero_mul]
            · have hy0 : volume (Set.Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N) ∩
                  Set.Icc 0 p.2) = 0 := by
                rw [Set.Icc_inter_Icc, Real.volume_Icc, ENNReal.ofReal_eq_zero, sub_nonpos]
                have hle : p.2 ≤ (i : ℝ) / N :=
                  hp.2.2.trans (div_le_div_of_nonneg_right
                    (by exact_mod_cast Nat.succ_le_of_lt hgt) hN_pos.le)
                exact (min_le_right _ _).trans (hle.trans (le_max_left _ _))
              rw [hy0, mul_zero]
          rw [measureReal_def, hdisj, ENNReal.toReal_zero, mul_zero]
        rw [setIntegral_congr_fun (measurableSet_empiricalCell N (σ j) j) hzero, integral_zero]
        ring
  simp_rw [hj_val]
  -- Split the double sum into the inversion terms and the diagonal terms.
  have hsplit : ∀ i j : Fin N,
      (if i < j ∧ σ j < σ i then (1 : ℝ) / (N : ℝ) ^ 2
        else if i = j then 1 / (4 * (N : ℝ) ^ 2) else 0) =
      (if i < j ∧ σ j < σ i then (1 : ℝ) / (N : ℝ) ^ 2 else 0) +
      (if i = j then (1 : ℝ) / (4 * (N : ℝ) ^ 2) else 0) := fun i j ↦ by
    by_cases h1 : i < j ∧ σ j < σ i
    · have hne : i ≠ j := h1.1.ne
      simp [h1, hne]
    · simp [h1]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hsum_inv : (∑ j : Fin N, ∑ i : Fin N,
      if i < j ∧ σ j < σ i then (1 : ℝ) / (N : ℝ) ^ 2 else 0) =
      (permInversions σ : ℝ) / (N : ℝ) ^ 2 := by
    rw [permInversions_def, Finset.inversions_univ]
    have hprod : (∑ p : Fin N × Fin N,
        if p.1 < p.2 ∧ σ p.2 < σ p.1 then (1 : ℝ) / (N : ℝ) ^ 2 else 0) =
        ((Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card : ℝ) *
          ((1 : ℝ) / (N : ℝ) ^ 2) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type', hprod]
    ring
  have hsum_diag : (∑ j : Fin N, ∑ i : Fin N,
      if i = j then (1 : ℝ) / (4 * (N : ℝ) ^ 2) else 0) = 1 / (4 * (N : ℝ)) := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_ne]
  rw [hsum_inv, hsum_diag]

/-! ### 2. Piecewise-Continuous Cell Densities, Quadrant Limits, and Smooth EL Solutions -/

/-- Left-quadrant grid cell index `u : Fin k` for `x₀ ∈ (0, 1]`, satisfying
`x u.castSucc < x₀ ≤ x u.succ`. -/
def UnitGrid.leftCellIdx {k : ℕ} (x : UnitGrid k) (x₀ : ℝ) (hx0 : 0 < x₀) (_hx1 : x₀ ≤ 1) :
    Fin k :=
  (Finset.univ.filter fun u : Fin k ↦ x u.castSucc < x₀).max' (by
    have hk : 0 < k := x.pos_len
    have : NeZero k := ⟨hk.ne'⟩
    exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simpa using hx0⟩⟩)

/-- Defining interval `x u.castSucc < x₀ ≤ x u.succ` of `UnitGrid.leftCellIdx`. -/
theorem UnitGrid.mem_leftCellIdx {k : ℕ} (x : UnitGrid k) {x₀ : ℝ} (hx0 : 0 < x₀) (hx1 : x₀ ≤ 1) :
    x (x.leftCellIdx x₀ hx0 hx1).castSucc < x₀ ∧ x₀ ≤ x (x.leftCellIdx x₀ hx0 hx1).succ := by
  let S := Finset.univ.filter fun u : Fin k ↦ x u.castSucc < x₀
  have hne : S.Nonempty := by
    have hk : 0 < k := x.pos_len
    have : NeZero k := ⟨hk.ne'⟩
    exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simpa using hx0⟩⟩
  let u := x.leftCellIdx x₀ hx0 hx1
  have hu_mem : u ∈ S := Finset.max'_mem S hne
  refine ⟨(Finset.mem_filter.mp hu_mem).2, ?_⟩
  by_contra hgt
  have hlt : x u.succ < x₀ := lt_of_not_ge hgt
  by_cases hlast : u.val + 1 = k
  · have hs : u.succ = Fin.last k := Fin.ext hlast
    rw [hs, x.apply_last] at hlt; linarith
  · have hlt_k : u.val + 1 < k := lt_of_le_of_ne (Nat.succ_le_of_lt u.isLt) hlast
    let u' : Fin k := ⟨u.val + 1, hlt_k⟩
    have hcast : u'.castSucc = u.succ := Fin.ext rfl
    have hu' : u' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u', hcast ▸ hlt⟩
    have hle : u' ≤ u := Finset.le_max' S u' hu'
    change u.val + 1 ≤ u.val at hle; omega

/-- Right-quadrant grid cell index `u : Fin k` for `x₀ ∈ [0, 1)`, satisfying
`x u.castSucc ≤ x₀ < x u.succ`. -/
def UnitGrid.rightCellIdx {k : ℕ} (x : UnitGrid k) (x₀ : ℝ) (hx0 : 0 ≤ x₀) (_hx1 : x₀ < 1) :
    Fin k :=
  (Finset.univ.filter fun u : Fin k ↦ x u.castSucc ≤ x₀).max' (by
    have hk : 0 < k := x.pos_len
    have : NeZero k := ⟨hk.ne'⟩
    exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simpa using hx0⟩⟩)

/-- Defining interval `x u.castSucc ≤ x₀ < x u.succ` of `UnitGrid.rightCellIdx`. -/
theorem UnitGrid.mem_rightCellIdx {k : ℕ} (x : UnitGrid k) {x₀ : ℝ} (hx0 : 0 ≤ x₀) (hx1 : x₀ < 1) :
    x (x.rightCellIdx x₀ hx0 hx1).castSucc ≤ x₀ ∧ x₀ < x (x.rightCellIdx x₀ hx0 hx1).succ := by
  let S := Finset.univ.filter fun u : Fin k ↦ x u.castSucc ≤ x₀
  have hne : S.Nonempty := by
    have hk : 0 < k := x.pos_len
    have : NeZero k := ⟨hk.ne'⟩
    exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simpa using hx0⟩⟩
  let u := x.rightCellIdx x₀ hx0 hx1
  have hu_mem : u ∈ S := Finset.max'_mem S hne
  refine ⟨(Finset.mem_filter.mp hu_mem).2, ?_⟩
  by_contra hge
  have hle : x u.succ ≤ x₀ := le_of_not_gt hge
  by_cases hlast : u.val + 1 = k
  · have hs : u.succ = Fin.last k := Fin.ext hlast
    rw [hs, x.apply_last] at hle; linarith
  · have hlt_k : u.val + 1 < k := lt_of_le_of_ne (Nat.succ_le_of_lt u.isLt) hlast
    let u' : Fin k := ⟨u.val + 1, hlt_k⟩
    have hcast : u'.castSucc = u.succ := Fin.ext rfl
    have hu' : u' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u', hcast ▸ hle⟩
    have hle_max : u' ≤ u := Finset.le_max' S u' hu'
    change u.val + 1 ≤ u.val at hle_max; omega

/-- Lower-left quadrant limit `g(x₀-, y₀-)` along `𝓝[<] x₀ ×ˢ 𝓝[<] y₀`. -/
def quadLimLL (g : ℝ × ℝ → ℝ) (x₀ y₀ : ℝ) : ℝ :=
  limUnder (𝓝[<] x₀ ×ˢ 𝓝[<] y₀) g

/-- Upper-right quadrant limit `g(x₀+, y₀+)` along `𝓝[>] x₀ ×ˢ 𝓝[>] y₀`. -/
def quadLimRR (g : ℝ × ℝ → ℝ) (x₀ y₀ : ℝ) : ℝ :=
  limUnder (𝓝[>] x₀ ×ˢ 𝓝[>] y₀) g

/-- Upper-left quadrant limit `g(x₀-, y₀+)` along `𝓝[<] x₀ ×ˢ 𝓝[>] y₀`. -/
def quadLimLR (g : ℝ × ℝ → ℝ) (x₀ y₀ : ℝ) : ℝ :=
  limUnder (𝓝[<] x₀ ×ˢ 𝓝[>] y₀) g

/-- Lower-right quadrant limit `g(x₀+, y₀-)` along `𝓝[>] x₀ ×ˢ 𝓝[<] y₀`. -/
def quadLimRL (g : ℝ × ℝ → ℝ) (x₀ y₀ : ℝ) : ℝ :=
  limUnder (𝓝[>] x₀ ×ˢ 𝓝[<] y₀) g

/-- Predicate asserting that `g : ℝ × ℝ → ℝ` and cell extensions `gCell u v` form a piecewise
cell-continuous density of class `[c, C]` representing `h : HeightFun` on `(x, y, I)`. -/
def IsCellContinuousDensity {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) (c C : ℝ) (h : HeightFun) (g : ℝ × ℝ → ℝ)
    (gCell : Fin k → Fin l → ℝ → ℝ → ℝ) : Prop :=
  (∀ p, 0 ≤ g p) ∧ Measurable g ∧
  (∀ x₀ ∈ Set.Icc (0 : ℝ) 1, ∀ y₀ ∈ Set.Icc (0 : ℝ) 1,
    h x₀ y₀ = ∫ t in (0 : ℝ)..y₀, ∫ s in x₀..1, g (s, t)) ∧
  (∀ u v, ContinuousOn (Function.uncurry (gCell u v)) (cellIcc x y u v)) ∧
  (∀ u v, ∀ p ∈ cellIoo x y u v, g p = gCell u v p.1 p.2) ∧
  (∀ u v, I u v = false → ∀ p ∈ cellIcc x y u v, gCell u v p.1 p.2 = 0) ∧
  (∀ u v, I u v = true → ∀ p ∈ cellIcc x y u v, c ≤ gCell u v p.1 p.2 ∧ gCell u v p.1 p.2 ≤ C)

/-- Definitional unfolding of `IsCellContinuousDensity`. -/
theorem isCellContinuousDensity_def {k l : ℕ} {x : UnitGrid k} {y : UnitGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} {c C : ℝ} {h : HeightFun} {g : ℝ × ℝ → ℝ}
    {gCell : Fin k → Fin l → ℝ → ℝ → ℝ} :
    IsCellContinuousDensity x y I c C h g gCell ↔
      (∀ p, 0 ≤ g p) ∧ Measurable g ∧
      (∀ x₀ ∈ Set.Icc (0 : ℝ) 1, ∀ y₀ ∈ Set.Icc (0 : ℝ) 1,
        h x₀ y₀ = ∫ t in (0 : ℝ)..y₀, ∫ s in x₀..1, g (s, t)) ∧
      (∀ u v, ContinuousOn (Function.uncurry (gCell u v)) (cellIcc x y u v)) ∧
      (∀ u v, ∀ p ∈ cellIoo x y u v, g p = gCell u v p.1 p.2) ∧
      (∀ u v, I u v = false → ∀ p ∈ cellIcc x y u v, gCell u v p.1 p.2 = 0) ∧
      (∀ u v, I u v = true → ∀ p ∈ cellIcc x y u v,
        c ≤ gCell u v p.1 p.2 ∧ gCell u v p.1 p.2 ≤ C) := Iff.rfl

namespace IsCellContinuousDensity

private lemma tendsto_quadrant_aux {k l : ℕ} {x : UnitGrid k} {y : UnitGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} {c C : ℝ} {h : HeightFun} {g : ℝ × ℝ → ℝ}
    {gCell : Fin k → Fin l → ℝ → ℝ → ℝ} (hg : IsCellContinuousDensity x y I c C h g gCell)
    (u : Fin k) (v : Fin l) {x₀ y₀ : ℝ}
    {fx : Filter ℝ} {fy : Filter ℝ}
    (hx_ev : ∀ᶠ s in fx, s ∈ Set.Ioo (x u.castSucc) (x u.succ))
    (hy_ev : ∀ᶠ t in fy, t ∈ Set.Ioo (y v.castSucc) (y v.succ))
    (hfx : fx ≤ 𝓝 x₀) (hfy : fy ≤ 𝓝 y₀)
    (hp_mem : (x₀, y₀) ∈ cellIcc x y u v) :
    Tendsto g (fx ×ˢ fy) (𝓝 (gCell u v x₀ y₀)) := by
  have hcont : Tendsto (Function.uncurry (gCell u v)) (𝓝[cellIcc x y u v] (x₀, y₀))
      (𝓝 (gCell u v x₀ y₀)) :=
    (hg.2.2.2.1 u v (x₀, y₀) hp_mem).tendsto
  have hev_oo : ∀ᶠ p : ℝ × ℝ in fx ×ˢ fy, p ∈ cellIoo x y u v :=
    hx_ev.prod_mk hy_ev
  have hle_filt : fx ×ˢ fy ≤ 𝓝[cellIcc x y u v] (x₀, y₀) := by
    rw [nhdsWithin, le_inf_iff]
    refine ⟨(Filter.prod_mono hfx hfy).trans (by rw [← nhds_prod_eq]), le_principal_iff.mpr ?_⟩
    filter_upwards [hev_oo] with p hp
    exact cellIoo_subset_cellIcc x y u v hp
  refine (hcont.mono_left hle_filt).congr' ?_
  filter_upwards [hev_oo] with p hp
  exact (hg.2.2.2.2.1 u v p hp).symm

/-- Convergence of `g` along `𝓝[<] x₀ ×ˢ 𝓝[<] y₀` to `gCell (leftCellIdx x₀) (leftCellIdx y₀)
x₀ y₀`. -/
theorem tendsto_nhdsLT_prod_nhdsLT {k l : ℕ} {x : UnitGrid k} {y : UnitGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} {c C : ℝ} {h : HeightFun} {g : ℝ × ℝ → ℝ}
    {gCell : Fin k → Fin l → ℝ → ℝ → ℝ}
    (hg : IsCellContinuousDensity x y I c C h g gCell)
    {x₀ y₀ : ℝ} (hx : x₀ ∈ Set.Ioo (0 : ℝ) 1) (hy : y₀ ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto g (𝓝[<] x₀ ×ˢ 𝓝[<] y₀)
      (𝓝 (gCell (x.leftCellIdx x₀ hx.1 hx.2.le) (y.leftCellIdx y₀ hy.1 hy.2.le) x₀ y₀)) := by
  obtain ⟨hu1, hu2⟩ := x.mem_leftCellIdx hx.1 hx.2.le
  obtain ⟨hv1, hv2⟩ := y.mem_leftCellIdx hy.1 hy.2.le
  refine hg.tendsto_quadrant_aux (x.leftCellIdx x₀ hx.1 hx.2.le) (y.leftCellIdx y₀ hy.1 hy.2.le)
    (?_) (?_) nhdsWithin_le_nhds nhdsWithin_le_nhds ⟨⟨hu1.le, hu2⟩, ⟨hv1.le, hv2⟩⟩
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hu1), self_mem_nhdsWithin] with s h1 h2
    exact ⟨h1, lt_of_lt_of_le h2 hu2⟩
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hv1), self_mem_nhdsWithin] with t h1 h2
    exact ⟨h1, lt_of_lt_of_le h2 hv2⟩

/-- Convergence of `g` along `𝓝[>] x₀ ×ˢ 𝓝[>] y₀` to `gCell (rightCellIdx x₀) (rightCellIdx y₀)
x₀ y₀`. -/
theorem tendsto_nhdsGT_prod_nhdsGT {k l : ℕ} {x : UnitGrid k} {y : UnitGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} {c C : ℝ} {h : HeightFun} {g : ℝ × ℝ → ℝ}
    {gCell : Fin k → Fin l → ℝ → ℝ → ℝ}
    (hg : IsCellContinuousDensity x y I c C h g gCell)
    {x₀ y₀ : ℝ} (hx : x₀ ∈ Set.Ioo (0 : ℝ) 1) (hy : y₀ ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto g (𝓝[>] x₀ ×ˢ 𝓝[>] y₀)
      (𝓝 (gCell (x.rightCellIdx x₀ hx.1.le hx.2) (y.rightCellIdx y₀ hy.1.le hy.2) x₀ y₀)) := by
  obtain ⟨hu1, hu2⟩ := x.mem_rightCellIdx hx.1.le hx.2
  obtain ⟨hv1, hv2⟩ := y.mem_rightCellIdx hy.1.le hy.2
  refine hg.tendsto_quadrant_aux (x.rightCellIdx x₀ hx.1.le hx.2) (y.rightCellIdx y₀ hy.1.le hy.2)
    (?_) (?_) nhdsWithin_le_nhds nhdsWithin_le_nhds ⟨⟨hu1, hu2.le⟩, ⟨hv1, hv2.le⟩⟩
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hu2)] with s h1 h2
    exact ⟨lt_of_le_of_lt hu1 h1, h2⟩
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hv2)] with t h1 h2
    exact ⟨lt_of_le_of_lt hv1 h1, h2⟩

/-- Convergence of `g` along `𝓝[<] x₀ ×ˢ 𝓝[>] y₀` to `gCell (leftCellIdx x₀) (rightCellIdx y₀)
x₀ y₀`. -/
theorem tendsto_nhdsLT_prod_nhdsGT {k l : ℕ} {x : UnitGrid k} {y : UnitGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} {c C : ℝ} {h : HeightFun} {g : ℝ × ℝ → ℝ}
    {gCell : Fin k → Fin l → ℝ → ℝ → ℝ}
    (hg : IsCellContinuousDensity x y I c C h g gCell)
    {x₀ y₀ : ℝ} (hx : x₀ ∈ Set.Ioo (0 : ℝ) 1) (hy : y₀ ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto g (𝓝[<] x₀ ×ˢ 𝓝[>] y₀)
      (𝓝 (gCell (x.leftCellIdx x₀ hx.1 hx.2.le) (y.rightCellIdx y₀ hy.1.le hy.2) x₀ y₀)) := by
  obtain ⟨hu1, hu2⟩ := x.mem_leftCellIdx hx.1 hx.2.le
  obtain ⟨hv1, hv2⟩ := y.mem_rightCellIdx hy.1.le hy.2
  refine hg.tendsto_quadrant_aux (x.leftCellIdx x₀ hx.1 hx.2.le) (y.rightCellIdx y₀ hy.1.le hy.2)
    (?_) (?_) nhdsWithin_le_nhds nhdsWithin_le_nhds ⟨⟨hu1.le, hu2⟩, ⟨hv1, hv2.le⟩⟩
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hu1), self_mem_nhdsWithin] with s h1 h2
    exact ⟨h1, lt_of_lt_of_le h2 hu2⟩
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hv2)] with t h1 h2
    exact ⟨lt_of_le_of_lt hv1 h1, h2⟩

/-- Convergence of `g` along `𝓝[>] x₀ ×ˢ 𝓝[<] y₀` to `gCell (rightCellIdx x₀) (leftCellIdx y₀)
x₀ y₀`. -/
theorem tendsto_nhdsGT_prod_nhdsLT {k l : ℕ} {x : UnitGrid k} {y : UnitGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} {c C : ℝ} {h : HeightFun} {g : ℝ × ℝ → ℝ}
    {gCell : Fin k → Fin l → ℝ → ℝ → ℝ}
    (hg : IsCellContinuousDensity x y I c C h g gCell)
    {x₀ y₀ : ℝ} (hx : x₀ ∈ Set.Ioo (0 : ℝ) 1) (hy : y₀ ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto g (𝓝[>] x₀ ×ˢ 𝓝[<] y₀)
      (𝓝 (gCell (x.rightCellIdx x₀ hx.1.le hx.2) (y.leftCellIdx y₀ hy.1 hy.2.le) x₀ y₀)) := by
  obtain ⟨hu1, hu2⟩ := x.mem_rightCellIdx hx.1.le hx.2
  obtain ⟨hv1, hv2⟩ := y.mem_leftCellIdx hy.1 hy.2.le
  refine hg.tendsto_quadrant_aux (x.rightCellIdx x₀ hx.1.le hx.2) (y.leftCellIdx y₀ hy.1 hy.2.le)
    (?_) (?_) nhdsWithin_le_nhds nhdsWithin_le_nhds ⟨⟨hu1, hu2.le⟩, ⟨hv1.le, hv2⟩⟩
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hu2)] with s h1 h2
    exact ⟨lt_of_le_of_lt hu1 h1, h2⟩
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hv1), self_mem_nhdsWithin] with t h1 h2
    exact ⟨h1, lt_of_lt_of_le h2 hv2⟩

theorem quadLimLL_eq {k l : ℕ} {x : UnitGrid k} {y : UnitGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} {c C : ℝ} {h : HeightFun} {g : ℝ × ℝ → ℝ}
    {gCell : Fin k → Fin l → ℝ → ℝ → ℝ}
    (hg : IsCellContinuousDensity x y I c C h g gCell)
    {x₀ y₀ : ℝ} (hx : x₀ ∈ Set.Ioo (0 : ℝ) 1) (hy : y₀ ∈ Set.Ioo (0 : ℝ) 1) :
    quadLimLL g x₀ y₀ =
      gCell (x.leftCellIdx x₀ hx.1 hx.2.le) (y.leftCellIdx y₀ hy.1 hy.2.le) x₀ y₀ := by
  have : (𝓝[<] x₀).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hx.1⟩
  have : (𝓝[<] y₀).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hy.1⟩
  exact (hg.tendsto_nhdsLT_prod_nhdsLT hx hy).limUnder_eq

theorem quadLimRR_eq {k l : ℕ} {x : UnitGrid k} {y : UnitGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} {c C : ℝ} {h : HeightFun} {g : ℝ × ℝ → ℝ}
    {gCell : Fin k → Fin l → ℝ → ℝ → ℝ}
    (hg : IsCellContinuousDensity x y I c C h g gCell)
    {x₀ y₀ : ℝ} (hx : x₀ ∈ Set.Ioo (0 : ℝ) 1) (hy : y₀ ∈ Set.Ioo (0 : ℝ) 1) :
    quadLimRR g x₀ y₀ =
      gCell (x.rightCellIdx x₀ hx.1.le hx.2) (y.rightCellIdx y₀ hy.1.le hy.2) x₀ y₀ := by
  have : (𝓝[>] x₀).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, hx.2⟩
  have : (𝓝[>] y₀).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, hy.2⟩
  exact (hg.tendsto_nhdsGT_prod_nhdsGT hx hy).limUnder_eq

theorem quadLimLR_eq {k l : ℕ} {x : UnitGrid k} {y : UnitGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} {c C : ℝ} {h : HeightFun} {g : ℝ × ℝ → ℝ}
    {gCell : Fin k → Fin l → ℝ → ℝ → ℝ}
    (hg : IsCellContinuousDensity x y I c C h g gCell)
    {x₀ y₀ : ℝ} (hx : x₀ ∈ Set.Ioo (0 : ℝ) 1) (hy : y₀ ∈ Set.Ioo (0 : ℝ) 1) :
    quadLimLR g x₀ y₀ =
      gCell (x.leftCellIdx x₀ hx.1 hx.2.le) (y.rightCellIdx y₀ hy.1.le hy.2) x₀ y₀ := by
  have : (𝓝[<] x₀).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hx.1⟩
  have : (𝓝[>] y₀).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, hy.2⟩
  exact (hg.tendsto_nhdsLT_prod_nhdsGT hx hy).limUnder_eq

theorem quadLimRL_eq {k l : ℕ} {x : UnitGrid k} {y : UnitGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} {c C : ℝ} {h : HeightFun} {g : ℝ × ℝ → ℝ}
    {gCell : Fin k → Fin l → ℝ → ℝ → ℝ}
    (hg : IsCellContinuousDensity x y I c C h g gCell)
    {x₀ y₀ : ℝ} (hx : x₀ ∈ Set.Ioo (0 : ℝ) 1) (hy : y₀ ∈ Set.Ioo (0 : ℝ) 1) :
    quadLimRL g x₀ y₀ =
      gCell (x.rightCellIdx x₀ hx.1.le hx.2) (y.leftCellIdx y₀ hy.1 hy.2.le) x₀ y₀ := by
  have : (𝓝[>] x₀).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, hx.2⟩
  have : (𝓝[<] y₀).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hy.1⟩
  exact (hg.tendsto_nhdsGT_prod_nhdsLT hx hy).limUnder_eq

end IsCellContinuousDensity

/-- Literal four-point Euler–Lagrange condition over all `0 < x₁ ≤ x₂ < 1` and `0 < y₁ ≤ y₂ < 1`,
representing a verbatim formalization of the source definition. -/
def IsLiteralSmoothELSolution {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) (r c C : ℝ) (h : HeightFun) : Prop :=
  h ∈ restrictedHeightSet x y I ∧ ∃ g gCell,
    IsCellContinuousDensity x y I c C h g gCell ∧
    ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, 0 < x₁ → x₁ ≤ x₂ → x₂ < 1 → 0 < y₁ → y₁ ≤ y₂ → y₂ < 1 →
      Real.log ((quadLimLL g x₁ y₁ * quadLimRR g x₂ y₂) /
        (quadLimLR g x₁ y₂ * quadLimRL g x₂ y₁)) -
          2 * r * ∫ t in y₁..y₂, ∫ s in x₁..x₂, g (s, t) = 0

/-- Repaired smooth solution to the Euler–Lagrange equations of class `[c, C]`: the logarithmic
four-point relation holds for every rectangle `0 < x₁ ≤ x₂ < 1`, `0 < y₁ ≤ y₂ < 1` whose four
quadrant limits are strictly positive. -/
def IsSmoothELSolution {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) (r c C : ℝ) (h : HeightFun) : Prop :=
  h ∈ restrictedHeightSet x y I ∧ ∃ g gCell,
    IsCellContinuousDensity x y I c C h g gCell ∧
    ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, 0 < x₁ → x₁ ≤ x₂ → x₂ < 1 → 0 < y₁ → y₁ ≤ y₂ → y₂ < 1 →
      0 < quadLimLL g x₁ y₁ → 0 < quadLimRR g x₂ y₂ →
      0 < quadLimLR g x₁ y₂ → 0 < quadLimRL g x₂ y₁ →
      Real.log ((quadLimLL g x₁ y₁ * quadLimRR g x₂ y₂) /
        (quadLimLR g x₁ y₂ * quadLimRL g x₂ y₁)) -
          2 * r * ∫ t in y₁..y₂, ∫ s in x₁..x₂, g (s, t) = 0

/-- Any literal smooth EL solution is also a repaired smooth EL solution. -/
theorem IsLiteralSmoothELSolution.isSmoothELSolution {k l : ℕ} {x : UnitGrid k} {y : UnitGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} {r c C : ℝ} {h : HeightFun}
    (hs : IsLiteralSmoothELSolution x y I r c C h) :
    IsSmoothELSolution x y I r c C h := by
  rcases hs with ⟨hh, g, gCell, hg, hel⟩
  exact ⟨hh, g, gCell, hg, fun _ _ _ _ hx1 hx12 hx2 hy1 hy12 hy2 _ _ _ _ ↦
    hel hx1 hx12 hx2 hy1 hy12 hy2⟩

/-- Additive potential structure on `g : ℝ × ℝ → ℝ` over `openCellDomain x y I`: there exist
integrable one-dimensional potentials `f₁, f₂ : ℝ → ℝ` and a bounded measurable correction
`q : ℝ × ℝ → ℝ` such that `log (g (s, t)) = f₁ s + f₂ t + q (s, t)` on `openCellDomain x y I` and
`exp(q)` solves the Euler–Lagrange linear compatibility. -/
def HasAdditiveELPotential {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) (r : ℝ) (g : ℝ × ℝ → ℝ) : Prop :=
  ∃ (f₁ f₂ : ℝ → ℝ),
    (∀ s t, (s, t) ∈ openCellDomain x y I →
      Real.log (g (s, t)) = f₁ s + f₂ t + 2 * r * (s * t -
        ∫ b in (0 : ℝ)..t, ∫ a in (0 : ℝ)..s, 1 - g (a, b))) ∧
    IntegrableOn f₁ (Set.Icc 0 1) ∧ IntegrableOn f₂ (Set.Icc 0 1)

/-- Definitional unfolding of `HasAdditiveELPotential`. -/
theorem hasAdditiveELPotential_def {k l : ℕ} {x : UnitGrid k} {y : UnitGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} {r : ℝ} {g : ℝ × ℝ → ℝ} :
    HasAdditiveELPotential x y I r g ↔
      ∃ (f₁ f₂ : ℝ → ℝ),
        (∀ s t, (s, t) ∈ openCellDomain x y I →
          Real.log (g (s, t)) = f₁ s + f₂ t + 2 * r * (s * t -
            ∫ b in (0 : ℝ)..t, ∫ a in (0 : ℝ)..s, 1 - g (a, b))) ∧
        IntegrableOn f₁ (Set.Icc 0 1) ∧ IntegrableOn f₂ (Set.Icc 0 1) := Iff.rfl

end Papers.arxiv_2408_14446
