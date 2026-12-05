module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "On the role of
   parametrization in models with a misspecified nuisance component", arXiv:2402.05708,
   https://arxiv.org/abs/2402.05708. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2402_05708.Defs
public import Papers.arxiv_2402_05708.MatchedPairsConsistency
public import Papers.arxiv_2402_05708.NormalMatchedPairs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Concrete Normal Matched-Pairs Witness (`arXiv:2402.05708`)

This module constructs a concrete, non-degenerate, standard-Lean-axiom joint non-vacuity witness
for the normal matched-pairs consistency theorems of `Papers.arxiv_2402_05708`.

## Main declarations

- `exNormalMP_and_propConsistencyPairs_witness`: normal matched-pairs witness instantiating both
  `exNormalMP_consistent` and `propConsistencyPairs_of_cond_antisym` under misspecified
  random-effects mixing (`ν_true = gaussianReal (3 / 2) 1`, `ν_assumed lam = Measure.dirac lam`).
-/

namespace Papers.arxiv_2402_05708

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal RealInnerProductSpace InnerProductSpace Matrix

public section

section SharedHelpers

private lemma strictConcaveOn_neg_quad_1d (s : Set ℝ) (hs : Convex ℝ s) {a : ℝ} (ha : 0 < a)
    (b c : ℝ) : StrictConcaveOn ℝ s (fun x : ℝ ↦ -a * (x - b) ^ 2 + c) := by
  refine ⟨hs, fun x _ y _ hxy u v hu hv huv ↦ ?_⟩
  have hu' : u = 1 - v := eq_sub_of_add_eq huv
  subst hu'
  have hid : (-a * (((1 - v) • x + v • y) - b) ^ 2 + c) -
      ((1 - v) • (-a * (x - b) ^ 2 + c) + v • (-a * (y - b) ^ 2 + c)) =
      a * (1 - v) * v * (x - y) ^ 2 := by
    simp only [smul_eq_mul]; ring
  have hdiff : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hpos : 0 < a * (1 - v) * v * (x - y) ^ 2 := by positivity
  linarith

private lemma strictConcaveOn_neg_quad_2d {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {s₁ : Set E₁} {s₂ : Set E₂} (hs₁ : Convex ℝ s₁) (hs₂ : Convex ℝ s₂)
    {f₁ : E₁ → ℝ} {f₂ : E₂ → ℝ} (hf₁ : StrictConcaveOn ℝ s₁ f₁)
    (hf₂ : StrictConcaveOn ℝ s₂ f₂) (c : ℝ) :
    StrictConcaveOn ℝ (s₁ ×ˢ s₂) (fun p : E₁ × E₂ ↦ f₁ p.1 + f₂ p.2 + c) := by
  refine ⟨hs₁.prod hs₂, fun p₁ hp₁ p₂ hp₂ hp a b ha hb hab ↦ ?_⟩
  have hle1 : a * f₁ p₁.1 + b * f₁ p₂.1 ≤ f₁ (a • p₁.1 + b • p₂.1) := by
    simpa [smul_eq_mul] using hf₁.concaveOn.2 hp₁.1 hp₂.1 ha.le hb.le hab
  have hle2 : a * f₂ p₁.2 + b * f₂ p₂.2 ≤ f₂ (a • p₁.2 + b • p₂.2) := by
    simpa [smul_eq_mul] using hf₂.concaveOn.2 hp₁.2 hp₂.2 ha.le hb.le hab
  have hC : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  have hlt : a * (f₁ p₁.1 + f₂ p₁.2) + b * (f₁ p₂.1 + f₂ p₂.2) <
      f₁ (a • p₁.1 + b • p₂.1) + f₂ (a • p₁.2 + b • p₂.2) := by
    by_cases h1 : p₁.1 = p₂.1
    · have h2 : p₁.2 ≠ p₂.2 := fun h ↦ hp (Prod.ext h1 h)
      have hlt2 := hf₂.2 hp₁.2 hp₂.2 h2 ha hb hab
      simp only [smul_eq_mul] at hlt2
      linarith
    · have hlt1 := hf₁.2 hp₁.1 hp₂.1 h1 ha hb hab
      simp only [smul_eq_mul] at hlt1
      linarith
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  linarith

end SharedHelpers

/-! ### 1. Normal matched pairs (`exNormalMP_consistent`, `propConsistencyPairs_of_cond_antisym`) -/

section NormalMPWitness

private lemma normalMP_pairMeasure_moments (ν_true : Measure ℝ) [IsProbabilityMeasure ν_true]
    (hν_mem : MemLp id 2 ν_true) (ψStar : ℝ) :
    let μ_pair := marginalPairMeasure ν_true
      (fun ψ γ y' ↦ gaussianPDFReal (gLoc ψ • γ) 1 y')
      (fun ψ γ y' ↦ gaussianPDFReal ((gLoc ψ)⁻¹ • γ) 1 y') ψStar
    IsProbabilityMeasure μ_pair ∧
      Integrable (fun y : ℝ × ℝ ↦ y.1) μ_pair ∧
      Integrable (fun y : ℝ × ℝ ↦ y.2) μ_pair ∧
      Integrable (fun y : ℝ × ℝ ↦ y.1 ^ 2) μ_pair ∧
      Integrable (fun y : ℝ × ℝ ↦ y.2 ^ 2) μ_pair ∧
      Integrable (fun y : ℝ × ℝ ↦ y.1 * y.2) μ_pair ∧
      ∫ y : ℝ × ℝ, (y.1 - y.2) ∂μ_pair = 2 * ψStar ∧
      ∫ y : ℝ × ℝ, (y.1 + y.2) ∂μ_pair = 2 * ∫ γ : ℝ, γ ∂ν_true := by
  intro μ_pair
  have hμ_eq : μ_pair = (normalPairSampleMeasure ν_true).map
      (fun ω ↦ (normalY₁ ψStar ω, normalY₀ ψStar ω)) := by
    have hmap := (normalPairSampleMeasure_map_eq ν_true ψStar).symm
    have hf1 : (fun ψ γ y₁ ↦ gaussianPDFReal (γ + ψ) 1 y₁) =
        fun ψ γ y₁ ↦ gaussianPDFReal (gLoc ψ • γ) 1 y₁ := by
      ext ψ γ y₁; simp [add_comm]
    have hf0 : (fun ψ γ y₀ ↦ gaussianPDFReal (γ - ψ) 1 y₀) =
        fun ψ γ y₀ ↦ gaussianPDFReal ((gLoc ψ)⁻¹ • γ) 1 y₀ := by
      ext ψ γ y₀; simp [sub_eq_add_neg, add_comm]
    rw [hf1, hf0] at hmap
    exact hmap
  let μZ := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hΦ : Measurable (fun ω : ℝ × ℝ × ℝ ↦ (normalY₁ ψStar ω, normalY₀ ψStar ω)) := by
    simp only [normalY₁_apply, normalY₀_apply]; fun_prop
  have hprob : IsProbabilityMeasure μ_pair :=
    ⟨by rw [hμ_eq, Measure.map_apply hΦ MeasurableSet.univ]; simp⟩
  have hG : MemLp (fun ω : ℝ × ℝ × ℝ ↦ ω.1) 2 (normalPairSampleMeasure ν_true) := by
    rw [normalPairSampleMeasure_def]; exact hν_mem.comp_fst μZ
  have hE₁ : MemLp (fun ω : ℝ × ℝ × ℝ ↦ ω.2.1) 2 (normalPairSampleMeasure ν_true) := by
    rw [normalPairSampleMeasure_def]
    exact ((memLp_id_gaussianReal 2).comp_fst (gaussianReal 0 1)).comp_snd ν_true
  have hE₀ : MemLp (fun ω : ℝ × ℝ × ℝ ↦ ω.2.2) 2 (normalPairSampleMeasure ν_true) := by
    rw [normalPairSampleMeasure_def]
    exact ((memLp_id_gaussianReal 2).comp_snd (gaussianReal 0 1)).comp_snd ν_true
  have hY₁ : MemLp (normalY₁ ψStar) 2 (normalPairSampleMeasure ν_true) := by
    rw [normalY₁_def]
    exact (hG.add (memLp_const ψStar)).add hE₁
  have hY₀ : MemLp (normalY₀ ψStar) 2 (normalPairSampleMeasure ν_true) := by
    rw [normalY₀_def]
    exact (hG.sub (memLp_const ψStar)).add hE₀
  have hp1 : MemLp Prod.fst 2 μ_pair := by
    rw [hμ_eq, memLp_map_measure_iff measurable_fst.aestronglyMeasurable hΦ.aemeasurable]
    exact hY₁
  have hp2 : MemLp Prod.snd 2 μ_pair := by
    rw [hμ_eq, memLp_map_measure_iff measurable_snd.aestronglyMeasurable hΦ.aemeasurable]
    exact hY₀
  have hz1 : Integrable (fun ω : ℝ × ℝ × ℝ ↦ ω.2.1) (normalPairSampleMeasure ν_true) := by
    rw [normalPairSampleMeasure_def]
    exact (((memLp_id_gaussianReal 1).integrable le_rfl).comp_fst (gaussianReal 0 1)).comp_snd _
  have hz2 : Integrable (fun ω : ℝ × ℝ × ℝ ↦ ω.2.2) (normalPairSampleMeasure ν_true) := by
    rw [normalPairSampleMeasure_def]
    exact (((memLp_id_gaussianReal 1).integrable le_rfl).comp_snd (gaussianReal 0 1)).comp_snd _
  have hz1_val : ∫ ω : ℝ × ℝ × ℝ, ω.2.1 ∂(normalPairSampleMeasure ν_true) = 0 := by
    rw [normalPairSampleMeasure_def, integral_fun_snd (fun z : ℝ × ℝ ↦ z.1),
      integral_fun_fst (fun x : ℝ ↦ x), integral_id_gaussianReal]
    simp
  have hz2_val : ∫ ω : ℝ × ℝ × ℝ, ω.2.2 ∂(normalPairSampleMeasure ν_true) = 0 := by
    rw [normalPairSampleMeasure_def, integral_fun_snd (fun z : ℝ × ℝ ↦ z.2),
      integral_fun_snd (fun x : ℝ ↦ x), integral_id_gaussianReal]
    simp
  have hZ_diff : ∫ ω : ℝ × ℝ × ℝ, (ω.2.1 - ω.2.2) ∂(normalPairSampleMeasure ν_true) = 0 := by
    rw [integral_sub hz1 hz2, hz1_val, hz2_val, sub_zero]
  have hZ_add : ∫ ω : ℝ × ℝ × ℝ, (ω.2.1 + ω.2.2) ∂(normalPairSampleMeasure ν_true) = 0 := by
    rw [integral_add hz1 hz2, hz1_val, hz2_val, add_zero]
  refine ⟨hprob, hp1.integrable one_le_two, hp2.integrable one_le_two,
    hp1.integrable_sq, hp2.integrable_sq, hp1.integrable_mul hp2, ?_, ?_⟩
  · have hmeas : AEStronglyMeasurable (fun y : ℝ × ℝ ↦ y.1 - y.2) μ_pair :=
      (measurable_fst.sub measurable_snd).aestronglyMeasurable
    rw [hμ_eq, integral_map hΦ.aemeasurable (hμ_eq ▸ hmeas)]
    have hsub : (fun ω : ℝ × ℝ × ℝ ↦ normalY₁ ψStar ω - normalY₀ ψStar ω) =
        fun ω ↦ 2 * ψStar + (ω.2.1 - ω.2.2) := funext fun ω ↦ by
      simp [normalY₁_apply, normalY₀_apply]; ring
    rw [hsub, integral_add (f := fun _ : ℝ × ℝ × ℝ ↦ 2 * ψStar)
        (g := fun ω : ℝ × ℝ × ℝ ↦ ω.2.1 - ω.2.2) (integrable_const _) (hz1.sub hz2),
      integral_const, hZ_diff, add_zero]
    simp
  · have hmeas : AEStronglyMeasurable (fun y : ℝ × ℝ ↦ y.1 + y.2) μ_pair :=
      (measurable_fst.add measurable_snd).aestronglyMeasurable
    rw [hμ_eq, integral_map hΦ.aemeasurable (hμ_eq ▸ hmeas)]
    have hadd : (fun ω : ℝ × ℝ × ℝ ↦ normalY₁ ψStar ω + normalY₀ ψStar ω) =
        fun ω ↦ 2 * ω.1 + (ω.2.1 + ω.2.2) := funext fun ω ↦ by
      simp [normalY₁_apply, normalY₀_apply]; ring
    rw [hadd, integral_add (f := fun ω : ℝ × ℝ × ℝ ↦ 2 * ω.1)
        (g := fun ω : ℝ × ℝ × ℝ ↦ ω.2.1 + ω.2.2)
        ((hG.integrable one_le_two).const_mul 2) (hz1.add hz2),
      hZ_add, add_zero, integral_const_mul, normalPairSampleMeasure_def,
      integral_fun_fst (fun γ : ℝ ↦ γ)]
    simp

private noncomputable def normalWitnessPairMeasure (ν_true : Measure ℝ) (ψStar : ℝ) :
    Measure (ℝ × ℝ) :=
  marginalPairMeasure ν_true
    (fun ψ γ y' ↦ gaussianPDFReal (gLoc ψ • γ) 1 y')
    (fun ψ γ y' ↦ gaussianPDFReal ((gLoc ψ)⁻¹ • γ) 1 y') ψStar

private noncomputable def normalWitnessLogLik (ν_assumed : ℝ → Measure ℝ) :
    ℝ → ℝ → ℝ × ℝ → ℝ :=
  assumedMarginalLogLik gLoc ν_assumed
    (fun γ y₁ ↦ gaussianPDFReal γ 1 y₁) (fun γ y₀ ↦ gaussianPDFReal γ 1 y₀)

private lemma normalMP_expectedObj_eq (ν_true : Measure ℝ) [IsProbabilityMeasure ν_true]
    (hν_mem : MemLp id 2 ν_true) (ψStar : ℝ) :
    let ν_assumed : ℝ → Measure ℝ := Measure.dirac
    let μ_pair := normalWitnessPairMeasure ν_true ψStar
    let ℓ := normalWitnessLogLik ν_assumed
    ∃ C : ℝ, ∀ ψ lam : ℝ,
      (∫ y, ℓ ψ lam y ∂μ_pair) =
        -((ψ - ψStar) ^ 2 + (lam - ∫ γ : ℝ, γ ∂ν_true) ^ 2) + C := by
  intro ν_assumed μ_pair ℓ
  obtain ⟨hprob, hy1, hy2, hy1_sq, hy2_sq, hy12, hdiff_m, hadd_m⟩ :=
    normalMP_pairMeasure_moments ν_true hν_mem ψStar
  have : IsProbabilityMeasure μ_pair := hprob
  change Integrable (fun y : ℝ × ℝ ↦ y.1) μ_pair at hy1
  change Integrable (fun y : ℝ × ℝ ↦ y.2) μ_pair at hy2
  change Integrable (fun y : ℝ × ℝ ↦ y.1 ^ 2) μ_pair at hy1_sq
  change Integrable (fun y : ℝ × ℝ ↦ y.2 ^ 2) μ_pair at hy2_sq
  change Integrable (fun y : ℝ × ℝ ↦ y.1 * y.2) μ_pair at hy12
  change ∫ y : ℝ × ℝ, (y.1 - y.2) ∂μ_pair = 2 * ψStar at hdiff_m
  change ∫ y : ℝ × ℝ, (y.1 + y.2) ∂μ_pair = 2 * ∫ γ : ℝ, γ ∂ν_true at hadd_m
  set m := ∫ γ : ℝ, γ ∂ν_true
  let R : ℝ × ℝ → ℝ := fun y ↦ -Real.log (2 * Real.pi * 1) -
    ((y.1 - ψStar) ^ 2 + (y.2 + ψStar) ^ 2) / 2 + (-m ^ 2 + m * (y.1 + y.2))
  have hlog_eq : ∀ ψ lam : ℝ, ∀ y : ℝ × ℝ,
      ℓ ψ lam y = (-((ψ - ψStar) ^ 2 + (lam - m) ^ 2) +
        (2 * (ψ - ψStar) * ((y.1 - y.2) / 2 - ψStar) +
          2 * (lam - m) * ((y.1 + y.2) / 2 - m))) + R y := by
    intro ψ lam y
    dsimp only [ℓ, normalWitnessLogLik, R]
    rw [normalMarginalLogLik_eq (v := 1) one_ne_zero ν_assumed ψ lam y]
    simp only [ν_assumed, integral_dirac, NNReal.coe_one, mul_one, div_one, Real.log_exp]
    ring
  have hR_int : Integrable R μ_pair := by
    have h1 : Integrable (fun y : ℝ × ℝ ↦ (y.1 - ψStar) ^ 2) μ_pair := by
      have : (fun y : ℝ × ℝ ↦ (y.1 - ψStar) ^ 2) =
          fun y ↦ y.1 ^ 2 - 2 * ψStar * y.1 + ψStar ^ 2 := funext fun y ↦ by ring
      rw [this]
      exact (hy1_sq.sub (hy1.const_mul (2 * ψStar))).add (integrable_const _)
    have h2 : Integrable (fun y : ℝ × ℝ ↦ (y.2 + ψStar) ^ 2) μ_pair := by
      have : (fun y : ℝ × ℝ ↦ (y.2 + ψStar) ^ 2) =
          fun y ↦ y.2 ^ 2 + 2 * ψStar * y.2 + ψStar ^ 2 := funext fun y ↦ by ring
      rw [this]
      exact (hy2_sq.add (hy2.const_mul (2 * ψStar))).add (integrable_const _)
    have h3 : Integrable (fun y : ℝ × ℝ ↦ -m ^ 2 + m * (y.1 + y.2)) μ_pair :=
      (integrable_const _).add ((hy1.add hy2).const_mul m)
    exact ((integrable_const _).sub ((h1.add h2).div_const 2)).add h3
  have hD_int : Integrable (fun y : ℝ × ℝ ↦ (y.1 - y.2) / 2 - ψStar) μ_pair :=
    ((hy1.sub hy2).div_const 2).sub (integrable_const ψStar)
  have hS_int : Integrable (fun y : ℝ × ℝ ↦ (y.1 + y.2) / 2 - m) μ_pair :=
    ((hy1.add hy2).div_const 2).sub (integrable_const m)
  have hD_zero : ∫ y : ℝ × ℝ, ((y.1 - y.2) / 2 - ψStar) ∂μ_pair = 0 := by
    rw [integral_sub (f := fun y : ℝ × ℝ ↦ (y.1 - y.2) / 2) (g := fun _ ↦ ψStar)
      ((hy1.sub hy2).div_const 2) (integrable_const ψStar), integral_div,
      hdiff_m, integral_const]
    simp
  have hS_zero : ∫ y : ℝ × ℝ, ((y.1 + y.2) / 2 - m) ∂μ_pair = 0 := by
    rw [integral_sub (f := fun y : ℝ × ℝ ↦ (y.1 + y.2) / 2) (g := fun _ ↦ m)
      ((hy1.add hy2).div_const 2) (integrable_const m), integral_div,
      hadd_m, integral_const]
    simp
  refine ⟨∫ y, R y ∂μ_pair, fun ψ lam ↦ ?_⟩
  simp_rw [hlog_eq ψ lam]
  have hL_int : Integrable (fun y : ℝ × ℝ ↦
      2 * (ψ - ψStar) * ((y.1 - y.2) / 2 - ψStar) +
        2 * (lam - m) * ((y.1 + y.2) / 2 - m)) μ_pair :=
    (hD_int.const_mul (2 * (ψ - ψStar))).add (hS_int.const_mul (2 * (lam - m)))
  have hC_int : Integrable (fun _ : ℝ × ℝ ↦ -((ψ - ψStar) ^ 2 + (lam - m) ^ 2)) μ_pair :=
    integrable_const _
  rw [integral_add
      (f := fun y : ℝ × ℝ ↦ -((ψ - ψStar) ^ 2 + (lam - m) ^ 2) +
        (2 * (ψ - ψStar) * ((y.1 - y.2) / 2 - ψStar) +
          2 * (lam - m) * ((y.1 + y.2) / 2 - m))) (g := R)
      (hC_int.add hL_int) hR_int,
    integral_add (f := fun _ : ℝ × ℝ ↦ -((ψ - ψStar) ^ 2 + (lam - m) ^ 2))
      (g := fun y : ℝ × ℝ ↦ 2 * (ψ - ψStar) * ((y.1 - y.2) / 2 - ψStar) +
        2 * (lam - m) * ((y.1 + y.2) / 2 - m)) hC_int hL_int,
    integral_const,
    integral_add (f := fun y : ℝ × ℝ ↦ 2 * (ψ - ψStar) * ((y.1 - y.2) / 2 - ψStar))
      (g := fun y : ℝ × ℝ ↦ 2 * (lam - m) * ((y.1 + y.2) / 2 - m))
      (hD_int.const_mul _) (hS_int.const_mul _),
    integral_const_mul, integral_const_mul, hD_zero, hS_zero]
  simp

private lemma normalMP_strictConcaveOn (ν_true : Measure ℝ) [IsProbabilityMeasure ν_true]
    (hν_mem : MemLp id 2 ν_true) (ψStar : ℝ) :
    StrictConcaveOn ℝ (Set.univ ×ˢ Set.univ) (fun p : ℝ × ℝ ↦
      ∫ y, normalWitnessLogLik Measure.dirac p.1 p.2 y ∂normalWitnessPairMeasure ν_true ψStar) := by
  obtain ⟨C, hC⟩ := normalMP_expectedObj_eq ν_true hν_mem ψStar
  set m := ∫ γ : ℝ, γ ∂ν_true
  have hfn : (fun p : ℝ × ℝ ↦
      ∫ y, normalWitnessLogLik Measure.dirac p.1 p.2 y ∂normalWitnessPairMeasure ν_true ψStar) =
      fun p : ℝ × ℝ ↦ (-1 * (p.1 - ψStar) ^ 2 + 0) + (-1 * (p.2 - m) ^ 2 + 0) + C := by
    ext p; rw [hC p.1 p.2]; ring
  rw [hfn]
  exact strictConcaveOn_neg_quad_2d convex_univ convex_univ
    (strictConcaveOn_neg_quad_1d Set.univ convex_univ one_pos ψStar 0)
    (strictConcaveOn_neg_quad_1d Set.univ convex_univ one_pos m 0) C

private lemma normalMP_hasFDerivAt_psi (ν_true : Measure ℝ) [IsProbabilityMeasure ν_true]
    (hν_mem : MemLp id 2 ν_true) (ψStar ψ lam : ℝ) :
    HasFDerivAt (fun ψ' ↦
      ∫ y, normalWitnessLogLik Measure.dirac ψ' lam y ∂normalWitnessPairMeasure ν_true ψStar)
      (expectedScorePsi (normalWitnessPairMeasure ν_true ψStar)
        (normalWitnessLogLik Measure.dirac) ψ lam) ψ := by
  obtain ⟨C, hC⟩ := normalMP_expectedObj_eq ν_true hν_mem ψStar
  set m := ∫ γ : ℝ, γ ∂ν_true
  have hfn : (fun ψ' : ℝ ↦
      ∫ y, normalWitnessLogLik Measure.dirac ψ' lam y ∂normalWitnessPairMeasure ν_true ψStar) =
      fun ψ' ↦ -(ψ' - ψStar) ^ 2 + (-(lam - m) ^ 2 + C) := by
    ext ψ'; rw [hC ψ' lam]; ring
  have hd : HasDerivAt (fun ψ' : ℝ ↦ -(ψ' - ψStar) ^ 2 + (-(lam - m) ^ 2 + C))
      (2 * (ψStar - ψ)) ψ := by
    have h1 : HasDerivAt (fun ψ' : ℝ ↦ (ψ' - ψStar) ^ 2) (2 * (ψ - ψStar)) ψ := by
      simpa using ((hasDerivAt_id ψ).sub_const ψStar).fun_pow 2
    exact (h1.neg.add_const _).congr_deriv (by ring)
  rw [hfn]
  have hf1 : (fun ψ' γ y₁ ↦ gaussianPDFReal (gLoc ψ' • γ) 1 y₁) =
      fun ψ' γ y₁ ↦ gaussianPDFReal (γ + ψ') 1 y₁ := by
    ext ψ' γ y₁; simp [add_comm]
  have hf0 : (fun ψ' γ y₀ ↦ gaussianPDFReal ((gLoc ψ')⁻¹ • γ) 1 y₀) =
      fun ψ' γ y₀ ↦ gaussianPDFReal (γ - ψ') 1 y₀ := by
    ext ψ' γ y₀; simp [sub_eq_add_neg, add_comm]
  have hsc : expectedScorePsi (normalWitnessPairMeasure ν_true ψStar)
      (normalWitnessLogLik Measure.dirac) ψ lam =
      (2 * (ψStar - ψ)) • (1 : ℝ →L[ℝ] ℝ) := by
    dsimp only [normalWitnessPairMeasure, normalWitnessLogLik]; rw [hf1, hf0]
    simpa using normalExpectedScorePsi_eq (v := 1) one_ne_zero ν_true Measure.dirac ψ ψStar lam
  rw [hsc]
  exact hd.hasFDerivAt.congr_fderiv (by ext; simp [smul_eq_mul, mul_comm])

private lemma normalMP_expectedScoreLambda_eq (ν_true : Measure ℝ) [IsProbabilityMeasure ν_true]
    (hν_mem : MemLp id 2 ν_true) (ψStar ψ lam : ℝ) :
    expectedScoreLambda (normalWitnessPairMeasure ν_true ψStar)
      (normalWitnessLogLik Measure.dirac) ψ lam =
      (2 * ((∫ γ : ℝ, γ ∂ν_true) - lam)) • (1 : ℝ →L[ℝ] ℝ) := by
  let ν_assumed : ℝ → Measure ℝ := Measure.dirac
  let μ_pair := normalWitnessPairMeasure ν_true ψStar
  let ℓ := normalWitnessLogLik ν_assumed
  change expectedScoreLambda μ_pair ℓ ψ lam =
    (2 * ((∫ γ : ℝ, γ ∂ν_true) - lam)) • (1 : ℝ →L[ℝ] ℝ)
  obtain ⟨hprob, hy1, hy2, _, _, _, _, hadd_m⟩ :=
    normalMP_pairMeasure_moments ν_true hν_mem ψStar
  have : IsProbabilityMeasure μ_pair := hprob
  change Integrable (fun y : ℝ × ℝ ↦ y.1) μ_pair at hy1
  change Integrable (fun y : ℝ × ℝ ↦ y.2) μ_pair at hy2
  change ∫ y : ℝ × ℝ, (y.1 + y.2) ∂μ_pair = 2 * ∫ γ : ℝ, γ ∂ν_true at hadd_m
  have hpt : ∀ y : ℝ × ℝ, fderiv ℝ (fun lam' ↦ ℓ ψ lam' y) lam =
      (y.1 + y.2 - 2 * lam) • (1 : ℝ →L[ℝ] ℝ) := by
    intro y
    have hfn : (fun lam' : ℝ ↦ ℓ ψ lam' y) = fun lam' ↦
        -Real.log (2 * Real.pi * 1) - ((y.1 - ψ) ^ 2 + (y.2 + ψ) ^ 2) / 2 +
          (-lam' ^ 2 + lam' * (y.1 + y.2)) := by
      ext lam'
      change assumedMarginalLogLik gLoc ν_assumed
        (fun γ y₁ ↦ gaussianPDFReal γ 1 y₁) (fun γ y₀ ↦ gaussianPDFReal γ 1 y₀) ψ lam' y = _
      rw [normalMarginalLogLik_eq (v := 1) one_ne_zero ν_assumed ψ lam' y]
      simp [ν_assumed, integral_dirac]
    have hd : HasDerivAt (fun lam' : ℝ ↦ -Real.log (2 * Real.pi * 1) -
        ((y.1 - ψ) ^ 2 + (y.2 + ψ) ^ 2) / 2 + (-lam' ^ 2 + lam' * (y.1 + y.2)))
        (y.1 + y.2 - 2 * lam) lam := by
      have hsq : HasDerivAt (fun lam' : ℝ ↦ lam' ^ 2) (2 * lam) lam := by
        simpa using (hasDerivAt_id lam).fun_pow 2
      have hmul : HasDerivAt (fun lam' : ℝ ↦ lam' * (y.1 + y.2)) (y.1 + y.2) lam := by
        simpa using (hasDerivAt_id lam).mul_const (y.1 + y.2)
      exact ((hsq.neg.add hmul).const_add _).congr_deriv (by ring)
    rw [hfn, hd.hasFDerivAt.fderiv]
    ext; simp [smul_eq_mul, mul_comm]
  rw [expectedScoreLambda_def]
  simp_rw [hpt]
  rw [integral_smul_const, integral_sub (f := fun x : ℝ × ℝ ↦ x.1 + x.2) (g := fun _ ↦ 2 * lam)
      (hy1.add hy2) (integrable_const (2 * lam)),
    hadd_m, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  congr 1; ring

private lemma normalMP_hasDerivAt_margLik (ν_assumed : ℝ → Measure ℝ)
    [∀ lam, IsProbabilityMeasure (ν_assumed lam)]
    (ψ lam u₁ u₀ : ℝ) :
    HasDerivAt
      (fun ψ' ↦ assumedMarginalLik gLoc ν_assumed
        (fun γ y₁ ↦ gaussianPDFReal γ 1 y₁) (fun γ y₀ ↦ gaussianPDFReal γ 1 y₀)
        ψ' lam (gLoc ψ • u₁) ((gLoc ψ)⁻¹ • u₀))
      (∫ γ, deriv (fun ψ' ↦
        gaussianPDFReal (gLoc ψ' • γ) 1 (gLoc ψ • u₁) *
          gaussianPDFReal ((gLoc ψ')⁻¹ • γ) 1 ((gLoc ψ)⁻¹ • u₀)) ψ ∂(ν_assumed lam)) ψ := by
  let F : ℝ → ℝ → ℝ := fun ψ' γ ↦
    gaussianPDFReal (gLoc ψ' • γ) 1 (gLoc ψ • u₁) *
      gaussianPDFReal ((gLoc ψ')⁻¹ • γ) 1 ((gLoc ψ)⁻¹ • u₀)
  let dF : ℝ → ℝ → ℝ := fun ψ' γ ↦
    ((u₁ - u₀ - 2 * (ψ' - ψ)) *
      ((2 * Real.pi)⁻¹ * Real.exp (-((u₁ - (ψ' - ψ) - γ) ^ 2 + (u₀ + (ψ' - ψ) - γ) ^ 2) / 2)))
  have hF_eq : ∀ ψ' γ, F ψ' γ =
      (2 * Real.pi)⁻¹ *
        Real.exp (-((u₁ - (ψ' - ψ) - γ) ^ 2 + (u₀ + (ψ' - ψ) - γ) ^ 2) / 2) := by
    intro ψ' γ
    dsimp [F]
    have h1 := normalJointDensity_standardized_unit ψ' γ (gLoc ψ • u₁) ((gLoc ψ)⁻¹ • u₀)
    simp only [gLoc_smul, gLoc_inv_smul] at h1 ⊢
    rw [show ψ' + γ = γ + ψ' by ring, show -ψ' + γ = γ - ψ' by ring, h1]
    congr 2; ring
  have hF_deriv : ∀ ψ' γ, HasDerivAt (fun z ↦ F z γ) (dF ψ' γ) ψ' := by
    intro ψ' γ
    simp_rw [fun z ↦ hF_eq z γ]
    have ha : HasDerivAt (fun z : ℝ ↦ (u₁ - (z - ψ) - γ) ^ 2)
        (-2 * (u₁ - (ψ' - ψ) - γ)) ψ' := by
      have hlin : HasDerivAt (fun z : ℝ ↦ u₁ - (z - ψ) - γ) (-1) ψ' := by
        simpa using (((hasDerivAt_id ψ').sub_const ψ).const_sub u₁).sub_const γ
      simpa [mul_comm, mul_assoc] using hlin.fun_pow 2
    have hb : HasDerivAt (fun z : ℝ ↦ (u₀ + (z - ψ) - γ) ^ 2)
        (2 * (u₀ + (ψ' - ψ) - γ)) ψ' := by
      have hlin : HasDerivAt (fun z : ℝ ↦ u₀ + (z - ψ) - γ) 1 ψ' := by
        simpa using (((hasDerivAt_id ψ').sub_const ψ).const_add u₀).sub_const γ
      simpa [mul_comm, mul_assoc] using hlin.fun_pow 2
    have hexp : HasDerivAt
        (fun z : ℝ ↦ -((u₁ - (z - ψ) - γ) ^ 2 + (u₀ + (z - ψ) - γ) ^ 2) / 2)
        (u₁ - u₀ - 2 * (ψ' - ψ)) ψ' := by
      exact ((ha.add hb).neg.div_const 2).congr_deriv (by ring)
    exact (hexp.exp.const_mul (2 * Real.pi)⁻¹).congr_deriv (by dsimp [dF]; ring)
  let B : ℝ := (|u₁| + |u₀| + 2) * (2 * Real.pi)⁻¹
  have hpi2 : 0 < 2 * Real.pi := Real.two_pi_pos
  have hbound : ∀ᵐ γ ∂(ν_assumed lam), ∀ ψ' ∈ Metric.ball ψ 1, ‖dF ψ' γ‖ ≤ B := by
    refine Filter.Eventually.of_forall fun γ ψ' hψ' ↦ ?_
    have hdist : |ψ' - ψ| ≤ 1 := (Real.dist_eq ψ' ψ ▸ Metric.mem_ball.mp hψ').le
    have hle0 : -((u₁ - (ψ' - ψ) - γ) ^ 2 + (u₀ + (ψ' - ψ) - γ) ^ 2) / 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (add_nonneg (sq_nonneg _) (sq_nonneg _))) (by norm_num)
    have hexp : Real.exp (-((u₁ - (ψ' - ψ) - γ) ^ 2 + (u₀ + (ψ' - ψ) - γ) ^ 2) / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr hle0
    have hlin : |u₁ - u₀ - 2 * (ψ' - ψ)| ≤ |u₁| + |u₀| + 2 := by
      calc |u₁ - u₀ - 2 * (ψ' - ψ)|
          ≤ |u₁ - u₀| + |2 * (ψ' - ψ)| := abs_sub _ _
        _ ≤ (|u₁| + |u₀|) + 2 * |ψ' - ψ| := by
            gcongr
            · exact abs_sub u₁ u₀
            · rw [abs_mul, abs_two]
        _ ≤ |u₁| + |u₀| + 2 := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hpi2),
      abs_of_pos (Real.exp_pos _)]
    calc |u₁ - u₀ - 2 * (ψ' - ψ)| *
          ((2 * Real.pi)⁻¹ *
            Real.exp (-((u₁ - (ψ' - ψ) - γ) ^ 2 + (u₀ + (ψ' - ψ) - γ) ^ 2) / 2))
        ≤ (|u₁| + |u₀| + 2) * ((2 * Real.pi)⁻¹ * 1) := by gcongr
      _ = B := by simp [B]
  have hmeas : ∀ ψ' : ℝ, AEStronglyMeasurable (F ψ') (ν_assumed lam) := fun ψ' ↦ by
    have : F ψ' = fun γ ↦ (2 * Real.pi)⁻¹ *
        Real.exp (-((u₁ - (ψ' - ψ) - γ) ^ 2 + (u₀ + (ψ' - ψ) - γ) ^ 2) / 2) :=
      funext (hF_eq ψ')
    rw [this]; fun_prop
  have hint0 : Integrable (F ψ) (ν_assumed lam) := by
    refine (integrable_const (2 * Real.pi)⁻¹).mono' (hmeas ψ)
      (Filter.Eventually.of_forall fun γ ↦ ?_)
    rw [hF_eq, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hpi2),
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hpi2.le)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (add_nonneg (sq_nonneg _) (sq_nonneg _))) (by norm_num)))
  have hmeas' : AEStronglyMeasurable (dF ψ) (ν_assumed lam) := by
    dsimp [dF]; fun_prop
  obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds ψ one_pos) (Filter.Eventually.of_forall hmeas) hint0 hmeas'
    hbound (integrable_const B) (Filter.Eventually.of_forall fun γ ψ' _ ↦ hF_deriv ψ' γ)
  have heq_fn : (fun ψ' ↦ assumedMarginalLik gLoc ν_assumed
      (fun γ y₁ ↦ gaussianPDFReal γ 1 y₁) (fun γ y₀ ↦ gaussianPDFReal γ 1 y₀)
      ψ' lam (gLoc ψ • u₁) ((gLoc ψ)⁻¹ • u₀)) = fun ψ' ↦ ∫ γ, F ψ' γ ∂(ν_assumed lam) := by
    ext ψ'; rw [assumedMarginalLik_def]
  have heq_int : (∫ γ, deriv (fun ψ' ↦
      gaussianPDFReal (gLoc ψ' • γ) 1 (gLoc ψ • u₁) *
        gaussianPDFReal ((gLoc ψ')⁻¹ • γ) 1 ((gLoc ψ)⁻¹ • u₀)) ψ ∂(ν_assumed lam)) =
      ∫ γ, dF ψ γ ∂(ν_assumed lam) :=
    integral_congr_ae (Filter.Eventually.of_forall fun γ ↦ (hF_deriv ψ γ).deriv)
  rw [heq_fn, heq_int]
  exact hderiv

/-- Concrete misspecified normal matched-pairs witness instantiating both `exNormalMP_consistent`
and `propConsistencyPairs_of_cond_antisym` under true mixing `ν_true = gaussianReal (3 / 2) 1`
and misspecified assumed family `ν_assumed lam = Measure.dirac lam`, with `ψStar = 2`,
`lam₀ = 3 / 2`, and variance `v = 1`. -/
theorem exNormalMP_and_propConsistencyPairs_witness :
    let ν_true : Measure ℝ := gaussianReal (3 / 2) 1
    let ν_assumed : ℝ → Measure ℝ := Measure.dirac
    let ψStar : ℝ := 2
    let lam₀ : ℝ := 3 / 2
    let μ_pair := marginalPairMeasure ν_true
      (fun ψ γ y' ↦ gaussianPDFReal (gLoc ψ • γ) 1 y')
      (fun ψ γ y' ↦ gaussianPDFReal ((gLoc ψ)⁻¹ • γ) 1 y') ψStar
    let ℓ := assumedMarginalLogLik gLoc ν_assumed
      (fun γ y₁ ↦ gaussianPDFReal γ 1 y₁) (fun γ y₀ ↦ gaussianPDFReal γ 1 y₀)
    IsProbabilityMeasure ν_true ∧
      (∀ lam : ℝ, IsProbabilityMeasure (ν_assumed lam)) ∧
      (∀ lam : ℝ, ν_assumed lam ≠ ν_true) ∧
      StrictConcaveOn ℝ (Set.univ ×ˢ Set.univ)
        (fun p : ℝ × ℝ ↦ ∫ y, ℓ p.1 p.2 y ∂μ_pair) ∧
      IsScoreLimit μ_pair ℓ Set.univ Set.univ ψStar lam₀ ∧
      IsLocalMOrthogonalPsi μ_pair ℓ ψStar Set.univ ∧
      (∀ lam : ℝ, expectedScorePsi μ_pair ℓ ψStar lam = 0) ∧
      (∀ ψ₀ : ℝ, IsScoreLimit μ_pair ℓ Set.univ Set.univ ψ₀ lam₀ → ψ₀ = ψStar) := by
  intro ν_true ν_assumed ψStar lam₀ μ_pair ℓ
  have hprob_true : IsProbabilityMeasure ν_true := inferInstance
  have hprob_assumed : ∀ lam : ℝ, IsProbabilityMeasure (ν_assumed lam) := fun _ ↦ inferInstance
  have hne : ∀ lam : ℝ, ν_assumed lam ≠ ν_true := fun lam heq ↦ by
    have h0 : ν_true {lam} = 0 :=
      (nullSingletonClass_gaussianReal one_ne_zero).measure_singleton lam
    have h1 : ν_assumed lam {lam} = 1 := Measure.dirac_apply_of_mem (Set.mem_singleton lam)
    rw [heq, h0] at h1
    exact zero_ne_one h1
  have hν_mem : MemLp id 2 ν_true := memLp_id_gaussianReal 2
  have hstrict : StrictConcaveOn ℝ (Set.univ ×ˢ Set.univ)
      (fun p : ℝ × ℝ ↦ ∫ y, ℓ p.1 p.2 y ∂μ_pair) :=
    normalMP_strictConcaveOn ν_true hν_mem ψStar
  have hfd : ∀ ψ : ℝ, HasFDerivAt (fun ψ' ↦ ∫ y, ℓ ψ' lam₀ y ∂μ_pair)
      (expectedScorePsi μ_pair ℓ ψ lam₀) ψ :=
    fun ψ ↦ normalMP_hasFDerivAt_psi ν_true hν_mem ψStar ψ lam₀
  have hmean_true : ∫ γ : ℝ, γ ∂ν_true = lam₀ := by
    change ∫ γ : ℝ, id γ ∂gaussianReal (3 / 2) 1 = 3 / 2
    exact integral_id_gaussianReal
  have hlim_star : IsScoreLimit μ_pair ℓ Set.univ Set.univ ψStar lam₀ := by
    rw [isScoreLimit_iff]
    refine ⟨Set.mem_univ _, Set.mem_univ _, ?_, ?_⟩
    · have hf1 : (fun ψ' γ y₁ ↦ gaussianPDFReal (gLoc ψ' • γ) 1 y₁) =
          fun ψ' γ y₁ ↦ gaussianPDFReal (γ + ψ') 1 y₁ := by
        ext ψ' γ y₁; simp [add_comm]
      have hf0 : (fun ψ' γ y₀ ↦ gaussianPDFReal ((gLoc ψ')⁻¹ • γ) 1 y₀) =
          fun ψ' γ y₀ ↦ gaussianPDFReal (γ - ψ') 1 y₀ := by
        ext ψ' γ y₀; simp [sub_eq_add_neg, add_comm]
      dsimp only [μ_pair, ℓ]; rw [hf1, hf0]
      rw [normalExpectedScorePsi_eq (v := 1) one_ne_zero ν_true ν_assumed ψStar ψStar lam₀]
      simp
    · change expectedScoreLambda (normalWitnessPairMeasure ν_true ψStar)
          (normalWitnessLogLik Measure.dirac) ψStar lam₀ = 0
      rw [normalMP_expectedScoreLambda_eq ν_true hν_mem ψStar ψStar lam₀, hmean_true]
      simp
  have hcons : ∀ ψ₀ : ℝ, IsScoreLimit μ_pair ℓ Set.univ Set.univ ψ₀ lam₀ →
      IsLocalMOrthogonalPsi μ_pair ℓ ψStar Set.univ ∧
        (∀ lam ∈ (Set.univ : Set ℝ), expectedScorePsi μ_pair ℓ ψStar lam = 0) ∧
        ψ₀ = ψStar := fun ψ₀ hlim₀ ↦
    exNormalMP_consistent (v := 1) one_ne_zero ν_true ν_assumed isOpen_univ hstrict hlim₀
      (Set.mem_univ _) (hfd ψ₀) (hfd ψStar)
  have hcond_diff : ∀ ψ γ u₁ u₀ : ℝ, DifferentiableAt ℝ
      (fun ψ' ↦ gaussianPDFReal (gLoc ψ' • γ) 1 (gLoc ψ • u₁) *
        gaussianPDFReal ((gLoc ψ')⁻¹ • γ) 1 ((gLoc ψ)⁻¹ • u₀)) ψ := by
    intro ψ γ u₁ u₀
    have h1 : DifferentiableAt ℝ (fun ψ' ↦ gaussianPDFReal (gLoc ψ' • γ) 1 (gLoc ψ • u₁)) ψ := by
      simp only [gaussianPDFReal_def, gLoc_smul, NNReal.coe_one, mul_one]
      have hsq : DifferentiableAt ℝ (fun ψ' : ℝ ↦ -(ψ + u₁ - (ψ' + γ)) ^ 2 / 2) ψ :=
        (((differentiableAt_const (ψ + u₁)).sub
          (differentiableAt_id.add_const γ)).pow 2).neg.div_const 2
      exact (Real.differentiable_exp.differentiableAt.comp ψ hsq).const_mul _
    have h0 : DifferentiableAt ℝ
        (fun ψ' ↦ gaussianPDFReal ((gLoc ψ')⁻¹ • γ) 1 ((gLoc ψ)⁻¹ • u₀)) ψ := by
      simp only [gaussianPDFReal_def, gLoc_inv_smul, NNReal.coe_one, mul_one]
      have hsq : DifferentiableAt ℝ (fun ψ' : ℝ ↦ -(-ψ + u₀ - (-ψ' + γ)) ^ 2 / 2) ψ :=
        (((differentiableAt_const (-ψ + u₀)).sub
          (differentiableAt_id.neg.add_const γ)).pow 2).neg.div_const 2
      exact (Real.differentiable_exp.differentiableAt.comp ψ hsq).const_mul _
    exact h1.mul h0
  have hf_meas : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ ↦
      gaussianPDFReal (gLoc ψStar • q.2) 1 q.1.1 *
        gaussianPDFReal ((gLoc ψStar)⁻¹ • q.2) 1 q.1.2)
      ((volume.prod volume).prod ν_true) := by
    simp only [gaussianPDFReal_def, gLoc_smul, gLoc_inv_smul, NNReal.coe_one, mul_one]
    fun_prop
  have hint : ∀ lam ∈ (Set.univ : Set ℝ), Integrable (fun q : (ℝ × ℝ) × ℝ ↦
      deriv (fun ψ' ↦ ℓ ψ' lam q.1) ψStar *
        (gaussianPDFReal (gLoc ψStar • q.2) 1 q.1.1 *
          gaussianPDFReal ((gLoc ψStar)⁻¹ • q.2) 1 q.1.2))
      ((volume.prod volume).prod ν_true) := by
    intro lam _
    have hlog : ∀ y : ℝ × ℝ, deriv (fun ψ' ↦ ℓ ψ' lam y) ψStar = y.1 - y.2 - 2 * ψStar := by
      intro y
      have hd := normalMarginalLogLik_deriv_psi (v := 1) one_ne_zero ν_assumed ψStar lam y
      simp only [NNReal.coe_one, div_one] at hd
      exact hd
    simp_rw [hlog]
    have hdens_meas : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
        gaussianPDFReal (gLoc ψStar • q.2) 1 q.1.1 *
          gaussianPDFReal ((gLoc ψStar)⁻¹ • q.2) 1 q.1.2) := by
      simp only [gaussianPDFReal_def, gLoc_smul, gLoc_inv_smul, NNReal.coe_one, mul_one]
      fun_prop
    have hprod_int : ∀ γ : ℝ, Integrable (fun p : ℝ × ℝ ↦
        (p.1 - p.2 - 2 * ψStar) *
          (gaussianPDFReal (gLoc ψStar • γ) 1 p.1 *
            gaussianPDFReal ((gLoc ψStar)⁻¹ • γ) 1 p.2)) (volume.prod volume) ∧
        ∫ p : ℝ × ℝ, ‖(p.1 - p.2 - 2 * ψStar) *
            (gaussianPDFReal (gLoc ψStar • γ) 1 p.1 *
              gaussianPDFReal ((gLoc ψStar)⁻¹ • γ) 1 p.2)‖ ∂(volume.prod volume) =
          ∫ z : ℝ × ℝ, |z.1 - z.2| ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
      intro γ
      let T : ℝ × ℝ → ℝ × ℝ := fun z ↦ (γ + ψStar + z.1, γ - ψStar + z.2)
      have hT : Measurable T :=
        (measurable_const.add measurable_fst).prodMk (measurable_const.add measurable_snd)
      have hmap_T : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map T =
          (volume.prod volume).withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal
            (gaussianPDFReal (gLoc ψStar • γ) 1 p.1 *
              gaussianPDFReal ((gLoc ψStar)⁻¹ • γ) 1 p.2)) := by
        have h1 : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
            (Prod.map (γ + ψStar + ·) (γ - ψStar + ·)) =
            (gaussianReal (γ + ψStar) 1).prod (gaussianReal (γ - ψStar) 1) := by
          rw [← Measure.map_prod_map _ _ (measurable_const_add _) (measurable_const_add _),
            gaussianReal_map_const_add, gaussianReal_map_const_add, zero_add, zero_add]
        refine h1.trans ?_
        rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
          prod_withDensity (measurable_gaussianPDF _ 1) (measurable_gaussianPDF _ 1)]
        congr 1; ext p
        rw [gaussianPDF_def, gaussianPDF_def, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ 1 p.1),
          gLoc_smul, gLoc_inv_smul, add_comm ψStar γ, sub_eq_add_neg, add_comm (-ψStar) γ]
      have hw_meas : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal
          (gaussianPDFReal (gLoc ψStar • γ) 1 p.1 *
            gaussianPDFReal ((gLoc ψStar)⁻¹ • γ) 1 p.2)) :=
        ((measurable_gaussianPDFReal _ 1).comp measurable_fst |>.mul
          ((measurable_gaussianPDFReal _ 1).comp measurable_snd)).ennreal_ofReal
      have hz_sub : Integrable (fun z : ℝ × ℝ ↦ z.1 - z.2)
          ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
        ((memLp_id_gaussianReal 1).integrable le_rfl).comp_fst (gaussianReal 0 1) |>.sub
          (((memLp_id_gaussianReal 1).integrable le_rfl).comp_snd (gaussianReal 0 1))
      have hint_T : Integrable (fun p : ℝ × ℝ ↦ p.1 - p.2 - 2 * ψStar)
          (((gaussianReal 0 1).prod (gaussianReal 0 1)).map T) := by
        have hmT : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.1 - p.2 - 2 * ψStar)
            (((gaussianReal 0 1).prod (gaussianReal 0 1)).map T) :=
          ((measurable_fst.sub measurable_snd).sub_const _).aestronglyMeasurable
        exact (integrable_map_measure hmT hT.aemeasurable).mpr
          (hz_sub.congr (Filter.Eventually.of_forall fun z ↦ by dsimp [T]; ring))
      rw [hmap_T, integrable_withDensity_iff hw_meas
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hint_T
      refine ⟨hint_T.congr (Filter.Eventually.of_forall fun p ↦ ?_), ?_⟩
      · dsimp only
        rw [ENNReal.toReal_ofReal (mul_nonneg (gaussianPDFReal_nonneg _ 1 _)
          (gaussianPDFReal_nonneg _ 1 _))]
      · have habs_T : (fun p : ℝ × ℝ ↦ ‖(p.1 - p.2 - 2 * ψStar) *
            (gaussianPDFReal (gLoc ψStar • γ) 1 p.1 *
              gaussianPDFReal ((gLoc ψStar)⁻¹ • γ) 1 p.2)‖) =
            fun p ↦ (ENNReal.ofReal (gaussianPDFReal (gLoc ψStar • γ) 1 p.1 *
              gaussianPDFReal ((gLoc ψStar)⁻¹ • γ) 1 p.2)).toReal • |p.1 - p.2 - 2 * ψStar| := by
          ext p
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ 1 _)
            (gaussianPDFReal_nonneg _ 1 _)), ENNReal.toReal_ofReal (mul_nonneg
            (gaussianPDFReal_nonneg _ 1 _) (gaussianPDFReal_nonneg _ 1 _)), smul_eq_mul, mul_comm]
        have hmeas_abs : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ |p.1 - p.2 - 2 * ψStar|)
            (((gaussianReal 0 1).prod (gaussianReal 0 1)).map T) :=
          (continuous_abs.measurable.comp ((measurable_fst.sub measurable_snd).sub_const _))
            |>.aestronglyMeasurable
        rw [habs_T, ← integral_withDensity_eq_integral_toReal_smul hw_meas
          (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← hmap_T,
          integral_map hT.aemeasurable hmeas_abs]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        dsimp [T]; congr 1; ring
    have hjoint_meas : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ ↦
        (q.1.1 - q.1.2 - 2 * ψStar) *
          (gaussianPDFReal (gLoc ψStar • q.2) 1 q.1.1 *
            gaussianPDFReal ((gLoc ψStar)⁻¹ • q.2) 1 q.1.2))
        ((volume.prod volume).prod ν_true) :=
      (((measurable_fst.fst.sub measurable_fst.snd).sub_const _).mul
        hdens_meas).aestronglyMeasurable
    refine (integrable_prod_iff' hjoint_meas).mpr
      ⟨Filter.Eventually.of_forall fun γ ↦ (hprod_int γ).1, ?_⟩
    simp_rw [fun γ ↦ (hprod_int γ).2]
    exact integrable_const _
  have hderiv_lam : ∀ lam ∈ (Set.univ : Set ℝ), HasFDerivAt
      (fun lam' ↦ expectedScorePsi μ_pair ℓ ψStar lam')
      (expectedCrossDeriv μ_pair ℓ ψStar lam) lam := by
    intro lam _
    have h0 : (fun lam' : ℝ ↦ expectedScorePsi μ_pair ℓ ψStar lam') = fun _ ↦ 0 :=
      funext fun lam' ↦ (hcons ψStar hlim_star).2.1 lam' (Set.mem_univ _)
    have hc : expectedCrossDeriv μ_pair ℓ ψStar lam = 0 :=
      (isMOrthogonalAt_iff _ _ _ _).mp
        ((isLocalMOrthogonalPsi_iff _ _ _ _).mp (hcons ψStar hlim_star).1 lam (Set.mem_univ _))
    rw [h0, hc]
    exact hasFDerivAt_const 0 lam
  have hμ_eq_of : marginalPairMeasureOf volume ν_true
      (fun ψ γ y ↦ gaussianPDFReal (gLoc ψ • γ) 1 y)
      (fun ψ γ y ↦ gaussianPDFReal ((gLoc ψ)⁻¹ • γ) 1 y) ψStar = μ_pair :=
    (marginalPairMeasure_eq_marginalPairMeasureOf ν_true _ _ _).symm
  have hderiv_lam' : ∀ lam ∈ (Set.univ : Set ℝ), HasFDerivAt
      (fun lam' ↦ expectedScorePsi (marginalPairMeasureOf volume ν_true
        (fun ψ γ y ↦ gaussianPDFReal (gLoc ψ • γ) 1 y)
        (fun ψ γ y ↦ gaussianPDFReal ((gLoc ψ)⁻¹ • γ) 1 y) ψStar) ℓ ψStar lam')
      (expectedCrossDeriv (marginalPairMeasureOf volume ν_true
        (fun ψ γ y ↦ gaussianPDFReal (gLoc ψ • γ) 1 y)
        (fun ψ γ y ↦ gaussianPDFReal ((gLoc ψ)⁻¹ • γ) 1 y) ψStar) ℓ ψStar lam) lam := by
    simpa only [hμ_eq_of] using hderiv_lam
  have hstrict' : StrictConcaveOn ℝ (Set.univ ×ˢ Set.univ)
      (fun p : ℝ × ℝ ↦ ∫ y, ℓ p.1 p.2 y ∂(marginalPairMeasureOf volume ν_true
        (fun ψ γ y' ↦ gaussianPDFReal (gLoc ψ • γ) 1 y')
        (fun ψ γ y' ↦ gaussianPDFReal ((gLoc ψ)⁻¹ • γ) 1 y') ψStar)) := by
    simpa only [hμ_eq_of] using hstrict
  have hlim_star' : IsScoreLimit (marginalPairMeasureOf volume ν_true
      (fun ψ γ y ↦ gaussianPDFReal (gLoc ψ • γ) 1 y)
      (fun ψ γ y ↦ gaussianPDFReal ((gLoc ψ)⁻¹ • γ) 1 y) ψStar)
      ℓ Set.univ Set.univ ψStar lam₀ := by
    simpa only [hμ_eq_of] using hlim_star
  have hfd' : HasFDerivAt (fun ψ' ↦ ∫ y, ℓ ψ' lam₀ y ∂(marginalPairMeasureOf volume ν_true
      (fun ψ γ y' ↦ gaussianPDFReal (gLoc ψ • γ) 1 y')
      (fun ψ γ y' ↦ gaussianPDFReal ((gLoc ψ)⁻¹ • γ) 1 y') ψStar))
      (expectedScorePsi (marginalPairMeasureOf volume ν_true
        (fun ψ γ y ↦ gaussianPDFReal (gLoc ψ • γ) 1 y)
        (fun ψ γ y ↦ gaussianPDFReal ((gLoc ψ)⁻¹ • γ) 1 y) ψStar) ℓ ψStar lam₀) ψStar := by
    simpa only [hμ_eq_of] using hfd ψStar
  have hpairs := propConsistencyPairs_of_cond_antisym volume ν_true (ν_assumed := ν_assumed)
    (normalPair_isPsiSymmetricParam 1) (fun γ u ↦ gaussianPDFReal_pos γ 1 u one_ne_zero)
    (fun lam u₁ u₀ ↦ integrable_dirac (by simp [ENNReal.mul_lt_top]))
    hcond_diff (normalMP_hasDerivAt_margLik ν_assumed)
    (normalPair_cond_isAntisymmetricScore one_ne_zero)
    isOpen_univ (measurePreserving_pairDestandardize_real (gLoc ψStar) (d₁ := fun _ ↦ 1)
      (d₀ := fun _ ↦ 1) (J₁ := fun _ ↦ 1) (J₀ := fun _ ↦ 1)
      (fun _ ↦ zero_lt_one) (fun _ _ ↦ mul_one 1)
      (fun y₁ ↦ by simpa using (hasDerivAt_id y₁).const_add (-ψStar))
      (fun y₀ ↦ by simpa using (hasDerivAt_id y₀).const_add ψStar)
      (fun _ ↦ abs_one) (fun _ ↦ abs_one))
    hf_meas hint hderiv_lam' hstrict' hlim_star' (Set.mem_univ _) hfd' hfd'
  rw [hμ_eq_of] at hpairs
  exact ⟨hprob_true, hprob_assumed, hne, hstrict, hlim_star, hpairs.1,
    fun lam ↦ hpairs.2.1 lam (Set.mem_univ _), fun ψ₀ hlim₀ ↦ (hcons ψ₀ hlim₀).2.2⟩

end NormalMPWitness

end

end Papers.arxiv_2402_05708
