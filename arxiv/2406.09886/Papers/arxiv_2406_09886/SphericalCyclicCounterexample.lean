module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Aurzada, Leif Döring, Helmut H.
   Pitters, "Occupation times and areas derived from random sampling", arXiv:2406.09886,
   https://arxiv.org/abs/2406.09886, DOI: https://doi.org/10.1214/25-aihp1561. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09886.SphericalCoordinates
public import Papers.arxiv_2406_09886.SphericalUniform
public import Papers.arxiv_2406_09886.SphericalCyclicOrder
public import Papers.arxiv_2406_09886.SphericalDetOriginCounterexample
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Probability.Distributions.UniformSphere
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Dirichlet.Basic
import TauCeti.Probability.Distributions.Dirichlet.Spacing
import TauCeti.Probability.Distributions.OrderStatistic.Basic
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Cyclic 1-Cycle Non-Invariance Counterexample (`d = 3, m = 3`)

Counterexample proving that even with a uniformly random basepoint `U_0` and cyclic ordering
`(V_0, …, V_3)`, the consecutive geodesic distances `(d(V_{k+1}, V_k))_{k : Fin 4}` on `S²` are
not invariant under arbitrary 1-cycle permutations `σ ∈ Cyc(4)` (specifically `(0 1 3 2)`), since
`E[cos² d(V_1, V_0) cos² d(V_2, V_1)] - E[cos² d(V_1, V_0) cos² d(V_3, V_2)] = -(4/405)(3/(16π²))`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Set Finset Real TauCeti TauCeti.Probability
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2406_09886

local notation:max "Euc " d:arg => EuclideanSpace ℝ (Fin d)
local notation:max "Sph " d:arg => sphere (0 : EuclideanSpace ℝ (Fin d)) 1

section CyclicCounterexample

private lemma map_uniform_relAngle_div {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ico 0 (2 * Real.pi)) :
    (uniformMeasure 0 (2 * Real.pi)).map (fun t ↦ relAngleModTwoPi t₀ t / (2 * Real.pi)) =
      uniformMeasure 0 1 := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hm_rel : Measurable (relAngleModTwoPi t₀) :=
    measurable_relAngleModTwoPi.comp (measurable_const.prodMk measurable_id)
  have hrel : (uniformMeasure 0 (2 * Real.pi)).map (relAngleModTwoPi t₀) =
      uniformMeasure 0 (2 * Real.pi) := by
    have hmθ : Measurable (fun u : Sph 2 ↦ theta2D u) :=
      measurable_theta2D.comp measurable_subtype_coe
    have hshift : AddCircle.haarAddCircle.map
        (fun a : AddCircle (2 * Real.pi) ↦ a + ((-t₀ : ℝ) : AddCircle (2 * Real.pi))) =
        AddCircle.haarAddCircle :=
      MeasureTheory.Measure.IsAddRightInvariant.map_add_right_eq_self
        (μ := AddCircle.haarAddCircle) _
    have hchain : (uniformMeasure 0 (2 * Real.pi)).map
        (fun t : ℝ ↦ theta2D (circleSphereHomeomorph
          ((t : AddCircle (2 * Real.pi)) + ((-t₀ : ℝ) : AddCircle (2 * Real.pi))) : Euc 2)) =
        uniformMeasure 0 (2 * Real.pi) := by
      have hm_sh : Measurable (fun a : AddCircle (2 * Real.pi) ↦
          a + ((-t₀ : ℝ) : AddCircle (2 * Real.pi))) := measurable_add_const _
      rw [show (fun t : ℝ ↦ theta2D (circleSphereHomeomorph
            ((t : AddCircle (2 * Real.pi)) + ((-t₀ : ℝ) : AddCircle (2 * Real.pi))) : Euc 2)) =
          ((fun u : Sph 2 ↦ theta2D u) ∘ circleSphereHomeomorph) ∘
            (fun a : AddCircle (2 * Real.pi) ↦ a + ((-t₀ : ℝ) : AddCircle (2 * Real.pi))) ∘
            ((↑) : ℝ → AddCircle (2 * Real.pi)) from rfl,
        ← Measure.map_map (hmθ.comp circleSphereHomeomorph.measurable)
          (hm_sh.comp AddCircle.measurable_mk'),
        ← Measure.map_map hm_sh AddCircle.measurable_mk', map_uniformMeasure_coe_addCircle, hshift,
        ← Measure.map_map hmθ circleSphereHomeomorph.measurable,
        map_circleSphereHomeomorph_haarAddCircle, map_theta2D_uniformSphere2]
    conv_rhs => rw [← hchain]
    refine Measure.map_congr ?_
    have : MeasureTheory.IsAtomless (uniformMeasure 0 (2 * Real.pi)) :=
      ProbabilityTheory.isAtomless_uniformMeasure Real.two_pi_pos
    filter_upwards [ae_mem_Ioc_uniformMeasure,
      (uniformMeasure 0 (2 * Real.pi)).ae_ne (2 * Real.pi)] with t ht hne
    have hcoe : ((relAngleModTwoPi t₀ t : ℝ) : AddCircle (2 * Real.pi)) =
        (t : AddCircle (2 * Real.pi)) + ((-t₀ : ℝ) : AddCircle (2 * Real.pi)) := by
      rw [← AddCircle.coe_add, relAngleModTwoPi_def]; split_ifs
      · rfl
      · rw [show t - t₀ + 2 * Real.pi = (t + -t₀) + 2 * Real.pi by ring, AddCircle.coe_add_period]
    exact (hcoe ▸ theta2D_circleSphereHomeomorph
      (relAngleModTwoPi_mem_Ico ht₀ ⟨ht.1.le, lt_of_le_of_ne ht.2 hne⟩)).symm
  rw [show (fun t ↦ relAngleModTwoPi t₀ t / (2 * Real.pi)) =
      (fun x ↦ x / (2 * Real.pi)) ∘ relAngleModTwoPi t₀ from rfl,
    ← Measure.map_map (by fun_prop) hm_rel, hrel, map_uniformMeasure_div_two_pi]

private lemma map_pi4_relAngle_div :
    (Measure.pi fun _ : Fin 4 ↦ uniformMeasure 0 (2 * Real.pi)).map
        (fun t : Fin 4 → ℝ ↦ fun j : Fin 3 ↦ relAngleModTwoPi (t 0) (t j.succ) / (2 * Real.pi)) =
      Measure.pi fun _ : Fin 3 ↦ uniformMeasure 0 1 := by
  have : IsProbabilityMeasure (uniformMeasure 0 (2 * Real.pi)) :=
    isProbabilityMeasure_uniformMeasure Real.two_pi_pos
  let μT := uniformMeasure 0 (2 * Real.pi)
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin 4 ↦ μT) 0
  let Ψ (p : ℝ × (Fin 3 → ℝ)) (j : Fin 3) : ℝ := relAngleModTwoPi p.1 (p.2 j) / (2 * Real.pi)
  have hΨ : Measurable Ψ := Measurable.of_eval fun j ↦
    (measurable_relAngleModTwoPi.comp
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))).div_const _
  rw [show (fun t : Fin 4 → ℝ ↦ fun j : Fin 3 ↦
        relAngleModTwoPi (t 0) (t j.succ) / (2 * Real.pi)) =
      Ψ ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 0 by
        ext t j; simp [Ψ, MeasurableEquiv.piFinSuccAbove, Fin.tail],
    ← Measure.map_map hΨ hmp.measurable, hmp.map_eq]
  ext s hs; rw [Measure.map_apply hΨ hs, Measure.prod_apply (hΨ hs)]
  have hsec : ∀ᵐ t₀ ∂μT, (Measure.pi fun _ : Fin 3 ↦ μT) (Prod.mk t₀ ⁻¹' (Ψ ⁻¹' s)) =
      (Measure.pi fun _ : Fin 3 ↦ uniformMeasure 0 1) s := by
    have : MeasureTheory.IsAtomless μT :=
      ProbabilityTheory.isAtomless_uniformMeasure Real.two_pi_pos
    filter_upwards [ae_mem_Ioc_uniformMeasure, μT.ae_ne (2 * Real.pi)] with t₀ ht₀ hne
    have hm_t : Measurable (fun x : Fin 3 → ℝ ↦ fun j : Fin 3 ↦
        relAngleModTwoPi t₀ (x j) / (2 * Real.pi)) :=
      Measurable.of_eval fun j ↦ (measurable_relAngleModTwoPi.comp
        (measurable_const.prodMk (measurable_pi_apply j))).div_const _
    change (Measure.pi fun _ : Fin 3 ↦ μT) ((fun x : Fin 3 → ℝ ↦ fun j : Fin 3 ↦
        relAngleModTwoPi t₀ (x j) / (2 * Real.pi)) ⁻¹' s) = _
    rw [← Measure.map_apply hm_t hs,
      Measure.pi_map_pi (f := fun _ x ↦ relAngleModTwoPi t₀ x / (2 * Real.pi)) fun _ ↦
        ((measurable_relAngleModTwoPi.comp (measurable_const.prodMk measurable_id)).div_const
          _).aemeasurable]
    have h1 := map_uniform_relAngle_div ⟨ht₀.1.le, lt_of_le_of_ne ht₀.2 hne⟩
    simp_rw [μT, h1]
  rw [lintegral_congr_ae hsec, lintegral_const, measure_univ, mul_one]

private lemma map_sphere3_cyclic_coords :
    (Measure.pi fun _ : Fin 4 ↦ uniformSphereMeasure (Euc 3)).map
        (fun u : Fin 4 → Sph 3 ↦
          (fun k : Fin 4 ↦ (sphereCyclicOrder 3 (by decide) u k : Euc 3) 0,
            fun j : Fin 3 ↦ orderStatistic j (fun i : Fin 3 ↦
              relAngleModTwoPi (sphericalTheta 3 (by decide) (u 0 : Euc 3))
                (sphericalTheta 3 (by decide) (u i.succ : Euc 3)) / (2 * Real.pi)))) =
      (Measure.pi fun _ : Fin 4 ↦ uniformMeasure (-1) 1).prod
        ((Measure.pi fun _ : Fin 3 ↦ uniformMeasure 0 1).map fun x k ↦ orderStatistic k x) := by
  have : IsProbabilityMeasure (uniformMeasure (-1) 1) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  have : IsProbabilityMeasure (uniformMeasure 0 (2 * Real.pi)) :=
    isProbabilityMeasure_uniformMeasure Real.two_pi_pos
  have hΦ : Measurable (fun u : Fin 4 → Sph 3 ↦
      (fun i ↦ (u i : Euc 3) 0, fun i ↦ sphericalTheta 3 (by decide) (u i : Euc 3))) :=
    (Measurable.of_eval fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.measurable.comp
        (measurable_subtype_coe.comp (measurable_pi_apply i))).prodMk
      (Measurable.of_eval (measurable_theta_eval 3 (by decide)))
  have hrel_j (j : Fin 3) : Measurable (fun t : Fin 4 → ℝ ↦ relAngleModTwoPi (t 0) (t j.succ)) :=
    measurable_relAngleModTwoPi.comp
      ((measurable_pi_apply 0).prodMk (measurable_pi_apply j.succ) :
        Measurable fun t : Fin 4 → ℝ ↦ (t 0, t j.succ))
  have hτ := measurableSet_extPerm_tupleSort
    (fun (t : Fin 4 → ℝ) (j : Fin 3) ↦ relAngleModTwoPi (t 0) (t j.succ)) hrel_j
  have hP1 := measurable_pi_prod_perm _ hτ
  have hmOS : Measurable (fun x : Fin 3 → ℝ ↦ fun k : Fin 3 ↦ orderStatistic k x) := by fun_prop
  have hmRel : Measurable (fun (t : Fin 4 → ℝ) (j : Fin 3) ↦
      relAngleModTwoPi (t 0) (t j.succ) / (2 * Real.pi)) :=
    Measurable.of_eval fun j ↦ (hrel_j j).div_const _
  let P2 : (Fin 4 → ℝ) × (Fin 4 → ℝ) → (Fin 4 → ℝ) × (Fin 3 → ℝ) :=
    Prod.map id ((fun x k ↦ orderStatistic k x) ∘ fun (t : Fin 4 → ℝ) (j : Fin 3) ↦
      relAngleModTwoPi (t 0) (t j.succ) / (2 * Real.pi))
  have hP2 : Measurable P2 := (measurable_id (α := Fin 4 → ℝ)).prodMap (hmOS.comp hmRel)
  have hcomp : (fun u : Fin 4 → Sph 3 ↦
      (fun k : Fin 4 ↦ (sphereCyclicOrder 3 (by decide) u k : Euc 3) 0,
        fun j : Fin 3 ↦ orderStatistic j (fun i : Fin 3 ↦
          relAngleModTwoPi (sphericalTheta 3 (by decide) (u 0 : Euc 3))
            (sphericalTheta 3 (by decide) (u i.succ : Euc 3)) / (2 * Real.pi)))) =
      P2 ∘
      (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
        (fun k ↦ p.1 (extPerm (Tuple.sort fun j : Fin 3 ↦
          relAngleModTwoPi (p.2 0) (p.2 j.succ)) k), p.2)) ∘
      (fun u : Fin 4 → Sph 3 ↦
        (fun i ↦ (u i : Euc 3) 0, fun i ↦ sphericalTheta 3 (by decide) (u i : Euc 3))) := by
    funext u
    refine Prod.ext (funext fun k ↦ ?_) rfl
    induction k using Fin.cases with
    | zero => simp only [P2, Function.comp_apply, Prod.map_apply, id_eq, extPerm_zero,
        sphereCyclicOrder_def, Fin.cons_zero]
    | succ k => simp only [P2, Function.comp_apply, Prod.map_apply, id_eq, extPerm_succ,
        sphereCyclicOrder_def, Fin.cons_succ]
  rw [hcomp, ← Measure.map_map hP2 (hP1.comp hΦ), ← Measure.map_map hP1 hΦ,
    map_pi_sphere3_coord_theta 4, map_pi_prod_perm (uniformMeasure (-1) 1) _ _ hτ,
    show P2 = Prod.map id ((fun x k ↦ orderStatistic k x) ∘ fun (t : Fin 4 → ℝ) (j : Fin 3) ↦
      relAngleModTwoPi (t 0) (t j.succ) / (2 * Real.pi)) from rfl,
    ← Measure.map_prod_map _ _ measurable_id (hmOS.comp hmRel), Measure.map_id,
    ← Measure.map_map hmOS hmRel, map_pi4_relAngle_div]

private lemma integral_cos_sq_z_inner {z₁ c : ℝ} (hz₁ : z₁ ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ z₀, (z₀ * z₁ + √(1 - z₀ ^ 2) * √(1 - z₁ ^ 2) * c) ^ 2 ∂uniformMeasure (-1) 1 =
      (1 / 3 : ℝ) * z₁ ^ 2 + (2 / 3 : ℝ) * (1 - z₁ ^ 2) * c ^ 2 := by
  have : IsProbabilityMeasure (uniformMeasure (-1) 1) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  have hsq1 : √(1 - z₁ ^ 2) ^ 2 = 1 - z₁ ^ 2 := Real.sq_sqrt (by nlinarith [hz₁.1, hz₁.2])
  have hae : (fun z₀ : ℝ ↦ (z₀ * z₁ + √(1 - z₀ ^ 2) * √(1 - z₁ ^ 2) * c) ^ 2)
      =ᵐ[uniformMeasure (-1) 1]
      fun z₀ : ℝ ↦ (z₁ ^ 2 * z₀ ^ 2 + (2 * z₁ * √(1 - z₁ ^ 2) * c) * (z₀ * √(1 - z₀ ^ 2))) +
        ((1 - z₁ ^ 2) * c ^ 2) * (1 - z₀ ^ 2) := by
    filter_upwards [ae_mem_Ioc_uniformMeasure] with z₀ hz₀
    have hsq0 : √(1 - z₀ ^ 2) ^ 2 = 1 - z₀ ^ 2 := Real.sq_sqrt (by nlinarith [hz₀.1, hz₀.2])
    linear_combination ((1 - z₁ ^ 2) * c ^ 2) * hsq0 + (√(1 - z₀ ^ 2) ^ 2 * c ^ 2) * hsq1
  rw [integral_congr_ae hae,
    integral_add (cont_int_u (by fun_prop)) (cont_int_u (by fun_prop)),
    integral_add (cont_int_u (by fun_prop)) (cont_int_u (by fun_prop)),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sub (cont_int_u continuous_const) (cont_int_u (by fun_prop)),
    integral_const, probReal_univ, one_smul,
    integral_odd_u (f := fun z ↦ z * √(1 - z ^ 2)) fun z ↦ by simp,
    show ∫ z : ℝ, z ^ 2 ∂uniformMeasure (-1) 1 = 1 / 3 by
      have h := integral_even_pow_u 1; norm_num at h; exact h]
  ring

private lemma integral_z_adj (c₀ c₁ : ℝ) :
    ∫ z : Fin 4 → ℝ,
        (z 1 * z 0 + √(1 - z 1 ^ 2) * √(1 - z 0 ^ 2) * c₀) ^ 2 *
          (z 2 * z 1 + √(1 - z 2 ^ 2) * √(1 - z 1 ^ 2) * c₁) ^ 2
        ∂(Measure.pi fun _ : Fin 4 ↦ uniformMeasure (-1) 1) =
      1 / 45 + (4 / 135) * (c₀ ^ 2 + c₁ ^ 2) + (32 / 135) * (c₀ ^ 2 * c₁ ^ 2) := by
  have : IsProbabilityMeasure (uniformMeasure (-1) 1) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 1).symm
  have hmp := (measurePreserving_piFinSuccAbove
    (fun _ : Fin 4 ↦ uniformMeasure (-1) 1) 1).symm
  rw [← hmp.map_eq, integral_map e.measurable.aemeasurable (by fun_prop)]
  have hrew : (fun p : ℝ × (Fin 3 → ℝ) ↦
        (e p 1 * e p 0 + √(1 - e p 1 ^ 2) * √(1 - e p 0 ^ 2) * c₀) ^ 2 *
          (e p 2 * e p 1 + √(1 - e p 2 ^ 2) * √(1 - e p 1 ^ 2) * c₁) ^ 2) =
      fun p : ℝ × (Fin 3 → ℝ) ↦
        (p.2 0 * p.1 + √(1 - p.2 0 ^ 2) * √(1 - p.1 ^ 2) * c₀) ^ 2 *
          (p.2 1 * p.1 + √(1 - p.2 1 ^ 2) * √(1 - p.1 ^ 2) * c₁) ^ 2 := by
    ext ⟨z1, w⟩
    have h1 : e (z1, w) 1 = z1 := by simp [e]
    have h0 : e (z1, w) 0 = w 0 := by
      simpa [e] using Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 ↦ ℝ) 1 z1 w 0
    have h2 : e (z1, w) 2 = w 1 := by
      simpa [e] using Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 ↦ ℝ) 1 z1 w 1
    rw [h1, h0, h2]; ring
  rw [hrew]
  have hint : Integrable (fun p : ℝ × (Fin 3 → ℝ) ↦
      (p.2 0 * p.1 + √(1 - p.2 0 ^ 2) * √(1 - p.1 ^ 2) * c₀) ^ 2 *
        (p.2 1 * p.1 + √(1 - p.2 1 ^ 2) * √(1 - p.1 ^ 2) * c₁) ^ 2)
      ((uniformMeasure (-1) 1).prod (Measure.pi fun _ : Fin 3 ↦ uniformMeasure (-1) 1)) := by
    refine Integrable.of_bound (by fun_prop) ((1 + |c₀|) ^ 2 * (1 + |c₁|) ^ 2) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_mem_Ioc_uniformMeasure,
      Measure.quasiMeasurePreserving_snd.ae (ae_pi_mem_Ioc_uniform (by norm_num))]
      with ⟨z1, w⟩ h1 hw
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_sq_inner_le (hw 0) h1) (abs_sq_inner_le (hw 1) h1) (abs_nonneg _)
      (by positivity)
  rw [integral_prod _ hint]
  have hinner (z1 : ℝ) (hz1 : z1 ∈ Set.Ioc (-1 : ℝ) 1) :
      (∫ w : Fin 3 → ℝ, (w 0 * z1 + √(1 - w 0 ^ 2) * √(1 - z1 ^ 2) * c₀) ^ 2 *
          (w 1 * z1 + √(1 - w 1 ^ 2) * √(1 - z1 ^ 2) * c₁) ^ 2
        ∂(Measure.pi fun _ : Fin 3 ↦ uniformMeasure (-1) 1)) =
        ((1 / 3 : ℝ) * z1 ^ 2 + (2 / 3 : ℝ) * (1 - z1 ^ 2) * c₀ ^ 2) *
          ((1 / 3 : ℝ) * z1 ^ 2 + (2 / 3 : ℝ) * (1 - z1 ^ 2) * c₁ ^ 2) := by
    rw [show (fun w : Fin 3 → ℝ ↦ (w 0 * z1 + √(1 - w 0 ^ 2) * √(1 - z1 ^ 2) * c₀) ^ 2 *
          (w 1 * z1 + √(1 - w 1 ^ 2) * √(1 - z1 ^ 2) * c₁) ^ 2) = fun w ↦ ∏ i : Fin 3,
        (![fun x ↦ (x * z1 + √(1 - x ^ 2) * √(1 - z1 ^ 2) * c₀) ^ 2,
          fun x ↦ (x * z1 + √(1 - x ^ 2) * √(1 - z1 ^ 2) * c₁) ^ 2,
          fun _ ↦ (1 : ℝ)] : Fin 3 → ℝ → ℝ) i (w i) by ext w; simp [Fin.prod_univ_three],
      integral_fintype_prod_eq_prod, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, integral_const, probReal_univ, one_smul, mul_one,
      integral_cos_sq_z_inner ⟨hz1.1.le, hz1.2⟩]
  rw [integral_congr_ae (ae_mem_Ioc_uniformMeasure.mono hinner)]
  have hexp (z : ℝ) : ((1 / 3 : ℝ) * z ^ 2 + (2 / 3 : ℝ) * (1 - z ^ 2) * c₀ ^ 2) *
      ((1 / 3 : ℝ) * z ^ 2 + (2 / 3 : ℝ) * (1 - z ^ 2) * c₁ ^ 2) =
      (1 / 9 * (1 - 2 * (c₀ ^ 2 + c₁ ^ 2) + 4 * c₀ ^ 2 * c₁ ^ 2) * z ^ (2 * 2) +
        (2 / 9 * (c₀ ^ 2 + c₁ ^ 2) - 8 / 9 * c₀ ^ 2 * c₁ ^ 2) * z ^ (2 * 1)) +
        4 / 9 * c₀ ^ 2 * c₁ ^ 2 * z ^ (2 * 0) := by ring
  simp_rw [hexp]
  rw [integral_add (cont_int_u (by fun_prop)) (cont_int_u (by fun_prop)),
    integral_add (cont_int_u (by fun_prop)) (cont_int_u (by fun_prop)),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_even_pow_u 2, integral_even_pow_u 1, integral_even_pow_u 0]
  norm_num; ring

private lemma integral_z_opp (c₀ c₂ : ℝ) :
    ∫ z : Fin 4 → ℝ,
        (z 1 * z 0 + √(1 - z 1 ^ 2) * √(1 - z 0 ^ 2) * c₀) ^ 2 *
          (z 3 * z 2 + √(1 - z 3 ^ 2) * √(1 - z 2 ^ 2) * c₂) ^ 2
        ∂(Measure.pi fun _ : Fin 4 ↦ uniformMeasure (-1) 1) =
      1 / 81 + (4 / 81) * (c₀ ^ 2 + c₂ ^ 2) + (16 / 81) * (c₀ ^ 2 * c₂ ^ 2) := by
  have : IsProbabilityMeasure (uniformMeasure (-1) 1) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  let ρ2 := (uniformMeasure (-1) 1).prod (uniformMeasure (-1) 1)
  have h2d (c : ℝ) : ∫ p : ℝ × ℝ, (p.2 * p.1 + √(1 - p.2 ^ 2) * √(1 - p.1 ^ 2) * c) ^ 2 ∂ρ2 =
      1 / 9 + (4 / 9) * c ^ 2 := by
    have hint : Integrable (fun p : ℝ × ℝ ↦
        (p.2 * p.1 + √(1 - p.2 ^ 2) * √(1 - p.1 ^ 2) * c) ^ 2) ρ2 := by
      refine Integrable.of_bound (by fun_prop) ((1 + |c|) ^ 2) ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_mem_Ioc_uniformMeasure,
        Measure.quasiMeasurePreserving_snd.ae ae_mem_Ioc_uniformMeasure] with ⟨z0, z1⟩ h0 h1
      exact Real.norm_eq_abs _ ▸ abs_sq_inner_le h1 h0
    rw [integral_prod_symm _ hint]
    have hinner (z1 : ℝ) (hz1 : z1 ∈ Set.Ioc (-1 : ℝ) 1) :
        (∫ z0 : ℝ, (z1 * z0 + √(1 - z1 ^ 2) * √(1 - z0 ^ 2) * c) ^ 2 ∂uniformMeasure (-1) 1) =
          (1 / 3 : ℝ) * z1 ^ 2 + (2 / 3 : ℝ) * (1 - z1 ^ 2) * c ^ 2 := by
      simpa only [mul_comm z1, mul_comm √(1 - z1 ^ 2)] using
        integral_cos_sq_z_inner (c := c) ⟨hz1.1.le, hz1.2⟩
    rw [integral_congr_ae (ae_mem_Ioc_uniformMeasure.mono hinner)]
    have hexp (z : ℝ) : (1 / 3 : ℝ) * z ^ 2 + (2 / 3 : ℝ) * (1 - z ^ 2) * c ^ 2 =
        (1 / 3 - 2 / 3 * c ^ 2) * z ^ (2 * 1) + (2 / 3 * c ^ 2) * z ^ (2 * 0) := by ring
    simp_rw [hexp]
    rw [integral_add (cont_int_u (by fun_prop)) (cont_int_u (by fun_prop)),
      integral_const_mul, integral_const_mul, integral_even_pow_u 1, integral_even_pow_u 0]
    norm_num; ring
  have hm : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (![p.1.1, p.1.2, p.2.1, p.2.2] : Fin 4 → ℝ)) :=
    Measurable.of_eval fun i ↦ by fin_cases i <;> fun_prop
  have hmap : (ρ2.prod ρ2).map (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ ![p.1.1, p.1.2, p.2.1, p.2.2]) =
      Measure.pi fun _ : Fin 4 ↦ uniformMeasure (-1) 1 := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),
      show (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (![p.1.1, p.1.2, p.2.1, p.2.2] : Fin 4 → ℝ)) ⁻¹'
        Set.univ.pi s = (s 0 ×ˢ s 1) ×ˢ (s 2 ×ˢ s 3) by
          ext ⟨⟨a, b⟩, ⟨c, d⟩⟩; simp [Fin.forall_fin_succ, and_assoc],
      Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_four]
    simp only [mul_assoc]
  rw [← hmap, integral_map hm.aemeasurable (by fun_prop)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  rw [integral_prod_mul
    (f := fun a : ℝ × ℝ ↦ (a.2 * a.1 + √(1 - a.2 ^ 2) * √(1 - a.1 ^ 2) * c₀) ^ 2)
    (g := fun b : ℝ × ℝ ↦ (b.2 * b.1 + √(1 - b.2 ^ 2) * √(1 - b.1 ^ 2) * c₂) ^ 2),
    h2d c₀, h2d c₂]; ring

private lemma integral_orderStat3_spacing_swap {f : ℝ → ℝ → ℝ}
    (hf : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2) :
    ∫ y, f (y 0) (y 2 - y 1) ∂((Measure.pi fun _ : Fin 3 ↦ uniformMeasure 0 1).map
        fun x k ↦ orderStatistic k x) =
      ∫ y, f (y 0) (y 1 - y 0) ∂((Measure.pi fun _ : Fin 3 ↦ uniformMeasure 0 1).map
        fun x k ↦ orderStatistic k x) := by
  let ρU := Measure.pi fun _ : Fin 3 ↦ uniformMeasure 0 1
  have hmOS : Measurable (fun x : Fin 3 → ℝ ↦ fun k : Fin 3 ↦ orderStatistic k x) := by fun_prop
  have hG := hasLaw_tupleSpacings_orderStatistics_iid_uniformMeasure
    (iIndepFun_pi (μ := fun _ : Fin 3 ↦ uniformMeasure 0 1) fun _ ↦ aemeasurable_id)
    (fun i : Fin 3 ↦ ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ ↦ uniformMeasure 0 1) i).map_eq⟩)
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  have hpm : Measurable (fun x : Euc 4 ↦ WithLp.toLp 2 fun k ↦ x (σ k)) :=
    (MeasurableEquiv.toLp 2 _).measurable.comp (Measurable.of_eval fun k ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (σ k)).continuous.measurable)
  have hψ : Measurable (fun x : Euc 4 ↦ f (x 0) (x 1)) := hf.measurable.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.measurable.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.measurable)
  have hψ2 : Measurable (fun x : Euc 4 ↦ f (x 0) (x 2)) := hf.measurable.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.measurable.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.measurable)
  have hdir : (∫ x, f (x 0) (x 2) ∂dirichletMeasure (fun _ : Fin 4 ↦ (1 : ℝ))) =
      ∫ x, f (x 0) (x 1) ∂dirichletMeasure (fun _ : Fin 4 ↦ (1 : ℝ)) := by
    have h := congrArg (fun ν ↦ ∫ x, f (x 0) (x 1) ∂ν) (map_perm_dirichletMeasure_ones σ)
    rw [integral_map hpm.aemeasurable hψ.aestronglyMeasurable] at h
    simpa only [WithLp.ofLp_toLp, show σ 0 = 0 by decide, show σ 1 = 2 by decide] using h
  have hsp (y : Fin 3 → ℝ) : tupleSpacings 0 1 y 0 = y 0 ∧ tupleSpacings 0 1 y 1 = y 1 - y 0 ∧
      tupleSpacings 0 1 y 2 = y 2 - y 1 := by
    refine ⟨by simp [tupleSpacings_apply], ?_, ?_⟩
    · rw [tupleSpacings_apply, show (1 : Fin 4).succ = (1 : Fin 3).castSucc.succ from rfl,
        show (1 : Fin 4).castSucc = (0 : Fin 3).castSucc.succ from rfl,
        Fin.cons_succ, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
    · rw [tupleSpacings_apply, show (2 : Fin 4).succ = (2 : Fin 3).castSucc.succ from rfl,
        show (2 : Fin 4).castSucc = (1 : Fin 3).castSucc.succ from rfl,
        Fin.cons_succ, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
  have hL := integral_map hG.aemeasurable hψ2.aestronglyMeasurable
  have hR := integral_map hG.aemeasurable hψ.aestronglyMeasurable
  rw [hG.map_eq] at hL hR
  have hM1 := integral_map (μ := ρU) hmOS.aemeasurable (hf.measurable.comp
    ((measurable_pi_apply 0).prodMk ((measurable_pi_apply 2).sub
      (measurable_pi_apply 1)))).aestronglyMeasurable
  have hM2 := integral_map (μ := ρU) hmOS.aemeasurable (hf.measurable.comp
    ((measurable_pi_apply 0).prodMk ((measurable_pi_apply 1).sub
      (measurable_pi_apply 0)))).aestronglyMeasurable
  have hE1 : (∫ x, f (orderStatistic 0 x) (orderStatistic 2 x - orderStatistic 1 x) ∂ρU) =
      ∫ x, f (x 0) (x 2) ∂dirichletMeasure (fun _ : Fin 4 ↦ (1 : ℝ)) := by
    simpa only [show ∀ (v : Fin 4 → ℝ) (i : Fin 4),
        ((EuclideanSpace.equiv (Fin 4) ℝ).symm v).ofLp i = v i from fun _ _ ↦ rfl,
      (hsp _).1, (hsp _).2.2, id_eq] using hL.symm
  have hE2 : (∫ x, f (orderStatistic 0 x) (orderStatistic 1 x - orderStatistic 0 x) ∂ρU) =
      ∫ x, f (x 0) (x 1) ∂dirichletMeasure (fun _ : Fin 4 ↦ (1 : ℝ)) := by
    simpa only [show ∀ (v : Fin 4 → ℝ) (i : Fin 4),
        ((EuclideanSpace.equiv (Fin 4) ℝ).symm v).ofLp i = v i from fun _ _ ↦ rfl,
      (hsp _).1, (hsp _).2.1, id_eq] using hR.symm
  exact hM1.trans (hE1.trans (hdir.trans (hE2.symm.trans hM2.symm)))

/-- **Counterexample (b), adjacent vs. opposite correlation (`d = 3, m = 3`, uniform `U_0`)**:
`E[cos² d(V_1, V_0) cos² d(V_2, V_1)] - E[cos² d(V_1, V_0) cos² d(V_3, V_2)]`
equals `-(4 / 405) * (3 / (16 * π²))`. -/
theorem counterexample_d3_m3_cyclic_adj_sub_opp_corr {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Fin 4 → Ω → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) P) :
    (∫ ω, (Real.cos (sphereDist
        (sphereCyclicOrder 3 (by decide) (fun j ↦ U j ω) 1)
        (sphereCyclicOrder 3 (by decide) (fun j ↦ U j ω) 0))) ^ 2 *
      (Real.cos (sphereDist
        (sphereCyclicOrder 3 (by decide) (fun j ↦ U j ω) 2)
        (sphereCyclicOrder 3 (by decide) (fun j ↦ U j ω) 1))) ^ 2 ∂P) -
    (∫ ω, (Real.cos (sphereDist
        (sphereCyclicOrder 3 (by decide) (fun j ↦ U j ω) 1)
        (sphereCyclicOrder 3 (by decide) (fun j ↦ U j ω) 0))) ^ 2 *
      (Real.cos (sphereDist
        (sphereCyclicOrder 3 (by decide) (fun j ↦ U j ω) 3)
        (sphereCyclicOrder 3 (by decide) (fun j ↦ U j ω) 2))) ^ 2 ∂P) =
      -(4 / 405 : ℝ) * (3 / (16 * Real.pi ^ 2)) := by
  have : IsProbabilityMeasure (uniformMeasure (-1) 1) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  let ρZ4 := Measure.pi fun _ : Fin 4 ↦ uniformMeasure (-1) 1
  let μOS3 := (Measure.pi fun _ : Fin 3 ↦ uniformMeasure 0 1).map fun x k ↦ orderStatistic k x
  have hmOS : Measurable (fun x : Fin 3 → ℝ ↦ fun k : Fin 3 ↦ orderStatistic k x) := by fun_prop
  have : IsProbabilityMeasure μOS3 :=
    (Measure.isProbabilityMeasure_map_iff hmOS.aemeasurable).mpr inferInstance
  have hpi := hindep.hasLaw_pi hlaw
  let F (u : Fin 4 → Sph 3) : (Fin 4 → ℝ) × (Fin 3 → ℝ) :=
    (fun k : Fin 4 ↦ (sphereCyclicOrder 3 (by decide) u k : Euc 3) 0,
      fun j : Fin 3 ↦ orderStatistic j (fun i : Fin 3 ↦
        relAngleModTwoPi (sphericalTheta 3 (by decide) (u 0 : Euc 3))
          (sphericalTheta 3 (by decide) (u i.succ : Euc 3)) / (2 * Real.pi)))
  have hF1 : Measurable (fun u : Fin 4 → Sph 3 ↦
      fun k : Fin 4 ↦ (sphereCyclicOrder 3 (by decide) u k : Euc 3) 0) :=
    (Measurable.of_eval fun k ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.measurable.comp
        (measurable_subtype_coe.comp (measurable_pi_apply k))).comp
      (measurable_sphereCyclicOrder 3 (by decide))
  have hF : Measurable F := hF1.prodMk <| hmOS.comp <| Measurable.of_eval fun i ↦
    (measurable_relAngleModTwoPi.comp
      ((measurable_theta_eval 3 (by decide) 0).prodMk
        (measurable_theta_eval 3 (by decide) i.succ))).div_const (2 * Real.pi)
  have hcos_rel (α β : ℝ) : Real.cos (β - α) = Real.cos (relAngleModTwoPi α β) := by
    rw [relAngleModTwoPi_def]; split_ifs <;> simp [Real.cos_add_two_pi]
  have hcos_rel_sub (α β γ : ℝ) :
      Real.cos (γ - β) = Real.cos (relAngleModTwoPi α γ - relAngleModTwoPi α β) := by
    rw [relAngleModTwoPi_def, relAngleModTwoPi_def]; split_ifs
    · congr 1; ring
    · rw [show γ - α - (β - α + 2 * Real.pi) = (γ - β) - 2 * Real.pi by ring,
        Real.cos_sub_two_pi]
    · rw [show γ - α + 2 * Real.pi - (β - α) = (γ - β) + 2 * Real.pi by ring,
        Real.cos_add_two_pi]
    · congr 1; ring
  have hcos_V (u : Fin 4 → Sph 3) :
      Real.cos (sphereDist (sphereCyclicOrder 3 (by decide) u 1)
          (sphereCyclicOrder 3 (by decide) u 0)) =
        (F u).1 1 * (F u).1 0 + √(1 - ((F u).1 1) ^ 2) * √(1 - ((F u).1 0) ^ 2) *
          Real.cos (2 * Real.pi * (F u).2 0) ∧
      Real.cos (sphereDist (sphereCyclicOrder 3 (by decide) u 2)
          (sphereCyclicOrder 3 (by decide) u 1)) =
        (F u).1 2 * (F u).1 1 + √(1 - ((F u).1 2) ^ 2) * √(1 - ((F u).1 1) ^ 2) *
          Real.cos (2 * Real.pi * ((F u).2 1 - (F u).2 0)) ∧
      Real.cos (sphereDist (sphereCyclicOrder 3 (by decide) u 3)
          (sphereCyclicOrder 3 (by decide) u 2)) =
        (F u).1 3 * (F u).1 2 + √(1 - ((F u).1 3) ^ 2) * √(1 - ((F u).1 2) ^ 2) *
          Real.cos (2 * Real.pi * ((F u).2 2 - (F u).2 1)) := by
    have hsort := tuple_sort_comp_strictMono (f := fun x : ℝ ↦ x / (2 * Real.pi))
      (fun _ _ h ↦ div_lt_div_of_pos_right h Real.two_pi_pos) (fun i : Fin 3 ↦
        relAngleModTwoPi (sphericalTheta 3 (by decide) (u 0 : Euc 3))
          (sphericalTheta 3 (by decide) (u i.succ : Euc 3)))
    have hrel_os (k : Fin 3) :
        relAngleModTwoPi (sphericalTheta 3 (by decide) (u 0 : Euc 3))
          (sphericalTheta 3 (by decide) (sphereCyclicOrder 3 (by decide) u k.succ : Euc 3)) =
        2 * Real.pi * (F u).2 k := by
      simp only [F, sphereCyclicOrder_def, Fin.cons_succ, orderStatistic_def]
      change _ = 2 * Real.pi * (relAngleModTwoPi _ (sphericalTheta 3 _
        (u (Tuple.sort ((fun x : ℝ ↦ x / (2 * Real.pi)) ∘ _) k).succ : Euc 3)) / (2 * Real.pi))
      rw [hsort]; field_simp [Real.two_pi_pos.ne']
    have hrel0 : relAngleModTwoPi (sphericalTheta 3 (by decide) (u 0 : Euc 3))
        (sphericalTheta 3 (by decide) (sphereCyclicOrder 3 (by decide) u 1 : Euc 3)) =
        2 * Real.pi * (F u).2 0 := hrel_os 0
    have hrel1 : relAngleModTwoPi (sphericalTheta 3 (by decide) (u 0 : Euc 3))
        (sphericalTheta 3 (by decide) (sphereCyclicOrder 3 (by decide) u 2 : Euc 3)) =
        2 * Real.pi * (F u).2 1 := hrel_os 1
    have hrel2 : relAngleModTwoPi (sphericalTheta 3 (by decide) (u 0 : Euc 3))
        (sphericalTheta 3 (by decide) (sphereCyclicOrder 3 (by decide) u 3 : Euc 3)) =
        2 * Real.pi * (F u).2 2 := hrel_os 2
    refine ⟨?_, ?_, ?_⟩
    · rw [cos_sphereDist, inner_sphere3_eq,
        show sphereCyclicOrder 3 (by decide) u 0 = u 0 from rfl, hcos_rel, hrel0]; rfl
    · rw [cos_sphereDist, inner_sphere3_eq,
        hcos_rel_sub (sphericalTheta 3 (by decide) (u 0 : Euc 3)), hrel1, hrel0, ← mul_sub]
    · rw [cos_sphereDist, inner_sphere3_eq,
        hcos_rel_sub (sphericalTheta 3 (by decide) (u 0 : Euc 3)), hrel2, hrel1, ← mul_sub]
  let Φadj (p : (Fin 4 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
    (p.1 1 * p.1 0 + √(1 - p.1 1 ^ 2) * √(1 - p.1 0 ^ 2) * Real.cos (2 * Real.pi * p.2 0)) ^ 2 *
      (p.1 2 * p.1 1 + √(1 - p.1 2 ^ 2) * √(1 - p.1 1 ^ 2) *
        Real.cos (2 * Real.pi * (p.2 1 - p.2 0))) ^ 2
  let Φopp (p : (Fin 4 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
    (p.1 1 * p.1 0 + √(1 - p.1 1 ^ 2) * √(1 - p.1 0 ^ 2) * Real.cos (2 * Real.pi * p.2 0)) ^ 2 *
      (p.1 3 * p.1 2 + √(1 - p.1 3 ^ 2) * √(1 - p.1 2 ^ 2) *
        Real.cos (2 * Real.pi * (p.2 2 - p.2 1))) ^ 2
  have htr {Φ : (Fin 4 → ℝ) × (Fin 3 → ℝ) → ℝ} (hΦ : Measurable Φ) :
      ∫ ω, Φ (F fun j ↦ U j ω) ∂P = ∫ p, Φ p ∂(ρZ4.prod μOS3) := by
    have h1 := integral_map hpi.aemeasurable (hΦ.comp hF).aestronglyMeasurable
    have h2 := integral_map (μ := Measure.pi fun _ : Fin 4 ↦ uniformSphereMeasure (Euc 3))
      hF.aemeasurable hΦ.aestronglyMeasurable
    rw [hpi.map_eq] at h1; rw [map_sphere3_cyclic_coords] at h2
    exact h1.symm.trans h2.symm
  have hbd16 {i₁ i₂ j₁ j₂ : Fin 4} {g₁ g₂ : (Fin 3 → ℝ) → ℝ} (hg₁ : Measurable g₁)
      (hg₂ : Measurable g₂) :
      Integrable (fun p : (Fin 4 → ℝ) × (Fin 3 → ℝ) ↦
        (p.1 i₁ * p.1 i₂ + √(1 - p.1 i₁ ^ 2) * √(1 - p.1 i₂ ^ 2) * Real.cos (g₁ p.2)) ^ 2 *
        (p.1 j₁ * p.1 j₂ + √(1 - p.1 j₁ ^ 2) * √(1 - p.1 j₂ ^ 2) * Real.cos (g₂ p.2)) ^ 2)
        (ρZ4.prod μOS3) := by
    refine Integrable.of_bound (by fun_prop) 16 ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_pi_mem_Ioc_uniform (by norm_num))]
      with ⟨z, y⟩ hz
    rw [Real.norm_eq_abs, abs_mul]
    have hle1 : |(z i₁ * z i₂ + √(1 - z i₁ ^ 2) * √(1 - z i₂ ^ 2) * Real.cos (g₁ y)) ^ 2| ≤ 4 :=
      (abs_sq_inner_le (hz i₁) (hz i₂)).trans <| by
        nlinarith [Real.abs_cos_le_one (g₁ y), abs_nonneg (Real.cos (g₁ y))]
    have hle2 : |(z j₁ * z j₂ + √(1 - z j₁ ^ 2) * √(1 - z j₂ ^ 2) * Real.cos (g₂ y)) ^ 2| ≤ 4 :=
      (abs_sq_inner_le (hz j₁) (hz j₂)).trans <| by
        nlinarith [Real.abs_cos_le_one (g₂ y), abs_nonneg (Real.cos (g₂ y))]
    nlinarith [abs_nonneg ((z i₁ * z i₂ + √(1 - z i₁ ^ 2) * √(1 - z i₂ ^ 2) * Real.cos (g₁ y)) ^ 2),
      abs_nonneg ((z j₁ * z j₂ + √(1 - z j₁ ^ 2) * √(1 - z j₂ ^ 2) * Real.cos (g₂ y)) ^ 2)]
  have hEadj : (∫ ω, (Real.cos (sphereDist
        (sphereCyclicOrder 3 (by decide) (fun j ↦ U j ω) 1)
        (sphereCyclicOrder 3 (by decide) (fun j ↦ U j ω) 0))) ^ 2 *
      (Real.cos (sphereDist
        (sphereCyclicOrder 3 (by decide) (fun j ↦ U j ω) 2)
        (sphereCyclicOrder 3 (by decide) (fun j ↦ U j ω) 1))) ^ 2 ∂P) =
      ∫ y, (1 / 45 + (4 / 135) * (Real.cos (2 * Real.pi * y 0) ^ 2 +
          Real.cos (2 * Real.pi * (y 1 - y 0)) ^ 2) +
        (32 / 135) * (Real.cos (2 * Real.pi * y 0) ^ 2 *
          Real.cos (2 * Real.pi * (y 1 - y 0)) ^ 2)) ∂μOS3 := by
    have hcongr : (fun ω ↦ (Real.cos (sphereDist
          (sphereCyclicOrder 3 (by decide) (fun j ↦ U j ω) 1)
          (sphereCyclicOrder 3 (by decide) (fun j ↦ U j ω) 0))) ^ 2 *
        (Real.cos (sphereDist
          (sphereCyclicOrder 3 (by decide) (fun j ↦ U j ω) 2)
          (sphereCyclicOrder 3 (by decide) (fun j ↦ U j ω) 1))) ^ 2) =
        fun ω ↦ Φadj (F fun j ↦ U j ω) := funext fun ω ↦ by
      obtain ⟨h1, h2, _⟩ := hcos_V (fun j ↦ U j ω); simp [Φadj, h1, h2]
    rw [hcongr, htr (by unfold Φadj; fun_prop)]
    dsimp only [Φadj]
    rw [integral_prod_symm _ (hbd16 (g₁ := fun y ↦ 2 * Real.pi * y 0)
      (g₂ := fun y ↦ 2 * Real.pi * (y 1 - y 0)) (by fun_prop) (by fun_prop))]
    dsimp only
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ integral_z_adj _ _)
  have hEopp : (∫ ω, (Real.cos (sphereDist
        (sphereCyclicOrder 3 (by decide) (fun j ↦ U j ω) 1)
        (sphereCyclicOrder 3 (by decide) (fun j ↦ U j ω) 0))) ^ 2 *
      (Real.cos (sphereDist
        (sphereCyclicOrder 3 (by decide) (fun j ↦ U j ω) 3)
        (sphereCyclicOrder 3 (by decide) (fun j ↦ U j ω) 2))) ^ 2 ∂P) =
      ∫ y, (1 / 81 + (4 / 81) * (Real.cos (2 * Real.pi * y 0) ^ 2 +
          Real.cos (2 * Real.pi * (y 1 - y 0)) ^ 2) +
        (16 / 81) * (Real.cos (2 * Real.pi * y 0) ^ 2 *
          Real.cos (2 * Real.pi * (y 1 - y 0)) ^ 2)) ∂μOS3 := by
    have hcongr : (fun ω ↦ (Real.cos (sphereDist
          (sphereCyclicOrder 3 (by decide) (fun j ↦ U j ω) 1)
          (sphereCyclicOrder 3 (by decide) (fun j ↦ U j ω) 0))) ^ 2 *
        (Real.cos (sphereDist
          (sphereCyclicOrder 3 (by decide) (fun j ↦ U j ω) 3)
          (sphereCyclicOrder 3 (by decide) (fun j ↦ U j ω) 2))) ^ 2) =
        fun ω ↦ Φopp (F fun j ↦ U j ω) := funext fun ω ↦ by
      obtain ⟨h1, _, h3⟩ := hcos_V (fun j ↦ U j ω); simp [Φopp, h1, h3]
    rw [hcongr, htr (by unfold Φopp; fun_prop)]
    dsimp only [Φopp]
    rw [integral_prod_symm _ (hbd16 (g₁ := fun y ↦ 2 * Real.pi * y 0)
        (g₂ := fun y ↦ 2 * Real.pi * (y 2 - y 1)) (by fun_prop) (by fun_prop))]
    dsimp only
    rw [integral_congr_ae (Filter.Eventually.of_forall fun y ↦ integral_z_opp _ _)]
    exact integral_orderStat3_spacing_swap (f := fun a b ↦
      1 / 81 + (4 / 81) * (Real.cos (2 * Real.pi * a) ^ 2 + Real.cos (2 * Real.pi * b) ^ 2) +
        (16 / 81) * (Real.cos (2 * Real.pi * a) ^ 2 * Real.cos (2 * Real.pi * b) ^ 2)) (by fun_prop)
  have hint_os (a b c : ℝ) : Integrable (fun y : Fin 3 → ℝ ↦
      a + b * (Real.cos (2 * Real.pi * y 0) ^ 2 + Real.cos (2 * Real.pi * (y 1 - y 0)) ^ 2) +
        c * (Real.cos (2 * Real.pi * y 0) ^ 2 * Real.cos (2 * Real.pi * (y 1 - y 0)) ^ 2)) μOS3 :=
    Integrable.of_bound (by fun_prop) (|a| + 2 * |b| + |c|) <|
      Filter.Eventually.of_forall fun y ↦ by
        have hc0 : Real.cos (2 * Real.pi * y 0) ^ 2 ≤ 1 := by
          nlinarith [abs_le.mp (Real.abs_cos_le_one (2 * Real.pi * y 0))]
        have hc1 : Real.cos (2 * Real.pi * (y 1 - y 0)) ^ 2 ≤ 1 := by
          nlinarith [abs_le.mp (Real.abs_cos_le_one (2 * Real.pi * (y 1 - y 0)))]
        rw [Real.norm_eq_abs]
        refine (abs_add_le _ _).trans
          (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
        · rw [abs_mul, abs_of_nonneg (a := Real.cos (2 * Real.pi * y 0) ^ 2 + _) (by positivity)]
          nlinarith [abs_nonneg b]
        · rw [abs_mul, abs_of_nonneg (a := Real.cos (2 * Real.pi * y 0) ^ 2 * _) (by positivity)]
          have h01 : Real.cos (2 * Real.pi * y 0) ^ 2 *
              Real.cos (2 * Real.pi * (y 1 - y 0)) ^ 2 ≤ 1 := by
            nlinarith [sq_nonneg (Real.cos (2 * Real.pi * y 0)),
              sq_nonneg (Real.cos (2 * Real.pi * (y 1 - y 0)))]
          nlinarith [abs_nonneg c]
  rw [hEadj, hEopp, ← integral_sub (hint_os _ _ _) (hint_os _ _ _)]
  have hsub : (fun y : Fin 3 → ℝ ↦
      (1 / 45 + (4 / 135) * (Real.cos (2 * Real.pi * y 0) ^ 2 +
          Real.cos (2 * Real.pi * (y 1 - y 0)) ^ 2) +
        (32 / 135) * (Real.cos (2 * Real.pi * y 0) ^ 2 *
          Real.cos (2 * Real.pi * (y 1 - y 0)) ^ 2)) -
      (1 / 81 + (4 / 81) * (Real.cos (2 * Real.pi * y 0) ^ 2 +
          Real.cos (2 * Real.pi * (y 1 - y 0)) ^ 2) +
        (16 / 81) * (Real.cos (2 * Real.pi * y 0) ^ 2 *
          Real.cos (2 * Real.pi * (y 1 - y 0)) ^ 2))) =
      fun y ↦ (4 / 405 : ℝ) * (Real.cos (4 * Real.pi * y 0) *
        Real.cos (4 * Real.pi * (y 1 - y 0))) := by
    ext y
    have h1 : Real.cos (4 * Real.pi * y 0) = 2 * Real.cos (2 * Real.pi * y 0) ^ 2 - 1 := by
      rw [show 4 * Real.pi * y 0 = 2 * (2 * Real.pi * y 0) by ring, Real.cos_two_mul]
    have h2 : Real.cos (4 * Real.pi * (y 1 - y 0)) =
        2 * Real.cos (2 * Real.pi * (y 1 - y 0)) ^ 2 - 1 := by
      rw [show 4 * Real.pi * (y 1 - y 0) = 2 * (2 * Real.pi * (y 1 - y 0)) by ring,
        Real.cos_two_mul]
    rw [h1, h2]; ring
  rw [hsub, integral_const_mul,
    integral_orderStat3_eq (g := fun x y ↦ Real.cos (4 * Real.pi * x) *
      Real.cos (4 * Real.pi * (y - x))) (by fun_prop)
      ⟨1, fun x y ↦ by
        rw [abs_mul]
        nlinarith [Real.abs_cos_le_one (4 * Real.pi * x),
          Real.abs_cos_le_one (4 * Real.pi * (y - x)),
          abs_nonneg (Real.cos (4 * Real.pi * x)),
          abs_nonneg (Real.cos (4 * Real.pi * (y - x)))]⟩]
  have h4pi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  have hsin4 : Real.sin (4 * Real.pi) = 0 := by
    simpa using Real.sin_nat_mul_pi 4
  have hcos4 : Real.cos (4 * Real.pi) = 1 := by
    rw [show 4 * Real.pi = 2 * Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_two_pi]
  have hinner (x : ℝ) :
      (∫ y in x..1, (1 - y) * (Real.cos (4 * Real.pi * x) * Real.cos (4 * Real.pi * (y - x)))) =
        Real.cos (4 * Real.pi * x) * ((1 - Real.cos (4 * Real.pi * x)) / (4 * Real.pi) ^ 2) := by
    rw [show (fun y ↦ (1 - y) * (Real.cos (4 * Real.pi * x) * Real.cos (4 * Real.pi * (y - x)))) =
        fun y ↦ Real.cos (4 * Real.pi * x) * ((1 - y) * Real.cos (4 * Real.pi * (y - x))) by
          ext y; ring,
      intervalIntegral.integral_const_mul, integral_sub_mul_cos_eq h4pi hsin4 hcos4]
  simp_rw [hinner]
  have hderiv (x : ℝ) (_ : x ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun x ↦ (Real.sin (4 * Real.pi * x) / (4 * Real.pi) - x / 2 -
          Real.sin (8 * Real.pi * x) / (16 * Real.pi)) / (4 * Real.pi) ^ 2)
        (Real.cos (4 * Real.pi * x) *
          ((1 - Real.cos (4 * Real.pi * x)) / (4 * Real.pi) ^ 2)) x := by
    have ha4 : HasDerivAt (fun x ↦ 4 * Real.pi * x) (4 * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (4 * Real.pi)
    have ha8 : HasDerivAt (fun x ↦ 8 * Real.pi * x) (8 * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (8 * Real.pi)
    refine ((((ha4.sin.div_const (4 * Real.pi)).sub ((hasDerivAt_id x).div_const 2)).sub
      (ha8.sin.div_const (16 * Real.pi))).div_const ((4 * Real.pi) ^ 2)).congr_deriv ?_
    rw [show Real.cos (8 * Real.pi * x) = 2 * Real.cos (4 * Real.pi * x) ^ 2 - 1 by
      rw [show 8 * Real.pi * x = 2 * (4 * Real.pi * x) by ring, Real.cos_two_mul]]
    field_simp [Real.pi_pos.ne']; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x ↦ Real.cos (4 * Real.pi * x) *
      ((1 - Real.cos (4 * Real.pi * x)) / (4 * Real.pi) ^ 2)).intervalIntegrable 0 1)]
  have hsin8 : Real.sin (8 * Real.pi) = 0 := by
    simpa using Real.sin_nat_mul_pi 8
  simp only [mul_one, mul_zero, hsin4, hsin8, Real.sin_zero, zero_div, zero_sub, sub_zero]
  field_simp [Real.pi_pos.ne']; ring

/-- **Counterexample (b), failure of literal 1-cycle / full exchangeability (`d = 3, m = 3`)**:
even with uniform random `U_0`, there exists a full 4-cycle `σ ∈ Cyc(4)` (`(0 1 3 2)`) that does
not preserve the law of consecutive geodesic distances `(d(V_{k+1}, V_k))_{k : Fin 4}`. -/
theorem counterexample_d3_m3_cyclic_not_oneCycle_invariant {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Fin 4 → Ω → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) P) :
    ∃ σ : Equiv.Perm (Fin 4), σ.IsCycle ∧ σ.support = Finset.univ ∧
      P.map (fun ω (k : Fin 4) ↦
          sphereDist
            (sphereCyclicOrder 3 (by decide) (fun j ↦ U j ω) (σ k + 1))
            (sphereCyclicOrder 3 (by decide) (fun j ↦ U j ω) (σ k))) ≠
        P.map (fun ω (k : Fin 4) ↦
          sphereDist
            (sphereCyclicOrder 3 (by decide) (fun j ↦ U j ω) (k + 1))
            (sphereCyclicOrder 3 (by decide) (fun j ↦ U j ω) k)) := by
  let σ : Equiv.Perm (Fin 4) :=
    { toFun := ![1, 3, 0, 2], invFun := ![2, 0, 3, 1],
      left_inv := fun x ↦ by fin_cases x <;> rfl,
      right_inv := fun x ↦ by fin_cases x <;> rfl }
  have hcyc : σ.IsCycle := ⟨0, by simp [σ], fun y _ ↦ by
    fin_cases y
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨2, rfl⟩⟩
  have hsupp : σ.support = Finset.univ := by
    ext i; simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]; fin_cases i <;> simp [σ]
  refine ⟨σ, hcyc, hsupp, fun heq ↦ ?_⟩
  have hmV : AEMeasurable (fun ω ↦ sphereCyclicOrder 3 (by decide) (fun j ↦ U j ω)) P :=
    (measurable_sphereCyclicOrder 3 (by decide) (m := 3)).comp_aemeasurable
      (hindep.hasLaw_pi hlaw).aemeasurable
  have hmD : AEMeasurable (fun ω (k : Fin 4) ↦ sphereDist
      (sphereCyclicOrder 3 (by decide) (fun j ↦ U j ω) (k + 1))
      (sphereCyclicOrder 3 (by decide) (fun j ↦ U j ω) k)) P :=
    AEMeasurable.of_eval fun k ↦ aemeasurable_sphereDist_pair
      ((measurable_pi_apply (k + 1)).comp_aemeasurable hmV)
      ((measurable_pi_apply k).comp_aemeasurable hmV)
  have hint1 := integral_eval_eq_of_map_comp hmD (idx := σ) heq
    (((Real.continuous_cos.measurable.comp (measurable_pi_apply 0)).pow_const 2).mul
      ((Real.continuous_cos.measurable.comp (measurable_pi_apply 1)).pow_const 2))
  have hint2 := integral_eval_eq_of_map_comp hmD (idx := fun k ↦ k + 1)
    (sphere_cyclic_distances_shiftInvariant 3 (by decide) hindep hlaw (1 : Fin 4))
    (((Real.continuous_cos.measurable.comp (measurable_pi_apply 0)).pow_const 2).mul
      ((Real.continuous_cos.measurable.comp (measurable_pi_apply 2)).pow_const 2))
  simp only [Pi.mul_apply, Function.comp_apply, show σ 0 = 1 from rfl, show σ 1 = 3 from rfl,
    show (0 : Fin 4) + 1 = 1 from rfl, show (1 : Fin 4) + 1 = 2 from rfl,
    show (2 : Fin 4) + 1 = 3 from rfl, show (3 : Fin 4) + 1 = 0 from rfl] at hint1 hint2
  have hdiff := counterexample_d3_m3_cyclic_adj_sub_opp_corr hindep hlaw
  rw [hint1.symm.trans hint2, sub_self] at hdiff
  have hpos : 0 < (4 / 405 : ℝ) * (3 / (16 * Real.pi ^ 2)) := by positivity
  linarith

end CyclicCounterexample

end Papers.arxiv_2406_09886
