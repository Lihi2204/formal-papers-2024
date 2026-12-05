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
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.OrderStatistic.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Probability.Distributions.UniformSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.OrderStatistic.Joint

/-!
# Deterministic-Origin Counterexample (`d = 3, m = 3`) to Spherical Distance Stationarity

Shared integration helpers on $\mathbb{S}^2$ (`Euc 3`) and counterexample showing that for `d = 3`,
`m = 3`, and deterministic basepoint `O = e_0 = (1, 0, 0) ∈ S²`, the consecutive geodesic distances
between lexicographic order statistics are not even cyclically shift-invariant
(`E[cos d(U_{3:1}, e_0)] = 0 < E[cos d(U_{3:2}, U_{3:1})]`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Set Finset Real TauCeti TauCeti.Probability
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2406_09886

local notation:max "Euc " d:arg => EuclideanSpace ℝ (Fin d)
local notation:max "Sph " d:arg => sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-! ### Shared `S²` integration and order-statistic helpers -/

section Sphere3Helpers

theorem ae_pi_mem_Ioc_uniform {n : ℕ} {a b : ℝ} (hab : a < b) :
    ∀ᵐ z ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure a b), ∀ i, z i ∈ Set.Ioc a b := by
  have : IsProbabilityMeasure (uniformMeasure a b) := isProbabilityMeasure_uniformMeasure hab
  exact ae_all_iff.mpr fun i ↦
    (measurePreserving_eval (fun _ ↦ uniformMeasure a b) i).quasiMeasurePreserving.ae
      ae_mem_Ioc_uniformMeasure

theorem cont_int_u {f : ℝ → ℝ} (hf : Continuous f) : Integrable f (uniformMeasure (-1) 1) :=
  integrable_uniformMeasure (hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)

theorem integral_odd_u {f : ℝ → ℝ} (hf : ∀ z, f (-z) = -f z) :
    ∫ z, f z ∂uniformMeasure (-1) 1 = 0 := by
  rw [integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1), smul_eq_mul]
  have h1 : (∫ x in (-1 : ℝ)..1, f (-x)) = ∫ x in (-1 : ℝ)..1, f x := by simp
  have h2 : (∫ x in (-1 : ℝ)..1, f (-x)) = -(∫ x in (-1 : ℝ)..1, f x) := by
    simp_rw [hf, intervalIntegral.integral_neg]
  rw [show (∫ x in (-1 : ℝ)..1, f x) = 0 by linarith, mul_zero]

theorem integral_even_pow_u (k : ℕ) :
    ∫ z : ℝ, z ^ (2 * k) ∂uniformMeasure (-1) 1 = 1 / (2 * (k : ℝ) + 1) := by
  rw [integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1), smul_eq_mul, integral_pow,
    one_pow, Odd.neg_one_pow ⟨k, rfl⟩]
  push_cast; field_simp

theorem abs_sq_inner_le {a b c : ℝ} (ha : a ∈ Set.Ioc (-1 : ℝ) 1)
    (hb : b ∈ Set.Ioc (-1 : ℝ) 1) :
    |(a * b + √(1 - a ^ 2) * √(1 - b ^ 2) * c) ^ 2| ≤ (1 + |c|) ^ 2 := by
  have ha1 : |a| ≤ 1 := abs_le.mpr ⟨ha.1.le, ha.2⟩
  have hb1 : |b| ≤ 1 := abs_le.mpr ⟨hb.1.le, hb.2⟩
  have hsa : √(1 - a ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [ha.1, ha.2])
  have hsb : √(1 - b ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [hb.1, hb.2])
  have htri : |a * b + √(1 - a ^ 2) * √(1 - b ^ 2) * c| ≤ 1 + |c| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]
    · rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
      have hss : √(1 - a ^ 2) * √(1 - b ^ 2) ≤ 1 := by
        nlinarith [Real.sqrt_nonneg (1 - a ^ 2), Real.sqrt_nonneg (1 - b ^ 2)]
      nlinarith [abs_nonneg c]
  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) htri 2

theorem sphere3_coord0_eq_cos_phi (u : Sph 3) :
    (u : Euc 3) 0 = Real.cos (sphericalPhi 3 (by decide) (u : Euc 3) 0) := by
  have h := eq_mul_cos_sphericalPhi 3 (by decide) (u : Euc 3) 0
  have hemp : (Finset.univ.filter fun j : Fin 1 ↦ j.1 < 0) = ∅ := by ext j; simp
  simpa [norm_eq_of_mem_sphere u, hemp] using h

theorem inner_sphere3_eq (u v : Sph 3) :
    ⟪(u : Euc 3), (v : Euc 3)⟫_ℝ =
      (u : Euc 3) 0 * (v : Euc 3) 0 +
        √(1 - ((u : Euc 3) 0) ^ 2) * √(1 - ((v : Euc 3) 0) ^ 2) *
          Real.cos (sphericalTheta 3 (by decide) (u : Euc 3) -
            sphericalTheta 3 (by decide) (v : Euc 3)) := by
  have hsin (w : Sph 3) :
      Real.sin (sphericalPhi 3 (by decide) (w : Euc 3) 0) = √(1 - ((w : Euc 3) 0) ^ 2) := by
    rw [sphere3_coord0_eq_cos_phi w, ← Real.sin_sq,
      Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc (sphericalPhi_mem_Icc 3 (by decide) _ 0))]
  have h := inner_eq_spherical_sum 3 (by decide) (u : Euc 3) (v : Euc 3)
  dsimp only [Nat.reduceSub] at h
  have hemp : (Finset.univ.filter fun j : Fin 1 ↦ j.1 < (0 : Fin 1).1) = ∅ := by ext j; simp
  simp only [norm_eq_of_mem_sphere, one_mul, Fin.sum_univ_one, Fin.prod_univ_one, hemp,
    Finset.prod_empty, mul_one, ← sphere3_coord0_eq_cos_phi, hsin] at h
  linarith

theorem map_sphere3_coord_prod_theta :
    (uniformSphereMeasure (Euc 3)).map
        (fun u : Sph 3 ↦ ((u : Euc 3) 0, sphericalTheta 3 (by decide) (u : Euc 3))) =
      (uniformMeasure (-1) 1).prod (uniformMeasure 0 (2 * Real.pi)) := by
  have : IsProbabilityMeasure (uniformMeasure 0 (2 * Real.pi)) :=
    isProbabilityMeasure_uniformMeasure Real.two_pi_pos
  have hmf : Measurable (fun f : Fin 1 → ℝ ↦ Real.cos (f 0)) :=
    Real.continuous_cos.measurable.comp (measurable_pi_apply 0)
  have hmφ : Measurable (fun u : Sph 3 ↦ sphericalPhi 3 (by decide) (u : Euc 3)) :=
    (measurable_sphericalPhi 3 (by decide)).comp measurable_subtype_coe
  have hmu : Measurable (fun u : Sph 3 ↦ (sphericalPhi 3 (by decide) (u : Euc 3),
      sphericalTheta 3 (by decide) (u : Euc 3))) :=
    hmφ.prodMk ((measurable_sphericalTheta 3 (by decide)).comp measurable_subtype_coe)
  have h := congrArg (Measure.map (Prod.map (fun f : Fin 1 → ℝ ↦ Real.cos (f 0)) id))
    (map_sphericalPhi_prod_sphericalTheta_uniformSphere 3 (by decide))
  rw [Measure.map_map (hmf.prodMap measurable_id) hmu,
    ← Measure.map_prod_map _ _ hmf measurable_id, Measure.map_id, Measure.map_map hmf hmφ] at h
  have harch : (uniformSphereMeasure (Euc 3)).map (fun u : Sph 3 ↦ (u : Euc 3) 0) =
      uniformMeasure (-1) 1 := by
    have hv : ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Euc 3)‖ = 1 := by simp
    simpa [EuclideanSpace.inner_single_left] using
      ProbabilityTheory.map_inner_uniformSphereMeasure_of_finrank_eq_three (E := Euc 3) (by simp) hv
  rw [show (Prod.map (fun f : Fin 1 → ℝ ↦ Real.cos (f 0)) id ∘
        fun u : Sph 3 ↦ (sphericalPhi 3 (by decide) (u : Euc 3),
          sphericalTheta 3 (by decide) (u : Euc 3))) =
      fun u : Sph 3 ↦ ((u : Euc 3) 0, sphericalTheta 3 (by decide) (u : Euc 3)) by
        ext u <;> simp [sphere3_coord0_eq_cos_phi],
    show ((fun f : Fin 1 → ℝ ↦ Real.cos (f 0)) ∘
        fun u : Sph 3 ↦ sphericalPhi 3 (by decide) (u : Euc 3)) =
      fun u : Sph 3 ↦ (u : Euc 3) 0 by ext u; simp [sphere3_coord0_eq_cos_phi], harch] at h
  exact h

theorem map_pi_sphere3_coord_theta (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ uniformSphereMeasure (Euc 3)).map
        (fun u : Fin n → Sph 3 ↦
          (fun i ↦ (u i : Euc 3) 0, fun i ↦ sphericalTheta 3 (by decide) (u i : Euc 3))) =
      (Measure.pi fun _ : Fin n ↦ uniformMeasure (-1) 1).prod
        (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 (2 * Real.pi)) := by
  have : IsProbabilityMeasure (uniformMeasure (-1) 1) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  have : IsProbabilityMeasure (uniformMeasure 0 (2 * Real.pi)) :=
    isProbabilityMeasure_uniformMeasure Real.two_pi_pos
  have hf : Measurable (fun u : Sph 3 ↦
      ((u : Euc 3) 0, sphericalTheta 3 (by decide) (u : Euc 3))) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.measurable.comp
      measurable_subtype_coe).prodMk
      ((measurable_sphericalTheta 3 (by decide)).comp measurable_subtype_coe)
  have hpi : (Measure.pi fun _ : Fin n ↦ uniformSphereMeasure (Euc 3)).map
        (fun u i ↦ ((u i : Euc 3) 0, sphericalTheta 3 (by decide) (u i : Euc 3))) =
      Measure.pi fun _ : Fin n ↦ (uniformMeasure (-1) 1).prod (uniformMeasure 0 (2 * Real.pi)) := by
    rw [Measure.pi_map_pi (f := fun _ (u : Sph 3) ↦
        ((u : Euc 3) 0, sphericalTheta 3 (by decide) (u : Euc 3))) fun _ ↦ hf.aemeasurable]
    simp_rw [map_sphere3_coord_prod_theta]
  have hmp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ ↦ uniformMeasure (-1) 1) (fun _ ↦ uniformMeasure 0 (2 * Real.pi))
  have hm_pi : Measurable (fun u : Fin n → Sph 3 ↦ fun i ↦
      ((u i : Euc 3) 0, sphericalTheta 3 (by decide) (u i : Euc 3))) :=
    Measurable.of_eval fun i ↦ hf.comp (measurable_pi_apply i)
  rw [← hmp.map_eq, ← hpi, Measure.map_map hmp.measurable hm_pi]; rfl

theorem measurable_pi_prod_perm {n : ℕ} {β : Type*} [MeasurableSpace β]
    (τ : β → Equiv.Perm (Fin n)) (hτ : ∀ σ, MeasurableSet {b | τ b = σ}) :
    Measurable (fun p : (Fin n → ℝ) × β ↦ (fun k ↦ p.1 (τ p.2 k), p.2)) := by
  refine (Measurable.of_eval fun k s hs ↦ ?_).prodMk measurable_snd
  rw [show (fun p : (Fin n → ℝ) × β ↦ p.1 (τ p.2 k)) ⁻¹' s =
      ⋃ σ : Equiv.Perm (Fin n), {p | τ p.2 = σ} ∩ {p | p.1 (σ k) ∈ s} by ext ⟨z, b⟩; simp]
  exact MeasurableSet.iUnion fun σ ↦
    ((hτ σ).preimage measurable_snd).inter (((measurable_pi_apply (σ k)).comp measurable_fst) hs)

theorem map_pi_prod_perm {n : ℕ} {β : Type*} [MeasurableSpace β]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (μ₂ : Measure β) [IsProbabilityMeasure μ₂]
    (τ : β → Equiv.Perm (Fin n)) (hτ : ∀ σ, MeasurableSet {b | τ b = σ}) :
    ((Measure.pi fun _ : Fin n ↦ ν).prod μ₂).map
        (fun p : (Fin n → ℝ) × β ↦ (fun k ↦ p.1 (τ p.2 k), p.2)) =
      (Measure.pi fun _ : Fin n ↦ ν).prod μ₂ := by
  let ρZ := Measure.pi fun _ : Fin n ↦ ν
  have hm := measurable_pi_prod_perm τ hτ
  refine (Measure.prod_eq fun s r hs hr ↦ ?_).symm
  rw [Measure.map_apply hm (hs.prod hr), Measure.prod_apply_symm (hm (hs.prod hr))]
  have hsec (b : β) :
      ρZ ((fun z ↦ (z, b)) ⁻¹' ((fun p : (Fin n → ℝ) × β ↦ (fun k ↦ p.1 (τ p.2 k), p.2)) ⁻¹'
        (s ×ˢ r))) = r.indicator (fun _ ↦ ρZ s) b := by
    by_cases hb : b ∈ r
    · rw [Set.indicator_of_mem hb]
      have hmp := measurePreserving_pi_comp_equiv ν (τ b)
      rw [show (fun z ↦ (z, b)) ⁻¹' _ = (fun z ↦ z ∘ τ b) ⁻¹' s by
            ext z; exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, hb⟩⟩,
        ← Measure.map_apply hmp.measurable hs, hmp.map_eq]
    · rw [Set.indicator_of_notMem hb,
        show (fun z ↦ (z, b)) ⁻¹' _ = ∅ by ext z; simp [hb], measure_empty]
  refine (lintegral_congr hsec).trans ?_
  rw [lintegral_indicator_const hr, mul_comm]

theorem integral_orderStat3_eq {g : ℝ → ℝ → ℝ}
    (hg : Continuous fun p : ℝ × ℝ ↦ g p.1 p.2) (hbdd : ∃ C : ℝ, ∀ x y, |g x y| ≤ C) :
    ∫ y, g (y 0) (y 1) ∂((Measure.pi fun _ : Fin 3 ↦ uniformMeasure 0 1).map
        fun x k ↦ orderStatistic k x) =
      6 * ∫ x in (0 : ℝ)..1, ∫ y in x..1, (1 - y) * g x y := by
  have : NullSingletonClass (uniformMeasure 0 1) := by
    have := ProbabilityTheory.isAtomless_uniformMeasure zero_lt_one; infer_instance
  let μU := uniformMeasure 0 1
  rw [map_orderStatistics_pi, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, integral_smul_measure,
    ENNReal.toReal_natCast, show ((3 : ℕ).factorial : ℝ) = 6 by norm_num]; congr 1
  have hm3 : Measurable (fun p : ℝ × ℝ × ℝ ↦ (![p.1, p.2.1, p.2.2] : Fin 3 → ℝ)) :=
    Measurable.of_eval fun i ↦ by fin_cases i <;> fun_prop
  have hprod3 : (μU.prod (μU.prod μU)).map (fun p : ℝ × ℝ × ℝ ↦ ![p.1, p.2.1, p.2.2]) =
      Measure.pi fun _ : Fin 3 ↦ μU := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply hm3 (MeasurableSet.univ_pi hs),
      show (fun p : ℝ × ℝ × ℝ ↦ (![p.1, p.2.1, p.2.2] : Fin 3 → ℝ)) ⁻¹' Set.univ.pi s =
        s 0 ×ˢ (s 1 ×ˢ s 2) by ext ⟨a, b, c⟩; simp [Fin.forall_fin_succ],
      Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_three, mul_assoc]
  have hind_m : AEStronglyMeasurable
      ({y : Fin 3 → ℝ | StrictMono y}.indicator fun y ↦ g (y 0) (y 1))
      ((μU.prod (μU.prod μU)).map fun p : ℝ × ℝ × ℝ ↦ ![p.1, p.2.1, p.2.2]) :=
    ((hg.comp ((continuous_apply 0).prodMk (continuous_apply 1))).measurable.indicator
      measurableSet_setOf_strictMono).aestronglyMeasurable
  rw [← integral_indicator measurableSet_setOf_strictMono, ← hprod3,
    integral_map hm3.aemeasurable hind_m]
  have hsm (a b c : ℝ) : StrictMono (![a, b, c] : Fin 3 → ℝ) ↔ a < b ∧ b < c :=
    ⟨fun h ↦ ⟨h (by decide : (0 : Fin 3) < 1), h (by decide : (1 : Fin 3) < 2)⟩,
      fun ⟨h1, h2⟩ i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all; linarith⟩
  rw [show (fun p : ℝ × ℝ × ℝ ↦
        {y : Fin 3 → ℝ | StrictMono y}.indicator (fun y ↦ g (y 0) (y 1)) ![p.1, p.2.1, p.2.2]) =
      fun p : ℝ × ℝ × ℝ ↦ if p.1 < p.2.1 ∧ p.2.1 < p.2.2 then g p.1 p.2.1 else 0 by
        ext ⟨a, b, c⟩; by_cases h : a < b ∧ b < c <;> simp [Set.indicator, hsm, h]]
  obtain ⟨C, hC⟩ := hbdd
  have hm : Measurable (fun p : ℝ × ℝ × ℝ ↦
      if p.1 < p.2.1 ∧ p.2.1 < p.2.2 then g p.1 p.2.1 else 0) :=
    Measurable.ite ((measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd)).inter
      (measurableSet_lt (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)))
      (hg.measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
      measurable_const
  have hint3 : Integrable (fun p : ℝ × ℝ × ℝ ↦
      if p.1 < p.2.1 ∧ p.2.1 < p.2.2 then g p.1 p.2.1 else 0) (μU.prod (μU.prod μU)) :=
    Integrable.of_bound hm.aestronglyMeasurable (max C 0) <|
      Filter.Eventually.of_forall fun ⟨a, b, c⟩ ↦ by
        split_ifs
        · exact (Real.norm_eq_abs _ ▸ hC a b).trans (le_max_left _ _)
        · simp
  rw [integral_prod _ hint3]
  have hstep1 (x : ℝ) (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
      (∫ q : ℝ × ℝ, (if x < q.1 ∧ q.1 < q.2 then g x q.1 else 0) ∂(μU.prod μU)) =
        ∫ y in x..1, (1 - y) * g x y := by
    have hint2 : Integrable (fun q : ℝ × ℝ ↦ if x < q.1 ∧ q.1 < q.2 then g x q.1 else 0)
        (μU.prod μU) :=
      Integrable.of_bound (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (max C 0) <| Filter.Eventually.of_forall fun ⟨b, c⟩ ↦ by
          split_ifs
          · exact (Real.norm_eq_abs _ ▸ hC x b).trans (le_max_left _ _)
          · simp
    rw [integral_prod _ hint2]
    have hz (y : ℝ) (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
        (∫ z, (if x < y ∧ y < z then g x y else 0) ∂μU) =
          if x < y then (1 - y) * g x y else 0 := by
      split_ifs with hxy
      · rw [show (fun z ↦ if x < y ∧ y < z then g x y else 0) =
            (Set.Ioi y).indicator (fun _ ↦ g x y) by
              ext z; by_cases hyz : y < z <;> simp [hxy, hyz],
          integral_indicator_const _ measurableSet_Ioi, Measure.real, uniformMeasure_apply,
          show Set.Ioi y ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc y 1 by
            ext z; exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hy.1.trans h1, h2⟩⟩,
          Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, inv_one, one_mul,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hy.2), smul_eq_mul]
      · simp [hxy]
    rw [integral_congr_ae (ae_mem_Ioc_uniformMeasure.mono hz), integral_uniformMeasure zero_le_one,
      sub_zero, inv_one, one_smul, intervalIntegral.integral_of_le zero_le_one,
      show (fun y ↦ if x < y then (1 - y) * g x y else 0) =
        (Set.Ioi x).indicator (fun y ↦ (1 - y) * g x y) by ext y; by_cases h : x < y <;> simp [h],
      setIntegral_indicator measurableSet_Ioi,
      show Set.Ioc (0 : ℝ) 1 ∩ Set.Ioi x = Set.Ioc x 1 by
        ext y; exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hx.1.trans h1, h2⟩, h1⟩⟩,
      ← intervalIntegral.integral_of_le hx.2]
  rw [integral_congr_ae (ae_mem_Ioc_uniformMeasure.mono hstep1),
    integral_uniformMeasure zero_le_one, sub_zero, inv_one, one_smul]

theorem integral_sub_mul_cos_eq {c : ℝ} (hc : c ≠ 0) (hsin : Real.sin c = 0)
    (hcos : Real.cos c = 1) (x : ℝ) :
    ∫ y in x..1, (1 - y) * Real.cos (c * (y - x)) = (1 - Real.cos (c * x)) / c ^ 2 := by
  have hderiv (y : ℝ) (_ : y ∈ Set.uIcc x 1) :
      HasDerivAt (fun y ↦ ((1 - y) / c) * Real.sin (c * (y - x)) -
          (1 / c ^ 2) * Real.cos (c * (y - x))) ((1 - y) * Real.cos (c * (y - x))) y := by
    have h1 : HasDerivAt (fun y ↦ (1 - y) / c) (-1 / c) y := by
      simpa using ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).div_const c
    have ha : HasDerivAt (fun y ↦ c * (y - x)) c y := by
      simpa using ((hasDerivAt_id y).sub_const x).const_mul c
    exact ((h1.mul ha.sin).sub (ha.cos.const_mul (1 / c ^ 2))).congr_deriv
      (by field_simp [hc]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun y ↦ (1 - y) * Real.cos (c * (y - x))).intervalIntegrable x 1)]
  have hcs : Real.cos (c * (1 - x)) = Real.cos (c * x) := by
    rw [mul_sub, mul_one, Real.cos_sub, hcos, hsin]; ring
  simp only [sub_self, mul_zero, zero_div, zero_mul, Real.sin_zero, Real.cos_zero, hcs]; ring

theorem integral_eval_eq_of_map_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Fin 4 → ℝ} (hmD : AEMeasurable D P) {idx : Fin 4 → Fin 4}
    (heq : P.map (fun ω k ↦ D ω (idx k)) = P.map D) {φ : (Fin 4 → ℝ) → ℝ} (hφ : Measurable φ) :
    ∫ ω, φ (fun k ↦ D ω (idx k)) ∂P = ∫ ω, φ (D ω) ∂P := by
  have hmDπ : AEMeasurable (fun ω k ↦ D ω (idx k)) P :=
    (Measurable.of_eval fun k ↦ measurable_pi_apply (idx k)).comp_aemeasurable hmD
  have h := congrArg (fun ν ↦ ∫ x : Fin 4 → ℝ, φ x ∂ν) heq
  rwa [integral_map hmDπ hφ.aestronglyMeasurable, integral_map hmD hφ.aestronglyMeasurable] at h

theorem measurableSet_extPerm_tupleSort {α : Type*} [MeasurableSpace α] {m : ℕ}
    (g : α → Fin m → ℝ) (hg : ∀ j, Measurable fun a ↦ g a j) (σ : Equiv.Perm (Fin (m + 1))) :
    MeasurableSet {a | extPerm (Tuple.sort (g a)) = σ} := by
  rw [show {a | extPerm (Tuple.sort (g a)) = σ} =
      ⋃ (ρ : Equiv.Perm (Fin m)) (_ : extPerm ρ = σ), {a | Tuple.sort (g a) = ρ} by ext a; simp]
  exact MeasurableSet.iUnion fun ρ ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_tupleSort_eq g hg ρ

theorem aemeasurable_sphere_os (d : ℕ) (hd : 2 ≤ d) (m : ℕ) :
    AEMeasurable (sphereOrderStatistic d hd (m := m))
      (Measure.pi fun _ : Fin m ↦ uniformSphereMeasure (Euc d)) := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  let g (u : Fin m → Sph d) (j : Fin m) : ℝ := sphericalTheta d hd (u j : Euc d)
  have hm : Measurable (fun u : Fin m → Sph d ↦ fun k : Fin m ↦ u (Tuple.sort (g u) k)) := by
    refine Measurable.of_eval fun k s hs ↦ ?_
    rw [show (fun u : Fin m → Sph d ↦ u (Tuple.sort (g u) k)) ⁻¹' s =
        ⋃ τ : Equiv.Perm (Fin m), {u | Tuple.sort (g u) = τ} ∩ {u | u (τ k) ∈ s} by ext u; simp]
    exact MeasurableSet.iUnion fun τ ↦
      (measurableSet_tupleSort_eq g (measurable_theta_eval d hd) τ).inter
        ((measurable_pi_apply (τ k)) hs)
  refine hm.aemeasurable.congr ?_
  filter_upwards [ae_injective_theta_pi d hd m] with u hinj
  exact funext fun k ↦ (sphereOrderStatistic_eq_sort_theta d hd hinj k).symm

end Sphere3Helpers

/-! ### Deterministic-origin counterexample (`d = 3, m = 3`, `O = e_0`) -/

section DetOriginCounterexample

/-- The deterministic north pole `e_0 = (1, 0, 0) ∈ S²`. -/
noncomputable def sphere3NorthPole : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by simp⟩

theorem sphere3NorthPole_def :
    (sphere3NorthPole : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := rfl

theorem sphericalTheta_sphere3NorthPole :
    sphericalTheta 3 (by decide) (sphere3NorthPole : EuclideanSpace ℝ (Fin 3)) = 0 := by
  rw [sphericalTheta_def]; unfold sphere3NorthPole; simp [Complex.arg_zero]

private lemma map_sphere3_os_coords :
    (Measure.pi fun _ : Fin 3 ↦ uniformSphereMeasure (Euc 3)).map
        (fun u : Fin 3 → Sph 3 ↦
          (fun k : Fin 3 ↦ (sphereOrderStatistic 3 (by decide) u k : Euc 3) 0,
            fun k : Fin 3 ↦ orderStatistic k
              (fun j ↦ sphericalTheta 3 (by decide) (u j : Euc 3) / (2 * Real.pi)))) =
      (Measure.pi fun _ : Fin 3 ↦ uniformMeasure (-1) 1).prod
        ((Measure.pi fun _ : Fin 3 ↦ uniformMeasure 0 1).map fun x k ↦ orderStatistic k x) := by
  have : IsProbabilityMeasure (uniformMeasure (-1) 1) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  have : IsProbabilityMeasure (uniformMeasure 0 (2 * Real.pi)) :=
    isProbabilityMeasure_uniformMeasure Real.two_pi_pos
  let Φ (u : Fin 3 → Sph 3) : (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
    (fun i ↦ (u i : Euc 3) 0, fun i ↦ sphericalTheta 3 (by decide) (u i : Euc 3))
  let P1 (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
    (fun k ↦ p.1 (Tuple.sort p.2 k), p.2)
  let P2 : (Fin 3 → ℝ) × (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
    Prod.map id fun t k ↦ orderStatistic k fun j ↦ t j / (2 * Real.pi)
  have hΦ : Measurable Φ := (Measurable.of_eval fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.measurable.comp
      (measurable_subtype_coe.comp (measurable_pi_apply i))).prodMk
    (Measurable.of_eval (measurable_theta_eval 3 (by decide)))
  have hτ : ∀ σ, MeasurableSet {t : Fin 3 → ℝ | Tuple.sort t = σ} :=
    measurableSet_tupleSort_eq id measurable_pi_apply
  have hP1 : Measurable P1 := measurable_pi_prod_perm Tuple.sort hτ
  have hmOS : Measurable (fun x : Fin 3 → ℝ ↦ fun k : Fin 3 ↦ orderStatistic k x) := by fun_prop
  have hmDiv : Measurable (fun t : Fin 3 → ℝ ↦ fun j ↦ t j / (2 * Real.pi)) :=
    Measurable.of_eval fun j ↦ (measurable_pi_apply j).div_const _
  have hP2 : Measurable P2 := (measurable_id (α := Fin 3 → ℝ)).prodMap (hmOS.comp hmDiv)
  have hae : (fun u : Fin 3 → Sph 3 ↦
      (fun k : Fin 3 ↦ (sphereOrderStatistic 3 (by decide) u k : Euc 3) 0,
        fun k : Fin 3 ↦ orderStatistic k
          (fun j ↦ sphericalTheta 3 (by decide) (u j : Euc 3) / (2 * Real.pi))))
      =ᵐ[Measure.pi fun _ : Fin 3 ↦ uniformSphereMeasure (Euc 3)] P2 ∘ P1 ∘ Φ := by
    filter_upwards [ae_injective_theta_pi 3 (by decide) 3] with u hinj
    refine Prod.ext (funext fun k ↦ ?_) rfl
    simp [P2, P1, Φ, sphereOrderStatistic_eq_sort_theta 3 (by decide) hinj k]
  rw [Measure.map_congr hae, ← Measure.map_map hP2 (hP1.comp hΦ), ← Measure.map_map hP1 hΦ,
    map_pi_sphere3_coord_theta 3, map_pi_prod_perm (uniformMeasure (-1) 1) _ Tuple.sort hτ,
    show P2 = Prod.map id ((fun x k ↦ orderStatistic k x) ∘ fun t j ↦ t j / (2 * Real.pi)) from rfl,
    ← Measure.map_prod_map _ _ measurable_id (hmOS.comp hmDiv), Measure.map_id,
    ← Measure.map_map hmOS hmDiv,
    Measure.pi_map_pi (f := fun _ (x : ℝ) ↦ x / (2 * Real.pi)) fun _ ↦ (by fun_prop)]
  simp_rw [map_uniformMeasure_div_two_pi]

theorem integral_sphere3_os_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Fin 3 → Ω → Sph 3} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (uniformSphereMeasure (Euc 3)) P)
    {φ : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ} (hφ : Measurable φ) :
    ∫ ω, φ (fun k ↦ (sphereOrderStatistic 3 (by decide) (fun j ↦ U j ω) k : Euc 3) 0,
        fun k ↦ orderStatistic k
          (fun j ↦ sphericalTheta 3 (by decide) (U j ω : Euc 3) / (2 * Real.pi))) ∂P =
      ∫ p, φ p ∂((Measure.pi fun _ : Fin 3 ↦ uniformMeasure (-1) 1).prod
        ((Measure.pi fun _ : Fin 3 ↦ uniformMeasure 0 1).map fun x k ↦ orderStatistic k x)) := by
  let F (u : Fin 3 → Sph 3) : (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
    (fun k ↦ (sphereOrderStatistic 3 (by decide) u k : Euc 3) 0,
      fun k ↦ orderStatistic k
        (fun j ↦ sphericalTheta 3 (by decide) (u j : Euc 3) / (2 * Real.pi)))
  have hpi := hindep.hasLaw_pi hlaw
  have hF : AEMeasurable F (Measure.pi fun _ : Fin 3 ↦ uniformSphereMeasure (Euc 3)) :=
    ((Measurable.of_eval fun k ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.measurable.comp
        (measurable_subtype_coe.comp (measurable_pi_apply k))).comp_aemeasurable
      (aemeasurable_sphere_os 3 (by decide) 3)).prodMk
      ((by fun_prop : Measurable fun x : Fin 3 → ℝ ↦ fun k ↦ orderStatistic k x).comp
        (Measurable.of_eval fun j ↦
          (measurable_theta_eval 3 (by decide) j).div_const _)).aemeasurable
  have h1 := integral_map hpi.aemeasurable
    (by rw [hpi.map_eq]; exact (hφ.comp_aemeasurable hF).aestronglyMeasurable)
  have h2 := integral_map hF hφ.aestronglyMeasurable
  rw [hpi.map_eq] at h1; rw [map_sphere3_os_coords] at h2
  exact h1.symm.trans h2.symm

/-- **Counterexample (a), mean of first distance (`d = 3, m = 3`, deterministic `O = e_0`)**:
`E[cos d(U_{3:1}, e_0)] = 0`. -/
theorem counterexample_d3_m3_detOrigin_first_mean_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Fin 3 → Ω → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) P) :
    ∫ ω, Real.cos (sphereDist
      (sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole
        (fun j ↦ U j ω) (0 : Fin 4).succ)
      (sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole
        (fun j ↦ U j ω) (0 : Fin 4).castSucc)) ∂P = 0 := by
  have : IsProbabilityMeasure (uniformMeasure (-1) 1) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  have hpt (ω : Ω) :
      Real.cos (sphereDist
        (sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole
          (fun j ↦ U j ω) (0 : Fin 4).succ)
        (sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole
          (fun j ↦ U j ω) (0 : Fin 4).castSucc)) =
      (sphereOrderStatistic 3 (by decide) (fun j ↦ U j ω) 0 : Euc 3) 0 := by
    rw [cos_sphereDist]
    simp [sphereOrderStatisticWithEndpoints_def, sphere3NorthPole,
      EuclideanSpace.inner_single_right]
  simp_rw [hpt]
  have htr := integral_sphere3_os_eq hindep hlaw (φ := fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ p.1 0)
    ((measurable_pi_apply 0).comp measurable_fst)
  rw [htr]
  have hmul : (∫ p : (Fin 3 → ℝ) × (Fin 3 → ℝ), p.1 0 ∂((Measure.pi fun _ : Fin 3 ↦
        uniformMeasure (-1) 1).prod
        ((Measure.pi fun _ : Fin 3 ↦ uniformMeasure 0 1).map fun x k ↦ orderStatistic k x))) =
      (∫ z : Fin 3 → ℝ, z 0 ∂(Measure.pi fun _ : Fin 3 ↦ uniformMeasure (-1) 1)) *
        ∫ _ : Fin 3 → ℝ, (1 : ℝ) ∂((Measure.pi fun _ : Fin 3 ↦ uniformMeasure 0 1).map
          fun x k ↦ orderStatistic k x) := by
    simpa using integral_prod_mul (f := fun z : Fin 3 → ℝ ↦ z 0) (g := fun _ : Fin 3 → ℝ ↦ (1 : ℝ))
      (μ := Measure.pi fun _ : Fin 3 ↦ uniformMeasure (-1) 1)
      (ν := (Measure.pi fun _ : Fin 3 ↦ uniformMeasure 0 1).map fun x k ↦ orderStatistic k x)
  rw [hmul, show (fun z : Fin 3 → ℝ ↦ z 0) =
      fun z ↦ ∏ i : Fin 3, (![fun x ↦ x, fun _ ↦ (1 : ℝ), fun _ ↦ 1] : Fin 3 → ℝ → ℝ) i (z i) by
        ext z; simp [Fin.prod_univ_three],
    integral_fintype_prod_eq_prod, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, show ∫ x, x ∂uniformMeasure (-1) 1 = 0 from integral_odd_u fun _ ↦ rfl,
    zero_mul]

/-- **Counterexample (a), mean of second distance (`d = 3, m = 3`, deterministic `O = e_0`)**:
`E[cos d(U_{3:2}, U_{3:1})] > 0`. -/
theorem counterexample_d3_m3_detOrigin_second_mean_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Fin 3 → Ω → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) P) :
    0 < ∫ ω, Real.cos (sphereDist
      (sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole
        (fun j ↦ U j ω) (1 : Fin 4).succ)
      (sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole
        (fun j ↦ U j ω) (1 : Fin 4).castSucc)) ∂P := by
  have : IsProbabilityMeasure (uniformMeasure (-1) 1) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  let ρZ := Measure.pi fun _ : Fin 3 ↦ uniformMeasure (-1) 1
  let μOS := (Measure.pi fun _ : Fin 3 ↦ uniformMeasure 0 1).map fun x k ↦ orderStatistic k x
  have : IsProbabilityMeasure μOS :=
    (Measure.isProbabilityMeasure_map_iff
      (by fun_prop : Measurable fun x : Fin 3 → ℝ ↦ fun k ↦ orderStatistic k x).aemeasurable).mpr
      inferInstance
  let Φ (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
    p.1 1 * p.1 0 + √(1 - (p.1 1) ^ 2) * √(1 - (p.1 0) ^ 2) *
      Real.cos (2 * Real.pi * (p.2 1 - p.2 0))
  have hΦ : Measurable Φ := by unfold Φ; fun_prop
  have hpi := hindep.hasLaw_pi hlaw
  have hae_P : ∀ᵐ ω ∂P,
      Real.cos (sphereDist
        (sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole
          (fun j ↦ U j ω) (1 : Fin 4).succ)
        (sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole
          (fun j ↦ U j ω) (1 : Fin 4).castSucc)) =
      Φ (fun k ↦ (sphereOrderStatistic 3 (by decide) (fun j ↦ U j ω) k : Euc 3) 0,
        fun k ↦ orderStatistic k
          (fun j ↦ sphericalTheta 3 (by decide) (U j ω : Euc 3) / (2 * Real.pi))) := by
    have hinj := ae_of_ae_map hpi.aemeasurable
      (by rw [hpi.map_eq]; exact ae_injective_theta_pi 3 (by decide) 3)
    filter_upwards [hinj] with ω hω
    rw [cos_sphereDist]
    change ⟪(sphereOrderStatistic 3 (by decide) (fun j ↦ U j ω) 1 : Euc 3),
        (sphereOrderStatistic 3 (by decide) (fun j ↦ U j ω) 0 : Euc 3)⟫_ℝ = _
    rw [inner_sphere3_eq]
    have hθ (k : Fin 3) : sphericalTheta 3 (by decide)
        (sphereOrderStatistic 3 (by decide) (fun j ↦ U j ω) k : Euc 3) =
        2 * Real.pi * orderStatistic k
          (fun j ↦ sphericalTheta 3 (by decide) (U j ω : Euc 3) / (2 * Real.pi)) := by
      rw [sphereOrderStatistic_eq_sort_theta 3 (by decide) hω k, orderStatistic_def]
      have hsort := tuple_sort_comp_strictMono (f := fun x : ℝ ↦ x / (2 * Real.pi))
        (fun _ _ h ↦ div_lt_div_of_pos_right h Real.two_pi_pos)
        (fun j : Fin 3 ↦ sphericalTheta 3 (by decide) (U j ω : Euc 3))
      change _ = 2 * Real.pi * (sphericalTheta 3 (by decide)
        (U (Tuple.sort ((fun x : ℝ ↦ x / (2 * Real.pi)) ∘
          fun j ↦ sphericalTheta 3 (by decide) (U j ω : Euc 3)) k) ω : Euc 3) / (2 * Real.pi))
      rw [hsort]; field_simp [Real.two_pi_pos.ne']
    simp only [Φ, hθ 1, hθ 0, mul_sub]
  rw [integral_congr_ae hae_P, integral_sphere3_os_eq hindep hlaw hΦ]
  have hint1 : Integrable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ p.1 1 * p.1 0) (ρZ.prod μOS) := by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_pi_mem_Ioc_uniform (by norm_num))]
      with ⟨z, _⟩ hz
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [abs_le.mpr ⟨(hz 1).1.le, (hz 1).2⟩, abs_le.mpr ⟨(hz 0).1.le, (hz 0).2⟩,
      abs_nonneg (z 1), abs_nonneg (z 0)]
  have hint2 : Integrable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      √(1 - (p.1 1) ^ 2) * √(1 - (p.1 0) ^ 2) * Real.cos (2 * Real.pi * (p.2 1 - p.2 0)))
      (ρZ.prod μOS) := by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_pi_mem_Ioc_uniform (by norm_num))]
      with ⟨z, y⟩ hz
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 := Real.sqrt_le_one.mpr (by nlinarith [(hz 1).1, (hz 1).2] : 1 - (z 1) ^ 2 ≤ 1)
    have h0 := Real.sqrt_le_one.mpr (by nlinarith [(hz 0).1, (hz 0).2] : 1 - (z 0) ^ 2 ≤ 1)
    have h01 : √(1 - (z 1) ^ 2) * √(1 - (z 0) ^ 2) ≤ 1 := by
      nlinarith [Real.sqrt_nonneg (1 - (z 1) ^ 2), Real.sqrt_nonneg (1 - (z 0) ^ 2)]
    nlinarith [Real.abs_cos_le_one (2 * Real.pi * (y 1 - y 0)),
      abs_nonneg (Real.cos (2 * Real.pi * (y 1 - y 0))),
      mul_nonneg (Real.sqrt_nonneg (1 - (z 1) ^ 2)) (Real.sqrt_nonneg (1 - (z 0) ^ 2))]
  rw [show ∫ p, Φ p ∂(ρZ.prod μOS) = (∫ p, p.1 1 * p.1 0 ∂(ρZ.prod μOS)) +
      ∫ p, √(1 - (p.1 1) ^ 2) * √(1 - (p.1 0) ^ 2) * Real.cos (2 * Real.pi * (p.2 1 - p.2 0))
        ∂(ρZ.prod μOS) from integral_add hint1 hint2,
    show (∫ p : (Fin 3 → ℝ) × (Fin 3 → ℝ), p.1 1 * p.1 0 ∂(ρZ.prod μOS)) =
      (∫ z, z 1 * z 0 ∂ρZ) * (∫ _ : Fin 3 → ℝ, (1 : ℝ) ∂μOS) by
        simpa using integral_prod_mul (f := fun z : Fin 3 → ℝ ↦ z 1 * z 0)
          (g := fun _ : Fin 3 → ℝ ↦ (1 : ℝ)) (μ := ρZ) (ν := μOS),
    integral_prod_mul (f := fun z : Fin 3 → ℝ ↦ √(1 - (z 1) ^ 2) * √(1 - (z 0) ^ 2))
      (g := fun y : Fin 3 → ℝ ↦ Real.cos (2 * Real.pi * (y 1 - y 0)))]
  have hz1 : ∫ z : Fin 3 → ℝ, z 1 * z 0 ∂ρZ = 0 := by
    rw [show (fun z : Fin 3 → ℝ ↦ z 1 * z 0) =
        fun z ↦ ∏ i : Fin 3, (![fun x ↦ x, fun x ↦ x, fun _ ↦ (1 : ℝ)] : Fin 3 → ℝ → ℝ) i (z i) by
          ext z; simp [Fin.prod_univ_three, mul_comm],
      integral_fintype_prod_eq_prod, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, show ∫ x, x ∂uniformMeasure (-1) 1 = 0 from integral_odd_u fun _ ↦ rfl,
      zero_mul]
  have hz2 : ∫ z : Fin 3 → ℝ, √(1 - (z 1) ^ 2) * √(1 - (z 0) ^ 2) ∂ρZ =
      (∫ x, √(1 - x ^ 2) ∂uniformMeasure (-1) 1) ^ 2 := by
    rw [show (fun z : Fin 3 → ℝ ↦ √(1 - (z 1) ^ 2) * √(1 - (z 0) ^ 2)) = fun z ↦ ∏ i : Fin 3,
        (![fun x ↦ √(1 - x ^ 2), fun x ↦ √(1 - x ^ 2), fun _ ↦ (1 : ℝ)] : Fin 3 → ℝ → ℝ) i (z i) by
          ext z; simp [Fin.prod_univ_three, mul_comm],
      integral_fintype_prod_eq_prod, Fin.prod_univ_three]
    simp [sq]
  have hsqrt_pos : 0 < ∫ x, √(1 - x ^ 2) ∂uniformMeasure (-1) 1 := by
    have hle : (fun x : ℝ ↦ 1 - x ^ 2) ≤ᵐ[uniformMeasure (-1) 1] fun x : ℝ ↦ √(1 - x ^ 2) := by
      filter_upwards [ae_mem_Ioc_uniformMeasure] with x hx
      have h0 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      exact (Real.sqrt_sq h0).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x]))
    have hval : ∫ x, (1 - x ^ 2) ∂uniformMeasure (-1) 1 = 2 / 3 := by
      rw [integral_sub (cont_int_u continuous_const) (cont_int_u (by fun_prop)),
        show (fun _ : ℝ ↦ (1 : ℝ)) = fun x ↦ x ^ (2 * 0) by ext; simp,
        show (fun x : ℝ ↦ x ^ 2) = fun x ↦ x ^ (2 * 1) by rfl,
        integral_even_pow_u 0, integral_even_pow_u 1]; norm_num
    linarith [integral_mono_ae (cont_int_u (by fun_prop)) (cont_int_u (by fun_prop)) hle]
  have hcos : ∫ y, Real.cos (2 * Real.pi * (y 1 - y 0)) ∂μOS = 3 / (2 * Real.pi ^ 2) := by
    rw [integral_orderStat3_eq (g := fun x y ↦ Real.cos (2 * Real.pi * (y - x))) (by fun_prop)
      ⟨1, fun _ _ ↦ Real.abs_cos_le_one _⟩]
    simp_rw [integral_sub_mul_cos_eq Real.two_pi_pos.ne' Real.sin_two_pi Real.cos_two_pi]
    have hderiv (x : ℝ) (_ : x ∈ Set.uIcc (0 : ℝ) 1) :
        HasDerivAt (fun x ↦ (x - Real.sin (2 * Real.pi * x) / (2 * Real.pi)) / (2 * Real.pi) ^ 2)
          ((1 - Real.cos (2 * Real.pi * x)) / (2 * Real.pi) ^ 2) x := by
      have ha : HasDerivAt (fun x ↦ 2 * Real.pi * x) (2 * Real.pi) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
      exact (((hasDerivAt_id x).sub (ha.sin.div_const (2 * Real.pi))).div_const
        ((2 * Real.pi) ^ 2)).congr_deriv (by field_simp [Real.two_pi_pos.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x ↦ (1 - Real.cos (2 * Real.pi * x)) /
        (2 * Real.pi) ^ 2).intervalIntegrable 0 1)]
    simp only [mul_one, mul_zero, Real.sin_two_pi, Real.sin_zero, zero_div, sub_zero]
    field_simp [Real.pi_pos.ne']; ring
  rw [hz1, zero_mul, zero_add, hz2, hcos]; positivity

/-- **Counterexample (a), non-stationarity (`d = 3, m = 3`, deterministic `O = e_0`)**:
consecutive distances `(d(U_{3:k}, U_{3:k-1}))_{k=1}^4` are not even cyclically shift-invariant. -/
theorem counterexample_d3_m3_detOrigin_not_shiftInvariant {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Fin 3 → Ω → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) P) :
    P.map (fun ω (k : Fin 4) ↦
        sphereDist
          (sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole
            (fun j ↦ U j ω) (k + 1).succ)
          (sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole
            (fun j ↦ U j ω) (k + 1).castSucc)) ≠
      P.map (fun ω (k : Fin 4) ↦
        sphereDist
          (sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole
            (fun j ↦ U j ω) k.succ)
          (sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole
            (fun j ↦ U j ω) k.castSucc)) := by
  intro heq
  have hpi := hindep.hasLaw_pi hlaw
  have hmW : ∀ r : Fin 5, AEMeasurable (fun u : Fin 3 → Sph 3 ↦
      sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole u r)
      (Measure.pi fun _ : Fin 3 ↦ uniformSphereMeasure (Euc 3)) := fun r ↦ by
    induction r using Fin.cases with
    | zero => exact aemeasurable_const
    | succ r =>
      induction r using Fin.lastCases with
      | last => exact aemeasurable_const
      | cast i =>
        rw [show (fun u : Fin 3 → Sph 3 ↦
            sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole u i.castSucc.succ) =
            fun u ↦ sphereOrderStatistic 3 (by decide) u i by
          ext u; simp [sphereOrderStatisticWithEndpoints_def]]
        exact (measurable_pi_apply i).comp_aemeasurable (aemeasurable_sphere_os 3 (by decide) 3)
  have hmD : AEMeasurable (fun u : Fin 3 → Sph 3 ↦ fun k : Fin 4 ↦
      sphereDist
        (sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole u k.succ)
        (sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole u k.castSucc))
      (Measure.pi fun _ : Fin 3 ↦ uniformSphereMeasure (Euc 3)) :=
    AEMeasurable.of_eval fun k ↦
      aemeasurable_sphereDist_pair (hmW k.succ) (hmW k.castSucc)
  have hmD_map : AEMeasurable (fun u : Fin 3 → Sph 3 ↦ fun k : Fin 4 ↦
      sphereDist
        (sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole u k.succ)
        (sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole u k.castSucc))
      (P.map fun ω i ↦ U i ω) := by rwa [hpi.map_eq]
  have hint := integral_eval_eq_of_map_comp
    (D := fun ω (k : Fin 4) ↦ sphereDist
      (sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole (fun j ↦ U j ω) k.succ)
      (sphereOrderStatisticWithEndpoints 3 (by decide) sphere3NorthPole (fun j ↦ U j ω) k.castSucc))
    (hmD_map.comp_aemeasurable hpi.aemeasurable) (idx := fun k ↦ k + 1) heq
    (Real.continuous_cos.measurable.comp (measurable_pi_apply 0))
  simp only [Function.comp_apply, zero_add] at hint
  have h0 := counterexample_d3_m3_detOrigin_first_mean_eq_zero hindep hlaw
  have h1 := counterexample_d3_m3_detOrigin_second_mean_pos hindep hlaw
  rw [hint, h0] at h1
  exact lt_irrefl 0 h1

end DetOriginCounterexample

end Papers.arxiv_2406_09886
