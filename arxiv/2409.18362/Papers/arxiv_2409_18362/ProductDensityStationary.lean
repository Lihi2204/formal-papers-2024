module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinlong Du, Harsha Honnappa, "Renewal
   Processes Represented as Doubly Stochastic Poisson Processes", arXiv:2409.18362,
   https://arxiv.org/abs/2409.18362v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Renewal.IntegratedTail.Laplace
public import Papers.arxiv_2409_18362.ProductDensityCox

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Stationary Renewal Mean Intensity and First-Interval Hit Rate (Section 3)

This module proves that an equilibrium delayed renewal point process
`delayedRenewalMeasure Y₀ W` with initial residual delay `Y₀ ~ F_real.integratedTailMeasure`
and i.i.d. inter-arrival times `W_m ~ F` has stationary Lebesgue mean intensity `(1 / μ) • nnvolume`
and small-interval hit rate `P₁(ξ(Ioc a (a + h)) ≠ 0) / h → 1 / μ` as `h → 0⁺`.

## Main declarations

* `Papers.arxiv_2409_18362.bind_delayedRenewalMeasure_eq_smul_nnvolume`
* `Papers.arxiv_2409_18362.tendsto_delayedRenewalMeasure_Ioc_ne_zero`

## Source correspondence

* Section 3 (stationary renewal point process ingredients for Eq. `\label{renewal}`) of
  `main.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Real TauCeti TauCeti.Probability
open PaperLib.MeasureTheory.Measure
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_18362

/-! ### Stationary renewal intensity and small-interval hit-rate limit -/

section StationaryRenewalHitRate

lemma map_prod_assoc_inv {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure μ₃] :
    (μ₁.prod (μ₂.prod μ₃)).map (fun q : α × (β × γ) ↦ ((q.1, q.2.1), q.2.2)) =
      (μ₁.prod μ₂).prod μ₃ := by
  let α_fn : α × (β × γ) → (α × β) × γ := fun q ↦ ((q.1, q.2.1), q.2.2)
  have hα_meas : Measurable α_fn :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  symm
  refine Measure.ext_prod fun {S} {T} hS hT ↦ ?_
  rw [Measure.map_apply hα_meas (hS.prod hT), Measure.prod_apply (hS.prod hT),
    Measure.prod_apply ((hS.prod hT).preimage hα_meas)]
  have hpt1 : (fun p : α × β ↦ μ₃ (Prod.mk p ⁻¹' (S ×ˢ T))) = S.indicator (fun _ ↦ μ₃ T) := by
    ext p; by_cases hp : p ∈ S <;> simp [hp]
  rw [hpt1, lintegral_indicator_const hS, Measure.prod_apply hS]
  have hpt2 : ∀ a : α,
      (μ₂.prod μ₃) (Prod.mk a ⁻¹' (α_fn ⁻¹' (S ×ˢ T))) = μ₂ (Prod.mk a ⁻¹' S) * μ₃ T := by
    intro a
    have hpre : Prod.mk a ⁻¹' (α_fn ⁻¹' (S ×ˢ T)) = (Prod.mk a ⁻¹' S) ×ˢ T := by
      ext bc; simp [α_fn]
    rw [hpre, Measure.prod_prod]
  simp_rw [hpt2]
  rw [lintegral_mul_const' _ _ (measure_ne_top μ₃ T), mul_comm]

lemma indepFun_Y0_prefix_post {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁}
    [IsProbabilityMeasure P₁] {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {Y₀ : Ω₁ → ℝ≥0} (hY₀_meas : Measurable Y₀)
    {W : ℕ → Ω₁ → ℝ≥0} (hW_meas : ∀ m, Measurable (W m)) (hW_indep : iIndepFun W P₁)
    (hW_law : ∀ m, HasLaw (W m) F P₁)
    (hYW_indep : IndepFun Y₀ (fun ω m ↦ W m ω) P₁) (m : ℕ) :
    IndepFun (fun ω ↦ (Y₀ ω, fun i : Fin m ↦ W i.1 ω)) (fun ω l ↦ W (m + l) ω) P₁ ∧
      P₁.map (fun ω l ↦ W (m + l) ω) = Measure.infinitePi fun _ : ℕ ↦ F := by
  let P_W : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ F
  let pre : Ω₁ → ℝ≥0 × (Fin m → ℝ≥0) := fun ω ↦ (Y₀ ω, fun i : Fin m ↦ W i.1 ω)
  let post : Ω₁ → (ℕ → ℝ≥0) := fun ω l ↦ W (m + l) ω
  have hpre_meas : Measurable pre := hY₀_meas.prodMk (measurable_pi_iff.mpr fun i ↦ hW_meas i.1)
  have hpost_meas : Measurable post := measurable_pi_iff.mpr fun l ↦ hW_meas (m + l)
  have hpost_map : P₁.map post = P_W := by
    rw [(hW_indep.precomp (g := fun l : ℕ ↦ m + l)
      (fun l₁ l₂ heq ↦ Nat.add_left_cancel heq)).map_fun_eq_infinitePi_map
      (fun l ↦ hW_meas (m + l))]
    exact congrArg Measure.infinitePi (funext fun l ↦ (hW_law (m + l)).map_eq)
  refine ⟨?_, hpost_map⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map hpre_meas.aemeasurable hpost_meas.aemeasurable]
  let full : Ω₁ → ℝ≥0 × (ℕ → ℝ≥0) := fun ω ↦ (Y₀ ω, fun k ↦ W k ω)
  have hfull_meas : Measurable full := hY₀_meas.prodMk (measurable_pi_iff.mpr hW_meas)
  have hW_map : P₁.map (fun ω k ↦ W k ω) = P_W := by
    rw [hW_indep.map_fun_eq_infinitePi_map hW_meas]
    exact congrArg Measure.infinitePi (funext fun k ↦ (hW_law k).map_eq)
  have hfull_map : P₁.map full = (P₁.map Y₀).prod P_W := by
    rw [hYW_indep.map_prod_eq_prod_map_map hY₀_meas.aemeasurable
      (measurable_pi_iff.mpr hW_meas).aemeasurable, hW_map]
  have hsplit_W := TauCeti.Probability.infinitePi_map_pair_comp (fun _ : ℕ ↦ F)
    (e := fun i : Fin m ↦ i.1) (g := fun l : ℕ ↦ m + l)
    (fun l₁ l₂ heq ↦ Nat.add_left_cancel heq)
    (Set.disjoint_left.mpr fun idx h1 h2 ↦ by
      rcases h1 with ⟨i, rfl⟩
      rcases h2 with ⟨l, hl⟩
      dsimp at hl
      have hi := i.2
      omega)
  let split_fn : (ℕ → ℝ≥0) → (Fin m → ℝ≥0) × (ℕ → ℝ≥0) :=
    fun w ↦ (fun i : Fin m ↦ w i.1, fun l ↦ w (m + l))
  have hsplit_meas : Measurable split_fn :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).prodMk
      (measurable_pi_iff.mpr fun l ↦ measurable_pi_apply (m + l))
  let α_fn : ℝ≥0 × ((Fin m → ℝ≥0) × (ℕ → ℝ≥0)) → (ℝ≥0 × (Fin m → ℝ≥0)) × (ℕ → ℝ≥0) :=
    fun q ↦ ((q.1, q.2.1), q.2.2)
  have hα_meas : Measurable α_fn :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  have hcomp_eq : (fun ω ↦ (pre ω, post ω)) = α_fn ∘ Prod.map id split_fn ∘ full := rfl
  let _ : IsProbabilityMeasure (P₁.map Y₀) :=
    (Measure.isProbabilityMeasure_map_iff hY₀_meas.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (P_W.map fun z (i : Fin m) ↦ z i.1) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (P_W.map fun z l ↦ z (m + l)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_pi_iff.mpr fun l ↦ measurable_pi_apply (m + l)).aemeasurable).mpr inferInstance
  rw [hcomp_eq, ← Measure.map_map hα_meas (measurable_id.prodMap hsplit_meas |>.comp hfull_meas),
    ← Measure.map_map (measurable_id.prodMap hsplit_meas) hfull_meas, hfull_map,
    ← Measure.map_prod_map _ _ measurable_id hsplit_meas, Measure.map_id, hsplit_W,
    map_prod_assoc_inv, hpost_map]
  congr 1
  let pref_fn : (ℕ → ℝ≥0) → (Fin m → ℝ≥0) := fun w i ↦ w i.1
  have hpref_meas : Measurable pref_fn := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hpre_eq : pre = Prod.map id pref_fn ∘ full := rfl
  rw [hpre_eq, ← Measure.map_map (measurable_id.prodMap hpref_meas) hfull_meas, hfull_map,
    ← Measure.map_prod_map _ _ measurable_id hpref_meas, Measure.map_id]

lemma pdf_measure_basic {f : ℝ → ℝ} (_hf_meas : Measurable f)
    (hf_neg : ∀ y < 0, f y = 0)
    (hF_prob : IsProbabilityMeasure (volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (f y)))
    (hmean_int : Integrable (fun y : ℝ ↦ y)
      (volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (f y))) :
    let F_real := volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (f y)
    let F := F_real.map Real.toNNReal
    F_real (Set.Iio 0) = 0 ∧ F_real {0} = 0 ∧ F {0} = 0 ∧
      F.map NNReal.toReal = F_real ∧ 0 < ∫ y : ℝ, y ∂F_real := by
  let F_real : Measure ℝ := volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (f y)
  let _ : IsProbabilityMeasure F_real := hF_prob
  let F : Measure ℝ≥0 := F_real.map Real.toNNReal
  have hneg : F_real (Set.Iio 0) = 0 := by
    rw [withDensity_apply _ measurableSet_Iio]
    exact setLIntegral_eq_zero measurableSet_Iio fun y (hy : y < 0) ↦ by simp [hf_neg y hy]
  have hzero_atom : F_real {0} = 0 := by
    rw [withDensity_apply _ (measurableSet_singleton 0),
      Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure]
  have hF0 : F {0} = 0 := by
    dsimp only [F]
    rw [Measure.map_apply measurable_real_toNNReal (measurableSet_singleton 0)]
    have hpre : Real.toNNReal ⁻¹' ({0} : Set ℝ≥0) = Set.Iio (0 : ℝ) ∪ {0} := by
      ext y; simp [le_iff_lt_or_eq]
    rw [hpre]
    exact nonpos_iff_eq_zero.mp
      ((measure_union_le _ _).trans (by rw [hneg, hzero_atom, add_zero]))
  have hnn_set : {y : ℝ | ¬ 0 ≤ y} = Set.Iio 0 := by ext y; simp
  have hnn : ∀ᵐ y ∂F_real, 0 ≤ y := ae_iff.mpr (by rw [hnn_set]; exact hneg)
  have hF_coe : F.map NNReal.toReal = F_real := by
    dsimp only [F]
    rw [Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
    have hae : (NNReal.toReal ∘ Real.toNNReal) =ᵐ[F_real] id := by
      filter_upwards [hnn] with y hy
      exact Real.coe_toNNReal y hy
    rw [Measure.map_congr hae, Measure.map_id]
  have hμ_pos : 0 < ∫ y : ℝ, y ∂F_real := by
    have hpos_supp : 0 < F_real (Set.Ioi 0) := by
      have huniv : (Set.univ : Set ℝ) = (Set.Iio 0 ∪ {0}) ∪ Set.Ioi 0 := by
        ext y
        simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi,
          true_iff]
        rcases lt_trichotomy y 0 with h1 | h2 | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h2)
        · exact Or.inr h3
      have hle : F_real Set.univ ≤ F_real (Set.Iio 0) + F_real {0} + F_real (Set.Ioi 0) := by
        rw [huniv]
        exact (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      rw [measure_univ, hneg, hzero_atom, zero_add, zero_add] at hle
      exact zero_lt_one.trans_le hle
    rw [integral_pos_iff_support_of_nonneg_ae hnn hmean_int]
    exact lt_of_lt_of_le hpos_supp (measure_mono fun y hy ↦ ne_of_gt (Set.mem_Ioi.mp hy))
  exact ⟨hneg, hzero_atom, hF0, hF_coe, hμ_pos⟩

/-- Stationary renewal mean-intensity theorem: when
`F_real = volume.withDensity (ENNReal.ofReal ∘ f)` is a probability distribution on `[0, ∞)`
with positive finite mean `μ = ∫ y, y ∂F_real > 0`, `Y₀` has equilibrium excess law
`F_real.integratedTailMeasure`, and `W` is an independent i.i.d. sequence with law
`F = F_real.map Real.toNNReal`, the intensity measure `P₁.bind (delayedRenewalMeasure Y₀ W)`
equals `ENNReal.ofReal (1 / μ) • TauCeti.nnvolume`. -/
theorem bind_delayedRenewalMeasure_eq_smul_nnvolume {Ω₁ : Type*} [MeasurableSpace Ω₁]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (_hf_nonneg : ∀ y, 0 ≤ f y)
    (hf_neg : ∀ y < 0, f y = 0)
    (hF_prob : IsProbabilityMeasure (volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (f y)))
    (hmean_int : Integrable (fun y : ℝ ↦ y)
      (volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (f y)))
    {Y₀ : Ω₁ → ℝ≥0} (hY₀_meas : Measurable Y₀)
    (hY₀_law : HasLaw (fun ω ↦ (Y₀ ω : ℝ))
      (integratedTailMeasure (volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (f y))) P₁)
    {W : ℕ → Ω₁ → ℝ≥0} (hW_meas : ∀ m, Measurable (W m)) (hW_indep : iIndepFun W P₁)
    (hW_law : ∀ m, HasLaw (W m)
      ((volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (f y)).map Real.toNNReal) P₁)
    (hYW_indep : IndepFun Y₀ (fun ω m ↦ W m ω) P₁) :
    P₁.bind (delayedRenewalMeasure Y₀ W) =
      ENNReal.ofReal (1 / ∫ y : ℝ, y ∂(volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (f y))) •
        TauCeti.nnvolume := by
  let F_real : Measure ℝ := volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (f y)
  let _ : IsProbabilityMeasure F_real := hF_prob
  let F : Measure ℝ≥0 := F_real.map Real.toNNReal
  let μ : ℝ := ∫ y : ℝ, y ∂F_real
  have hbasic := pdf_measure_basic hf_meas hf_neg hF_prob hmean_int
  have hneg : F_real (Set.Iio 0) = 0 := hbasic.1
  have hzero_atom : F_real {0} = 0 := hbasic.2.1
  have hF_coe : F.map NNReal.toReal = F_real := hbasic.2.2.2.1
  have hμ_pos : 0 < μ := hbasic.2.2.2.2
  have hm_arr : ∀ m : ℕ, Measurable (TauCeti.Probability.arrival W m) := fun m ↦ by
    rw [funext (TauCeti.Probability.arrival_def W m)]
    exact Finset.measurable_sum _ fun i _ ↦ hW_meas i
  let M₁ : Measure ℝ≥0 := P₁.bind (delayedRenewalMeasure Y₀ W)
  let M₂ : Measure ℝ≥0 := ENNReal.ofReal (1 / μ) • TauCeti.nnvolume
  have hlap_eq : ∀ θ : ℝ, 0 < θ →
      ∫⁻ x : ℝ≥0, ENNReal.ofReal (Real.exp (-θ * (x : ℝ))) ∂M₁ =
        ENNReal.ofReal (1 / (θ * μ)) := by
    intro θ hθ
    let φ : ℝ := ∫ y : ℝ, Real.exp (-θ * y) ∂F_real
    have hφ_int : Integrable (fun y : ℝ ↦ Real.exp (-θ * y)) F_real :=
      F_real.integrable_exp_neg_mul_of_nonneg hneg hθ.le
    have hφ_nonneg : 0 ≤ φ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
    have hφ_lt_one : φ < 1 := by
      have hsub_pos : 0 < ∫ y : ℝ, (1 - Real.exp (-θ * y)) ∂F_real := by
        have hnn_set : {y : ℝ | ¬ 0 ≤ y} = Set.Iio 0 := by ext y; simp
        have hy_nn : ∀ᵐ y ∂F_real, 0 ≤ y := ae_iff.mpr (by rw [hnn_set]; exact hneg)
        have hnn : ∀ᵐ y ∂F_real, 0 ≤ 1 - Real.exp (-θ * y) := by
          filter_upwards [hy_nn] with y hy
          rw [sub_nonneg, Real.exp_le_one_iff]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ.le) hy
        rw [integral_pos_iff_support_of_nonneg_ae hnn ((integrable_const 1).sub hφ_int)]
        have hpos_ioi : 0 < F_real (Set.Ioi 0) := by
          have huniv : (Set.univ : Set ℝ) = (Set.Iio 0 ∪ {0}) ∪ Set.Ioi 0 := by
            ext y
            simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff,
              Set.mem_Ioi, true_iff]
            rcases lt_trichotomy y 0 with h1 | h2 | h3
            · exact Or.inl (Or.inl h1)
            · exact Or.inl (Or.inr h2)
            · exact Or.inr h3
          have h1 : F_real Set.univ ≤ F_real (Set.Iio 0) + F_real {0} + F_real (Set.Ioi 0) := by
            rw [huniv]
            exact (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
          rw [measure_univ, hneg, hzero_atom, zero_add, zero_add] at h1
          exact zero_lt_one.trans_le h1
        refine lt_of_lt_of_le hpos_ioi (measure_mono fun y hy ↦ ?_)
        have hlt : Real.exp (-θ * y) < 1 :=
          Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hθ) hy)
        exact sub_ne_zero.mpr hlt.ne'
      rw [integral_sub (integrable_const 1) hφ_int, integral_const, probReal_univ, one_smul]
        at hsub_pos
      linarith
    have hY₀_lap : ∫⁻ ω, ENNReal.ofReal (Real.exp (-θ * (Y₀ ω : ℝ))) ∂P₁ =
        ENNReal.ofReal ((1 - φ) / (θ * μ)) := by
      have hint_Y : Integrable (fun ω ↦ Real.exp (-θ * (Y₀ ω : ℝ))) P₁ := by
        refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ.le) (Y₀ ω).coe_nonneg
      rw [← ofReal_integral_eq_lintegral_ofReal hint_Y (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      congr 1
      have hcont_exp : Continuous fun y : ℝ ↦ Real.exp (-θ * y) := by fun_prop
      have hmap_int : ∫ ω, Real.exp (-θ * (Y₀ ω : ℝ)) ∂P₁ =
          ∫ y : ℝ, Real.exp (-θ * y) ∂(integratedTailMeasure F_real) := by
        calc ∫ ω, Real.exp (-θ * (Y₀ ω : ℝ)) ∂P₁
            = ∫ y : ℝ, Real.exp (-θ * y) ∂(P₁.map fun ω ↦ (Y₀ ω : ℝ)) :=
              (integral_map (measurable_coe_nnreal_real.comp hY₀_meas).aemeasurable
                hcont_exp.aestronglyMeasurable).symm
          _ = ∫ y : ℝ, Real.exp (-θ * y) ∂(integratedTailMeasure F_real) := by
              rw [hY₀_law.map_eq]
      rw [hmap_int, F_real.integral_exp_integratedTailMeasure hneg hμ_pos hθ]
    have hW_lap : ∀ m : ℕ,
        ∫⁻ ω, ENNReal.ofReal (Real.exp (-θ * (TauCeti.Probability.arrival W m ω : ℝ))) ∂P₁ =
          (ENNReal.ofReal φ) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hind_m : IndepFun (TauCeti.Probability.arrival W m) (W m) P₁ := by
          let S_set : Finset ℕ := Finset.range m
          have hnot : m ∉ S_set := Finset.notMem_range_self
          have hind_fin := hW_indep.indepFun_finset S_set ({m} : Finset ℕ)
            (Finset.disjoint_singleton_right.mpr hnot) hW_meas
          let sum_fn : (S_set → ℝ≥0) → ℝ≥0 := fun g ↦ ∑ i : S_set, g i
          let m_idx : ({m} : Finset ℕ) := ⟨m, Finset.mem_singleton_self m⟩
          let eval_fn : (({m} : Finset ℕ) → ℝ≥0) → ℝ≥0 := fun g ↦ g m_idx
          have hc := hind_fin.comp (φ := sum_fn) (ψ := eval_fn)
            (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
            (measurable_pi_apply (X := fun _ : ({m} : Finset ℕ) ↦ ℝ≥0) m_idx)
          refine hc.congr (ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun _ ↦ rfl)
          dsimp only [Function.comp_apply, sum_fn, S_set]
          rw [TauCeti.Probability.arrival_def]
          exact Finset.sum_coe_sort (Finset.range m) (fun i ↦ W i ω)
        have hstep : ∀ ω, ENNReal.ofReal
            (Real.exp (-θ * (TauCeti.Probability.arrival W (m + 1) ω : ℝ))) =
            ENNReal.ofReal (Real.exp (-θ * (TauCeti.Probability.arrival W m ω : ℝ))) *
            ENNReal.ofReal (Real.exp (-θ * (W m ω : ℝ))) := by
          intro ω
          rw [TauCeti.Probability.arrival_def, Finset.sum_range_succ, NNReal.coe_add, mul_add,
            Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, ← TauCeti.Probability.arrival_def]
        simp_rw [hstep]
        let fA : Ω₁ → ℝ≥0∞ := fun ω ↦
          ENNReal.ofReal (Real.exp (-θ * (TauCeti.Probability.arrival W m ω : ℝ)))
        let fB : Ω₁ → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (-θ * (W m ω : ℝ)))
        have hfA_meas : Measurable fA := ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp
            (measurable_const.mul (measurable_coe_nnreal_real.comp (hm_arr m))))
        have hfB_meas : Measurable fB := ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp
            (measurable_const.mul (measurable_coe_nnreal_real.comp (hW_meas m))))
        have hind_exp : IndepFun fA fB P₁ := hind_m.comp
          (φ := fun a : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-θ * (a : ℝ))))
          (ψ := fun b : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-θ * (b : ℝ))))
          (by fun_prop) (by fun_prop)
        have hmul_int := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hfA_meas hfB_meas
          hind_exp
        dsimp only [Pi.mul_apply, fA, fB] at hmul_int
        rw [hmul_int, ih, pow_succ]
        congr 1
        have hint_Wm : Integrable (fun ω ↦ Real.exp (-θ * (W m ω : ℝ))) P₁ := by
          refine (integrable_const (1 : ℝ)).mono'
            (Real.continuous_exp.measurable.comp
              (measurable_const.mul (measurable_coe_nnreal_real.comp (hW_meas m)))
                |>.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ.le) (W m ω).coe_nonneg
        rw [← ofReal_integral_eq_lintegral_ofReal hint_Wm (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
        congr 1
        have hcont_nn : Continuous fun z : ℝ≥0 ↦ Real.exp (-θ * (z : ℝ)) := by fun_prop
        have hcont_r : Continuous fun y : ℝ ↦ Real.exp (-θ * y) := by fun_prop
        calc ∫ ω, Real.exp (-θ * (W m ω : ℝ)) ∂P₁
            = ∫ z : ℝ≥0, Real.exp (-θ * (z : ℝ)) ∂(P₁.map (W m)) :=
              (integral_map (hW_meas m).aemeasurable hcont_nn.aestronglyMeasurable).symm
          _ = ∫ z : ℝ≥0, Real.exp (-θ * (z : ℝ)) ∂F := by rw [(hW_law m).map_eq]
          _ = ∫ y : ℝ, Real.exp (-θ * y) ∂(F.map NNReal.toReal) :=
              (integral_map measurable_coe_nnreal_real.aemeasurable
                hcont_r.aestronglyMeasurable).symm
          _ = φ := by rw [hF_coe]
    dsimp only [M₁]
    rw [Measure.lintegral_bind (measurable_delayedRenewalMeasure hY₀_meas hW_meas).aemeasurable
      (by fun_prop :
        Measurable fun x : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-θ * (x : ℝ)))).aemeasurable]
    have hsum_pt : ∀ ω, ∫⁻ x : ℝ≥0, ENNReal.ofReal (Real.exp (-θ * (x : ℝ)))
        ∂delayedRenewalMeasure Y₀ W ω =
        ∑' m : ℕ, ENNReal.ofReal (Real.exp (-θ * (Y₀ ω : ℝ))) *
          ENNReal.ofReal (Real.exp (-θ * (TauCeti.Probability.arrival W m ω : ℝ))) := by
      intro ω
      rw [delayedRenewalMeasure_def, lintegral_sum_measure]
      refine tsum_congr fun m ↦ ?_
      rw [lintegral_dirac' _ (by fun_prop), NNReal.coe_add, mul_add, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
    simp_rw [hsum_pt]
    have hm_term : ∀ m : ℕ, AEMeasurable (fun ω ↦
        ENNReal.ofReal (Real.exp (-θ * (Y₀ ω : ℝ))) *
          ENNReal.ofReal (Real.exp (-θ * (TauCeti.Probability.arrival W m ω : ℝ)))) P₁ := by
      intro m
      exact ((ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_coe_nnreal_real.comp hY₀_meas)))).mul
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_coe_nnreal_real.comp (hm_arr m)))))).aemeasurable
    rw [lintegral_tsum hm_term]
    have hterm_eq : ∀ m : ℕ,
        ∫⁻ ω, ENNReal.ofReal (Real.exp (-θ * (Y₀ ω : ℝ))) *
          ENNReal.ofReal (Real.exp (-θ * (TauCeti.Probability.arrival W m ω : ℝ))) ∂P₁ =
        ENNReal.ofReal ((1 - φ) / (θ * μ)) * (ENNReal.ofReal φ) ^ m := by
      intro m
      have hind_arr : IndepFun Y₀ (TauCeti.Probability.arrival W m) P₁ := by
        have hc := hYW_indep.comp measurable_id
          (Finset.measurable_sum (Finset.range m) fun i _ ↦ measurable_pi_apply i)
        refine hc.congr (ae_of_all _ fun _ ↦ rfl) (ae_of_all _ fun ω ↦ ?_)
        dsimp only [Function.comp_apply]
        rw [TauCeti.Probability.arrival_def]
      let gY : Ω₁ → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (-θ * (Y₀ ω : ℝ)))
      let gA : Ω₁ → ℝ≥0∞ := fun ω ↦
        ENNReal.ofReal (Real.exp (-θ * (TauCeti.Probability.arrival W m ω : ℝ)))
      have hgY : Measurable gY := ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_coe_nnreal_real.comp hY₀_meas)))
      have hgA : Measurable gA := ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_coe_nnreal_real.comp (hm_arr m))))
      have hind_exp : IndepFun gY gA P₁ := hind_arr.comp
        (φ := fun a : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-θ * (a : ℝ))))
        (ψ := fun b : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-θ * (b : ℝ))))
        (by fun_prop) (by fun_prop)
      have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hgY hgA hind_exp
      dsimp only [Pi.mul_apply, gY, gA] at hmul
      rw [hmul, hY₀_lap, hW_lap m]
    simp_rw [hterm_eq]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hφ_nonneg,
      ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hφ_lt_one),
      ← ENNReal.ofReal_mul (div_nonneg (sub_nonneg.mpr hφ_lt_one.le) (by positivity))]
    congr 1
    have hne : 1 - φ ≠ 0 := (sub_pos.mpr hφ_lt_one).ne'
    field_simp
  have hlap_M₂ : ∀ θ : ℝ, 0 < θ →
      ∫⁻ x : ℝ≥0, ENNReal.ofReal (Real.exp (-θ * (x : ℝ))) ∂M₂ =
        ENNReal.ofReal (1 / (θ * μ)) := by
    intro θ hθ
    dsimp only [M₂]
    rw [lintegral_smul_measure, smul_eq_mul]
    have hnnv : ∫⁻ x : ℝ≥0, ENNReal.ofReal (Real.exp (-θ * (x : ℝ))) ∂TauCeti.nnvolume =
        ENNReal.ofReal (1 / θ) := by
      have hmap := lintegral_map (μ := TauCeti.nnvolume)
        (f := fun y : ℝ ↦ ENNReal.ofReal (Real.exp (-θ * y))) (by fun_prop)
        measurable_coe_nnreal_real
      rw [TauCeti.map_coe_nnvolume] at hmap
      rw [← hmap]
      have hioi : volume.restrict (Set.Ici (0 : ℝ)) = volume.restrict (Set.Ioi (0 : ℝ)) :=
        Measure.restrict_congr_set Ioi_ae_eq_Ici.symm
      rw [hioi, ← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hθ) 0)
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      congr 1
      let _ := isProbabilityMeasure_expMeasure hθ
      have hexp1 : ∫ _ : ℝ, (1 : ℝ) ∂expMeasure θ = 1 := by simp
      rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hθ] at hexp1
      simp only [smul_eq_mul, mul_one] at hexp1
      rw [integral_const_mul] at hexp1
      have hθ_ne : θ ≠ 0 := hθ.ne'
      have hneg_mul : (∫ y in Set.Ioi (0 : ℝ), Real.exp (-θ * y)) =
          ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(θ * y)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by rw [neg_mul]
      rw [hneg_mul]
      field_simp at hexp1 ⊢
      linarith
    rw [hnnv, ← ENNReal.ofReal_mul (one_div_nonneg.mpr hμ_pos.le)]
    congr 1
    ring
  let w_neg : ℝ≥0 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-(x : ℝ)))
  let w_pos : ℝ≥0 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (x : ℝ))
  have hw_neg : Measurable w_neg := by fun_prop
  have hw_pos : Measurable w_pos := by fun_prop
  let ν₁ := M₁.withDensity w_neg
  let ν₂ := M₂.withDensity w_neg
  have hν₁_fin : IsFiniteMeasure ν₁ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simpa [w_neg] using (hlap_eq 1 zero_lt_one).trans_lt ENNReal.ofReal_lt_top
  have hν₂_fin : IsFiniteMeasure ν₂ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simpa [w_neg] using (hlap_M₂ 1 zero_lt_one).trans_lt ENNReal.ofReal_lt_top
  have hν_eq : ν₁ = ν₂ := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_natCast_mul_eq fun k ↦ ?_
    have hint1 : Integrable (fun x : ℝ≥0 ↦ Real.exp (-(k : ℝ) * (x : ℝ))) ν₁ := by
      refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k)) x.coe_nonneg
    have hint2 : Integrable (fun x : ℝ≥0 ↦ Real.exp (-(k : ℝ) * (x : ℝ))) ν₂ := by
      refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k)) x.coe_nonneg
    have hprod_eq : (w_neg * fun x : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(k : ℝ) * (x : ℝ)))) =
        fun x : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-((k : ℝ) + 1) * (x : ℝ))) := by
      ext x
      dsimp only [Pi.mul_apply, w_neg]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring
    have hl1 : ENNReal.ofReal (∫ x : ℝ≥0, Real.exp (-(k : ℝ) * (x : ℝ)) ∂ν₁) =
        ENNReal.ofReal (1 / (((k : ℝ) + 1) * μ)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint1 (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
        lintegral_withDensity_eq_lintegral_mul _ hw_neg (by fun_prop), hprod_eq]
      exact hlap_eq ((k : ℝ) + 1) (by positivity)
    have hl2 : ENNReal.ofReal (∫ x : ℝ≥0, Real.exp (-(k : ℝ) * (x : ℝ)) ∂ν₂) =
        ENNReal.ofReal (1 / (((k : ℝ) + 1) * μ)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
        lintegral_withDensity_eq_lintegral_mul _ hw_neg (by fun_prop), hprod_eq]
      exact hlap_M₂ ((k : ℝ) + 1) (by positivity)
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      (integral_nonneg fun _ ↦ (Real.exp_pos _).le)).mp (hl1.trans hl2.symm)
  have hrec : ∀ M : Measure ℝ≥0, (M.withDensity w_neg).withDensity w_pos = M := by
    intro M
    rw [← withDensity_mul M hw_neg hw_pos]
    have hmul1 : w_neg * w_pos = 1 := by
      ext x
      dsimp only [Pi.mul_apply, w_neg, w_pos, Pi.one_apply]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        ENNReal.ofReal_one]
    rw [hmul1, withDensity_one]
  calc M₁ = ν₁.withDensity w_pos := (hrec M₁).symm
    _ = ν₂.withDensity w_pos := by rw [hν_eq]
    _ = M₂ := hrec M₂

lemma renewalFunction_zero_of_singleton_zero {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (h0 : F {0} = 0) : F.renewalFunction 0 = 0 := by
  let P_W : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ F
  have hindep : iIndepFun (fun k (w : ℕ → ℝ≥0) ↦ w k) P_W :=
    TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hid : ∀ k, IdentDistrib (fun w : ℕ → ℝ≥0 ↦ w k) (fun w ↦ w 0) P_W P_W :=
    fun k ↦ F.identDistrib_eval_infinitePi k 0
  have hmap0 : P_W.map (fun w : ℕ → ℝ≥0 ↦ w 0) = F := Measure.infinitePi_map_eval _ 0
  rw [← hmap0, ← TauCeti.Probability.lintegral_renewalCount hindep hid 0]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  have hw0_pos : ∀ᵐ w ∂P_W, w 0 ≠ 0 := by
    rw [ae_iff]
    have hpre : {w : ℕ → ℝ≥0 | ¬ w 0 ≠ 0} = (fun w : ℕ → ℝ≥0 ↦ w 0) ⁻¹' {0} := by ext w; simp
    rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 0), hmap0, h0]
  filter_upwards [hw0_pos] with w hw0
  rw [Pi.zero_apply, TauCeti.Probability.renewalCount_def]
  refine tsum_eq_zero_iff.mpr fun n ↦ ?_
  have hgt : ¬ TauCeti.Probability.arrival (fun k (w' : ℕ → ℝ≥0) ↦ w' k) (n + 1) w ≤ 0 := by
    rw [TauCeti.Probability.arrival_def, Finset.sum_range_succ']
    intro hle
    exact hw0 ((le_add_self.trans hle).antisymm (zero_le : 0 ≤ w 0))
  exact ite_eq_right hgt

/-- Small-interval hit-rate limit for stationary delayed renewal processes:
`P₁.real {ω | delayedRenewalMeasure Y₀ W ω (Set.Ioc a (a + h)) ≠ 0} / h → 1 / μ` as `h → 0⁺`. -/
theorem tendsto_delayedRenewalMeasure_Ioc_ne_zero {Ω₁ : Type*} [MeasurableSpace Ω₁]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y)
    (hf_neg : ∀ y < 0, f y = 0)
    (hF_prob : IsProbabilityMeasure (volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (f y)))
    (hmean_int : Integrable (fun y : ℝ ↦ y)
      (volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (f y)))
    {Y₀ : Ω₁ → ℝ≥0} (hY₀_meas : Measurable Y₀)
    (hY₀_law : HasLaw (fun ω ↦ (Y₀ ω : ℝ))
      (integratedTailMeasure (volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (f y))) P₁)
    {W : ℕ → Ω₁ → ℝ≥0} (hW_meas : ∀ m, Measurable (W m)) (hW_indep : iIndepFun W P₁)
    (hW_law : ∀ m, HasLaw (W m)
      ((volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (f y)).map Real.toNNReal) P₁)
    (hYW_indep : IndepFun Y₀ (fun ω m ↦ W m ω) P₁) (a : ℝ≥0) :
    Tendsto (fun h : ℝ≥0 ↦
      P₁.real {ω | delayedRenewalMeasure Y₀ W ω (Set.Ioc a (a + h)) ≠ 0} / (h : ℝ))
      (𝓝[>] 0)
      (𝓝 (1 / ∫ y : ℝ, y ∂(volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (f y)))) := by
  let F_real : Measure ℝ := volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (f y)
  let _ : IsProbabilityMeasure F_real := hF_prob
  let F : Measure ℝ≥0 := F_real.map Real.toNNReal
  let _ : IsProbabilityMeasure F :=
    (Measure.isProbabilityMeasure_map_iff measurable_real_toNNReal.aemeasurable).mpr inferInstance
  let μ : ℝ := ∫ y : ℝ, y ∂F_real
  have hbasic := pdf_measure_basic hf_meas hf_neg hF_prob hmean_int
  have hF0 : F {0} = 0 := hbasic.2.2.1
  have hμ_pos : 0 < μ := hbasic.2.2.2.2
  have hbind := bind_delayedRenewalMeasure_eq_smul_nnvolume hf_meas hf_nonneg hf_neg hF_prob
    hmean_int hY₀_meas hY₀_law hW_meas hW_indep hW_law hYW_indep
  have hm_arr : ∀ m : ℕ, Measurable (TauCeti.Probability.arrival W m) := fun m ↦ by
    rw [funext (TauCeti.Probability.arrival_def W m)]
    exact Finset.measurable_sum _ fun i _ ↦ hW_meas i
  let S : ℕ → Ω₁ → ℝ≥0 := fun m ω ↦ Y₀ ω + TauCeti.Probability.arrival W m ω
  have hS_meas : ∀ m, Measurable (S m) := fun m ↦ hY₀_meas.add (hm_arr m)
  have hS_mono : ∀ ω, Monotone (fun m ↦ S m ω) := fun ω ↦
    monotone_nat_of_le_succ fun m ↦ by
      dsimp only [S]
      rw [TauCeti.Probability.arrival_def, TauCeti.Probability.arrival_def, Finset.sum_range_succ,
        ← add_assoc]
      exact le_self_add
  have hmean_h : ∀ h : ℝ≥0,
      ∫⁻ ω, delayedRenewalMeasure Y₀ W ω (Set.Ioc a (a + h)) ∂P₁ =
        ENNReal.ofReal ((h : ℝ) / μ) := by
    intro h
    rw [← Measure.bind_apply measurableSet_Ioc
      (measurable_delayedRenewalMeasure hY₀_meas hW_meas).aemeasurable,
      hbind, smul_apply, smul_eq_mul, TauCeti.nnvolume_Ioc, add_tsub_cancel_left,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (one_div_nonneg.mpr hμ_pos.le),
      one_div_mul_eq_div]
  have hineq : ∀ h : ℝ≥0,
      P₁ {ω | delayedRenewalMeasure Y₀ W ω (Set.Ioc a (a + h)) ≠ 0} ≤
        ENNReal.ofReal ((h : ℝ) / μ) ∧
      ENNReal.ofReal ((h : ℝ) / μ) ≤
        P₁ {ω | delayedRenewalMeasure Y₀ W ω (Set.Ioc a (a + h)) ≠ 0} *
          (1 + F.renewalFunction h) := by
    intro h
    let E := {ω | delayedRenewalMeasure Y₀ W ω (Set.Ioc a (a + h)) ≠ 0}
    have hE_meas : MeasurableSet E :=
      ((measurableSet_eq_fun (Measure.measurable_coe measurableSet_Ioc) measurable_const).compl)
        |>.preimage (measurable_delayedRenewalMeasure hY₀_meas hW_meas)
    refine ⟨?_, ?_⟩
    · rw [← hmean_h h, ← lintegral_indicator_one hE_meas]
      refine lintegral_mono fun ω ↦ ?_
      by_cases hω : ω ∈ E
      · rw [Set.indicator_of_mem hω, Pi.one_apply]
        dsimp only [E, Set.mem_ofPred_eq] at hω
        rw [delayedRenewalMeasure_def, Measure.sum_apply _ measurableSet_Ioc] at hω ⊢
        have hex_m : ∃ m : ℕ, Measure.dirac (S m ω) (Set.Ioc a (a + h)) ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hω (tsum_eq_zero_iff.mpr hall)
        obtain ⟨m, hm⟩ := hex_m
        calc (1 : ℝ≥0∞) = Measure.dirac (S m ω) (Set.Ioc a (a + h)) := by
              rw [Measure.dirac_apply' _ measurableSet_Ioc]
              by_cases hmem : S m ω ∈ Set.Ioc a (a + h)
              · simp [hmem]
              · simp [hmem] at hm
          _ ≤ ∑' k, Measure.dirac (S k ω) (Set.Ioc a (a + h)) :=
              le_tsum (fun k ↦ Measure.dirac (S k ω) (Set.Ioc a (a + h))) m
      · simp [hω]
    · let Am : ℕ → Set Ω₁ := fun m ↦
        {ω | (∀ r < m, S r ω ≤ a) ∧ S m ω ∈ Set.Ioc a (a + h)}
      have hAm_meas : ∀ m, MeasurableSet (Am m) := fun m ↦ by
        have h1 : MeasurableSet {ω | ∀ r ∈ Finset.range m, S r ω ≤ a} := by
          have heq : {ω | ∀ r ∈ Finset.range m, S r ω ≤ a} =
              ⋂ r ∈ Finset.range m, {ω | S r ω ≤ a} := by ext ω; simp
          rw [heq]
          exact Finset.measurableSet_biInter _ fun r _ ↦
            measurableSet_le (hS_meas r) measurable_const
        have h1' : {ω | ∀ r < m, S r ω ≤ a} = {ω | ∀ r ∈ Finset.range m, S r ω ≤ a} := by
          ext ω; simp
        rw [show Am m = {ω | ∀ r < m, S r ω ≤ a} ∩ {ω | S m ω ∈ Set.Ioc a (a + h)} from rfl, h1']
        exact h1.inter (measurableSet_Ioc.preimage (hS_meas m))
      have hAm_disj : Pairwise (Function.onFun Disjoint Am) := by
        intro m₁ m₂ hne
        rw [Function.onFun, Set.disjoint_left]
        intro ω h₁ h₂
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact not_lt_of_ge (h₂.1 m₁ hlt) h₁.2.1
        · exact not_lt_of_ge (h₁.1 m₂ hgt) h₂.2.1
      have hAm_union : ⋃ m, Am m = E := by
        ext ω
        simp only [Set.mem_iUnion, E, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨m, _, hm⟩
          rw [delayedRenewalMeasure_def, Measure.sum_apply _ measurableSet_Ioc]
          intro hzero
          have hm0 := tsum_eq_zero_iff.mp hzero m
          simp [Measure.dirac_apply' _ measurableSet_Ioc, S, hm] at hm0
        · intro hne
          rw [delayedRenewalMeasure_def, Measure.sum_apply _ measurableSet_Ioc] at hne
          have hex : ∃ m : ℕ, S m ω ∈ Set.Ioc a (a + h) := by
            by_contra hall
            push Not at hall
            refine hne (tsum_eq_zero_iff.mpr fun m ↦ ?_)
            simp [Measure.dirac_apply' _ measurableSet_Ioc, S, hall m]
          classical
          let m := Nat.find hex
          refine ⟨m, fun r hr ↦ ?_, Nat.find_spec hex⟩
          have hnot : S r ω ∉ Set.Ioc a (a + h) := Nat.find_min hex hr
          have hle_m : S r ω ≤ a + h := (hS_mono ω hr.le).trans (Nat.find_spec hex).2
          by_contra hgt
          exact hnot ⟨not_le.mp hgt, hle_m⟩
      have htsum_shift : ∀ (g : ℕ → ℝ≥0∞) (m : ℕ),
          (∑' r : ℕ, g r) = (∑ r ∈ Finset.range m, g r) + ∑' d : ℕ, g (m + d) := by
        intro g m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [ih, Finset.sum_range_succ, add_assoc]
          congr 1
          rw [tsum_eq_zero_add' CompleteLattice.summable, Nat.add_zero]
          congr 1
          exact tsum_congr fun d ↦ congrArg g (by omega)
      have hpt_le : ∀ ω, delayedRenewalMeasure Y₀ W ω (Set.Ioc a (a + h)) ≤
          ∑' m : ℕ, (Am m).indicator
            (fun ω' ↦ 1 + TauCeti.Probability.renewalCount (fun k ω'' ↦ W (m + k) ω'') h ω') ω := by
        intro ω
        by_cases hω : ω ∈ E
        · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hAm_union.symm ▸ hω)
          have hsingle : ∑' k : ℕ, (Am k).indicator
              (fun ω' ↦ 1 + TauCeti.Probability.renewalCount (fun l ω'' ↦ W (k + l) ω'') h ω') ω =
              1 + TauCeti.Probability.renewalCount (fun l ω'' ↦ W (m + l) ω'') h ω := by
            rw [tsum_eq_single m]
            · simp [hm]
            · intro k hkm
              have hnot : ω ∉ Am k := fun hk ↦ Set.disjoint_left.mp (hAm_disj hkm) hk hm
              simp [hnot]
          rw [hsingle, delayedRenewalMeasure_def, Measure.sum_apply _ measurableSet_Ioc,
            htsum_shift _ m]
          have hpre0 : ∑ r ∈ Finset.range m, Measure.dirac (S r ω) (Set.Ioc a (a + h)) = 0 := by
            refine Finset.sum_eq_zero fun r hr ↦ ?_
            have hle_a : S r ω ≤ a := hm.1 r (Finset.mem_range.mp hr)
            have hnot : S r ω ∉ Set.Ioc a (a + h) := fun hc ↦ not_lt_of_ge hle_a hc.1
            simp [Measure.dirac_apply' _ measurableSet_Ioc, hnot]
          rw [hpre0, zero_add, tsum_eq_zero_add' CompleteLattice.summable]
          have hd0 : Measure.dirac (S (m + 0) ω) (Set.Ioc a (a + h)) = 1 := by
            simp [Measure.dirac_apply' _ measurableSet_Ioc, hm.2]
          rw [hd0]
          refine add_le_add le_rfl ?_
          rw [TauCeti.Probability.renewalCount_def]
          refine tsum_le_tsum fun d ↦ ?_
          rw [Measure.dirac_apply' _ measurableSet_Ioc]
          by_cases hmem : S (m + (d + 1)) ω ∈ Set.Ioc a (a + h)
          · have harr_eq : S (m + (d + 1)) ω =
                S m ω + TauCeti.Probability.arrival (fun l ω'' ↦ W (m + l) ω'') (d + 1) ω := by
              dsimp only [S]
              rw [TauCeti.Probability.arrival_def, Finset.sum_range_add, add_assoc,
                TauCeti.Probability.arrival_def, TauCeti.Probability.arrival_def]
            have hle_h : TauCeti.Probability.arrival (fun l ω'' ↦ W (m + l) ω'') (d + 1) ω ≤ h := by
              have h1 : S m ω +
                  TauCeti.Probability.arrival (fun l ω'' ↦ W (m + l) ω'') (d + 1) ω ≤ a + h :=
                harr_eq ▸ hmem.2
              exact le_of_add_le_add_left (a := a) ((add_le_add hm.2.1.le le_rfl).trans h1)
            rw [Set.indicator_of_mem hmem, Pi.one_apply, ite_eq_left hle_h]
          · rw [Set.indicator_of_notMem hmem]
            exact zero_le
        · have h0 : delayedRenewalMeasure Y₀ W ω (Set.Ioc a (a + h)) = 0 := by
            simpa [E] using hω
          rw [h0]
          exact zero_le
      have hm_rc_base : Measurable fun w : ℕ → ℝ≥0 ↦
          TauCeti.Probability.renewalCount (fun l (w' : ℕ → ℝ≥0) ↦ w' l) h w := by
        have hfn : (fun w : ℕ → ℝ≥0 ↦
            TauCeti.Probability.renewalCount (fun l (w' : ℕ → ℝ≥0) ↦ w' l) h w) =
            fun w ↦ ∑' d : ℕ,
              if (∑ l ∈ Finset.range (d + 1), w l) ≤ h then (1 : ℝ≥0∞) else 0 := by
          ext w
          rw [TauCeti.Probability.renewalCount_def]
          simp only [TauCeti.Probability.arrival_def]
        rw [hfn]
        exact Measurable.tsum fun d ↦ Measurable.ite
          (measurableSet_le (Finset.measurable_sum _ fun l _ ↦ measurable_pi_apply l)
            measurable_const) measurable_const measurable_const
      rw [← hmean_h h]
      calc ∫⁻ ω, delayedRenewalMeasure Y₀ W ω (Set.Ioc a (a + h)) ∂P₁
          ≤ ∫⁻ ω, ∑' m : ℕ, (Am m).indicator
              (fun ω' ↦ 1 +
                TauCeti.Probability.renewalCount (fun l ω'' ↦ W (m + l) ω'') h ω') ω ∂P₁ :=
            lintegral_mono hpt_le
        _ = ∑' m : ℕ, ∫⁻ ω, (Am m).indicator
              (fun ω' ↦ 1 +
                TauCeti.Probability.renewalCount (fun l ω'' ↦ W (m + l) ω'') h ω') ω ∂P₁ := by
            refine lintegral_tsum fun m ↦ ?_
            have hm_rc_m : Measurable fun ω' : Ω₁ ↦
                1 + TauCeti.Probability.renewalCount (fun l ω'' ↦ W (m + l) ω'') h ω' := by
              have hcomp : (fun ω' : Ω₁ ↦
                  TauCeti.Probability.renewalCount (fun l ω'' ↦ W (m + l) ω'') h ω') =
                  (fun w : ℕ → ℝ≥0 ↦
                    TauCeti.Probability.renewalCount (fun l w' ↦ w' l) h w) ∘
                  (fun ω' l ↦ W (m + l) ω') := by
                ext ω'
                simp [TauCeti.Probability.renewalCount_def, TauCeti.Probability.arrival_def]
              have hm_rc_only : Measurable fun ω' : Ω₁ ↦
                  TauCeti.Probability.renewalCount (fun l ω'' ↦ W (m + l) ω'') h ω' := by
                rw [hcomp]
                exact hm_rc_base.comp (measurable_pi_iff.mpr fun l ↦ hW_meas (m + l))
              exact measurable_const.add hm_rc_only
            exact (hm_rc_m.indicator (hAm_meas m)).aemeasurable
        _ = ∑' m : ℕ, P₁ (Am m) * (1 + F.renewalFunction h) := by
            refine tsum_congr fun m ↦ ?_
            let pre : Ω₁ → ℝ≥0 × (Fin m → ℝ≥0) := fun ω ↦ (Y₀ ω, fun i : Fin m ↦ W i.1 ω)
            let post : Ω₁ → (ℕ → ℝ≥0) := fun ω l ↦ W (m + l) ω
            have hpre_meas : Measurable pre :=
              hY₀_meas.prodMk (measurable_pi_iff.mpr fun i ↦ hW_meas i.1)
            have hpost_meas : Measurable post := measurable_pi_iff.mpr fun l ↦ hW_meas (m + l)
            have hind_pre_post :=
              (indepFun_Y0_prefix_post hY₀_meas hW_meas hW_indep hW_law hYW_indep m).1
            let Am_set : Set (ℝ≥0 × (Fin m → ℝ≥0)) :=
              {q | (∀ r : Fin m,
                q.1 + (∑ i ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < r.1), q.2 i) ≤ a) ∧
                q.1 + (∑ i : Fin m, q.2 i) ∈ Set.Ioc a (a + h)}
            have hsum_lt_eq : ∀ (ω : Ω₁) (r : Fin m),
                (∑ i ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < r.1), W i.1 ω) =
                  ∑ k ∈ Finset.range r.1, W k ω := by
              intro ω r
              refine Finset.sum_bij (fun i _ ↦ i.1) ?_ ?_ ?_ ?_
              · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
              · intro i₁ _ i₂ _ heq; exact Fin.ext heq
              · intro k hk
                exact ⟨⟨k, (Finset.mem_range.mp hk).trans r.2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩
              · intro _ _; rfl
            have hAm_pre : Am m = pre ⁻¹' Am_set := by
              ext ω
              simp only [Am, Am_set, pre, Set.mem_preimage, Set.mem_ofPred_eq, S,
                TauCeti.Probability.arrival_def]
              refine and_congr ?_ (by rw [Fin.sum_univ_eq_sum_range (fun k ↦ W k ω) m])
              exact ⟨fun hall r ↦ by rw [hsum_lt_eq]; exact hall r.1 r.2,
                fun hall r hr ↦ by have h1 := hall ⟨r, hr⟩; rwa [hsum_lt_eq] at h1⟩
            have hAm_set_meas : MeasurableSet Am_set := by
              have heq_set : Am_set =
                  (⋂ r : Fin m, {q : ℝ≥0 × (Fin m → ℝ≥0) |
                    q.1 + (∑ i ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < r.1), q.2 i) ≤ a}) ∩
                  {q : ℝ≥0 × (Fin m → ℝ≥0) |
                    q.1 + (∑ i : Fin m, q.2 i) ∈ Set.Ioc a (a + h)} := by
                ext q; simp [Am_set]
              rw [heq_set]
              refine (MeasurableSet.iInter fun r ↦ measurableSet_le
                (measurable_fst.add (Finset.measurable_sum _ fun i _ ↦
                  (measurable_pi_apply i).comp measurable_snd)) measurable_const).inter ?_
              exact measurableSet_Ioc.preimage
                (measurable_fst.add (Finset.measurable_sum _ fun i _ ↦
                  (measurable_pi_apply i).comp measurable_snd))
            let rc_fn : (ℕ → ℝ≥0) → ℝ≥0∞ := fun w ↦
              1 + TauCeti.Probability.renewalCount (fun l (w' : ℕ → ℝ≥0) ↦ w' l) h w
            have hrc_meas : Measurable rc_fn := measurable_const.add hm_rc_base
            let ind_fn : ℝ≥0 × (Fin m → ℝ≥0) → ℝ≥0∞ := Am_set.indicator (fun _ ↦ (1 : ℝ≥0∞))
            have hind_ind : IndepFun (ind_fn ∘ pre) (rc_fn ∘ post) P₁ :=
              hind_pre_post.comp (measurable_const.indicator hAm_set_meas) hrc_meas
            have hpt_prod : ∀ ω, (Am m).indicator
                (fun ω' ↦ 1 +
                  TauCeti.Probability.renewalCount (fun l ω'' ↦ W (m + l) ω'') h ω') ω =
                ((ind_fn ∘ pre) * (rc_fn ∘ post)) ω := by
              intro ω
              dsimp only [Pi.mul_apply, Function.comp_apply, ind_fn, rc_fn, post]
              rw [hAm_pre]
              by_cases hmem : pre ω ∈ Am_set <;> simp [hmem,
                TauCeti.Probability.renewalCount_def, TauCeti.Probability.arrival_def]
            simp_rw [hpt_prod]
            rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
              ((measurable_const.indicator hAm_set_meas).comp hpre_meas)
              (hrc_meas.comp hpost_meas) hind_ind]
            congr 1
            · have hcomp_ind : ((Am_set.indicator fun _ ↦ (1 : ℝ≥0∞)) ∘ pre) =
                  (Am m).indicator (fun _ ↦ 1) := by
                ext ω
                rw [Function.comp_apply, ← Set.indicator_comp_right, ← hAm_pre]
                rfl
              rw [hcomp_ind]
              exact lintegral_indicator_one (hAm_meas m)
            · dsimp only [Function.comp_def, rc_fn, post]
              have hshift_indep : iIndepFun (fun l ω ↦ W (m + l) ω) P₁ :=
                hW_indep.precomp (fun l₁ l₂ heq ↦ Nat.add_left_cancel heq)
              have hshift_id : ∀ l, IdentDistrib (fun ω ↦ W (m + l) ω) (fun ω ↦ W (m + 0) ω)
                  P₁ P₁ := fun l ↦ (hW_law (m + l)).identDistrib (hW_law (m + 0))
              have hpt_rc : ∀ ω, TauCeti.Probability.renewalCount (fun l w' ↦ w' l) h
                  (fun l ↦ W (m + l) ω) =
                  TauCeti.Probability.renewalCount (fun l ω' ↦ W (m + l) ω') h ω := fun _ ↦ by
                simp [TauCeti.Probability.renewalCount_def, TauCeti.Probability.arrival_def]
              simp_rw [hpt_rc]
              rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
                TauCeti.Probability.lintegral_renewalCount hshift_indep hshift_id h,
                (hW_law (m + 0)).map_eq]
        _ = (∑' m : ℕ, P₁ (Am m)) * (1 + F.renewalFunction h) := ENNReal.tsum_mul_right
        _ = P₁ E * (1 + F.renewalFunction h) := by
            rw [← measure_iUnion hAm_disj hAm_meas, hAm_union]
  have hrf_lt : ∀ h : ℝ≥0, F.renewalFunction h < ∞ :=
    Measure.renewalFunction_lt_top F (by rw [hF0]; exact zero_lt_one)
  have hrf_lim : Tendsto (fun h : ℝ≥0 ↦ (F.renewalFunction h).toReal) (𝓝[>] 0) (𝓝 0) := by
    have hcont := (F.continuousWithinAt_renewalFunction_Ici 0).tendsto.mono_left
      (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    rw [renewalFunction_zero_of_singleton_zero hF0] at hcont
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hcont
  have hlow_lim : Tendsto (fun h : ℝ≥0 ↦ (1 / μ) / (1 + (F.renewalFunction h).toReal))
      (𝓝[>] 0) (𝓝 ((1 / μ) / (1 + 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add hrf_lim) (by norm_num)
  rw [add_zero, div_one] at hlow_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin] with h (hh : (0 : ℝ≥0) < h)
    have hh_real : (0 : ℝ) < (h : ℝ) := NNReal.coe_pos.mpr hh
    have hfin_rhs : P₁ {ω | delayedRenewalMeasure Y₀ W ω (Set.Ioc a (a + h)) ≠ 0} *
        (1 + F.renewalFunction h) ≠ ∞ :=
      ENNReal.mul_ne_top (measure_ne_top _ _) (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
        (hrf_lt h).ne⟩)
    have hto := ENNReal.toReal_mono hfin_rhs (hineq h).2
    rw [ENNReal.toReal_ofReal (div_nonneg hh_real.le hμ_pos.le),
      ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.one_ne_top (hrf_lt h).ne,
      ENNReal.toReal_one] at hto
    have hden_pos : 0 < 1 + (F.renewalFunction h).toReal :=
      add_pos_of_pos_of_nonneg zero_lt_one ENNReal.toReal_nonneg
    rw [div_le_iff₀ hden_pos, div_mul_eq_mul_div, le_div_iff₀ hh_real]
    have hto' : (h : ℝ) * (1 / μ) ≤
        P₁.real {ω | delayedRenewalMeasure Y₀ W ω (Set.Ioc a (a + h)) ≠ 0} *
          (1 + (F.renewalFunction h).toReal) := by
      rw [Measure.real]
      linarith [show (h : ℝ) / μ = (h : ℝ) * (1 / μ) by ring]
    linarith
  · filter_upwards [eventually_mem_nhdsWithin] with h (hh : (0 : ℝ≥0) < h)
    have hh_real : (0 : ℝ) < (h : ℝ) := NNReal.coe_pos.mpr hh
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hineq h).1
    rw [ENNReal.toReal_ofReal (div_nonneg hh_real.le hμ_pos.le)] at h1
    rw [div_le_iff₀ hh_real]
    have h1' : P₁.real {ω | delayedRenewalMeasure Y₀ W ω (Set.Ioc a (a + h)) ≠ 0} ≤
        (h : ℝ) / μ := h1
    have hrhs_eq : (1 / μ) * (h : ℝ) = (h : ℝ) / μ := one_div_mul_eq_div μ (h : ℝ)
    linarith

end StationaryRenewalHitRate

end Papers.arxiv_2409_18362

end

end
