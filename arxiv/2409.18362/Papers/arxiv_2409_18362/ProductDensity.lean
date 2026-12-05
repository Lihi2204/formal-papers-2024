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

public import Papers.arxiv_2409_18362.ProductDensityStationary

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Stationary Renewal Product Densities and Coinciding-Density Bridge (Section 3)

This module proves the small-interval consecutive-arrival limit for stationary (equilibrium
delayed) renewal point processes `delayedRenewalMeasure Y₀ W` (`Eq. \ref{renewal}` of `main.tex`)
and combines it with `tendsto_cox_consecutiveIntervalEvent_eq_dsppProductDensity` to establish
`coinciding_densities_of_cox_eq_stationaryRenewal` directly from point-process equality in law.

## Main declarations

* `tendsto_stationaryRenewal_consecutiveIntervalEvent_eq_renewalProductDensity`
* `coinciding_densities_of_cox_eq_stationaryRenewal`

## Source correspondence

* Section 3 (Eqs. `\label{renewal}` and `\label{dspp}`) of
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

/-! ### Stationary renewal consecutive-interval limit and coinciding-density theorem -/

section StationaryRenewalProductDensity

private def postEvent {n : ℕ} (x : Fin n → ℝ≥0) (u₀ h : ℝ≥0) : Set (ℕ → ℝ≥0) :=
  {w : ℕ → ℝ≥0 |
    (∀ i : Fin (n - 1),
      ∃ d : ℕ, 1 ≤ d ∧ u₀ + (∑ l ∈ Finset.range d, w l) ∈
        Set.Ioc (x ⟨i.1 + 1, by omega⟩) (x ⟨i.1 + 1, by omega⟩ + h)) ∧
    (∀ j : Fin (n - 1), ∀ d : ℕ, 1 ≤ d →
      u₀ + (∑ l ∈ Finset.range d, w l) ∉
        Set.Ioc (x ⟨j.1, by omega⟩ + h) (x ⟨j.1 + 1, by omega⟩))}

private lemma measurableSet_postEvent {n : ℕ} (x : Fin n → ℝ≥0) (u₀ h : ℝ≥0) :
    MeasurableSet (postEvent x u₀ h) := by
  have heq : postEvent x u₀ h =
      (⋂ i : Fin (n - 1), ⋃ d : ℕ, ⋃ (_ : 1 ≤ d),
        {w : ℕ → ℝ≥0 | u₀ + (∑ l ∈ Finset.range d, w l) ∈
          Set.Ioc (x ⟨i.1 + 1, by omega⟩) (x ⟨i.1 + 1, by omega⟩ + h)}) ∩
      (⋂ j : Fin (n - 1), ⋂ d : ℕ, ⋂ (_ : 1 ≤ d),
        {w : ℕ → ℝ≥0 | u₀ + (∑ l ∈ Finset.range d, w l) ∈
          Set.Ioc (x ⟨j.1, by omega⟩ + h) (x ⟨j.1 + 1, by omega⟩)}ᶜ) := by
    ext w
    simp only [postEvent, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion, Set.mem_compl_iff,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ by obtain ⟨d, hd1, hd2⟩ := h1 i; exact ⟨d, hd1, hd2⟩, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ by obtain ⟨d, hd1, hd2⟩ := h1 i; exact ⟨d, hd1, hd2⟩, h2⟩⟩
  rw [heq]
  refine (MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iUnion fun _ ↦ ?_).inter
    (MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun _ ↦ ?_)
  · exact measurableSet_Ioc.preimage
      (measurable_const.add (Finset.measurable_sum _ fun l _ ↦ measurable_pi_apply l))
  · exact (measurableSet_Ioc.preimage
      (measurable_const.add (Finset.measurable_sum _ fun l _ ↦ measurable_pi_apply l))).compl

private lemma measurableSet_postEvent_prod {n : ℕ} (x : Fin n → ℝ≥0) (h : ℝ≥0) :
    MeasurableSet {p : ℝ≥0 × (ℕ → ℝ≥0) | p.2 ∈ postEvent x p.1 h} := by
  have heq : {p : ℝ≥0 × (ℕ → ℝ≥0) | p.2 ∈ postEvent x p.1 h} =
      (⋂ i : Fin (n - 1), ⋃ d : ℕ, ⋃ (_ : 1 ≤ d),
        {p : ℝ≥0 × (ℕ → ℝ≥0) | p.1 + (∑ l ∈ Finset.range d, p.2 l) ∈
          Set.Ioc (x ⟨i.1 + 1, by omega⟩) (x ⟨i.1 + 1, by omega⟩ + h)}) ∩
      (⋂ j : Fin (n - 1), ⋂ d : ℕ, ⋂ (_ : 1 ≤ d),
        {p : ℝ≥0 × (ℕ → ℝ≥0) | p.1 + (∑ l ∈ Finset.range d, p.2 l) ∈
          Set.Ioc (x ⟨j.1, by omega⟩ + h) (x ⟨j.1 + 1, by omega⟩)}ᶜ) := by
    ext p
    simp only [postEvent, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion, Set.mem_compl_iff,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ by obtain ⟨d, hd1, hd2⟩ := h1 i; exact ⟨d, hd1, hd2⟩, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ by obtain ⟨d, hd1, hd2⟩ := h1 i; exact ⟨d, hd1, hd2⟩, h2⟩⟩
  rw [heq]
  refine (MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iUnion fun _ ↦ ?_).inter
    (MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun _ ↦ ?_)
  · exact measurableSet_Ioc.preimage
      (measurable_fst.add (Finset.measurable_sum _ fun l _ ↦
        (measurable_pi_apply l).comp measurable_snd))
  · exact (measurableSet_Ioc.preimage
      (measurable_fst.add (Finset.measurable_sum _ fun l _ ↦
        (measurable_pi_apply l).comp measurable_snd))).compl

private lemma postEvent_uniform_limit {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ y, 0 ≤ f y) (hf_neg : ∀ y < 0, f y = 0)
    (hf_cont : ContinuousOn f (Set.Ici 0))
    (hF_prob : IsProbabilityMeasure (volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (f y))) :
    ∀ (n : ℕ) (hn : 1 ≤ n) (x : Fin n → ℝ≥0) (_hx : StrictMono x) (ε : ℝ) (_hε : 0 < ε),
      let F : Measure ℝ≥0 :=
        (volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (f y)).map Real.toNNReal
      let P_W : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ F
      let L : ℝ := ∏ j : Fin (n - 1), f ((x ⟨j.1 + 1, by omega⟩ : ℝ) - (x ⟨j.1, by omega⟩ : ℝ))
      ∀ᶠ h : ℝ≥0 in 𝓝[>] 0, ∀ u₀ ∈ Set.Ioc (x ⟨0, by omega⟩) (x ⟨0, by omega⟩ + h),
        |(P_W.real (postEvent x u₀ h)) / (h : ℝ) ^ (n - 1) - L| ≤ ε := by
  let F_real : Measure ℝ := volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (f y)
  let _ : IsProbabilityMeasure F_real := hF_prob
  let F : Measure ℝ≥0 := F_real.map Real.toNNReal
  let _ : IsProbabilityMeasure F :=
    (Measure.isProbabilityMeasure_map_iff measurable_real_toNNReal.aemeasurable).mpr inferInstance
  let P_W : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ F
  have hF0 : F {0} = 0 := by
    dsimp only [F]
    rw [Measure.map_apply measurable_real_toNNReal (measurableSet_singleton 0)]
    have hpre : Real.toNNReal ⁻¹' ({0} : Set ℝ≥0) = Set.Iio (0 : ℝ) ∪ {0} := by
      ext y; simp [le_iff_lt_or_eq]
    have hneg : F_real (Set.Iio 0) = 0 := by
      rw [withDensity_apply _ measurableSet_Iio]
      exact setLIntegral_eq_zero measurableSet_Iio fun y (hy : y < 0) ↦ by simp [hf_neg y hy]
    have hzero : F_real {0} = 0 := by
      rw [withDensity_apply _ (measurableSet_singleton 0),
        Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure]
    rw [hpre]
    exact nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans (by rw [hneg, hzero, add_zero]))
  have hrf_lim : Tendsto (fun h : ℝ≥0 ↦ (F.renewalFunction h).toReal) (𝓝[>] 0) (𝓝 0) := by
    have hcont := (F.continuousWithinAt_renewalFunction_Ici 0).tendsto.mono_left
      (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    rw [renewalFunction_zero_of_singleton_zero hF0] at hcont
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hcont
  intro n
  induction n with
  | zero => intro hn; omega
  | succ k ih =>
    cases k with
    | zero =>
      intro _ x _ ε hε
      dsimp only
      filter_upwards [eventually_mem_nhdsWithin] with h _ u₀ _
      have huniv : postEvent x u₀ h = Set.univ := by ext w; simp [postEvent]
      rw [huniv, probReal_univ, pow_zero, div_one]
      have hprod1 : (∏ j : Fin 0, f ((x ⟨j.1 + 1, by omega⟩ : ℝ) - (x ⟨j.1, by omega⟩ : ℝ))) = 1 :=
        rfl
      rw [hprod1, sub_self, abs_zero]
      exact hε.le
    | succ m =>
      intro _ x hx ε hε
      dsimp only
      let i0 : Fin (m + 2) := ⟨0, by omega⟩
      let i1 : Fin (m + 2) := ⟨1, by omega⟩
      let x' : Fin (m + 1) → ℝ≥0 := Fin.tail x
      have hx' : StrictMono x' := fun a₁ a₂ hlt ↦ hx (Fin.succ_lt_succ_iff.mpr hlt)
      let L' : ℝ := ∏ j : Fin m, f ((x' ⟨j.1 + 1, by omega⟩ : ℝ) - (x' ⟨j.1, by omega⟩ : ℝ))
      have hL'_nn : 0 ≤ L' := Finset.prod_nonneg fun _ _ ↦ hf_nonneg _
      let gap0 : ℝ := (x i1 : ℝ) - (x i0 : ℝ)
      have hgap0_pos : 0 < gap0 :=
        sub_pos.mpr (NNReal.coe_lt_coe.mpr (hx (Fin.lt_def.mpr Nat.zero_lt_one)))
      obtain ⟨C, hC_spec⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Set.Icc (0 : ℝ) ((x i1 : ℝ) + 2))
        (hf_cont.mono fun y hy ↦ Set.mem_Ici.mpr hy.1)
      let C₁ : ℝ := max C 1
      have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
      have hf_le_C₁ : ∀ y ∈ Set.Icc (0 : ℝ) ((x i1 : ℝ) + 2), f y ≤ C₁ := by
        intro y hy
        have hCy : ‖f y‖ ≤ C := hC_spec y hy
        rw [Real.norm_eq_abs] at hCy
        exact (le_abs_self (f y)).trans (hCy.trans (le_max_left C 1))
      let δ_Q : ℝ := ε / (4 * C₁)
      have hδ_Q_pos : 0 < δ_Q := div_pos hε (by positivity)
      have hih := ih (Nat.succ_pos m) x' hx' δ_Q hδ_Q_pos
      dsimp only at hih
      let δ_f : ℝ := ε / (4 * (L' + 1))
      have hδ_f_pos : 0 < δ_f := div_pos hε (by positivity)
      obtain ⟨η_f, hη_f_pos, hη_f⟩ := Metric.continuousWithinAt_iff.mp
        (hf_cont gap0 (Set.mem_Ici.mpr hgap0_pos.le)) δ_f hδ_f_pos
      have hex_sep : ∃ δ_s : ℝ≥0, 0 < δ_s ∧
          ∀ j : Fin (m + 1), x ⟨j.1, by omega⟩ + 2 * δ_s ≤ x ⟨j.1 + 1, by omega⟩ := by
        let gaps : Finset ℝ≥0 := Finset.univ.image
          (fun j : Fin (m + 1) ↦ (x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩) / 2)
        have hne : gaps.Nonempty := Finset.Nonempty.image ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ _
        let δ_s := gaps.min' hne
        have hpos : 0 < δ_s := by
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem gaps hne)
          dsimp only [δ_s]
          rw [← hj]
          have hlt := hx (Fin.lt_def.mpr (Nat.lt_succ_self j.1) :
            (⟨j.1, by omega⟩ : Fin (m + 2)) < ⟨j.1 + 1, by omega⟩)
          exact div_pos (tsub_pos_of_lt hlt) two_pos
        refine ⟨δ_s, hpos, fun j ↦ ?_⟩
        have hle := Finset.min'_le gaps _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        have h2 : 2 * δ_s ≤ x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩ := by
          have hmul := mul_le_mul_of_nonneg_left hle zero_le_two
          rwa [mul_div_cancel₀ _ two_ne_zero] at hmul
        exact add_le_of_le_tsub_left_of_le
          (hx (Fin.lt_def.mpr (Nat.lt_succ_self j.1) :
            (⟨j.1, by omega⟩ : Fin (m + 2)) < ⟨j.1 + 1, by omega⟩)).le h2
      obtain ⟨δ_s, hδ_s_pos, hδ_s⟩ := hex_sep
      have hev_rf : ∀ᶠ h : ℝ≥0 in 𝓝[>] 0,
          (F.renewalFunction h).toReal * C₁ * (L' + δ_Q) ≤ ε / 2 := by
        have hlim0 : Tendsto (fun h : ℝ≥0 ↦ (F.renewalFunction h).toReal * C₁ * (L' + δ_Q))
            (𝓝[>] 0) (𝓝 (0 * C₁ * (L' + δ_Q))) :=
          (hrf_lim.mul tendsto_const_nhds).mul tendsto_const_nhds
        rw [zero_mul, zero_mul] at hlim0
        exact ((tendsto_order.mp hlim0).2 (ε / 2) (half_pos hε)).mono fun _ hh ↦ hh.le
      let r_max : ℝ≥0 := min (min δ_s 1) (Real.toNNReal (min (η_f / 2) (gap0 / 2)))
      have hr_max_pos : 0 < r_max :=
        lt_min (lt_min hδ_s_pos zero_lt_one)
          (Real.toNNReal_pos.mpr (lt_min (half_pos hη_f_pos) (half_pos hgap0_pos)))
      have hev_r : ∀ᶠ h : ℝ≥0 in 𝓝[>] 0, h < r_max :=
        eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hr_max_pos)
      filter_upwards [eventually_mem_nhdsWithin, hih, hev_rf, hev_r] with
        h (hh_pos : (0 : ℝ≥0) < h) hQ' hrf_bd hh_lt u₀ hu₀
      have hu₀_i0 : u₀ ∈ Set.Ioc (x i0) (x i0 + h) := hu₀
      have hh_real : (0 : ℝ) < (h : ℝ) := NNReal.coe_pos.mpr hh_pos
      have hh_le_1 : h ≤ 1 := hh_lt.le.trans ((min_le_left _ _).trans (min_le_right _ _))
      have hh_sep : ∀ j : Fin (m + 1), x ⟨j.1, by omega⟩ + 2 * h ≤ x ⟨j.1 + 1, by omega⟩ := by
        intro j
        have hle_s : h ≤ δ_s := hh_lt.le.trans ((min_le_left _ _).trans (min_le_left _ _))
        exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle_s zero_le_two)).trans (hδ_s j)
      have hh_η : (h : ℝ) < η_f / 2 := by
        have h1 : h < Real.toNNReal (min (η_f / 2) (gap0 / 2)) :=
          lt_of_lt_of_le hh_lt (min_le_right _ _)
        have h2 := NNReal.coe_lt_coe.mpr h1
        rw [Real.coe_toNNReal _ (le_min (half_pos hη_f_pos).le (half_pos hgap0_pos).le)] at h2
        exact lt_of_lt_of_le h2 (min_le_left _ _)
      have hx01 : x i0 + h ≤ x i1 := by
        have h2h : h ≤ 2 * h := by rw [two_mul]; exact le_self_add
        exact (add_le_add le_rfl h2h).trans (hh_sep ⟨0, by omega⟩)
      let exitPiece : ℕ → Set (ℕ → ℝ≥0) := fun r ↦
        {w : ℕ → ℝ≥0 |
          (∀ c : ℕ, 1 ≤ c → c < r + 1 → u₀ + (∑ l ∈ Finset.range c, w l) ≤ x i0 + h) ∧
          u₀ + (∑ l ∈ Finset.range (r + 1), w l) ∈ Set.Ioc (x i1) (x i1 + h) ∧
          (fun l ↦ w (r + 1 + l)) ∈ postEvent x' (u₀ + ∑ l ∈ Finset.range (r + 1), w l) h}
      have hexit_disj : Pairwise (Function.onFun Disjoint exitPiece) := by
        intro r₁ r₂ hne
        rw [Function.onFun, Set.disjoint_left]
        intro w hw₁ hw₂
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle := hw₂.1 (r₁ + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hlt)
          exact not_lt_of_ge (hle.trans hx01) hw₁.2.1.1
        · have hle := hw₁.1 (r₂ + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hgt)
          exact not_lt_of_ge (hle.trans hx01) hw₂.2.1.1
      have hexit_meas : ∀ r : ℕ, MeasurableSet (exitPiece r) := by
        intro r
        have h1 : MeasurableSet {w : ℕ → ℝ≥0 |
            ∀ c ∈ Finset.Ico 1 (r + 1), u₀ + (∑ l ∈ Finset.range c, w l) ≤ x i0 + h} := by
          have heq : {w : ℕ → ℝ≥0 |
              ∀ c ∈ Finset.Ico 1 (r + 1), u₀ + (∑ l ∈ Finset.range c, w l) ≤ x i0 + h} =
              ⋂ c ∈ Finset.Ico 1 (r + 1),
                {w : ℕ → ℝ≥0 | u₀ + (∑ l ∈ Finset.range c, w l) ≤ x i0 + h} := by
            ext w; simp
          rw [heq]
          exact Finset.measurableSet_biInter _ fun c _ ↦ measurableSet_le
            (measurable_const.add (Finset.measurable_sum _ fun l _ ↦ measurable_pi_apply l))
            measurable_const
        have h2 : MeasurableSet {w : ℕ → ℝ≥0 |
            u₀ + (∑ l ∈ Finset.range (r + 1), w l) ∈ Set.Ioc (x i1) (x i1 + h)} :=
          measurableSet_Ioc.preimage
            (measurable_const.add (Finset.measurable_sum _ fun l _ ↦ measurable_pi_apply l))
        have h3 : MeasurableSet {w : ℕ → ℝ≥0 |
            (fun l ↦ w (r + 1 + l)) ∈ postEvent x' (u₀ + ∑ l ∈ Finset.range (r + 1), w l) h} :=
          (measurableSet_postEvent_prod x' h).preimage
            ((measurable_const.add (Finset.measurable_sum _ fun l _ ↦ measurable_pi_apply l))
              |>.prodMk (measurable_pi_iff.mpr fun l ↦ measurable_pi_apply (r + 1 + l)))
        have heq_ep : exitPiece r =
            {w : ℕ → ℝ≥0 |
              ∀ c ∈ Finset.Ico 1 (r + 1), u₀ + (∑ l ∈ Finset.range c, w l) ≤ x i0 + h} ∩
            ({w : ℕ → ℝ≥0 |
              u₀ + (∑ l ∈ Finset.range (r + 1), w l) ∈ Set.Ioc (x i1) (x i1 + h)} ∩
            {w : ℕ → ℝ≥0 | (fun l ↦ w (r + 1 + l)) ∈
              postEvent x' (u₀ + ∑ l ∈ Finset.range (r + 1), w l) h}) := by
          ext w; simp [exitPiece]
        rw [heq_ep]
        exact h1.inter (h2.inter h3)
      have hexit_union : ⋃ r : ℕ, exitPiece r = postEvent x u₀ h := by
        ext w
        simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨r, hpre_r, hu1, hpost_r⟩
          refine ⟨fun i ↦ ?_, fun j d hd ↦ ?_⟩
          · by_cases hi0 : i.1 = 0
            · refine ⟨r + 1, Nat.succ_pos _, ?_⟩
              have hi_eq : (⟨i.1 + 1, by omega⟩ : Fin (m + 2)) = i1 := by ext; simp [hi0, i1]
              rwa [hi_eq]
            · obtain ⟨d', hd'1, hd'_mem⟩ := hpost_r.1 ⟨i.1 - 1, by omega⟩
              refine ⟨r + 1 + d', by omega, ?_⟩
              rw [Finset.sum_range_add, ← add_assoc]
              have hx_eq : x' ⟨(⟨i.1 - 1, by omega⟩ : Fin m).1 + 1, by omega⟩ =
                  x ⟨i.1 + 1, by omega⟩ := by
                dsimp only [x', Fin.tail]; congr 1; ext; dsimp; omega
              rwa [hx_eq] at hd'_mem
          · by_cases hj0 : j.1 = 0
            · have hj_eq0 : (⟨j.1, by omega⟩ : Fin (m + 2)) = i0 := by ext; simp [hj0, i0]
              have hj_eq1 : (⟨j.1 + 1, by omega⟩ : Fin (m + 2)) = i1 := by ext; simp [hj0, i1]
              rw [hj_eq0, hj_eq1]
              by_cases hlt : d < r + 1
              · exact fun hc ↦ not_lt_of_ge (hpre_r d hd hlt) hc.1
              · have hmono_sum : ∑ l ∈ Finset.range (r + 1), w l ≤ ∑ l ∈ Finset.range d, w l :=
                  Finset.sum_le_sum_of_subset (Finset.range_mono (not_lt.mp hlt))
                exact fun hc ↦ not_lt_of_ge hc.2
                  (lt_of_lt_of_le hu1.1 (add_le_add le_rfl hmono_sum))
            · by_cases hle_d : d ≤ r + 1
              · have hmono_sum : ∑ l ∈ Finset.range d, w l ≤ ∑ l ∈ Finset.range (r + 1), w l :=
                  Finset.sum_le_sum_of_subset (Finset.range_mono hle_d)
                have hle_u1 : u₀ + ∑ l ∈ Finset.range d, w l ≤ x i1 + h :=
                  (add_le_add le_rfl hmono_sum).trans hu1.2
                have hx1_le : x i1 + h ≤ x ⟨j.1, by omega⟩ + h :=
                  add_le_add
                    (hx.monotone (Fin.le_def.mpr (Nat.pos_of_ne_zero hj0) :
                      i1 ≤ ⟨j.1, by omega⟩)) le_rfl
                exact fun hc ↦ not_lt_of_ge (hle_u1.trans hx1_le) hc.1
              · have hd_split : d = (r + 1) + (d - (r + 1)) := by omega
                have hnot := hpost_r.2 ⟨j.1 - 1, by omega⟩ (d - (r + 1)) (by omega)
                rw [hd_split, Finset.sum_range_add, ← add_assoc]
                have hx_eq1 : x' ⟨j.1 - 1, by omega⟩ = x ⟨j.1, by omega⟩ := by
                  dsimp only [x', Fin.tail]; congr 1; ext; dsimp; omega
                have hx_eq2 : x' ⟨(⟨j.1 - 1, by omega⟩ : Fin m).1 + 1, by omega⟩ =
                    x ⟨j.1 + 1, by omega⟩ := by
                  dsimp only [x', Fin.tail]; congr 1; ext; dsimp; omega
                rwa [hx_eq1, hx_eq2] at hnot
        · intro hw
          obtain ⟨d₁, hd₁_pos, hd₁_mem⟩ := hw.1 ⟨0, Nat.succ_pos m⟩
          have hex : ∃ r : ℕ, x i0 + h < u₀ + ∑ l ∈ Finset.range (r + 1), w l :=
            ⟨d₁ - 1, by
              rw [Nat.sub_add_cancel hd₁_pos]
              exact hx01.trans_lt hd₁_mem.1⟩
          classical
          let r := Nat.find hex
          have hr_gt : x i0 + h < u₀ + ∑ l ∈ Finset.range (r + 1), w l := Nat.find_spec hex
          have hr_pre : ∀ c : ℕ, 1 ≤ c → c < r + 1 →
              u₀ + (∑ l ∈ Finset.range c, w l) ≤ x i0 + h := by
            intro c hc1 hcr
            rw [(Nat.sub_add_cancel hc1).symm]
            exact not_lt.mp (Nat.find_min hex (by omega))
          have hr_u1 : u₀ + (∑ l ∈ Finset.range (r + 1), w l) ∈ Set.Ioc (x i1) (x i1 + h) := by
            have hnot_gap : u₀ + (∑ l ∈ Finset.range (r + 1), w l) ∉ Set.Ioc (x i0 + h) (x i1) :=
              hw.2 ⟨0, Nat.succ_pos m⟩ (r + 1) (Nat.succ_pos _)
            have hgt_x1 : x i1 < u₀ + ∑ l ∈ Finset.range (r + 1), w l := by
              by_contra hle
              exact hnot_gap ⟨hr_gt, not_lt.mp hle⟩
            have hle_d1 : r + 1 ≤ d₁ := by
              by_contra hgt
              exact not_lt_of_ge ((hr_pre d₁ hd₁_pos (not_le.mp hgt)).trans hx01) hd₁_mem.1
            have hmono_sum : ∑ l ∈ Finset.range (r + 1), w l ≤ ∑ l ∈ Finset.range d₁, w l :=
              Finset.sum_le_sum_of_subset (Finset.range_mono hle_d1)
            exact ⟨hgt_x1, (add_le_add le_rfl hmono_sum).trans hd₁_mem.2⟩
          refine ⟨r, hr_pre, hr_u1, ⟨fun i ↦ ?_, fun j d' hd' ↦ ?_⟩⟩
          · have hi_lt : i.1 < m := i.2
            obtain ⟨d_i, _, hd_i_mem⟩ := hw.1 ⟨i.1 + 1, by omega⟩
            have hx1_le : x i1 + h ≤ x ⟨i.1 + 2, by omega⟩ := by
              have h2h : h ≤ 2 * h := by rw [two_mul]; exact le_self_add
              have h1 := (add_le_add le_rfl h2h).trans (hh_sep ⟨1, by omega⟩)
              have h2 : x ⟨2, by omega⟩ ≤ x ⟨i.1 + 2, by omega⟩ :=
                hx.monotone (Fin.le_def.mpr (Nat.le_add_left 2 i.1) :
                  (⟨2, by omega⟩ : Fin (m + 2)) ≤ ⟨i.1 + 2, by omega⟩)
              exact h1.trans h2
            have hr_lt_di : r + 1 < d_i := by
              by_contra hge
              have hmono_sum : ∑ l ∈ Finset.range d_i, w l ≤ ∑ l ∈ Finset.range (r + 1), w l :=
                Finset.sum_le_sum_of_subset (Finset.range_mono (not_lt.mp hge))
              have hle_u1 : u₀ + ∑ l ∈ Finset.range d_i, w l ≤ x i1 + h :=
                (add_le_add le_rfl hmono_sum).trans hr_u1.2
              exact not_lt_of_ge (hle_u1.trans hx1_le) hd_i_mem.1
            refine ⟨d_i - (r + 1), by omega, ?_⟩
            have hsplit : r + 1 + (d_i - (r + 1)) = d_i := Nat.add_sub_of_le hr_lt_di.le
            rw [add_assoc, ← Finset.sum_range_add, hsplit]
            simpa [x', Fin.tail] using hd_i_mem
          · have hj_lt : j.1 < m := j.2
            have hnot := hw.2 ⟨j.1 + 1, by omega⟩ (r + 1 + d') (by omega)
            rw [add_assoc, ← Finset.sum_range_add]
            simpa [x', Fin.tail] using hnot
      let Q' : ℝ≥0 → ℝ := fun u₁ ↦ P_W.real (postEvent x' u₁ h)
      have hQ'_meas : Measurable Q' := by
        have hm_prod : Measurable fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦
            ({q : ℝ≥0 × (ℕ → ℝ≥0) | q.2 ∈ postEvent x' q.1 h}).indicator (fun _ ↦ (1 : ℝ)) p :=
          measurable_const.indicator (measurableSet_postEvent_prod x' h)
        have heq_Q' : Q' = fun u₁ ↦
            ∫ w, ({q : ℝ≥0 × (ℕ → ℝ≥0) | q.2 ∈ postEvent x' q.1 h}).indicator
              (fun _ ↦ (1 : ℝ)) (u₁, w) ∂P_W := by
          ext u₁
          have hsec : (fun w ↦ ({q : ℝ≥0 × (ℕ → ℝ≥0) | q.2 ∈ postEvent x' q.1 h}).indicator
              (fun _ ↦ (1 : ℝ)) (u₁, w)) =
              (postEvent x' u₁ h).indicator (fun _ ↦ (1 : ℝ)) := by
            ext w; by_cases hw : w ∈ postEvent x' u₁ h <;> simp [hw]
          rw [hsec, integral_indicator_const _ (measurableSet_postEvent x' u₁ h),
            smul_eq_mul, mul_one]
        rw [heq_Q']
        exact hm_prod.stronglyMeasurable.integral_prod_right'.measurable
      have hQ'_nn : ∀ u₁, 0 ≤ Q' u₁ := fun _ ↦ measureReal_nonneg
      have hx'0_eq : x' ⟨0, by omega⟩ = x i1 := rfl
      have hQ'_upper : ∀ u₁ ∈ Set.Ioc (x i1) (x i1 + h), Q' u₁ ≤ (L' + δ_Q) * (h : ℝ) ^ m := by
        intro u₁ hu₁
        have h1 : |Q' u₁ / (h : ℝ) ^ m - L'| ≤ δ_Q :=
          hQ' u₁ (hx'0_eq.symm ▸ hu₁)
        have habs := (abs_le.mp h1).2
        exact (div_le_iff₀ (pow_pos hh_real m)).mp (by linarith)
      have hQ'_lower : ∀ u₁ ∈ Set.Ioc (x i1) (x i1 + h), (L' - δ_Q) * (h : ℝ) ^ m ≤ Q' u₁ := by
        intro u₁ hu₁
        have h1 : |Q' u₁ / (h : ℝ) ^ m - L'| ≤ δ_Q :=
          hQ' u₁ (hx'0_eq.symm ▸ hu₁)
        have habs := (abs_le.mp h1).1
        exact (le_div_iff₀ (pow_pos hh_real m)).mp (by linarith)
      have hr0_eq : P_W.real (exitPiece 0) =
          ∫ y in Set.Ioc ((x i1 : ℝ) - (u₀ : ℝ)) (((x i1 + h : ℝ≥0) : ℝ) - (u₀ : ℝ)),
            f y * Q' (u₀ + Real.toNNReal y) := by
        have hex0 : exitPiece 0 = (fun w : ℕ → ℝ≥0 ↦ (w 0, fun l ↦ w (l + 1))) ⁻¹'
            {p : ℝ≥0 × (ℕ → ℝ≥0) |
              u₀ + p.1 ∈ Set.Ioc (x i1) (x i1 + h) ∧ p.2 ∈ postEvent x' (u₀ + p.1) h} := by
          ext w
          have hsum1 : ∑ l ∈ Finset.range (0 + 1), w l = w 0 := Finset.sum_range_one w
          have hshift0 : (fun l ↦ w (0 + 1 + l)) = fun l ↦ w (l + 1) :=
            funext fun l ↦ congrArg w (by omega)
          simp only [exitPiece, Set.mem_preimage, Set.mem_ofPred_eq]
          rw [hsum1, hshift0]
          exact ⟨fun h0 ↦ h0.2, fun hp ↦ ⟨fun c hc1 hc0 ↦ by omega, hp⟩⟩
        let S₀ : Set (ℝ≥0 × (ℕ → ℝ≥0)) :=
          {p | u₀ + p.1 ∈ Set.Ioc (x i1) (x i1 + h) ∧ p.2 ∈ postEvent x' (u₀ + p.1) h}
        have hS₀_meas : MeasurableSet S₀ :=
          (measurableSet_Ioc.preimage (measurable_const.add measurable_fst)).inter
            ((measurableSet_postEvent_prod x' h).preimage
              ((measurable_const.add measurable_fst).prodMk measurable_snd))
        have hsplit0 : P_W.map (fun w : ℕ → ℝ≥0 ↦ (w 0, fun l ↦ w (l + 1))) = F.prod P_W := by
          have h := TauCeti.Probability.infinitePi_map_pair_comp (fun _ : ℕ ↦ F)
            (e := fun _ : Unit ↦ (0 : ℕ)) (g := Nat.succ) Nat.succ_injective
            (Set.disjoint_left.mpr fun idx h1 h2 ↦ by
              rcases h1 with ⟨_, rfl⟩; rcases h2 with ⟨l, hl⟩; exact Nat.succ_ne_zero l hl)
          let φ : (Unit → ℝ≥0) × (ℕ → ℝ≥0) → ℝ≥0 × (ℕ → ℝ≥0) := fun p ↦ (p.1 (), p.2)
          have hφ : Measurable φ :=
            ((measurable_pi_apply ()).comp measurable_fst).prodMk measurable_snd
          have hc := congrArg (fun ν : Measure ((Unit → ℝ≥0) × (ℕ → ℝ≥0)) ↦ ν.map φ) h
          have hl : ((Measure.infinitePi fun _ : ℕ ↦ F).map
              (fun z : ℕ → ℝ≥0 ↦ (fun _ : Unit ↦ z 0, fun l ↦ z (l + 1)))).map φ =
              P_W.map (fun w : ℕ → ℝ≥0 ↦ (w 0, fun l ↦ w (l + 1))) := by
            rw [Measure.map_map hφ ((Measurable.of_eval fun _ ↦ measurable_pi_apply 0).prodMk
              (Measurable.of_eval fun l ↦ measurable_pi_apply (l + 1)))]
            rfl
          have hr : (((Measure.infinitePi fun _ : ℕ ↦ F).map fun z (_ : Unit) ↦ z 0).prod P_W).map
              φ = F.prod P_W := by
            have h2 : ((Measure.infinitePi fun _ : ℕ ↦ F).map fun z (_ : Unit) ↦ z 0).map
                (fun g : Unit → ℝ≥0 ↦ g ()) = F :=
              (Measure.map_map (measurable_pi_apply ())
                (Measurable.of_eval fun _ ↦ measurable_pi_apply 0)).trans
                (Measure.infinitePi_map_eval (fun _ : ℕ ↦ F) 0)
            have hprod := Measure.map_prod_map
              ((Measure.infinitePi fun _ : ℕ ↦ F).map fun z (_ : Unit) ↦ z 0) P_W
              (measurable_pi_apply ()) measurable_id
            have hφ_eq : Prod.map (fun g : Unit → ℝ≥0 ↦ g ()) (id : (ℕ → ℝ≥0) → (ℕ → ℝ≥0)) = φ :=
              rfl
            rw [hφ_eq, h2, Measure.map_id] at hprod
            exact hprod.symm
          rw [hl, hr] at hc
          exact hc
        have hm_ht : Measurable fun w : ℕ → ℝ≥0 ↦ (w 0, fun l ↦ w (l + 1)) :=
          (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun l ↦ measurable_pi_apply (l + 1))
        rw [hex0, ← map_measureReal_apply hm_ht hS₀_meas, hsplit0]
        have hs0_int : (F.prod P_W).real S₀ =
            ∫ p, S₀.indicator (fun _ ↦ (1 : ℝ)) p ∂(F.prod P_W) := by
          rw [integral_indicator_const _ hS₀_meas, smul_eq_mul, mul_one]
        rw [hs0_int, integral_prod _ ((integrable_indicator_iff hS₀_meas).mpr
          (integrableOn_const (measure_ne_top _ _)))]
        have hinner : ∀ w₀ : ℝ≥0,
            (∫ w', S₀.indicator (fun _ ↦ (1 : ℝ)) (w₀, w') ∂P_W) =
              ({z : ℝ≥0 | u₀ + z ∈ Set.Ioc (x i1) (x i1 + h)}).indicator
                (fun z ↦ Q' (u₀ + z)) w₀ := by
          intro w₀
          by_cases hw₀ : u₀ + w₀ ∈ Set.Ioc (x i1) (x i1 + h)
          · have hsec : (fun w' ↦ S₀.indicator (fun _ ↦ (1 : ℝ)) (w₀, w')) =
                (postEvent x' (u₀ + w₀) h).indicator (fun _ ↦ (1 : ℝ)) := by
              ext w'
              by_cases hw' : w' ∈ postEvent x' (u₀ + w₀) h
              · have hmem_S₀ : (w₀, w') ∈ S₀ := ⟨hw₀, hw'⟩
                rw [Set.indicator_of_mem hmem_S₀, Set.indicator_of_mem hw']
              · have hnmem_S₀ : (w₀, w') ∉ S₀ := fun hc ↦ hw' hc.2
                rw [Set.indicator_of_notMem hnmem_S₀, Set.indicator_of_notMem hw']
            have hw₀_mem : w₀ ∈ {z : ℝ≥0 | u₀ + z ∈ Set.Ioc (x i1) (x i1 + h)} := hw₀
            rw [hsec, integral_indicator_const _ (measurableSet_postEvent x' (u₀ + w₀) h),
              smul_eq_mul, mul_one, Set.indicator_of_mem hw₀_mem]
          · have hsec : (fun w' ↦ S₀.indicator (fun _ ↦ (1 : ℝ)) (w₀, w')) = fun _ ↦ 0 := by
              ext w'
              have hnmem_S₀ : (w₀, w') ∉ S₀ := fun hc ↦ hw₀ hc.1
              exact Set.indicator_of_notMem hnmem_S₀ _
            have hw₀_nmem : w₀ ∉ {z : ℝ≥0 | u₀ + z ∈ Set.Ioc (x i1) (x i1 + h)} := hw₀
            rw [hsec, integral_zero, Set.indicator_of_notMem hw₀_nmem]
        simp_rw [hinner]
        let g_nn : ℝ≥0 → ℝ := ({z : ℝ≥0 | u₀ + z ∈ Set.Ioc (x i1) (x i1 + h)}).indicator
          (fun z ↦ Q' (u₀ + z))
        have hg_nn_meas : Measurable g_nn :=
          (hQ'_meas.comp (measurable_const.add measurable_id)).indicator
            (measurableSet_Ioc.preimage (measurable_const.add measurable_id))
        calc ∫ z : ℝ≥0, g_nn z ∂F
            = ∫ y : ℝ, g_nn (Real.toNNReal y) ∂F_real :=
              integral_map measurable_real_toNNReal.aemeasurable hg_nn_meas.aestronglyMeasurable
          _ = ∫ y : ℝ, (ENNReal.ofReal (f y)).toReal • g_nn (Real.toNNReal y) ∂volume :=
              integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
                (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _
          _ = ∫ y in Set.Ioc ((x i1 : ℝ) - (u₀ : ℝ)) (((x i1 + h : ℝ≥0) : ℝ) - (u₀ : ℝ)),
                f y * Q' (u₀ + Real.toNNReal y) := by
              have hu₀_le_x1 : u₀ ≤ x i1 := hu₀_i0.2.trans hx01
              have hsub_pos : 0 ≤ (x i1 : ℝ) - (u₀ : ℝ) :=
                sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu₀_le_x1)
              rw [← integral_indicator measurableSet_Ioc]
              refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
              dsimp only
              rw [ENNReal.toReal_ofReal (hf_nonneg y)]
              dsimp only [g_nn]
              by_cases hy_mem :
                  y ∈ Set.Ioc ((x i1 : ℝ) - (u₀ : ℝ)) (((x i1 + h : ℝ≥0) : ℝ) - (u₀ : ℝ))
              · have hy_nn : 0 ≤ y := hsub_pos.trans hy_mem.1.le
                have hy2 : y ≤ (x i1 : ℝ) + (h : ℝ) - (u₀ : ℝ) := by
                  simpa [NNReal.coe_add] using hy_mem.2
                have hmem_nn : Real.toNNReal y ∈
                    {z : ℝ≥0 | u₀ + z ∈ Set.Ioc (x i1) (x i1 + h)} := by
                  rw [Set.mem_ofPred_eq, Set.mem_Ioc, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe]
                  simp only [NNReal.coe_add, Real.coe_toNNReal y hy_nn]
                  exact ⟨by linarith [hy_mem.1], by linarith [hy2]⟩
                rw [Set.indicator_of_mem hmem_nn, Set.indicator_of_mem hy_mem, smul_eq_mul]
              · rw [Set.indicator_of_notMem hy_mem]
                by_cases hy_nn : 0 ≤ y
                · have hnot_nn : Real.toNNReal y ∉
                      {z : ℝ≥0 | u₀ + z ∈ Set.Ioc (x i1) (x i1 + h)} := by
                    intro hc
                    rw [Set.mem_ofPred_eq, Set.mem_Ioc, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe]
                      at hc
                    simp only [NNReal.coe_add, Real.coe_toNNReal y hy_nn] at hc
                    have hc2 : y ≤ ((x i1 + h : ℝ≥0) : ℝ) - (u₀ : ℝ) := by
                      rw [NNReal.coe_add]; linarith [hc.2]
                    exact hy_mem ⟨by linarith [hc.1], hc2⟩
                  rw [Set.indicator_of_notMem hnot_nn, smul_zero]
                · rw [hf_neg y (not_le.mp hy_nn), zero_smul]
      have htail_bd : (∑' r : ℕ, P_W (exitPiece (r + 1))).toReal ≤
          (F.renewalFunction h).toReal * C₁ * (L' + δ_Q) * (h : ℝ) ^ (m + 1) := by
        have hr_piece : ∀ r : ℕ, P_W (exitPiece (r + 1)) ≤
            (F.convolutionPower (r + 1) (Set.Iic h)) *
              ENNReal.ofReal (C₁ * (L' + δ_Q) * (h : ℝ) ^ (m + 1)) := by
          intro r
          let pre_r : (ℕ → ℝ≥0) → ℝ≥0 := fun w ↦ ∑ l ∈ Finset.range (r + 1), w l
          let mid_r : (ℕ → ℝ≥0) → ℝ≥0 := fun w ↦ w (r + 1)
          let post_r : (ℕ → ℝ≥0) → (ℕ → ℝ≥0) := fun w l ↦ w (r + 2 + l)
          have hsub_r : exitPiece (r + 1) ⊆
              {w | pre_r w ≤ h ∧ u₀ + pre_r w + mid_r w ∈ Set.Ioc (x i1) (x i1 + h) ∧
                post_r w ∈ postEvent x' (u₀ + pre_r w + mid_r w) h} := by
            intro w hw
            have h1 : u₀ + pre_r w ≤ x i0 + h := hw.1 (r + 1) (Nat.succ_pos _) (Nat.lt_succ_self _)
            have hpre_le : pre_r w ≤ h :=
              le_of_add_le_add_left (a := x i0) ((add_le_add hu₀_i0.1.le le_rfl).trans h1)
            have hsum_eq : u₀ + ∑ l ∈ Finset.range (r + 2), w l = u₀ + pre_r w + mid_r w := by
              rw [Finset.sum_range_succ, add_assoc]
            refine ⟨hpre_le, hsum_eq ▸ hw.2.1, ?_⟩
            rw [← hsum_eq]
            exact hw.2.2
          refine (measure_mono hsub_r).trans ?_
          have hsplit1 := TauCeti.Probability.infinitePi_map_pair_comp (fun _ : ℕ ↦ F)
            (e := fun i : Fin (r + 2) ↦ i.1) (g := fun l : ℕ ↦ r + 2 + l)
            (fun l₁ l₂ h_eq ↦ Nat.add_left_cancel h_eq)
            (Set.disjoint_left.mpr fun idx h1 h2 ↦ by
              rcases h1 with ⟨i, rfl⟩
              rcases h2 with ⟨l, hl⟩
              dsimp at hl
              have hi := i.2
              omega)
          have hind_eval : iIndepFun (fun k (w : ℕ → ℝ≥0) ↦ w k) P_W :=
            TauCeti.Probability.iIndepFun_eval_infinitePi _
          have hind_pm : IndepFun pre_r mid_r P_W := by
            have hfin := hind_eval.indepFun_finset (Finset.range (r + 1)) ({r + 1} : Finset ℕ)
              (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self) measurable_pi_apply
            let r1_idx : ({r + 1} : Finset ℕ) := ⟨r + 1, Finset.mem_singleton_self _⟩
            have hc := hfin.comp
              (φ := fun g : Finset.range (r + 1) → ℝ≥0 ↦ ∑ i, g i)
              (ψ := fun g : ({r + 1} : Finset ℕ) → ℝ≥0 ↦ g r1_idx)
              (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
              (measurable_pi_apply (X := fun _ : ({r + 1} : Finset ℕ) ↦ ℝ≥0) r1_idx)
            exact hc.congr (ae_of_all _ fun w ↦ by
              dsimp only [Function.comp_apply, pre_r]; rw [Finset.sum_coe_sort])
              (ae_of_all _ fun _ ↦ rfl)
          let E_r : Set ((Fin (r + 2) → ℝ≥0) × (ℕ → ℝ≥0)) :=
            {p | (∑ i : Fin (r + 1), p.1 (Fin.castSucc i)) ≤ h ∧
              u₀ + (∑ i : Fin (r + 1), p.1 (Fin.castSucc i)) + p.1 (Fin.last (r + 1)) ∈
                Set.Ioc (x i1) (x i1 + h) ∧
              p.2 ∈ postEvent x'
                (u₀ + (∑ i : Fin (r + 1), p.1 (Fin.castSucc i)) + p.1 (Fin.last (r + 1))) h}
          have hE_r_meas : MeasurableSet E_r := by
            have hm_s : Measurable fun p : (Fin (r + 2) → ℝ≥0) × (ℕ → ℝ≥0) ↦
                ∑ i : Fin (r + 1), p.1 (Fin.castSucc i) :=
              Finset.measurable_sum _ fun (i : Fin (r + 1)) _ ↦
                (measurable_pi_apply (Fin.castSucc i)).comp measurable_fst
            have hm_u : Measurable fun p : (Fin (r + 2) → ℝ≥0) × (ℕ → ℝ≥0) ↦
                u₀ + (∑ i : Fin (r + 1), p.1 (Fin.castSucc i)) + p.1 (Fin.last (r + 1)) :=
              (measurable_const.add hm_s).add
                ((measurable_pi_apply (Fin.last (r + 1))).comp measurable_fst)
            have heq_Er : E_r =
                {p : (Fin (r + 2) → ℝ≥0) × (ℕ → ℝ≥0) |
                  (∑ i : Fin (r + 1), p.1 (Fin.castSucc i)) ≤ h} ∩
                ({p : (Fin (r + 2) → ℝ≥0) × (ℕ → ℝ≥0) |
                  u₀ + (∑ i : Fin (r + 1), p.1 (Fin.castSucc i)) + p.1 (Fin.last (r + 1)) ∈
                    Set.Ioc (x i1) (x i1 + h)} ∩
                {p : (Fin (r + 2) → ℝ≥0) × (ℕ → ℝ≥0) |
                  p.2 ∈ postEvent x'
                    (u₀ + (∑ i : Fin (r + 1), p.1 (Fin.castSucc i)) + p.1 (Fin.last (r + 1))) h}) :=
              by ext p; rfl
            rw [heq_Er]
            exact (measurableSet_le hm_s measurable_const).inter
              ((measurableSet_Ioc.preimage hm_u).inter
                ((measurableSet_postEvent_prod x' h).preimage (hm_u.prodMk measurable_snd)))
          have hpre_E_r : {w | pre_r w ≤ h ∧ u₀ + pre_r w + mid_r w ∈ Set.Ioc (x i1) (x i1 + h) ∧
              post_r w ∈ postEvent x' (u₀ + pre_r w + mid_r w) h} =
              (fun w : ℕ → ℝ≥0 ↦ (fun i : Fin (r + 2) ↦ w i.1, fun l : ℕ ↦ w (r + 2 + l))) ⁻¹'
                E_r := by
            ext w
            have hsum_cast : (∑ i : Fin (r + 1), w (Fin.castSucc i).1) = pre_r w :=
              Fin.sum_univ_eq_sum_range w (r + 1)
            have hlast : w (Fin.last (r + 1)).1 = mid_r w := rfl
            simp only [E_r, Set.mem_preimage, Set.mem_ofPred_eq]
            rw [hsum_cast, hlast]
          rw [hpre_E_r, ← Measure.map_apply
            ((measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).prodMk
              (measurable_pi_iff.mpr fun l ↦ measurable_pi_apply (r + 2 + l))) hE_r_meas,
            hsplit1, Measure.prod_apply hE_r_meas]
          have hsec_le : ∀ g : Fin (r + 2) → ℝ≥0,
              P_W (Prod.mk g ⁻¹' E_r) ≤
                ({q : Fin (r + 2) → ℝ≥0 |
                  (∑ i : Fin (r + 1), q (Fin.castSucc i)) ≤ h ∧
                  u₀ + (∑ i : Fin (r + 1), q (Fin.castSucc i)) + q (Fin.last (r + 1)) ∈
                    Set.Ioc (x i1) (x i1 + h)}).indicator
                  (fun _ ↦ ENNReal.ofReal ((L' + δ_Q) * (h : ℝ) ^ m)) g := by
            intro g
            by_cases hg : (∑ i : Fin (r + 1), g (Fin.castSucc i)) ≤ h ∧
                u₀ + (∑ i : Fin (r + 1), g (Fin.castSucc i)) + g (Fin.last (r + 1)) ∈
                  Set.Ioc (x i1) (x i1 + h)
            · have hg_mem : g ∈ {q : Fin (r + 2) → ℝ≥0 |
                  (∑ i : Fin (r + 1), q (Fin.castSucc i)) ≤ h ∧
                  u₀ + (∑ i : Fin (r + 1), q (Fin.castSucc i)) + q (Fin.last (r + 1)) ∈
                    Set.Ioc (x i1) (x i1 + h)} := hg
              rw [Set.indicator_of_mem hg_mem]
              have hpre_g : Prod.mk g ⁻¹' E_r =
                  postEvent x'
                    (u₀ + (∑ i : Fin (r + 1), g (Fin.castSucc i)) + g (Fin.last (r + 1))) h := by
                ext w'
                simp only [E_r, Set.mem_preimage, Set.mem_ofPred_eq]
                exact ⟨fun h1 ↦ h1.2.2, fun h2 ↦ ⟨hg.1, hg.2, h2⟩⟩
              rw [hpre_g, ← ENNReal.ofReal_toReal (measure_ne_top P_W _)]
              exact ENNReal.ofReal_le_ofReal (hQ'_upper _ hg.2)
            · have hpre_g : Prod.mk g ⁻¹' E_r = ∅ := by
                ext w'
                simp only [E_r, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
                  iff_false]
                exact fun h1 ↦ hg ⟨h1.1, h1.2.1⟩
              rw [hpre_g, measure_empty]
              exact zero_le
          refine (lintegral_mono hsec_le).trans ?_
          have hm_ind_set : MeasurableSet {q : Fin (r + 2) → ℝ≥0 |
              (∑ i : Fin (r + 1), q (Fin.castSucc i)) ≤ h ∧
              u₀ + (∑ i : Fin (r + 1), q (Fin.castSucc i)) + q (Fin.last (r + 1)) ∈
                Set.Ioc (x i1) (x i1 + h)} := by
            have heq_ind : {q : Fin (r + 2) → ℝ≥0 |
                (∑ i : Fin (r + 1), q (Fin.castSucc i)) ≤ h ∧
                u₀ + (∑ i : Fin (r + 1), q (Fin.castSucc i)) + q (Fin.last (r + 1)) ∈
                  Set.Ioc (x i1) (x i1 + h)} =
                {q : Fin (r + 2) → ℝ≥0 | (∑ i : Fin (r + 1), q (Fin.castSucc i)) ≤ h} ∩
                {q : Fin (r + 2) → ℝ≥0 |
                  u₀ + (∑ i : Fin (r + 1), q (Fin.castSucc i)) + q (Fin.last (r + 1)) ∈
                    Set.Ioc (x i1) (x i1 + h)} := by ext q; rfl
            rw [heq_ind]
            exact (measurableSet_le
              (Finset.measurable_sum _ fun (i : Fin (r + 1)) _ ↦
                measurable_pi_apply (Fin.castSucc i))
              measurable_const).inter
              (measurableSet_Ioc.preimage ((measurable_const.add
                (Finset.measurable_sum _ fun (i : Fin (r + 1)) _ ↦
                  measurable_pi_apply (Fin.castSucc i))).add
                (measurable_pi_apply (Fin.last (r + 1)))))
          rw [lintegral_indicator_const hm_ind_set, Measure.map_apply
            (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1) hm_ind_set]
          have hpre_pm : (fun w : ℕ → ℝ≥0 ↦ fun i : Fin (r + 2) ↦ w i.1) ⁻¹'
              {q : Fin (r + 2) → ℝ≥0 |
                (∑ i : Fin (r + 1), q (Fin.castSucc i)) ≤ h ∧
                u₀ + (∑ i : Fin (r + 1), q (Fin.castSucc i)) + q (Fin.last (r + 1)) ∈
                  Set.Ioc (x i1) (x i1 + h)} =
              (fun w ↦ (pre_r w, mid_r w)) ⁻¹'
                {p : ℝ≥0 × ℝ≥0 | p.1 ≤ h ∧ u₀ + p.1 + p.2 ∈ Set.Ioc (x i1) (x i1 + h)} := by
            ext w
            have hsum_cast : (∑ i : Fin (r + 1), w (Fin.castSucc i).1) = pre_r w :=
              Fin.sum_univ_eq_sum_range w (r + 1)
            have hlast : w (Fin.last (r + 1)).1 = mid_r w := rfl
            simp only [Set.mem_preimage, Set.mem_ofPred_eq]
            rw [hsum_cast, hlast]
          have hm_pm_set : MeasurableSet
              {p : ℝ≥0 × ℝ≥0 | p.1 ≤ h ∧ u₀ + p.1 + p.2 ∈ Set.Ioc (x i1) (x i1 + h)} := by
            have heq_pm : {p : ℝ≥0 × ℝ≥0 |
                p.1 ≤ h ∧ u₀ + p.1 + p.2 ∈ Set.Ioc (x i1) (x i1 + h)} =
                {p : ℝ≥0 × ℝ≥0 | p.1 ≤ h} ∩
                {p : ℝ≥0 × ℝ≥0 | u₀ + p.1 + p.2 ∈ Set.Ioc (x i1) (x i1 + h)} := by ext p; rfl
            rw [heq_pm]
            exact (measurableSet_le measurable_fst measurable_const).inter
              (measurableSet_Ioc.preimage
                ((measurable_const.add measurable_fst).add measurable_snd))
          have hm_pre_r : Measurable pre_r :=
            Finset.measurable_sum _ fun l _ ↦ measurable_pi_apply l
          have hm_mid_r : Measurable mid_r := measurable_pi_apply (r + 1)
          rw [hpre_pm, ← Measure.map_apply (hm_pre_r.prodMk hm_mid_r) hm_pm_set,
            hind_pm.map_prod_eq_prod_map_map hm_pre_r.aemeasurable hm_mid_r.aemeasurable,
            Measure.infinitePi_map_eval (fun _ : ℕ ↦ F) (r + 1),
            Measure.prod_apply hm_pm_set]
          have hF_slice : ∀ s : ℝ≥0,
              F (Prod.mk s ⁻¹'
                {p : ℝ≥0 × ℝ≥0 | p.1 ≤ h ∧ u₀ + p.1 + p.2 ∈ Set.Ioc (x i1) (x i1 + h)}) ≤
                (Set.Iic h).indicator (fun _ ↦ ENNReal.ofReal (C₁ * (h : ℝ))) s := by
            intro s
            by_cases hs : s ≤ h
            · rw [Set.indicator_of_mem hs]
              have hpre_s : Prod.mk s ⁻¹'
                  {p : ℝ≥0 × ℝ≥0 | p.1 ≤ h ∧ u₀ + p.1 + p.2 ∈ Set.Ioc (x i1) (x i1 + h)} =
                  {z : ℝ≥0 | u₀ + s + z ∈ Set.Ioc (x i1) (x i1 + h)} := by
                ext z; simp [hs]
              rw [hpre_s]
              dsimp only [F]
              have hm_z : MeasurableSet {z : ℝ≥0 | u₀ + s + z ∈ Set.Ioc (x i1) (x i1 + h)} :=
                measurableSet_Ioc.preimage (measurable_const.add measurable_id)
              rw [Measure.map_apply measurable_real_toNNReal hm_z,
                withDensity_apply _ (hm_z.preimage measurable_real_toNNReal)]
              have hsub_real :
                  Real.toNNReal ⁻¹' {z : ℝ≥0 | u₀ + s + z ∈ Set.Ioc (x i1) (x i1 + h)} ⊆
                  Set.Ioc ((x i1 : ℝ) - (u₀ : ℝ) - (s : ℝ))
                    (((x i1 + h : ℝ≥0) : ℝ) - (u₀ : ℝ) - (s : ℝ)) := by
                intro y hy
                simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioc] at hy ⊢
                have hy_pos : 0 < Real.toNNReal y := by
                  by_contra h0
                  have hz : Real.toNNReal y = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
                  rw [hz, add_zero] at hy
                  have hu_s : u₀ + s ≤ x i0 + 2 * h := by
                    calc u₀ + s ≤ (x i0 + h) + h := add_le_add hu₀_i0.2 hs
                      _ = x i0 + 2 * h := by ring
                  exact not_lt_of_ge (hu_s.trans (hh_sep ⟨0, by omega⟩)) hy.1
                have hy_real : 0 < y := Real.toNNReal_pos.mp hy_pos
                rw [← NNReal.coe_lt_coe, ← NNReal.coe_le_coe] at hy
                simp only [NNReal.coe_add, Real.coe_toNNReal y hy_real.le] at hy ⊢
                exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
              calc ∫⁻ y in Real.toNNReal ⁻¹' {z : ℝ≥0 | u₀ + s + z ∈ Set.Ioc (x i1) (x i1 + h)},
                    ENNReal.ofReal (f y) ∂volume
                  ≤ ∫⁻ y in Set.Ioc ((x i1 : ℝ) - (u₀ : ℝ) - (s : ℝ))
                      (((x i1 + h : ℝ≥0) : ℝ) - (u₀ : ℝ) - (s : ℝ)),
                    ENNReal.ofReal C₁ ∂volume := by
                    refine (lintegral_mono_set hsub_real).trans ?_
                    refine setLIntegral_mono' measurableSet_Ioc fun y hy ↦ ?_
                    by_cases hy0 : 0 ≤ y
                    · refine ENNReal.ofReal_le_ofReal (hf_le_C₁ y ⟨hy0, ?_⟩)
                      have h1 : y ≤ ((x i1 + h : ℝ≥0) : ℝ) - (u₀ : ℝ) - (s : ℝ) := hy.2
                      have h2 : (h : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr hh_le_1
                      simp only [NNReal.coe_add] at h1
                      linarith [u₀.coe_nonneg, s.coe_nonneg]
                    · rw [hf_neg y (not_le.mp hy0), ENNReal.ofReal_zero]
                      exact zero_le
                _ = ENNReal.ofReal (C₁ * (h : ℝ)) := by
                    rw [setLIntegral_const, Real.volume_Ioc]
                    have hdiff : (((x i1 + h : ℝ≥0) : ℝ) - (u₀ : ℝ) - (s : ℝ)) -
                        ((x i1 : ℝ) - (u₀ : ℝ) - (s : ℝ)) = (h : ℝ) := by
                      simp only [NNReal.coe_add]; ring
                    rw [hdiff, ← ENNReal.ofReal_mul hC₁_pos.le]
            · have hpre_s : Prod.mk s ⁻¹'
                  {p : ℝ≥0 × ℝ≥0 | p.1 ≤ h ∧ u₀ + p.1 + p.2 ∈ Set.Ioc (x i1) (x i1 + h)} = ∅ := by
                ext z; simp [hs]
              rw [hpre_s, measure_empty, Set.indicator_of_notMem hs]
          have harr_law : P_W.map pre_r = F.convolutionPower (r + 1) := by
            have hlaw_arr := TauCeti.Probability.hasLaw_arrival hind_eval
              (fun k ↦ F.identDistrib_eval_infinitePi k 0) (r + 1)
            rw [Measure.infinitePi_map_eval (fun _ : ℕ ↦ F) 0] at hlaw_arr
            have hpre_eq : pre_r = TauCeti.Probability.arrival (fun k w ↦ w k) (r + 1) :=
              funext fun w ↦
                (TauCeti.Probability.arrival_def (fun k (w' : ℕ → ℝ≥0) ↦ w' k) (r + 1) w).symm
            rw [hpre_eq]
            exact hlaw_arr.map_eq
          rw [mul_comm (ENNReal.ofReal _)]
          refine (mul_le_mul_of_nonneg_right (lintegral_mono hF_slice) zero_le).trans ?_
          rw [lintegral_indicator_const measurableSet_Iic, harr_law,
            mul_comm (ENNReal.ofReal _) (F.convolutionPower _ _), mul_assoc,
            ← ENNReal.ofReal_mul (mul_nonneg hC₁_pos.le hh_real.le)]
          refine le_of_eq ?_
          congr 2
          rw [pow_succ]
          ring
        have hsum_le : ∑' r : ℕ, P_W (exitPiece (r + 1)) ≤
            F.renewalFunction h * ENNReal.ofReal (C₁ * (L' + δ_Q) * (h : ℝ) ^ (m + 1)) := by
          calc ∑' r : ℕ, P_W (exitPiece (r + 1))
              ≤ ∑' r : ℕ, (F.convolutionPower (r + 1) (Set.Iic h)) *
                  ENNReal.ofReal (C₁ * (L' + δ_Q) * (h : ℝ) ^ (m + 1)) :=
                tsum_le_tsum hr_piece
            _ = F.renewalFunction h * ENNReal.ofReal (C₁ * (L' + δ_Q) * (h : ℝ) ^ (m + 1)) := by
                rw [ENNReal.tsum_mul_right, Measure.renewalFunction_eq_tsum]
        have hrf_fin : F.renewalFunction h ≠ ∞ :=
          (Measure.renewalFunction_lt_top F (by rw [hF0]; exact zero_lt_one) h).ne
        have hfin_rhs : F.renewalFunction h *
            ENNReal.ofReal (C₁ * (L' + δ_Q) * (h : ℝ) ^ (m + 1)) ≠ ∞ :=
          ENNReal.mul_ne_top hrf_fin ENNReal.ofReal_ne_top
        have hto := ENNReal.toReal_mono hfin_rhs hsum_le
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hto
        linarith
      have htotal_eq : P_W.real (postEvent x u₀ h) =
          P_W.real (exitPiece 0) + (∑' r : ℕ, P_W (exitPiece (r + 1))).toReal := by
        rw [← hexit_union, Measure.real, measure_iUnion hexit_disj hexit_meas,
          tsum_eq_zero_add' CompleteLattice.summable, ENNReal.toReal_add (measure_ne_top _ _)]
        · rfl
        · intro htop
          have hdisj_succ : Pairwise (Function.onFun Disjoint fun r ↦ exitPiece (r + 1)) :=
            fun a₁ a₂ ha ↦ @hexit_disj (a₁ + 1) (a₂ + 1) (by omega)
          have hmeas_succ : ∀ r, MeasurableSet (exitPiece (r + 1)) :=
            fun r ↦ hexit_meas (r + 1)
          have huniv_le : ∑' r : ℕ, P_W (exitPiece (r + 1)) ≤ P_W Set.univ := by
            rw [← measure_iUnion hdisj_succ hmeas_succ]
            exact measure_mono (Set.subset_univ _)
          exact (measure_ne_top P_W Set.univ) (top_unique (htop ▸ huniv_le))
      let I_y : Set ℝ := Set.Ioc ((x i1 : ℝ) - (u₀ : ℝ)) (((x i1 + h : ℝ≥0) : ℝ) - (u₀ : ℝ))
      have hvol_Iy : volume.real I_y = (h : ℝ) := by
        dsimp only [I_y]
        rw [Measure.real, Real.volume_Ioc]
        have hd : (((x i1 + h : ℝ≥0) : ℝ) - (u₀ : ℝ)) - ((x i1 : ℝ) - (u₀ : ℝ)) = (h : ℝ) := by
          simp only [NNReal.coe_add]; ring
        rw [hd, ENNReal.toReal_ofReal hh_real.le]
      have hu₀_le_r : (u₀ : ℝ) ≤ (x i0 : ℝ) + (h : ℝ) := by
        have h1 : (u₀ : ℝ) ≤ ((x i0 + h : ℝ≥0) : ℝ) := NNReal.coe_le_coe.mpr hu₀_i0.2
        rwa [NNReal.coe_add] at h1
      have hf_Iy : ∀ y ∈ I_y, |f y - f gap0| ≤ δ_f ∧ f y ≤ C₁ := by
        intro y hy
        have hu₀_gt_r : (x i0 : ℝ) < (u₀ : ℝ) := NNReal.coe_lt_coe.mpr hu₀_i0.1
        have hy_pos : 0 < y := by
          have hx01_r : (x i0 : ℝ) + 2 * (h : ℝ) ≤ (x i1 : ℝ) := by
            exact_mod_cast hh_sep ⟨0, by omega⟩
          linarith [hy.1, hu₀_le_r]
        have hy_dist : dist y gap0 < η_f := by
          rw [Real.dist_eq]
          dsimp only [gap0]
          have h1 : y > (x i1 : ℝ) - (u₀ : ℝ) := hy.1
          have h2 : y ≤ (x i1 : ℝ) + (h : ℝ) - (u₀ : ℝ) := by simpa [NNReal.coe_add] using hy.2
          rw [abs_lt]
          exact ⟨by linarith [hu₀_le_r, hh_η], by linarith [hu₀_gt_r, hh_η]⟩
        refine ⟨(hη_f (Set.mem_Ici.mpr hy_pos.le) hy_dist).le, hf_le_C₁ y ⟨hy_pos.le, ?_⟩⟩
        have h2 : y ≤ (x i1 : ℝ) + (h : ℝ) - (u₀ : ℝ) := by simpa [NNReal.coe_add] using hy.2
        have hh1 : (h : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr hh_le_1
        linarith [u₀.coe_nonneg]
      have hu1_Iy : ∀ y ∈ I_y, u₀ + Real.toNNReal y ∈ Set.Ioc (x i1) (x i1 + h) := by
        intro y hy
        have hy_pos : 0 ≤ y := by
          have hx01_r : (x i0 : ℝ) + 2 * (h : ℝ) ≤ (x i1 : ℝ) := by
            exact_mod_cast hh_sep ⟨0, by omega⟩
          linarith [hy.1, hu₀_le_r]
        have hy_gt : (x i1 : ℝ) - (u₀ : ℝ) < y := hy.1
        have hy_le : y ≤ (x i1 : ℝ) + (h : ℝ) - (u₀ : ℝ) := by simpa [NNReal.coe_add] using hy.2
        rw [Set.mem_Ioc, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe]
        simp only [NNReal.coe_add, Real.coe_toNNReal y hy_pos]
        exact ⟨by linarith, by linarith⟩
      have hint_fQ : IntegrableOn (fun y ↦ f y * Q' (u₀ + Real.toNNReal y)) I_y volume := by
        refine (integrableOn_const (C := C₁ * ((L' + δ_Q) * (h : ℝ) ^ m))
          (by dsimp only [I_y]; simp)).mono'
          ((hf_meas.mul (hQ'_meas.comp (measurable_const.add measurable_real_toNNReal)))
            |>.aestronglyMeasurable) ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_
        rw [Real.norm_of_nonneg (mul_nonneg (hf_nonneg y) (hQ'_nn _))]
        exact mul_le_mul (hf_Iy y hy).2 (hQ'_upper _ (hu1_Iy y hy)) (hQ'_nn _) hC₁_pos.le
      have hL_prod : (∏ j : Fin (m + 1),
          f ((x ⟨j.1 + 1, by omega⟩ : ℝ) - (x ⟨j.1, by omega⟩ : ℝ))) = f gap0 * L' := by
        rw [Fin.prod_univ_succ]
        rfl
      change |(P_W.real (postEvent x u₀ h)) / (h : ℝ) ^ (m + 1) -
          ∏ j : Fin (m + 1), f ((x ⟨j.1 + 1, by omega⟩ : ℝ) - (x ⟨j.1, by omega⟩ : ℝ))| ≤ ε
      rw [hL_prod, htotal_eq, hr0_eq]
      have hpow_pos : 0 < (h : ℝ) ^ (m + 1) := pow_pos hh_real (m + 1)
      have hr0_div_upper :
          (∫ y in I_y, f y * Q' (u₀ + Real.toNNReal y)) / (h : ℝ) ^ (m + 1) ≤
            f gap0 * L' + ε / 2 := by
        have hint_le : ∫ y in I_y, f y * Q' (u₀ + Real.toNNReal y) ≤
            ∫ _ in I_y, ((f gap0 * L' + ε / 2) * (h : ℝ) ^ m) := by
          refine setIntegral_mono_on hint_fQ (integrableOn_const (by dsimp only [I_y]; simp))
            measurableSet_Ioc fun y hy ↦ ?_
          have hfy_le : f y ≤ f gap0 + δ_f := by linarith [(abs_le.mp (hf_Iy y hy).1).2]
          have hfy_C : f y ≤ C₁ := (hf_Iy y hy).2
          have hQ_le := hQ'_upper _ (hu1_Iy y hy)
          have hprod_le : f y * Q' (u₀ + Real.toNNReal y) ≤
              (f gap0 * L' + f y * δ_Q + δ_f * L') * (h : ℝ) ^ m := by
            have h1 : f y * Q' (u₀ + Real.toNNReal y) ≤ f y * ((L' + δ_Q) * (h : ℝ) ^ m) :=
              mul_le_mul_of_nonneg_left hQ_le (hf_nonneg y)
            have h2 : f y * L' ≤ (f gap0 + δ_f) * L' :=
              mul_le_mul_of_nonneg_right hfy_le hL'_nn
            have hpow_nn : 0 ≤ (h : ℝ) ^ m := (pow_pos hh_real m).le
            nlinarith
          refine hprod_le.trans (mul_le_mul_of_nonneg_right ?_ (pow_pos hh_real m).le)
          have hb1 : f y * δ_Q ≤ ε / 4 := by
            calc f y * δ_Q ≤ C₁ * (ε / (4 * C₁)) :=
                  mul_le_mul_of_nonneg_right hfy_C hδ_Q_pos.le
              _ = ε / 4 := by field_simp
          have hb2 : δ_f * L' ≤ ε / 4 := by
            have hne : L' + 1 ≠ 0 := by positivity
            calc δ_f * L' = (ε / (4 * (L' + 1))) * L' := rfl
              _ ≤ (ε / (4 * (L' + 1))) * (L' + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith) hδ_f_pos.le
              _ = ε / 4 := by field_simp
          linarith
        rw [setIntegral_const, hvol_Iy, smul_eq_mul] at hint_le
        rw [div_le_iff₀ hpow_pos, pow_succ']
        linarith
      have hr0_div_lower :
          f gap0 * L' - ε / 2 ≤
            (∫ y in I_y, f y * Q' (u₀ + Real.toNNReal y)) / (h : ℝ) ^ (m + 1) := by
        have hint_ge : ∫ _ in I_y, ((f gap0 * L' - ε / 2) * (h : ℝ) ^ m) ≤
            ∫ y in I_y, f y * Q' (u₀ + Real.toNNReal y) := by
          refine setIntegral_mono_on (integrableOn_const (by dsimp only [I_y]; simp)) hint_fQ
            measurableSet_Ioc fun y hy ↦ ?_
          have hfy_ge : f gap0 - δ_f ≤ f y := by linarith [(abs_le.mp (hf_Iy y hy).1).1]
          have hfy_C : f y ≤ C₁ := (hf_Iy y hy).2
          have hQ_ge := hQ'_lower _ (hu1_Iy y hy)
          have hprod_ge : (f gap0 * L' - f y * δ_Q - δ_f * L') * (h : ℝ) ^ m ≤
              f y * Q' (u₀ + Real.toNNReal y) := by
            have h1 : f y * ((L' - δ_Q) * (h : ℝ) ^ m) ≤ f y * Q' (u₀ + Real.toNNReal y) :=
              mul_le_mul_of_nonneg_left hQ_ge (hf_nonneg y)
            have h2 : (f gap0 - δ_f) * L' ≤ f y * L' :=
              mul_le_mul_of_nonneg_right hfy_ge hL'_nn
            have hpow_nn : 0 ≤ (h : ℝ) ^ m := (pow_pos hh_real m).le
            nlinarith
          refine (mul_le_mul_of_nonneg_right ?_ (pow_pos hh_real m).le).trans hprod_ge
          have hb1 : f y * δ_Q ≤ ε / 4 := by
            calc f y * δ_Q ≤ C₁ * (ε / (4 * C₁)) :=
                  mul_le_mul_of_nonneg_right hfy_C hδ_Q_pos.le
              _ = ε / 4 := by field_simp
          have hb2 : δ_f * L' ≤ ε / 4 := by
            have hne : L' + 1 ≠ 0 := by positivity
            calc δ_f * L' = (ε / (4 * (L' + 1))) * L' := rfl
              _ ≤ (ε / (4 * (L' + 1))) * (L' + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith) hδ_f_pos.le
              _ = ε / 4 := by field_simp
          linarith
        rw [setIntegral_const, hvol_Iy, smul_eq_mul] at hint_ge
        rw [le_div_iff₀ hpow_pos, pow_succ']
        linarith
      have htail_div_upper :
          (∑' r : ℕ, P_W (exitPiece (r + 1))).toReal / (h : ℝ) ^ (m + 1) ≤ ε / 2 := by
        rw [div_le_iff₀ hpow_pos]
        exact htail_bd.trans (mul_le_mul_of_nonneg_right hrf_bd hpow_pos.le)
      have htail_div_nn : 0 ≤ (∑' r : ℕ, P_W (exitPiece (r + 1))).toReal / (h : ℝ) ^ (m + 1) :=
        div_nonneg ENNReal.toReal_nonneg hpow_pos.le
      rw [add_div, abs_le]
      exact ⟨by linarith, by linarith⟩

/-- Small-interval stationary renewal product density theorem (Eq. `\label{renewal}` of `main.tex`):
for a stationary renewal point process `delayedRenewalMeasure Y₀ W` with equilibrium residual delay
`Y₀ ~ F_real.integratedTailMeasure` and i.i.d. inter-arrival increments `W_m ~ F` having continuous
nonnegative density `f` on `[0, ∞)` and mean `μ = ∫ y, y ∂F_real`, for every `n ≥ 1` and strictly
increasing `x : Fin n → ℝ≥0`,
`P₁.real {ω | delayedRenewalMeasure Y₀ W ω ∈ consecutiveIntervalEvent x h} / h^n →
  renewalProductDensity μ f x` as `h → 0⁺`. -/
theorem tendsto_stationaryRenewal_consecutiveIntervalEvent_eq_renewalProductDensity
    {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y)
    (hf_neg : ∀ y < 0, f y = 0) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hF_prob : IsProbabilityMeasure (volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (f y)))
    (hmean_int : Integrable (fun y : ℝ ↦ y)
      (volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (f y)))
    {Y₀ : Ω₁ → ℝ≥0} (hY₀_meas : Measurable Y₀)
    (hY₀_law : HasLaw (fun ω ↦ (Y₀ ω : ℝ))
      (integratedTailMeasure (volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (f y))) P₁)
    {W : ℕ → Ω₁ → ℝ≥0} (hW_meas : ∀ m, Measurable (W m)) (hW_indep : iIndepFun W P₁)
    (hW_law : ∀ m, HasLaw (W m)
      ((volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (f y)).map Real.toNNReal) P₁)
    (hYW_indep : IndepFun Y₀ (fun ω m ↦ W m ω) P₁)
    {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ≥0} (hx : StrictMono x) :
    Tendsto (fun h : ℝ≥0 ↦
      P₁.real {ω | delayedRenewalMeasure Y₀ W ω ∈ consecutiveIntervalEvent x h} / (h : ℝ) ^ n)
      (𝓝[>] 0)
      (𝓝 (renewalProductDensity
        (∫ y : ℝ, y ∂(volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (f y)))
        f (fun i ↦ (x i : ℝ)))) := by
  let F_real : Measure ℝ := volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (f y)
  let _ : IsProbabilityMeasure F_real := hF_prob
  let F : Measure ℝ≥0 := F_real.map Real.toNNReal
  let _ : IsProbabilityMeasure F :=
    (Measure.isProbabilityMeasure_map_iff measurable_real_toNNReal.aemeasurable).mpr inferInstance
  let P_W : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ F
  let μ : ℝ := ∫ y : ℝ, y ∂F_real
  let L : ℝ := ∏ j : Fin (n - 1), f ((x ⟨j.1 + 1, by omega⟩ : ℝ) - (x ⟨j.1, by omega⟩ : ℝ))
  let i₀ : Fin n := ⟨0, by omega⟩
  have hhit_lim := tendsto_delayedRenewalMeasure_Ioc_ne_zero hf_meas hf_nonneg hf_neg hF_prob
    hmean_int hY₀_meas hY₀_law hW_meas hW_indep hW_law hYW_indep (x i₀)
  have hm_arr : ∀ m : ℕ, Measurable (TauCeti.Probability.arrival W m) := fun m ↦ by
    rw [funext (TauCeti.Probability.arrival_def W m)]
    exact Finset.measurable_sum _ fun i _ ↦ hW_meas i
  have hex_δ : ∃ δ : ℝ≥0, 0 < δ ∧
      ∀ j : Fin (n - 1), x ⟨j.1, by omega⟩ + δ ≤ x ⟨j.1 + 1, by omega⟩ := by
    by_cases hn1 : n ≤ 1
    · exact ⟨1, zero_lt_one, fun j ↦ False.elim (by have := j.2; omega)⟩
    · have _ : 2 ≤ n := by omega
      let gaps : Finset ℝ≥0 := Finset.univ.image
        (fun j : Fin (n - 1) ↦ x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩)
      have hne : gaps.Nonempty := Finset.Nonempty.image ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ _
      let δ := gaps.min' hne
      have hpos : 0 < δ := by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem gaps hne)
        dsimp only [δ]
        rw [← hj]
        exact tsub_pos_of_lt (hx (Fin.lt_def.mpr (Nat.lt_succ_self j.1) :
          (⟨j.1, by omega⟩ : Fin n) < ⟨j.1 + 1, by omega⟩))
      refine ⟨δ, hpos, fun j ↦ ?_⟩
      have hle := Finset.min'_le gaps _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      exact add_le_of_le_tsub_left_of_le
        (hx (Fin.lt_def.mpr (Nat.lt_succ_self j.1) :
          (⟨j.1, by omega⟩ : Fin n) < ⟨j.1 + 1, by omega⟩)).le hle
  obtain ⟨δ, hδ_pos, hδ_sep⟩ := hex_δ
  have hsandwich : ∀ {h : ℝ≥0}, (hh_pos : 0 < h) → (hh_δ : h < δ) →
      ∀ {a b : ℝ}, 0 ≤ a →
      (∀ u₀ ∈ Set.Ioc (x i₀) (x i₀ + h), a ≤ P_W.real (postEvent x u₀ h) ∧
        P_W.real (postEvent x u₀ h) ≤ b) →
      a * P₁.real {ω | delayedRenewalMeasure Y₀ W ω (Set.Ioc (x i₀) (x i₀ + h)) ≠ 0} ≤
        P₁.real {ω | delayedRenewalMeasure Y₀ W ω ∈ consecutiveIntervalEvent x h} ∧
      P₁.real {ω | delayedRenewalMeasure Y₀ W ω ∈ consecutiveIntervalEvent x h} ≤
        b * P₁.real {ω | delayedRenewalMeasure Y₀ W ω (Set.Ioc (x i₀) (x i₀ + h)) ≠ 0} := by
    intro h hh_pos hh_δ a b ha hbd
    have hsep : ∀ j : Fin (n - 1), x ⟨j.1, by omega⟩ + h ≤ x ⟨j.1 + 1, by omega⟩ := fun j ↦
      (add_le_add le_rfl hh_δ.le).trans (hδ_sep j)
    let S : ℕ → Ω₁ → ℝ≥0 := fun m ω ↦ Y₀ ω + TauCeti.Probability.arrival W m ω
    have hS_meas : ∀ m, Measurable (S m) := fun m ↦ hY₀_meas.add (hm_arr m)
    have hS_mono : ∀ ω, Monotone (fun m ↦ S m ω) := fun ω ↦
      monotone_nat_of_le_succ fun m ↦ by
        dsimp only [S]
        rw [TauCeti.Probability.arrival_def, TauCeti.Probability.arrival_def,
          Finset.sum_range_succ, ← add_assoc]
        exact le_self_add
    let Am : ℕ → Set Ω₁ := fun m ↦
      {ω | (∀ r < m, S r ω ≤ x i₀) ∧ S m ω ∈ Set.Ioc (x i₀) (x i₀ + h)}
    have hAm_meas : ∀ m, MeasurableSet (Am m) := fun m ↦ by
      have h1 : MeasurableSet {ω | ∀ r ∈ Finset.range m, S r ω ≤ x i₀} := by
        have heq : {ω | ∀ r ∈ Finset.range m, S r ω ≤ x i₀} =
            ⋂ r ∈ Finset.range m, {ω | S r ω ≤ x i₀} := by ext ω; simp
        rw [heq]
        exact Finset.measurableSet_biInter _ fun r _ ↦
          measurableSet_le (hS_meas r) measurable_const
      have h1' : {ω | ∀ r < m, S r ω ≤ x i₀} = {ω | ∀ r ∈ Finset.range m, S r ω ≤ x i₀} := by
        ext ω; simp
      have hAm_def : Am m =
          {ω | ∀ r < m, S r ω ≤ x i₀} ∩ {ω | S m ω ∈ Set.Ioc (x i₀) (x i₀ + h)} := rfl
      rw [hAm_def, h1']
      exact h1.inter (measurableSet_Ioc.preimage (hS_meas m))
    have hAm_disj : Pairwise (Function.onFun Disjoint Am) := by
      intro m₁ m₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h₁ h₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact not_lt_of_ge (h₂.1 m₁ hlt) h₁.2.1
      · exact not_lt_of_ge (h₁.1 m₂ hgt) h₂.2.1
    have hAm_union : ⋃ m, Am m =
        {ω | delayedRenewalMeasure Y₀ W ω (Set.Ioc (x i₀) (x i₀ + h)) ≠ 0} := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨m, _, hm⟩
        rw [delayedRenewalMeasure_def, Measure.sum_apply _ measurableSet_Ioc]
        intro hzero
        have hm0 := tsum_eq_zero_iff.mp hzero m
        simp [Measure.dirac_apply' _ measurableSet_Ioc, S, hm] at hm0
      · intro hne
        rw [delayedRenewalMeasure_def, Measure.sum_apply _ measurableSet_Ioc] at hne
        have hex : ∃ m : ℕ, S m ω ∈ Set.Ioc (x i₀) (x i₀ + h) := by
          by_contra hall
          push Not at hall
          refine hne (tsum_eq_zero_iff.mpr fun m ↦ ?_)
          simp [Measure.dirac_apply' _ measurableSet_Ioc, S, hall m]
        classical
        let m := Nat.find hex
        refine ⟨m, fun r hr ↦ ?_, Nat.find_spec hex⟩
        have hnot : S r ω ∉ Set.Ioc (x i₀) (x i₀ + h) := Nat.find_min hex hr
        have hle_m : S r ω ≤ x i₀ + h := (hS_mono ω hr.le).trans (Nat.find_spec hex).2
        by_contra hgt
        exact hnot ⟨not_le.mp hgt, hle_m⟩
    let Cm : ℕ → Set Ω₁ := fun m ↦
      Am m ∩ {ω | (fun l ↦ W (m + l) ω) ∈ postEvent x (S m ω) h}
    have hCm_meas : ∀ m, MeasurableSet (Cm m) := fun m ↦
      (hAm_meas m).inter ((measurableSet_postEvent_prod x h).preimage
        ((hS_meas m).prodMk (measurable_pi_iff.mpr fun l ↦ hW_meas (m + l))))
    have hCm_disj : Pairwise (Function.onFun Disjoint Cm) := fun m₁ m₂ hne ↦
      (hAm_disj hne).mono Set.inter_subset_left Set.inter_subset_left
    have hCm_union : ⋃ m, Cm m =
        {ω | delayedRenewalMeasure Y₀ W ω ∈ consecutiveIntervalEvent x h} := by
      ext ω
      simp only [Set.mem_iUnion, Cm, Set.mem_inter_iff, Set.mem_ofPred_eq,
        consecutiveIntervalEvent_def]
      constructor
      · rintro ⟨m, hmA, hmP⟩
        refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
        · by_cases hi0 : i.1 = 0
          · have hi_eq : i = i₀ := Fin.ext hi0
            rw [hi_eq, delayedRenewalMeasure_def, Measure.sum_apply _ measurableSet_Ioc]
            intro hzero
            have hm0 := tsum_eq_zero_iff.mp hzero m
            simp [Measure.dirac_apply' _ measurableSet_Ioc, S, hmA.2] at hm0
          · obtain ⟨d, _, hd_mem⟩ := hmP.1 ⟨i.1 - 1, by omega⟩
            rw [delayedRenewalMeasure_def, Measure.sum_apply _ measurableSet_Ioc]
            intro hzero
            have hmd := tsum_eq_zero_iff.mp hzero (m + d)
            have harr_eq : Y₀ ω + TauCeti.Probability.arrival W (m + d) ω =
                S m ω + ∑ l ∈ Finset.range d, W (m + l) ω := by
              dsimp only [S]
              rw [TauCeti.Probability.arrival_def, Finset.sum_range_add, add_assoc,
                TauCeti.Probability.arrival_def]
            have hx_eq : (⟨(⟨i.1 - 1, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩ : Fin n) = i := by
              ext; dsimp; omega
            rw [hx_eq] at hd_mem
            rw [Measure.dirac_apply' _ measurableSet_Ioc, harr_eq, Set.indicator_of_mem hd_mem]
              at hmd
            exact one_ne_zero hmd
        · rw [delayedRenewalMeasure_def, Measure.sum_apply _ measurableSet_Ioc]
          refine tsum_eq_zero_iff.mpr fun r ↦ ?_
          rw [Measure.dirac_apply' _ measurableSet_Ioc]
          have hnot : Y₀ ω + TauCeti.Probability.arrival W r ω ∉
              Set.Ioc (x ⟨j.1, by omega⟩ + h) (x ⟨j.1 + 1, by omega⟩) := by
            by_cases hlt : r < m
            · have hle0 : Y₀ ω + TauCeti.Probability.arrival W r ω ≤ x i₀ := hmA.1 r hlt
              have hx_le : x i₀ ≤ x ⟨j.1, by omega⟩ :=
                hx.monotone (Fin.le_def.mpr (Nat.zero_le j.1) : i₀ ≤ ⟨j.1, by omega⟩)
              exact fun hc ↦ not_lt_of_ge (hle0.trans (hx_le.trans le_self_add)) hc.1
            · by_cases heq_r : r = m
              · subst heq_r
                have hx_le : x i₀ + h ≤ x ⟨j.1, by omega⟩ + h :=
                  add_le_add
                    (hx.monotone (Fin.le_def.mpr (Nat.zero_le j.1) : i₀ ≤ ⟨j.1, by omega⟩))
                    le_rfl
                exact fun hc ↦ not_lt_of_ge (hmA.2.2.trans hx_le) hc.1
              · have hd_pos : 1 ≤ r - m := by omega
                have hr_eq : r = m + (r - m) := by omega
                have harr_eq : Y₀ ω + TauCeti.Probability.arrival W r ω =
                    S m ω + ∑ l ∈ Finset.range (r - m), W (m + l) ω := by
                  conv_lhs => rw [hr_eq]
                  dsimp only [S]
                  rw [TauCeti.Probability.arrival_def, Finset.sum_range_add, add_assoc,
                    TauCeti.Probability.arrival_def]
                rw [harr_eq]
                exact hmP.2 j (r - m) hd_pos
          exact Set.indicator_of_notMem hnot _
      · intro hconsec
        have hhit0 : ω ∈ {ω' | delayedRenewalMeasure Y₀ W ω' (Set.Ioc (x i₀) (x i₀ + h)) ≠ 0} :=
          hconsec.1 i₀
        rw [← hAm_union] at hhit0
        obtain ⟨m, hmA⟩ := Set.mem_iUnion.mp hhit0
        refine ⟨m, hmA, ⟨fun i ↦ ?_, fun j d hd ↦ ?_⟩⟩
        · have hi_lt : i.1 < n - 1 := i.2
          have hne_i := hconsec.1 ⟨i.1 + 1, by omega⟩
          rw [delayedRenewalMeasure_def, Measure.sum_apply _ measurableSet_Ioc] at hne_i
          have hex_r : ∃ r : ℕ,
              S r ω ∈ Set.Ioc (x ⟨i.1 + 1, by omega⟩) (x ⟨i.1 + 1, by omega⟩ + h) := by
            by_contra hall
            push Not at hall
            refine hne_i (tsum_eq_zero_iff.mpr fun r ↦ ?_)
            simp [Measure.dirac_apply' _ measurableSet_Ioc, S, hall r]
          obtain ⟨r, hr_mem⟩ := hex_r
          have hm_lt_r : m < r := by
            by_contra hge
            have hle_m : S r ω ≤ x i₀ + h := (hS_mono ω (not_lt.mp hge)).trans hmA.2.2
            have hx0_le : x i₀ + h ≤ x ⟨i.1 + 1, by omega⟩ :=
              (hsep ⟨0, by omega⟩).trans
                (hx.monotone (Fin.le_def.mpr (Nat.le_add_left 1 i.1) :
                  (⟨1, by omega⟩ : Fin n) ≤ ⟨i.1 + 1, by omega⟩))
            exact not_lt_of_ge (hle_m.trans hx0_le) hr_mem.1
          refine ⟨r - m, by omega, ?_⟩
          have hr_eq : m + (r - m) = r := Nat.add_sub_of_le hm_lt_r.le
          have harr_eq : S m ω + ∑ l ∈ Finset.range (r - m), W (m + l) ω = S r ω := by
            dsimp only [S]
            rw [TauCeti.Probability.arrival_def, add_assoc, ← Finset.sum_range_add, hr_eq,
              ← TauCeti.Probability.arrival_def]
          rwa [harr_eq]
        · have hzero_j := hconsec.2 j
          rw [delayedRenewalMeasure_def, Measure.sum_apply _ measurableSet_Ioc] at hzero_j
          have hmd := tsum_eq_zero_iff.mp hzero_j (m + d)
          intro hc
          have harr_eq : Y₀ ω + TauCeti.Probability.arrival W (m + d) ω =
              S m ω + ∑ l ∈ Finset.range d, W (m + l) ω := by
            dsimp only [S]
            rw [TauCeti.Probability.arrival_def, Finset.sum_range_add, add_assoc,
              TauCeti.Probability.arrival_def]
          rw [Measure.dirac_apply' _ measurableSet_Ioc, harr_eq, Set.indicator_of_mem hc] at hmd
          exact one_ne_zero hmd
    have hCm_bounds : ∀ m : ℕ,
        ENNReal.ofReal a * P₁ (Am m) ≤ P₁ (Cm m) ∧
        P₁ (Cm m) ≤ ENNReal.ofReal b * P₁ (Am m) := by
      intro m
      let pre : Ω₁ → ℝ≥0 × (Fin m → ℝ≥0) := fun ω ↦ (Y₀ ω, fun i : Fin m ↦ W i.1 ω)
      let post : Ω₁ → (ℕ → ℝ≥0) := fun ω l ↦ W (m + l) ω
      have hpre_meas : Measurable pre :=
        hY₀_meas.prodMk (measurable_pi_iff.mpr fun i ↦ hW_meas i.1)
      have hpost_meas : Measurable post := measurable_pi_iff.mpr fun l ↦ hW_meas (m + l)
      obtain ⟨hind_pre_post, hpost_map⟩ :=
        indepFun_Y0_prefix_post hY₀_meas hW_meas hW_indep hW_law hYW_indep m
      let Am_set : Set (ℝ≥0 × (Fin m → ℝ≥0)) :=
        {q | (∀ r : Fin m,
          q.1 + (∑ i ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < r.1), q.2 i) ≤ x i₀) ∧
          q.1 + (∑ i : Fin m, q.2 i) ∈ Set.Ioc (x i₀) (x i₀ + h)}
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
              q.1 + (∑ i ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < r.1), q.2 i) ≤ x i₀}) ∩
            {q : ℝ≥0 × (Fin m → ℝ≥0) |
              q.1 + (∑ i : Fin m, q.2 i) ∈ Set.Ioc (x i₀) (x i₀ + h)} := by
          ext q; simp [Am_set]
        rw [heq_set]
        refine (MeasurableSet.iInter fun r ↦ measurableSet_le
          (measurable_fst.add (Finset.measurable_sum _ fun i _ ↦
            (measurable_pi_apply i).comp measurable_snd)) measurable_const).inter ?_
        exact measurableSet_Ioc.preimage
          (measurable_fst.add (Finset.measurable_sum _ fun i _ ↦
            (measurable_pi_apply i).comp measurable_snd))
      let Cm_set : Set ((ℝ≥0 × (Fin m → ℝ≥0)) × (ℕ → ℝ≥0)) :=
        {p | p.1 ∈ Am_set ∧ p.2 ∈ postEvent x (p.1.1 + ∑ i : Fin m, p.1.2 i) h}
      have hCm_set_meas : MeasurableSet Cm_set :=
        (hAm_set_meas.preimage measurable_fst).inter
          ((measurableSet_postEvent_prod x h).preimage
            (((measurable_fst.comp measurable_fst).add
              (Finset.measurable_sum _ fun i _ ↦
                (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)))
              |>.prodMk measurable_snd))
      have hCm_pre : Cm m = (fun ω ↦ (pre ω, post ω)) ⁻¹' Cm_set := by
        ext ω
        simp only [Cm, Cm_set, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, hAm_pre]
        refine and_congr Iff.rfl ?_
        dsimp only [pre, post, S]
        rw [TauCeti.Probability.arrival_def, Fin.sum_univ_eq_sum_range (fun k ↦ W k ω) m]
      have hCm_eval : P₁ (Cm m) =
          ∫⁻ q, Am_set.indicator
            (fun q' ↦ P_W (postEvent x (q'.1 + ∑ i : Fin m, q'.2 i) h)) q ∂(P₁.map pre) := by
        rw [hCm_pre, ← Measure.map_apply (hpre_meas.prodMk hpost_meas) hCm_set_meas,
          hind_pre_post.map_prod_eq_prod_map_map hpre_meas.aemeasurable hpost_meas.aemeasurable,
          hpost_map, Measure.prod_apply hCm_set_meas]
        refine lintegral_congr fun q ↦ ?_
        by_cases hq : q ∈ Am_set
        · have hsec : Prod.mk q ⁻¹' Cm_set = postEvent x (q.1 + ∑ i : Fin m, q.2 i) h := by
            ext w; simp [Cm_set, hq]
          rw [hsec, Set.indicator_of_mem hq]
        · have hsec : Prod.mk q ⁻¹' Cm_set = ∅ := by ext w; simp [Cm_set, hq]
          simp [hsec, hq]
      have hAm_eval : P₁ (Am m) = (P₁.map pre) Am_set := by
        rw [hAm_pre, Measure.map_apply hpre_meas hAm_set_meas]
      rw [hCm_eval, hAm_eval]
      refine ⟨?_, ?_⟩
      · rw [← lintegral_indicator_const hAm_set_meas]
        refine lintegral_mono fun q ↦ ?_
        by_cases hq : q ∈ Am_set
        · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq,
            ← ENNReal.ofReal_toReal (measure_ne_top P_W _)]
          exact ENNReal.ofReal_le_ofReal (hbd _ hq.2).1
        · simp [hq]
      · rw [← lintegral_indicator_const hAm_set_meas]
        refine lintegral_mono fun q ↦ ?_
        by_cases hq : q ∈ Am_set
        · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq,
            ← ENNReal.ofReal_toReal (measure_ne_top P_W _)]
          exact ENNReal.ofReal_le_ofReal (hbd _ hq.2).2
        · simp [hq]
    have hlow_enn : ENNReal.ofReal a *
        P₁ {ω | delayedRenewalMeasure Y₀ W ω (Set.Ioc (x i₀) (x i₀ + h)) ≠ 0} ≤
        P₁ {ω | delayedRenewalMeasure Y₀ W ω ∈ consecutiveIntervalEvent x h} := by
      rw [← hAm_union, ← hCm_union, measure_iUnion hAm_disj hAm_meas,
        measure_iUnion hCm_disj hCm_meas, ← ENNReal.tsum_mul_left]
      exact tsum_le_tsum fun m ↦ (hCm_bounds m).1
    have hhigh_enn : P₁ {ω | delayedRenewalMeasure Y₀ W ω ∈ consecutiveIntervalEvent x h} ≤
        ENNReal.ofReal b *
          P₁ {ω | delayedRenewalMeasure Y₀ W ω (Set.Ioc (x i₀) (x i₀ + h)) ≠ 0} := by
      rw [← hAm_union, ← hCm_union, measure_iUnion hAm_disj hAm_meas,
        measure_iUnion hCm_disj hCm_meas, ← ENNReal.tsum_mul_left]
      exact tsum_le_tsum fun m ↦ (hCm_bounds m).2
    have hb_nn : 0 ≤ b := by
      have hex_u : (x i₀ + h / 2 : ℝ≥0) ∈ Set.Ioc (x i₀) (x i₀ + h) :=
        ⟨lt_add_of_pos_right (x i₀) (half_pos hh_pos), add_le_add le_rfl (NNReal.half_le_self h)⟩
      exact measureReal_nonneg.trans (hbd _ hex_u).2
    refine ⟨?_, ?_⟩
    · have hto := ENNReal.toReal_mono (measure_ne_top _ _) hlow_enn
      simpa [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha] using hto
    · have hto := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hhigh_enn
      simpa [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hb_nn] using hto
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hμ_nn : 0 ≤ 1 / μ := by
    refine ge_of_tendsto hhit_lim ?_
    filter_upwards [eventually_mem_nhdsWithin] with h (hh : (0 : ℝ≥0) < h)
    exact div_nonneg measureReal_nonneg (NNReal.coe_pos.mpr hh).le
  let η : ℝ := ε / (2 * (1 / μ + 1))
  have hη_pos : 0 < η := div_pos hε (by positivity)
  have hev_Q := postEvent_uniform_limit hf_meas hf_nonneg hf_neg hf_cont hF_prob n hn x hx η hη_pos
  dsimp only at hev_Q
  let δ_hit : ℝ := ε / (2 * (L + η + 1))
  have hL_nn : 0 ≤ L := Finset.prod_nonneg fun _ _ ↦ hf_nonneg _
  have hδ_hit_pos : 0 < δ_hit := div_pos hε (by positivity)
  have hev_hit := (Metric.tendsto_nhds.mp hhit_lim) δ_hit hδ_hit_pos
  have hev_δ : ∀ᶠ h : ℝ≥0 in 𝓝[>] 0, h < δ :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hδ_pos)
  filter_upwards [eventually_mem_nhdsWithin, hev_Q, hev_hit, hev_δ] with
    h (hh_pos : (0 : ℝ≥0) < h) hQ hhit hh_δ
  have hh_real : (0 : ℝ) < (h : ℝ) := NNReal.coe_pos.mpr hh_pos
  have hpow_nm1 : 0 < (h : ℝ) ^ (n - 1) := pow_pos hh_real (n - 1)
  have hpow_n : (h : ℝ) ^ n = (h : ℝ) ^ (n - 1) * (h : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
  let a : ℝ := max (L - η) 0 * (h : ℝ) ^ (n - 1)
  let b : ℝ := (L + η) * (h : ℝ) ^ (n - 1)
  have hbd_ab : ∀ u₀ ∈ Set.Ioc (x i₀) (x i₀ + h),
      a ≤ P_W.real (postEvent x u₀ h) ∧ P_W.real (postEvent x u₀ h) ≤ b := by
    intro u₀ hu₀
    have habs := abs_le.mp (hQ u₀ hu₀)
    refine ⟨?_, (div_le_iff₀ hpow_nm1).mp (by linarith [habs.2])⟩
    dsimp only [a]
    by_cases hLη : 0 ≤ L - η
    · rw [max_eq_left hLη]
      exact (le_div_iff₀ hpow_nm1).mp (by linarith [habs.1])
    · rw [max_eq_right (not_le.mp hLη).le, zero_mul]
      exact measureReal_nonneg
  have hsw := hsandwich hh_pos hh_δ (mul_nonneg (le_max_right _ _) hpow_nm1.le) hbd_ab
  let r_hit : ℝ := P₁.real {ω | delayedRenewalMeasure Y₀ W ω (Set.Ioc (x i₀) (x i₀ + h)) ≠ 0} /
    (h : ℝ)
  have hr_hit_nn : 0 ≤ r_hit := div_nonneg measureReal_nonneg hh_real.le
  have hr_hit_dist : |r_hit - 1 / μ| < δ_hit := by simpa [Real.dist_eq, r_hit] using hhit
  have hquot_upper :
      P₁.real {ω | delayedRenewalMeasure Y₀ W ω ∈ consecutiveIntervalEvent x h} / (h : ℝ) ^ n ≤
        (L + η) * r_hit := by
    rw [hpow_n, ← div_div]
    have h1 : P₁.real {ω | delayedRenewalMeasure Y₀ W ω ∈ consecutiveIntervalEvent x h} /
        (h : ℝ) ^ (n - 1) ≤ (L + η) *
        P₁.real {ω | delayedRenewalMeasure Y₀ W ω (Set.Ioc (x i₀) (x i₀ + h)) ≠ 0} := by
      rw [div_le_iff₀ hpow_nm1]
      simpa [b, mul_assoc, mul_comm ((h : ℝ) ^ (n - 1))] using hsw.2
    simpa [r_hit, mul_div_assoc] using div_le_div_of_nonneg_right h1 hh_real.le
  have hquot_lower :
      (L - η) * r_hit ≤
        P₁.real {ω | delayedRenewalMeasure Y₀ W ω ∈ consecutiveIntervalEvent x h} /
          (h : ℝ) ^ n := by
    have hmax : (L - η) * r_hit ≤ max (L - η) 0 * r_hit :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hr_hit_nn
    refine hmax.trans ?_
    have h1 : max (L - η) 0 *
        P₁.real {ω | delayedRenewalMeasure Y₀ W ω (Set.Ioc (x i₀) (x i₀ + h)) ≠ 0} ≤
        P₁.real {ω | delayedRenewalMeasure Y₀ W ω ∈ consecutiveIntervalEvent x h} /
          (h : ℝ) ^ (n - 1) := by
      rw [le_div_iff₀ hpow_nm1]
      simpa [a, mul_assoc, mul_comm ((h : ℝ) ^ (n - 1))] using hsw.1
    rw [hpow_n, ← div_div]
    simpa [r_hit, mul_div_assoc] using div_le_div_of_nonneg_right h1 hh_real.le
  rw [Real.dist_eq]
  have hren_def : renewalProductDensity μ f (fun i ↦ (x i : ℝ)) = (1 / μ) * L := rfl
  rw [hren_def, abs_lt]
  have herr1 : η * (1 / μ) < ε / 2 := by
    have hne1 : 1 / μ + 1 ≠ 0 := by positivity
    calc η * (1 / μ) = (ε / (2 * (1 / μ + 1))) * (1 / μ) := rfl
      _ < (ε / (2 * (1 / μ + 1))) * (1 / μ + 1) :=
          mul_lt_mul_of_pos_left (by linarith) hη_pos
      _ = ε / 2 := by field_simp
  have herr2 : (L + η) * |r_hit - 1 / μ| < ε / 2 := by
    have hne2 : L + η + 1 ≠ 0 := by positivity
    calc (L + η) * |r_hit - 1 / μ| ≤ (L + η) * δ_hit :=
          mul_le_mul_of_nonneg_left hr_hit_dist.le (by positivity)
      _ < (L + η + 1) * δ_hit :=
          mul_lt_mul_of_pos_right (by linarith) hδ_hit_pos
      _ = ε / 2 := by dsimp only [δ_hit]; field_simp
  have hdiff_up : (L + η) * r_hit - (1 / μ) * L =
      (L + η) * (r_hit - 1 / μ) + η * (1 / μ) := by ring
  have hdiff_lo : (L - η) * r_hit - (1 / μ) * L =
      (L - η) * (r_hit - 1 / μ) - η * (1 / μ) := by ring
  have hlo_abs : |(L - η) * (r_hit - 1 / μ)| ≤ (L + η) * |r_hit - 1 / μ| := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  constructor
  · have h1 : -((L + η) * |r_hit - 1 / μ|) ≤ (L - η) * (r_hit - 1 / μ) :=
      (neg_le_neg hlo_abs).trans (neg_abs_le ((L - η) * (r_hit - 1 / μ)))
    linarith [hquot_lower, hdiff_lo]
  · have h1 : (L + η) * (r_hit - 1 / μ) ≤ (L + η) * |r_hit - 1 / μ| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    linarith [hquot_upper, hdiff_up]

/-- Coinciding product-density theorem from point-process equality (Section 3 of `main.tex`):
whenever a directed Cox process `IsCoxProcess P N` (with bounded nonnegative intensity `Λ`) and a
stationary renewal process `delayedRenewalMeasure Y₀ W` (with continuous inter-arrival PDF `f` on
`[0, ∞)`) have equal point-process distributions `P.map N = P₁.map (delayedRenewalMeasure Y₀ W)`,
their `n`-point consecutive-arrival product densities coincide identically at every strictly
increasing configuration `x : Fin n → ℝ≥0` where `Λ` is almost surely right-continuous. -/
theorem coinciding_densities_of_cox_eq_stationaryRenewal
    {Ω Ω₁ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁]
    {P : Measure Ω} {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {N : Ω → Measure ℝ≥0} {Λ : ℝ → Ω → ℝ}
    (hΛ_meas : Measurable (Function.uncurry Λ))
    {M : ℝ} (hM : 0 ≤ M) (hΛ_nonneg : ∀ s ω, 0 ≤ Λ s ω) (hΛ_le : ∀ s ω, Λ s ω ≤ M)
    (hCox : IsCoxProcess P N
      (fun ω ↦ TauCeti.nnvolume.withDensity fun t : ℝ≥0 ↦ ENNReal.ofReal (Λ (t : ℝ) ω)))
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y)
    (hf_neg : ∀ y < 0, f y = 0) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hF_prob : IsProbabilityMeasure (volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (f y)))
    (hmean_int : Integrable (fun y : ℝ ↦ y)
      (volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (f y)))
    {Y₀ : Ω₁ → ℝ≥0} (hY₀_meas : Measurable Y₀)
    (hY₀_law : HasLaw (fun ω ↦ (Y₀ ω : ℝ))
      (integratedTailMeasure (volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (f y))) P₁)
    {W : ℕ → Ω₁ → ℝ≥0} (hW_meas : ∀ m, Measurable (W m)) (hW_indep : iIndepFun W P₁)
    (hW_law : ∀ m, HasLaw (W m)
      ((volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (f y)).map Real.toNNReal) P₁)
    (hYW_indep : IndepFun Y₀ (fun ω m ↦ W m ω) P₁)
    (hmap_eq : P.map N = P₁.map (delayedRenewalMeasure Y₀ W))
    {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ≥0} (hx : StrictMono x)
    (hΛ_rc : ∀ i : Fin n, ∀ᵐ ω ∂P,
      ContinuousWithinAt (fun s ↦ Λ s ω) (Set.Ici (x i : ℝ)) (x i : ℝ)) :
    renewalProductDensity
        (∫ y : ℝ, y ∂(volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (f y)))
        f (fun i ↦ (x i : ℝ)) =
      dsppProductDensity P Λ (fun i ↦ (x i : ℝ)) := by
  have hlim_cox := tendsto_cox_consecutiveIntervalEvent_eq_dsppProductDensity
    hΛ_meas hM hΛ_nonneg hΛ_le hCox hx hΛ_rc
  have hlim_ren := tendsto_stationaryRenewal_consecutiveIntervalEvent_eq_renewalProductDensity
    hf_meas hf_nonneg hf_neg hf_cont hF_prob hmean_int hY₀_meas hY₀_law hW_meas hW_indep hW_law
    hYW_indep hn hx
  have hfun_eq : (fun h : ℝ≥0 ↦
      P₁.real {ω | delayedRenewalMeasure Y₀ W ω ∈ consecutiveIntervalEvent x h} / (h : ℝ) ^ n) =
      fun h : ℝ≥0 ↦ P.real {ω | N ω ∈ consecutiveIntervalEvent x h} / (h : ℝ) ^ n := by
    ext h
    congr 1
    have hm_set := measurableSet_consecutiveIntervalEvent x h
    calc P₁.real {ω | delayedRenewalMeasure Y₀ W ω ∈ consecutiveIntervalEvent x h}
        = (P₁.map (delayedRenewalMeasure Y₀ W)).real (consecutiveIntervalEvent x h) :=
          (map_measureReal_apply (measurable_delayedRenewalMeasure hY₀_meas hW_meas) hm_set).symm
      _ = (P.map N).real (consecutiveIntervalEvent x h) := by rw [hmap_eq]
      _ = P.real {ω | N ω ∈ consecutiveIntervalEvent x h} :=
          map_measureReal_apply hCox.measurable_left hm_set
  rw [hfun_eq] at hlim_ren
  exact tendsto_nhds_unique hlim_ren hlim_cox

end StationaryRenewalProductDensity

end Papers.arxiv_2409_18362

end

end
