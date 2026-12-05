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

public import PaperLib.Probability.RandomMeasure.CoxProcess
public import Papers.arxiv_2409_18362.ProductDensityCox
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.LevyKhintchine.Representation
public import TauCeti.Probability.Renewal.ArrivalMeasure
public import TauCeti.Probability.Renewal.Count

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Analysis.CompletelyMonotone.FiniteDifference.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.RandomMeasure.Determination

/-!
# Analytic Continuation & Lévy–Khintchine Representation for DSPP-Renewal Necessity

This module establishes the two analytic pillars required for the necessity direction (`→`) of
Headline Theorem 3.1 without assuming any alternating or two-state structure on
the general DSPP intensity `Λ`:

1. **Directing-measure identifiability (`isCoxProcess_map_right_eq_of_map_left_eq`)**: if two
   directed Cox processes `(N₁, Λ₁)` and `(N₂, Λ₂)` on `ℝ≥0` have almost surely locally finite
   directing measures (`∀ T, Λ_r ω (Iic T) < ∞`) and identical point-process laws
   `P₁.map N₁ = P₂.map N₂`, then their directing measures have identical laws
   `P₁.map Λ₁ = P₂.map Λ₂`.
2. **Analytic Laplace identity & Bernstein–Lévy–Khintchine exponent
   (`exists_levyKhintchine_of_cox_eq_renewal`)**: if a renewal process `renewalArrivalMeasure W`
   (`W_m ~ i.i.d. F`, `F {0} = 0`) has the same point-process law as a general bounded-intensity
   Cox process `IsCoxProcess P N` (`0 ≤ Λ ≤ L`, `L > 0`), then `ψ(θ) := (1 - φ(θ)) / φ(θ)`
   (`φ = laplaceTransform F`) is a Bernstein function with positive linear drift `1 / lam > 0`
   (`lam > 0`), zero killing term, and Bernstein–Lévy measure `ν`, and the analytic identity
   `∫ t, (∫ ω, exp(-z * cumIntensity Λ t ω) ∂P) ∂nnrealExpMeasure θ = ψ θ / (ψ θ + z)` holds for
   all `θ > 0` and all `z > -θ / L`.

## Main declarations

* `Papers.arxiv_2409_18362.cumIntensity`
* `Papers.arxiv_2409_18362.isCoxProcess_map_right_eq_of_map_left_eq`
* `Papers.arxiv_2409_18362.tendsto_bernsteinLevyJumpExponent_div_atTop`
* `Papers.arxiv_2409_18362.exists_levyKhintchine_of_cox_eq_renewal`

## Source correspondence

* Section 3 & Theorem 3.1 (`\label{mainthm}`, necessity direction) of
  `main.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Real TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_18362

/-! ### Part 1: Directing-measure identifiability from Cox point-process law -/

section DirectingIdentifiability

private lemma expNeg_ofReal_eq {r : ℝ} (hr : 0 ≤ r) :
    (ENNReal.expNeg (ENNReal.ofReal r) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-r)) := by
  have h1 : ENNReal.ofReal r = (Real.toNNReal r : ℝ≥0∞) := rfl
  rw [h1, ENNReal.expNeg_coe, Real.coe_toNNReal r hr]
  rfl

private lemma lintegral_expNeg_sum_indicator_eq_ofReal
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {Λ : Ω → Measure X}
    (hΛ : Measurable Λ) (hfin : ∀ᵐ ω ∂P, Λ ω Set.univ < ∞)
    {k : ℕ} {A : Fin k → Set X} (hA : ∀ i, MeasurableSet (A i))
    {u : Fin k → ℝ} (hu_nn : ∀ i, 0 ≤ u i) :
    (∫⁻ ω, (ENNReal.expNeg
        (∫⁻ x, (∑ i, (A i).indicator (fun _ ↦ ENNReal.ofReal (u i)) x) ∂Λ ω) : ℝ≥0∞) ∂P) =
      ENNReal.ofReal (∫ ω, Real.exp (-∑ i, u i * (Λ ω (A i)).toReal) ∂P) := by
  have hX_meas : ∀ i, Measurable fun ω ↦ (Λ ω (A i)).toReal := fun i ↦
    ENNReal.measurable_toReal.comp ((Measure.measurable_coe (hA i)).comp hΛ)
  have hint : Integrable (fun ω ↦ Real.exp (-∑ i, u i * (Λ ω (A i)).toReal)) P := by
    refine (integrable_const (1 : ℝ)).mono'
      ((Real.continuous_exp.measurable.comp (Measurable.neg
        (Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (hX_meas i))))
          |>.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hu_nn i) ENNReal.toReal_nonneg
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  refine lintegral_congr_ae (hfin.mono fun ω hω ↦ ?_)
  dsimp only
  rw [lintegral_finsetSum _ fun i _ ↦ measurable_const.indicator (hA i)]
  have hsum_eq : (∑ i, ∫⁻ x, (A i).indicator (fun _ ↦ ENNReal.ofReal (u i)) x ∂Λ ω) =
      ENNReal.ofReal (∑ i, u i * (Λ ω (A i)).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (hu_nn i) ENNReal.toReal_nonneg]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hAi_fin : Λ ω (A i) ≠ ∞ := ((measure_mono (Set.subset_univ _)).trans_lt hω).ne
    rw [lintegral_indicator_const (hA i), ENNReal.ofReal_mul (hu_nn i),
      ENNReal.ofReal_toReal hAi_fin]
  rw [hsum_eq, expNeg_ofReal_eq
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hu_nn i) ENNReal.toReal_nonneg)]

private lemma mgf_erase_analyticOnNhd
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {X : Fin k → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_nn : ∀ i ω, 0 ≤ X i ω) {u : Fin k → ℝ} (hu_nn : ∀ i, 0 ≤ u i) (i_m : Fin k) :
    let μ : Measure Ω := P.withDensity fun ω ↦
      ENNReal.ofReal (Real.exp (-∑ i ∈ Finset.univ.erase i_m, u i * X i ω))
    AnalyticOnNhd ℝ (mgf (fun ω ↦ -X i_m ω) μ) (Set.Ioi 0) ∧
      ∀ s : ℝ, mgf (fun ω ↦ -X i_m ω) μ s =
        ∫ ω, Real.exp (-∑ i, Function.update u i_m s i * X i ω) ∂P := by
  dsimp only
  let w : Ω → ℝ := fun ω ↦ Real.exp (-∑ i ∈ Finset.univ.erase i_m, u i * X i ω)
  have hw_meas : Measurable w := Real.continuous_exp.measurable.comp
    (Measurable.neg (Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (hX_meas i)))
  have hw_le : ∀ ω, w ω ≤ 1 := fun ω ↦ Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hu_nn i) (hX_nn i ω)))
  let μ : Measure Ω := P.withDensity fun ω ↦ ENNReal.ofReal (w ω)
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ ω, ENNReal.ofReal (w ω) ∂P
        ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P := lintegral_mono fun ω ↦ ENNReal.ofReal_le_one.mpr (hw_le ω)
      _ < ∞ := by simp
  refine ⟨ProbabilityTheory.analyticOnNhd_mgf.mono ?_, fun s ↦ ?_⟩
  · refine isOpen_Ioi.subset_interior_iff.mpr fun s (hs : 0 < s) ↦ ?_
    rw [integrableExpSet, Set.mem_ofPred_eq]
    refine (integrable_const (1 : ℝ)).mono'
      ((Real.continuous_exp.measurable.comp
        (measurable_const.mul (hX_meas i_m).neg)).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos hs.le (neg_nonpos.mpr (hX_nn i_m ω))
  · rw [mgf, integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only [w]
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ← Real.exp_add]
    congr 1
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun i ↦ Function.update u i_m s i * X i ω) (Finset.mem_univ i_m)
    rw [Function.update_self] at hsplit
    have herase : (∑ i ∈ Finset.univ.erase i_m, Function.update u i_m s i * X i ω) =
        ∑ i ∈ Finset.univ.erase i_m, u i * X i ω :=
      Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [herase] at hsplit
    linarith

private lemma isCoxProcess_map_right_eq_of_map_left_eq_univ
    {Ω₁ Ω₂ X : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace X]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {N₁ Λ₁ : Ω₁ → Measure X} {N₂ Λ₂ : Ω₂ → Measure X}
    (h₁ : IsCoxProcess P₁ N₁ Λ₁) (h₂ : IsCoxProcess P₂ N₂ Λ₂)
    (hfin₁ : ∀ᵐ ω ∂P₁, Λ₁ ω Set.univ < ∞)
    (hfin₂ : ∀ᵐ ω ∂P₂, Λ₂ ω Set.univ < ∞)
    (hmap : P₁.map N₁ = P₂.map N₂) :
    P₁.map Λ₁ = P₂.map Λ₂ := by
  let _ := h₁.isProbabilityMeasure
  let _ := h₂.isProbabilityMeasure
  refine Measure.map_eq_of_laplaceFunctional_sum_indicator_eq
    h₁.measurable_right.aemeasurable h₂.measurable_right.aemeasurable
    fun k A hA hd c ↦ ?_
  let X₁ : Fin k → Ω₁ → ℝ := fun i ω ↦ (Λ₁ ω (A i)).toReal
  let X₂ : Fin k → Ω₂ → ℝ := fun i ω ↦ (Λ₂ ω (A i)).toReal
  have hX₁_meas : ∀ i, Measurable (X₁ i) := fun i ↦
    ENNReal.measurable_toReal.comp ((Measure.measurable_coe (hA i)).comp h₁.measurable_right)
  have hX₂_meas : ∀ i, Measurable (X₂ i) := fun i ↦
    ENNReal.measurable_toReal.comp ((Measure.measurable_coe (hA i)).comp h₂.measurable_right)
  have hX₁_nn : ∀ i ω, 0 ≤ X₁ i ω := fun _ _ ↦ ENNReal.toReal_nonneg
  have hX₂_nn : ∀ i ω, 0 ≤ X₂ i ω := fun _ _ ↦ ENNReal.toReal_nonneg
  let F₁ : (Fin k → ℝ) → ℝ := fun u ↦ ∫ ω, Real.exp (-∑ i, u i * X₁ i ω) ∂P₁
  let F₂ : (Fin k → ℝ) → ℝ := fun u ↦ ∫ ω, Real.exp (-∑ i, u i * X₂ i ω) ∂P₂
  have hF_Ico : ∀ u : Fin k → ℝ, (∀ i, 0 ≤ u i) → (∀ i, u i < 1) → F₁ u = F₂ u := by
    intro u hu_nn hu_lt
    let v : Fin k → ℝ≥0∞ := fun i ↦ ENNReal.ofReal (-Real.log (1 - u i))
    let f : X → ℝ≥0∞ := fun x ↦ ∑ i, (A i).indicator (fun _ ↦ v i) x
    have hf_meas : Measurable f :=
      Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator (hA i)
    have hpt_f : ∀ x : X,
        1 - (ENNReal.expNeg (f x) : ℝ≥0∞) =
          ∑ i, (A i).indicator (fun _ ↦ ENNReal.ofReal (u i)) x := by
      intro x
      by_cases hex : ∃ i : Fin k, x ∈ A i
      · obtain ⟨i₀, hi₀⟩ := hex
        have hnot : ∀ j : Fin k, j ≠ i₀ → x ∉ A j := fun j hj hxj ↦
          Set.disjoint_left.mp (hd hj) hxj hi₀
        have hfx : f x = v i₀ := by
          dsimp only [f]
          rw [Finset.sum_eq_single i₀]
          · exact Set.indicator_of_mem hi₀ _
          · intro j _ hj; exact Set.indicator_of_notMem (hnot j hj) _
          · intro hc; exact False.elim (hc (Finset.mem_univ i₀))
        have hrhs : (∑ i, (A i).indicator (fun _ ↦ ENNReal.ofReal (u i)) x) =
            ENNReal.ofReal (u i₀) := by
          rw [Finset.sum_eq_single i₀]
          · exact Set.indicator_of_mem hi₀ _
          · intro j _ hj; exact Set.indicator_of_notMem (hnot j hj) _
          · intro hc; exact False.elim (hc (Finset.mem_univ i₀))
        rw [hfx, hrhs]
        have hlog_nn : 0 ≤ -Real.log (1 - u i₀) :=
          neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr (hu_lt i₀).le) (by linarith [hu_nn i₀]))
        have h1u_pos : 0 < 1 - u i₀ := sub_pos.mpr (hu_lt i₀)
        rw [expNeg_ofReal_eq hlog_nn, neg_neg, Real.exp_log h1u_pos,
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 h1u_pos.le]
        ring_nf
      · push Not at hex
        have hfx : f x = 0 := Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hex i) _
        have hrhs : (∑ i, (A i).indicator (fun _ ↦ ENNReal.ofReal (u i)) x) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hex i) _
        rw [hfx, hrhs, ENNReal.expNeg_zero, ENNReal.coe_one, tsub_self]
    have hlap_eq := (Measure.map_eq_iff_laplaceFunctional_eq
      h₁.measurable_left.aemeasurable h₂.measurable_left.aemeasurable).mp hmap f hf_meas
    rw [h₁.laplaceFunctional_eq hf_meas, h₂.laplaceFunctional_eq hf_meas] at hlap_eq
    simp_rw [hpt_f] at hlap_eq
    rw [lintegral_expNeg_sum_indicator_eq_ofReal h₁.measurable_right hfin₁ hA hu_nn,
      lintegral_expNeg_sum_indicator_eq_ofReal h₂.measurable_right hfin₂ hA hu_nn] at hlap_eq
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      (integral_nonneg fun _ ↦ (Real.exp_pos _).le)).mp hlap_eq
  have hF_step : ∀ m ≤ k, ∀ u : Fin k → ℝ,
      (∀ i, 0 ≤ u i) → (∀ i : Fin k, m ≤ i.1 → u i < 1) → F₁ u = F₂ u := by
    intro m
    induction m with
    | zero =>
      intro _ u hu_nn hu_lt
      exact hF_Ico u hu_nn fun i ↦ hu_lt i (Nat.zero_le _)
    | succ m ih =>
      intro hmk u hu_nn hu_lt
      let i_m : Fin k := ⟨m, hmk⟩
      by_cases hu_zero : u i_m ≤ 0
      · refine ih (Nat.le_of_succ_le hmk) u hu_nn fun i hi ↦ ?_
        by_cases heq : i.1 = m
        · have hi_eq : i = i_m := Fin.ext heq
          rw [hi_eq]; linarith
        · exact hu_lt i (by omega)
      · have hu_pos : 0 < u i_m := not_le.mp hu_zero
        obtain ⟨hana₁, hmgf₁_eq⟩ := mgf_erase_analyticOnNhd (P := P₁) hX₁_meas hX₁_nn hu_nn i_m
        obtain ⟨hana₂, hmgf₂_eq⟩ := mgf_erase_analyticOnNhd (P := P₂) hX₂_meas hX₂_nn hu_nn i_m
        have hev : mgf (fun ω ↦ -X₁ i_m ω)
              (P₁.withDensity fun ω ↦
                ENNReal.ofReal (Real.exp (-∑ i ∈ Finset.univ.erase i_m, u i * X₁ i ω))) =ᶠ[
            𝓝 (1 / 2 : ℝ)]
            mgf (fun ω ↦ -X₂ i_m ω)
              (P₂.withDensity fun ω ↦
                ENNReal.ofReal (Real.exp (-∑ i ∈ Finset.univ.erase i_m, u i * X₂ i ω))) := by
          filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)] with s hs
          rw [hmgf₁_eq s, hmgf₂_eq s]
          refine ih (Nat.le_of_succ_le hmk) (Function.update u i_m s)
            (fun i ↦ by
              by_cases hi : i = i_m
              · subst hi; rw [Function.update_self]; exact hs.1.le
              · rw [Function.update_of_ne hi]; exact hu_nn i)
            (fun i hi ↦ by
              by_cases heq : i = i_m
              · subst heq; rw [Function.update_self]; exact hs.2
              · rw [Function.update_of_ne heq]
                have hne_val : i.1 ≠ m := fun hv ↦ heq (Fin.ext hv)
                exact hu_lt i (by omega))
        have heq_on := hana₁.eqOn_of_preconnected_of_eventuallyEq hana₂ isPreconnected_Ioi
          (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioi 0) hev (Set.mem_Ioi.mpr hu_pos)
        rw [hmgf₁_eq (u i_m), hmgf₂_eq (u i_m), Function.update_eq_self] at heq_on
        exact heq_on
  have hF_nat : F₁ (fun i ↦ (c i : ℝ)) = F₂ (fun i ↦ (c i : ℝ)) :=
    hF_step k le_rfl (fun i ↦ (c i : ℝ)) (fun i ↦ Nat.cast_nonneg (c i))
      fun i hi ↦ False.elim (by have := i.2; omega)
  have hnat_ind : (fun x : X ↦ ∑ i, (A i).indicator (fun _ ↦ (c i : ℝ≥0∞)) x) =
      fun x ↦ ∑ i, (A i).indicator (fun _ ↦ ENNReal.ofReal (c i : ℝ)) x := by
    ext x; simp [ENNReal.ofReal_natCast]
  rw [Measure.laplaceFunctional_def, Measure.laplaceFunctional_def, hnat_ind,
    lintegral_expNeg_sum_indicator_eq_ofReal h₁.measurable_right hfin₁ hA
      (fun i ↦ Nat.cast_nonneg (c i)),
    lintegral_expNeg_sum_indicator_eq_ofReal h₂.measurable_right hfin₂ hA
      (fun i ↦ Nat.cast_nonneg (c i))]
  exact congrArg ENNReal.ofReal hF_nat

/-- **Directing-measure identifiability for Cox processes on `ℝ≥0`.** If two directed Cox processes
`(N₁, Λ₁)` and `(N₂, Λ₂)` on `ℝ≥0` have almost surely locally finite directing measures on bounded
intervals `[0, T]` and equal point-process distributions `P₁.map N₁ = P₂.map N₂`, then their
directing random measures have equal distributions `P₁.map Λ₁ = P₂.map Λ₂`. -/
theorem isCoxProcess_map_right_eq_of_map_left_eq
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {N₁ Λ₁ : Ω₁ → Measure ℝ≥0} {N₂ Λ₂ : Ω₂ → Measure ℝ≥0}
    (h₁ : IsCoxProcess P₁ N₁ Λ₁) (h₂ : IsCoxProcess P₂ N₂ Λ₂)
    (hfin₁ : ∀ᵐ ω ∂P₁, ∀ T : ℝ≥0, Λ₁ ω (Set.Iic T) < ∞)
    (hfin₂ : ∀ᵐ ω ∂P₂, ∀ T : ℝ≥0, Λ₂ ω (Set.Iic T) < ∞)
    (hmap : P₁.map N₁ = P₂.map N₂) :
    P₁.map Λ₁ = P₂.map Λ₂ := by
  let _ := h₁.isProbabilityMeasure
  let _ := h₂.isProbabilityMeasure
  have hres_eq : ∀ m : ℕ,
      P₁.map (fun ω ↦ (Λ₁ ω).restrict (Set.Iic (m : ℝ≥0))) =
        P₂.map (fun ω ↦ (Λ₂ ω).restrict (Set.Iic (m : ℝ≥0))) := by
    intro m
    have hm_res := Measure.measurable_restrict_const (X := ℝ≥0) (measurableSet_Iic (a := (m : ℝ≥0)))
    have hmap_m : P₁.map (fun ω ↦ (N₁ ω).restrict (Set.Iic (m : ℝ≥0))) =
        P₂.map (fun ω ↦ (N₂ ω).restrict (Set.Iic (m : ℝ≥0))) := by
      have hc1 : (fun ω ↦ (N₁ ω).restrict (Set.Iic (m : ℝ≥0))) =
          (fun μ : Measure ℝ≥0 ↦ μ.restrict (Set.Iic (m : ℝ≥0))) ∘ N₁ := rfl
      have hc2 : (fun ω ↦ (N₂ ω).restrict (Set.Iic (m : ℝ≥0))) =
          (fun μ : Measure ℝ≥0 ↦ μ.restrict (Set.Iic (m : ℝ≥0))) ∘ N₂ := rfl
      rw [hc1, hc2, ← Measure.map_map hm_res h₁.measurable_left,
        ← Measure.map_map hm_res h₂.measurable_left, hmap]
    exact isCoxProcess_map_right_eq_of_map_left_eq_univ
      (h₁.restrict measurableSet_Iic) (h₂.restrict measurableSet_Iic)
      (hfin₁.mono fun ω hω ↦ by rw [Measure.restrict_apply_univ]; exact hω m)
      (hfin₂.mono fun ω hω ↦ by rw [Measure.restrict_apply_univ]; exact hω m)
      hmap_m
  refine Measure.map_eq_of_laplaceFunctional_eq
    h₁.measurable_right.aemeasurable h₂.measurable_right.aemeasurable fun f hf ↦ ?_
  let f_seq : ℕ → ℝ≥0 → ℝ≥0∞ := fun m ↦ (Set.Iic (m : ℝ≥0)).indicator f
  have hf_seq_meas : ∀ m, Measurable (f_seq m) := fun m ↦ hf.indicator measurableSet_Iic
  have hf_seq_mono : Monotone f_seq := fun m₁ m₂ hm x ↦
    Set.indicator_le_indicator_of_subset
      (Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hm)) (fun _ ↦ zero_le) x
  have hf_sup : (fun x ↦ ⨆ m, f_seq m x) = f := by
    ext x
    refine le_antisymm (iSup_le fun m ↦ Set.indicator_le_self _ _ x) ?_
    calc f x = f_seq ⌈x⌉₊ x := (Set.indicator_of_mem (Nat.le_ceil x) f).symm
      _ ≤ ⨆ m, f_seq m x := le_iSup (fun m ↦ f_seq m x) ⌈x⌉₊
  have hlim₁ := Measure.tendsto_laplaceFunctional_iSup (P := P₁)
    h₁.measurable_right hf_seq_meas hf_seq_mono
  have hlim₂ := Measure.tendsto_laplaceFunctional_iSup (P := P₂)
    h₂.measurable_right hf_seq_meas hf_seq_mono
  rw [hf_sup] at hlim₁ hlim₂
  have hterm_eq : (fun m ↦ P₁.laplaceFunctional Λ₁ (f_seq m)) =
      fun m ↦ P₂.laplaceFunctional Λ₂ (f_seq m) := by
    ext m
    dsimp only [f_seq]
    rw [← Measure.laplaceFunctional_restrict P₁ Λ₁ measurableSet_Iic f,
      ← Measure.laplaceFunctional_restrict P₂ Λ₂ measurableSet_Iic f]
    exact (Measure.map_eq_iff_laplaceFunctional_eq
      (h₁.restrict measurableSet_Iic).measurable_right.aemeasurable
      (h₂.restrict measurableSet_Iic).measurable_right.aemeasurable).mp (hres_eq m) f hf
  rw [hterm_eq] at hlim₁
  exact tendsto_nhds_unique hlim₁ hlim₂

end DirectingIdentifiability

/-! ### Part 2: Cumulative intensity & Bernstein–Lévy–Khintchine representation -/

section LevyKhintchineNecessity

/-- Cumulative intensity `A(t, ω) = ∫_{(0, t]} Λ(s, ω) ds` of an intensity process `Λ` over
`[0, t]`. -/
def cumIntensity {Ω : Type*} (Λ : ℝ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), Λ s ω

lemma cumIntensity_def {Ω : Type*} (Λ : ℝ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    cumIntensity Λ t ω = ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), Λ s ω := by
  rw [cumIntensity]

@[simp]
lemma cumIntensity_zero {Ω : Type*} (Λ : ℝ → Ω → ℝ) (ω : Ω) : cumIntensity Λ 0 ω = 0 := by
  simp [cumIntensity_def]

lemma withDensity_nnvolume_Iic_eq_cumIntensity {Ω : Type*} [MeasurableSpace Ω]
    {Λ : ℝ → Ω → ℝ} (hΛ_meas : Measurable (Function.uncurry Λ))
    {M : ℝ} (hM : 0 ≤ M) (hΛ_nonneg : ∀ s ω, 0 ≤ Λ s ω) (hΛ_le : ∀ s ω, Λ s ω ≤ M)
    (t : ℝ≥0) (ω : Ω) :
    (TauCeti.nnvolume.withDensity fun u : ℝ≥0 ↦ ENNReal.ofReal (Λ (u : ℝ) ω)) (Set.Iic t) =
      ENNReal.ofReal (cumIntensity Λ t ω) := by
  let μ := TauCeti.nnvolume.withDensity fun u : ℝ≥0 ↦ ENNReal.ofReal (Λ (u : ℝ) ω)
  have h0 : μ {0} = 0 := by
    rw [withDensity_apply _ (measurableSet_singleton 0)]
    have hnn0 : TauCeti.nnvolume {0} = 0 := by
      have hsub : ({0} : Set ℝ≥0) ⊆ Set.Iic 0 := fun u hu ↦ by simp [Set.mem_singleton_iff.mp hu]
      exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans (by simp))
    rw [Measure.restrict_eq_zero.mpr hnn0, lintegral_zero_measure]
  have hsplit : Set.Iic t = {0} ∪ Set.Ioc 0 t := by
    ext u
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
    constructor
    · intro hu
      rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ u) with rfl | hpos
      · exact Or.inl rfl
      · exact Or.inr ⟨hpos, hu⟩
    · rintro (rfl | ⟨_, hu⟩)
      · exact zero_le
      · exact hu
  have hdisj : Disjoint ({0} : Set ℝ≥0) (Set.Ioc 0 t) :=
    Set.disjoint_singleton_left.mpr fun hc ↦ lt_irrefl 0 hc.1
  have hm_slice : Measurable fun s ↦ Λ s ω :=
    hΛ_meas.comp (measurable_id.prodMk measurable_const)
  have hioc : μ (Set.Ioc 0 t) = ENNReal.ofReal (cumIntensity Λ t ω) := by
    rw [cumIntensity_def]
    have h := withDensity_nnvolume_Ioc_eq hm_slice hM (fun s ↦ hΛ_nonneg s ω)
      (fun s ↦ hΛ_le s ω) 0 t
    simpa only [NNReal.coe_zero] using h
  dsimp only [μ] at h0 hioc
  rw [hsplit, measure_union hdisj measurableSet_Ioc, h0, zero_add, hioc]

lemma cumIntensity_sub_eq {Ω : Type*} [MeasurableSpace Ω]
    {Λ : ℝ → Ω → ℝ} (hΛ_meas : Measurable (Function.uncurry Λ))
    {M : ℝ} (_ : 0 ≤ M) (hΛ_nonneg : ∀ s ω, 0 ≤ Λ s ω) (hΛ_le : ∀ s ω, Λ s ω ≤ M)
    {t₁ t₂ : ℝ≥0} (ht : t₁ ≤ t₂) (ω : Ω) :
    cumIntensity Λ t₂ ω - cumIntensity Λ t₁ ω =
      ∫ s in Set.Ioc (t₁ : ℝ) (t₂ : ℝ), Λ s ω := by
  have hm_slice : Measurable fun s ↦ Λ s ω :=
    hΛ_meas.comp (measurable_id.prodMk measurable_const)
  have hint_on : ∀ a b : ℝ, IntegrableOn (fun s ↦ Λ s ω) (Set.Ioc a b) volume := fun a b ↦ by
    refine (integrableOn_const (C := M) (by simp)).mono' hm_slice.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ ?_
    rw [Real.norm_of_nonneg (hΛ_nonneg s ω)]
    exact hΛ_le s ω
  have hunion : Set.Ioc (0 : ℝ) (t₂ : ℝ) =
      Set.Ioc (0 : ℝ) (t₁ : ℝ) ∪ Set.Ioc (t₁ : ℝ) (t₂ : ℝ) :=
    (Set.Ioc_union_Ioc_eq_Ioc t₁.coe_nonneg (NNReal.coe_le_coe.mpr ht)).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) (t₁ : ℝ)) (Set.Ioc (t₁ : ℝ) (t₂ : ℝ)) :=
    Set.Ioc_disjoint_Ioc_of_le le_rfl
  rw [cumIntensity_def, cumIntensity_def, hunion,
    setIntegral_union hdisj measurableSet_Ioc (hint_on 0 t₁) (hint_on t₁ t₂)]
  ring

lemma cumIntensity_bounds {Ω : Type*} [MeasurableSpace Ω]
    {Λ : ℝ → Ω → ℝ} (hΛ_meas : Measurable (Function.uncurry Λ))
    {M : ℝ} (_ : 0 ≤ M) (hΛ_nonneg : ∀ s ω, 0 ≤ Λ s ω) (hΛ_le : ∀ s ω, Λ s ω ≤ M)
    (t : ℝ≥0) (ω : Ω) :
    0 ≤ cumIntensity Λ t ω ∧ cumIntensity Λ t ω ≤ M * (t : ℝ) := by
  have hm_slice : Measurable fun s ↦ Λ s ω :=
    hΛ_meas.comp (measurable_id.prodMk measurable_const)
  have hint : IntegrableOn (fun s ↦ Λ s ω) (Set.Ioc (0 : ℝ) (t : ℝ)) volume := by
    refine (integrableOn_const (C := M) (by simp)).mono' hm_slice.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ ?_
    rw [Real.norm_of_nonneg (hΛ_nonneg s ω)]
    exact hΛ_le s ω
  refine ⟨setIntegral_nonneg measurableSet_Ioc fun s _ ↦ hΛ_nonneg s ω, ?_⟩
  calc cumIntensity Λ t ω ≤ ∫ _ in Set.Ioc (0 : ℝ) (t : ℝ), M :=
        setIntegral_mono_on hint (integrableOn_const (by simp)) measurableSet_Ioc
          fun s _ ↦ hΛ_le s ω
    _ = M * (t : ℝ) := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal t.coe_nonneg, smul_eq_mul, mul_comm]

lemma monotone_cumIntensity {Ω : Type*} [MeasurableSpace Ω]
    {Λ : ℝ → Ω → ℝ} (hΛ_meas : Measurable (Function.uncurry Λ))
    {M : ℝ} (hM : 0 ≤ M) (hΛ_nonneg : ∀ s ω, 0 ≤ Λ s ω) (hΛ_le : ∀ s ω, Λ s ω ≤ M) (ω : Ω) :
    Monotone (fun t ↦ cumIntensity Λ t ω) := by
  intro t₁ t₂ ht
  have hsub := cumIntensity_sub_eq hΛ_meas hM hΛ_nonneg hΛ_le ht ω
  have hnn : 0 ≤ ∫ s in Set.Ioc (t₁ : ℝ) (t₂ : ℝ), Λ s ω :=
    setIntegral_nonneg measurableSet_Ioc fun s _ ↦ hΛ_nonneg s ω
  linarith

lemma continuous_cumIntensity {Ω : Type*} [MeasurableSpace Ω]
    {Λ : ℝ → Ω → ℝ} (hΛ_meas : Measurable (Function.uncurry Λ))
    {M : ℝ} (hM : 0 ≤ M) (hΛ_nonneg : ∀ s ω, 0 ≤ Λ s ω) (hΛ_le : ∀ s ω, Λ s ω ≤ M) (ω : Ω) :
    Continuous (fun t ↦ cumIntensity Λ t ω) := by
  rw [Metric.continuous_iff]
  intro t₀ ε hε
  refine ⟨ε / (M + 1), div_pos hε (by positivity), fun t ht ↦ ?_⟩
  have hm_slice : Measurable fun s ↦ Λ s ω :=
    hΛ_meas.comp (measurable_id.prodMk measurable_const)
  have hdiff_le : ∀ {a b : ℝ≥0}, a ≤ b →
      |cumIntensity Λ b ω - cumIntensity Λ a ω| ≤ M * ((b : ℝ) - (a : ℝ)) := by
    intro a b hab
    have hnn : 0 ≤ cumIntensity Λ b ω - cumIntensity Λ a ω :=
      sub_nonneg.mpr (monotone_cumIntensity hΛ_meas hM hΛ_nonneg hΛ_le ω hab)
    rw [abs_of_nonneg hnn, cumIntensity_sub_eq hΛ_meas hM hΛ_nonneg hΛ_le hab ω]
    have hint : IntegrableOn (fun s ↦ Λ s ω) (Set.Ioc (a : ℝ) (b : ℝ)) volume := by
      refine (integrableOn_const (C := M) (by simp)).mono' hm_slice.aestronglyMeasurable ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ ?_
      rw [Real.norm_of_nonneg (hΛ_nonneg s ω)]
      exact hΛ_le s ω
    calc ∫ s in Set.Ioc (a : ℝ) (b : ℝ), Λ s ω
        ≤ ∫ _ in Set.Ioc (a : ℝ) (b : ℝ), M :=
          setIntegral_mono_on hint (integrableOn_const (by simp)) measurableSet_Ioc
            fun s _ ↦ hΛ_le s ω
      _ = M * ((b : ℝ) - (a : ℝ)) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)),
            smul_eq_mul, mul_comm]
  rw [Real.dist_eq]
  have hdist_r : |(t : ℝ) - (t₀ : ℝ)| < ε / (M + 1) := ht
  have habs_le : |cumIntensity Λ t ω - cumIntensity Λ t₀ ω| ≤ M * |(t : ℝ) - (t₀ : ℝ)| := by
    rcases le_total t₀ t with hle | hge
    · rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))]
      exact hdiff_le hle
    · rw [abs_sub_comm, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hge)), neg_sub]
      exact hdiff_le hge
  have hne : M + 1 ≠ 0 := by positivity
  calc |cumIntensity Λ t ω - cumIntensity Λ t₀ ω|
      ≤ M * |(t : ℝ) - (t₀ : ℝ)| := habs_le
    _ ≤ (M + 1) * |(t : ℝ) - (t₀ : ℝ)| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hdist_r (by positivity)
    _ = ε := by field_simp

lemma measurable_cumIntensity_uncurry {Ω : Type*} [MeasurableSpace Ω]
    {Λ : ℝ → Ω → ℝ} (hΛ_meas : Measurable (Function.uncurry Λ)) :
    Measurable (fun p : Ω × ℝ≥0 ↦ cumIntensity Λ p.2 p.1) := by
  have hg : Measurable fun q : ℝ × (Ω × ℝ≥0) ↦
      if 0 < q.1 ∧ q.1 ≤ (q.2.2 : ℝ) then Λ q.1 q.2.1 else 0 := by
    refine Measurable.ite ?_
      (hΛ_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
      measurable_const
    exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst (measurable_coe_nnreal_real.comp
        (measurable_snd.comp measurable_snd)))
  have heq : (fun p : Ω × ℝ≥0 ↦ cumIntensity Λ p.2 p.1) =
      fun p : Ω × ℝ≥0 ↦
        ∫ s : ℝ, (if 0 < s ∧ s ≤ (p.2 : ℝ) then Λ s p.1 else 0) ∂volume := by
    ext p
    rw [cumIntensity_def, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    by_cases hs : s ∈ Set.Ioc (0 : ℝ) (p.2 : ℝ)
    · dsimp only; rw [Set.indicator_of_mem hs]; rw [Set.mem_Ioc] at hs; rw [ite_eq_left hs]
    · dsimp only; rw [Set.indicator_of_notMem hs]; rw [Set.mem_Ioc] at hs; rw [ite_eq_right hs]
  rw [heq]
  exact hg.stronglyMeasurable.integral_prod_left.measurable

lemma map_coe_nnrealExpMeasure (r : ℝ) :
    (TauCeti.Probability.nnrealExpMeasure r).map NNReal.toReal = expMeasure r := by
  rw [TauCeti.Probability.nnrealExpMeasure_def,
    Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
  have hae : (NNReal.toReal ∘ Real.toNNReal) =ᵐ[expMeasure r] id := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with y hy
    exact Real.coe_toNNReal y hy.le
  rw [Measure.map_congr hae, Measure.map_id]

lemma measureReal_Ici_nnrealExpMeasure {r : ℝ} (hr : 0 < r) (S : ℝ≥0) :
    (TauCeti.Probability.nnrealExpMeasure r).real (Set.Ici S) = Real.exp (-(r * (S : ℝ))) := by
  let _ := isProbabilityMeasure_expMeasure hr
  let _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hr
  have hpre : NNReal.toReal ⁻¹' Set.Ici (S : ℝ) = Set.Ici S := by ext u; simp
  calc (TauCeti.Probability.nnrealExpMeasure r).real (Set.Ici S)
      = (TauCeti.Probability.nnrealExpMeasure r).real (NNReal.toReal ⁻¹' Set.Ici (S : ℝ)) := by
          rw [hpre]
    _ = ((TauCeti.Probability.nnrealExpMeasure r).map NNReal.toReal).real (Set.Ici (S : ℝ)) :=
        (map_measureReal_apply measurable_coe_nnreal_real measurableSet_Ici).symm
    _ = (expMeasure r).real (Set.Ici (S : ℝ)) := by rw [map_coe_nnrealExpMeasure r]
    _ = (expMeasure r).real (Set.Ioi (S : ℝ)) :=
        congrArg ENNReal.toReal (measure_congr Ioi_ae_eq_Ici.symm)
    _ = Real.exp (-(r * (S : ℝ))) := by
        rw [TauCeti.Probability.measureReal_Ioi_expMeasure hr (S : ℝ), ite_eq_left S.coe_nonneg]

lemma measureReal_Iic_nnrealExpMeasure {r : ℝ} (hr : 0 < r) (x : ℝ) (hx : 0 ≤ x) :
    (TauCeti.Probability.nnrealExpMeasure r).real {e : ℝ≥0 | (e : ℝ) ≤ x} =
      1 - Real.exp (-(r * x)) := by
  let _ := isProbabilityMeasure_expMeasure hr
  let _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hr
  have hpre : {e : ℝ≥0 | (e : ℝ) ≤ x} = NNReal.toReal ⁻¹' Set.Iic x := rfl
  rw [hpre, ← map_measureReal_apply measurable_coe_nnreal_real measurableSet_Iic,
    map_coe_nnrealExpMeasure r, ← cdf_eq_real, cdf_expMeasure_eq hr x, ite_eq_left hx]

private lemma squeeze_zero_of_abs_le {f g : ℝ → ℝ} (hg : Tendsto g atTop (𝓝 0))
    (hbd : ∀ᶠ θ in atTop, |f θ| ≤ g θ) : Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds] at hg ⊢
  intro ε hε
  filter_upwards [hg ε hε, hbd] with θ hθ hle
  rw [Real.dist_eq, sub_zero] at hθ ⊢
  exact lt_of_le_of_lt hle (lt_of_le_of_lt (le_abs_self _) hθ)

/-- For any Bernstein–Lévy measure `ν`, `bernsteinLevyJumpExponent ν θ / θ → 0` as `θ → +∞`. -/
theorem tendsto_bernsteinLevyJumpExponent_div_atTop {ν : Measure ℝ≥0}
    (hν : TauCeti.IsBernsteinLevyMeasure ν) :
    Tendsto (fun θ : ℝ ↦ TauCeti.bernsteinLevyJumpExponent ν θ / θ) atTop (𝓝 0) := by
  have heq : ∀ᶠ θ : ℝ in atTop,
      TauCeti.bernsteinLevyJumpExponent ν θ / θ =
        ∫ x : ℝ≥0, (1 - Real.exp (-(θ * (x : ℝ)))) / θ ∂ν := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with θ _
    rw [TauCeti.bernsteinLevyJumpExponent_apply, integral_div]
  rw [tendsto_congr' heq]
  have hzero_int : (0 : ℝ) = ∫ _ : ℝ≥0, (0 : ℝ) ∂ν := by simp
  rw [hzero_int]
  refine tendsto_integral_filter_of_dominated_convergence (fun x : ℝ≥0 ↦ min 1 (x : ℝ))
    ?_ ?_ hν.integrable_min_one ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with θ hθ
    exact ((TauCeti.integrable_one_sub_exp_neg_mul_of_integrable_min_one hν.integrable_min_one
      (zero_le_one.trans hθ)).div_const θ).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with θ hθ
    refine ae_of_all _ fun x ↦ ?_
    have hθ_pos : 0 < θ := zero_lt_one.trans_le hθ
    have hnum_nn : 0 ≤ 1 - Real.exp (-(θ * (x : ℝ))) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg hθ_pos.le x.coe_nonneg)))
    rw [Real.norm_of_nonneg (div_nonneg hnum_nn hθ_pos.le)]
    by_cases hx : (x : ℝ) ≤ 1
    · rw [min_eq_right hx, div_le_iff₀ hθ_pos]
      have hlin : 1 - Real.exp (-(θ * (x : ℝ))) ≤ θ * (x : ℝ) := by
        linarith [Real.one_sub_le_exp_neg (θ * (x : ℝ))]
      linarith
    · rw [min_eq_left (not_le.mp hx).le, div_le_iff₀ hθ_pos]
      have h1 : 1 - Real.exp (-(θ * (x : ℝ))) ≤ 1 := by
        linarith [Real.exp_pos (-(θ * (x : ℝ)))]
      linarith
  · have hno0 : ∀ᵐ x ∂ν, x ≠ 0 := ae_iff.mpr (by
      simpa only [Classical.not_not, Set.ofPred_eq_eq_singleton] using hν.measure_singleton_zero)
    filter_upwards [hno0] with x _
    have hbd : ∀ᶠ θ : ℝ in atTop, |(1 - Real.exp (-(θ * (x : ℝ)))) / θ| ≤ 1 / θ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with θ hθ
      have hnn : 0 ≤ 1 - Real.exp (-(θ * (x : ℝ))) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hθ.le x.coe_nonneg)))
      have hle1 : 1 - Real.exp (-(θ * (x : ℝ))) ≤ 1 := by
        linarith [Real.exp_pos (-(θ * (x : ℝ)))]
      rw [abs_of_nonneg (div_nonneg hnn hθ.le)]
      exact div_le_div_of_nonneg_right hle1 hθ.le
    exact squeeze_zero_of_abs_le (tendsto_const_nhds.div_atTop tendsto_id) hbd

/-- **Analytic Laplace & Lévy–Khintchine theorem for a renewal process represented as a DSPP.**
Whenever `P.map N = P₁.map (renewalArrivalMeasure W)` for i.i.d. increments `W_m ~ F` (`F {0} = 0`)
and a directed Cox process `IsCoxProcess P N` with bounded nonnegative intensity `0 ≤ Λ ≤ L`
(`0 < L`), there exist `lam > 0` and a Bernstein–Lévy measure `ν` on `ℝ≥0` such that:
1. For all `θ > 0`, `0 < laplaceTransform F θ` and `laplaceTransform F θ < 1`;
2. Setting `ψ θ := (1 - laplaceTransform F θ) / laplaceTransform F θ`, for all `θ ≥ 0`,
   `ψ θ = (1 / lam) * θ + bernsteinLevyJumpExponent ν θ`;
3. For all `θ > 0` and all `z > -θ / L`, `(ω, t) ↦ exp(-z * cumIntensity Λ t ω)` is integrable
   under `P.prod (nnrealExpMeasure θ)` and
   `∫ t, (∫ ω, Real.exp (-z * cumIntensity Λ t ω) ∂P) ∂nnrealExpMeasure θ = ψ θ / (ψ θ + z)`. -/
theorem exists_levyKhintchine_of_cox_eq_renewal
    {Ω Ω₁ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁]
    {P : Measure Ω} {P₁ : Measure Ω₁}
    {N : Ω → Measure ℝ≥0} {Λ : ℝ → Ω → ℝ}
    (hΛ_meas : Measurable (Function.uncurry Λ))
    {L : ℝ} (hL : 0 < L) (hΛ_nonneg : ∀ s ω, 0 ≤ Λ s ω) (hΛ_le : ∀ s ω, Λ s ω ≤ L)
    (hCox : IsCoxProcess P N
      (fun ω ↦ TauCeti.nnvolume.withDensity fun t : ℝ≥0 ↦ ENNReal.ofReal (Λ (t : ℝ) ω)))
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hF0 : F {0} = 0)
    {W : ℕ → Ω₁ → ℝ≥0} (hW_meas : ∀ m, Measurable (W m)) (hW_indep : iIndepFun W P₁)
    (hW_law : ∀ m, HasLaw (W m) F P₁)
    (hmap : P.map N = P₁.map (TauCeti.Probability.renewalArrivalMeasure W)) :
    ∃ (lam : ℝ) (ν : Measure ℝ≥0),
      0 < lam ∧ TauCeti.IsBernsteinLevyMeasure ν ∧
      (∀ θ : ℝ, 0 < θ → 0 < TauCeti.laplaceTransform F θ ∧ TauCeti.laplaceTransform F θ < 1) ∧
      (∀ θ : ℝ, 0 ≤ θ →
        (1 - TauCeti.laplaceTransform F θ) / TauCeti.laplaceTransform F θ =
          (1 / lam) * θ + TauCeti.bernsteinLevyJumpExponent ν θ) ∧
      (∀ θ : ℝ, 0 < θ → ∀ z : ℝ, -θ / L < z →
        Integrable (fun p : Ω × ℝ≥0 ↦ Real.exp (-z * cumIntensity Λ p.2 p.1))
          (P.prod (TauCeti.Probability.nnrealExpMeasure θ)) ∧
        ∫ t : ℝ≥0, (∫ ω, Real.exp (-z * cumIntensity Λ t ω) ∂P)
            ∂TauCeti.Probability.nnrealExpMeasure θ =
          ((1 - TauCeti.laplaceTransform F θ) / TauCeti.laplaceTransform F θ) /
            (((1 - TauCeti.laplaceTransform F θ) / TauCeti.laplaceTransform F θ) + z)) := by
  let _ := hCox.isProbabilityMeasure
  let _ := hW_indep.isProbabilityMeasure
  let φ : ℝ → ℝ := TauCeti.laplaceTransform F
  let ψ : ℝ → ℝ := fun θ ↦ (1 - φ θ) / φ θ
  have hW_id : ∀ m, IdentDistrib (W m) (W 0) P₁ P₁ := fun m ↦ (hW_law m).identDistrib (hW_law 0)
  have hW0_lt1 : P₁ {ω | W 0 ω = 0} < 1 := by
    have hpre : {ω | W 0 ω = 0} = (W 0) ⁻¹' {0} := rfl
    rw [hpre, ← Measure.map_apply (hW_meas 0) (measurableSet_singleton 0), (hW_law 0).map_eq, hF0]
    exact zero_lt_one
  have hφ_pos_nn : ∀ θ : ℝ, 0 ≤ θ → 0 < φ θ := by
    intro θ hθ
    dsimp only [φ]
    rw [TauCeti.laplaceTransform_apply]
    have hint : Integrable (fun x : ℝ≥0 ↦ Real.exp (-(θ * (x : ℝ)))) F := by
      refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg hθ x.coe_nonneg)
    exact integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hint
      |>.mpr (by
        have hsupp : Function.support (fun x : ℝ≥0 ↦ Real.exp (-(θ * (x : ℝ)))) = Set.univ :=
          Set.eq_univ_of_forall fun x ↦ (Real.exp_pos _).ne'
        rw [hsupp, measure_univ]
        exact zero_lt_one)
  have hφ_lt1 : ∀ θ : ℝ, 0 < θ → φ θ < 1 := by
    intro θ hθ
    dsimp only [φ]
    rw [TauCeti.laplaceTransform_apply]
    have hint : Integrable (fun x : ℝ≥0 ↦ Real.exp (-(θ * (x : ℝ)))) F := by
      refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg hθ.le x.coe_nonneg)
    have hsub_pos : 0 < ∫ x : ℝ≥0, (1 - Real.exp (-(θ * (x : ℝ)))) ∂F := by
      rw [integral_pos_iff_support_of_nonneg_ae
        (ae_of_all _ fun x ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (mul_nonneg hθ.le x.coe_nonneg))))
        ((integrable_const 1).sub hint)]
      have hpos_c : 0 < F ({0}ᶜ) := by
        rw [measure_compl (measurableSet_singleton 0) (measure_ne_top F _), measure_univ, hF0,
          tsub_zero]
        exact zero_lt_one
      refine lt_of_lt_of_le hpos_c (measure_mono fun x hx ↦ ?_)
      have hx_pos : (0 : ℝ) < (x : ℝ) :=
        NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hx))
      exact sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr
        (neg_lt_zero.mpr (mul_pos hθ hx_pos))).ne'
    rw [integral_sub (integrable_const 1) hint, integral_const, probReal_univ, one_smul] at hsub_pos
    linarith
  have hψ_pos : ∀ θ : ℝ, 0 < θ → 0 < ψ θ := fun θ hθ ↦
    div_pos (sub_pos.mpr (hφ_lt1 θ hθ)) (hφ_pos_nn θ hθ.le)
  have hA_meas_t : ∀ t : ℝ≥0, Measurable (fun ω ↦ cumIntensity Λ t ω) := fun t ↦
    (measurable_cumIntensity_uncurry hΛ_meas).comp (measurable_id.prodMk measurable_const)
  have hpt_z : ∀ (t : ℝ≥0) (z : ℝ), 0 < z → z < 1 →
      ∫ ω, Real.exp (-z * cumIntensity Λ t ω) ∂P =
        ∫ ω, (1 - z) ^ (TauCeti.Probability.renewalCountNat W t ω) ∂P₁ := by
    intro t z hz0 hz1
    let c_z : ℝ≥0∞ := ENNReal.ofReal (-Real.log (1 - z))
    let f_t : ℝ≥0 → ℝ≥0∞ := (Set.Iic t).indicator (fun _ ↦ c_z)
    have hf_t : Measurable f_t := measurable_const.indicator measurableSet_Iic
    have hlog_nn : 0 ≤ -Real.log (1 - z) :=
      neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
    have hexp_cz : (ENNReal.expNeg c_z : ℝ≥0∞) = ENNReal.ofReal (1 - z) := by
      dsimp only [c_z]
      rw [expNeg_ofReal_eq hlog_nn, neg_neg, Real.exp_log (by linarith)]
    have h1_sub_cz : 1 - (ENNReal.expNeg c_z : ℝ≥0∞) = ENNReal.ofReal z := by
      rw [hexp_cz, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by linarith)]
      ring_nf
    have hlap := (Measure.map_eq_iff_laplaceFunctional_eq
      hCox.measurable_left.aemeasurable
      (TauCeti.Probability.measurable_renewalArrivalMeasure hW_meas).aemeasurable).mp
      hmap f_t hf_t
    have hlhs : P.laplaceFunctional N f_t =
        ENNReal.ofReal (∫ ω, Real.exp (-z * cumIntensity Λ t ω) ∂P) := by
      rw [hCox.laplaceFunctional_eq hf_t]
      have hint : Integrable (fun ω ↦ Real.exp (-z * cumIntensity Λ t ω)) P := by
        refine (integrable_const (1 : ℝ)).mono'
          ((Real.continuous_exp.measurable.comp
            (measurable_const.mul (hA_meas_t t))).aestronglyMeasurable)
          (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz0.le)
          (cumIntensity_bounds hΛ_meas hL.le hΛ_nonneg hΛ_le t ω).1
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      refine lintegral_congr fun ω ↦ ?_
      have hpt_ind : (fun x : ℝ≥0 ↦ 1 - (ENNReal.expNeg (f_t x) : ℝ≥0∞)) =
          (Set.Iic t).indicator (fun _ ↦ ENNReal.ofReal z) := by
        ext x
        by_cases hx : x ≤ t
        · simp [f_t, hx, h1_sub_cz]
        · simp [f_t, hx]
      rw [hpt_ind, lintegral_indicator_const measurableSet_Iic,
        withDensity_nnvolume_Iic_eq_cumIntensity hΛ_meas hL.le hΛ_nonneg hΛ_le t ω,
        ← ENNReal.ofReal_mul hz0.le,
        expNeg_ofReal_eq (mul_nonneg hz0.le
          (cumIntensity_bounds hΛ_meas hL.le hΛ_nonneg hΛ_le t ω).1),
        neg_mul]
    have hrhs : P₁.laplaceFunctional (TauCeti.Probability.renewalArrivalMeasure W) f_t =
        ENNReal.ofReal (∫ ω, (1 - z) ^ (TauCeti.Probability.renewalCountNat W t ω) ∂P₁) := by
      rw [Measure.laplaceFunctional_indicator_const _ _ measurableSet_Iic c_z]
      have hpow_nn : ∀ ω, 0 ≤ (1 - z) ^ (TauCeti.Probability.renewalCountNat W t ω) :=
        fun _ ↦ pow_nonneg (by linarith) _
      have hint : Integrable
          (fun ω ↦ (1 - z) ^ (TauCeti.Probability.renewalCountNat W t ω)) P₁ := by
        refine (integrable_const (1 : ℝ)).mono'
          ((measurable_const.pow
            (TauCeti.Probability.measurable_renewalCountNat hW_meas t)).aestronglyMeasurable)
          (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (hpow_nn ω)]
        exact pow_le_one₀ (by linarith) (by linarith)
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hpow_nn)]
      refine lintegral_congr_ae
        ((TauCeti.Probability.ae_tendsto_arrival_atTop hW_indep hW_id hW0_lt1).mono fun ω hω ↦ ?_)
      dsimp only
      rw [TauCeti.Probability.renewalArrivalMeasure_Iic,
        ← TauCeti.Probability.natCast_renewalCountNat hω t,
        ENNReal.expNeg_mul_natCast, ENNReal.coe_pow, hexp_cz,
        ENNReal.ofReal_pow (by linarith)]
    rw [hlhs, hrhs] at hlap
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      (integral_nonneg fun _ ↦ pow_nonneg (by linarith) _)).mp hlap
  have harr_lap : ∀ (θ : ℝ), 0 < θ → ∀ m : ℕ,
      ∫ ω, Real.exp (-(θ * (TauCeti.Probability.arrival W m ω : ℝ))) ∂P₁ = (φ θ) ^ m := by
    intro θ hθ m
    have hcont : Continuous fun x : ℝ≥0 ↦ Real.exp (-(θ * (x : ℝ))) := by fun_prop
    induction m with
    | zero => simp [TauCeti.Probability.arrival_zero]
    | succ m ih =>
      have hind_mw : IndepFun (TauCeti.Probability.arrival W m) (W m) P₁ := by
        have hfin := hW_indep.indepFun_finset (Finset.range m) ({m} : Finset ℕ)
          (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self) hW_meas
        let m_idx : ({m} : Finset ℕ) := ⟨m, Finset.mem_singleton_self m⟩
        have hc := hfin.comp
          (φ := fun g : Finset.range m → ℝ≥0 ↦ ∑ i, g i)
          (ψ := fun g : ({m} : Finset ℕ) → ℝ≥0 ↦ g m_idx)
          (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
          (measurable_pi_apply (X := fun _ : ({m} : Finset ℕ) ↦ ℝ≥0) m_idx)
        exact hc.congr (ae_of_all _ fun ω ↦ by
          dsimp only [Function.comp_apply]
          rw [TauCeti.Probability.arrival_def]
          exact Finset.sum_coe_sort (Finset.range m) (fun i ↦ W i ω))
          (ae_of_all _ fun _ ↦ rfl)
      have hpt : ∀ ω : Ω₁,
          Real.exp (-(θ * (TauCeti.Probability.arrival W (m + 1) ω : ℝ))) =
            Real.exp (-(θ * (TauCeti.Probability.arrival W m ω : ℝ))) *
              Real.exp (-(θ * (W m ω : ℝ))) := fun ω ↦ by
        rw [TauCeti.Probability.arrival_succ, NNReal.coe_add, mul_add, neg_add, Real.exp_add]
      simp_rw [hpt]
      have hind_exp := hind_mw.comp hcont.measurable hcont.measurable
      have hmul := hind_exp.integral_fun_mul_eq_mul_integral
        (hcont.comp_aestronglyMeasurable
          (TauCeti.Probability.measurable_arrival hW_meas m).aestronglyMeasurable)
        (hcont.comp_aestronglyMeasurable (hW_meas m).aestronglyMeasurable)
      dsimp only [Function.comp_apply] at hmul
      have hwm : ∫ ω, Real.exp (-(θ * (W m ω : ℝ))) ∂P₁ = φ θ := by
        dsimp only [φ]
        rw [TauCeti.laplaceTransform_apply, ← (hW_law m).map_eq,
          integral_map (hW_law m).aemeasurable hcont.aestronglyMeasurable]
      rw [hmul, ih, hwm, pow_succ]
  have hlap_Ioo : ∀ (θ : ℝ), 0 < θ → ∀ (z : ℝ), 0 < z → z < 1 →
      ∫ t : ℝ≥0, (∫ ω, Real.exp (-z * cumIntensity Λ t ω) ∂P)
          ∂TauCeti.Probability.nnrealExpMeasure θ =
        ψ θ / (ψ θ + z) := by
    intro θ hθ z hz0 hz1
    let _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hθ
    simp_rw [hpt_z _ z hz0 hz1]
    have htelesc : ∀ m : ℕ, 1 - (1 - z) ^ m = z * ∑ k ∈ Finset.range m, (1 - z) ^ k := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, mul_add, ← ih]; ring
    have hjoint_meas : Measurable
        (fun p : Ω₁ × ℝ≥0 ↦ (1 - z) ^ (TauCeti.Probability.renewalCountNat W p.2 p.1)) := by
      classical
      have hcnt : Measurable fun p : Ω₁ × ℝ≥0 ↦
          TauCeti.Probability.renewalCountNat W p.2 p.1 := by
        have heq_cnt : (fun p : Ω₁ × ℝ≥0 ↦
            TauCeti.Probability.renewalCountNat W p.2 p.1) =
            fun p : Ω₁ × ℝ≥0 ↦
              if Tendsto (fun n ↦ TauCeti.Probability.arrival W n p.1) atTop atTop then
                ⌊(∑' n : ℕ,
                  if TauCeti.Probability.arrival W (n + 1) p.1 ≤ p.2 then (1 : ℝ≥0∞)
                  else 0).toReal⌋₊
              else 0 := by
          ext p
          simp only [TauCeti.Probability.renewalCountNat_def, TauCeti.Probability.renewalCount_def]
        rw [heq_cnt]
        have hm_tend : MeasurableSet
            {p : Ω₁ × ℝ≥0 |
              Tendsto (fun n ↦ TauCeti.Probability.arrival W n p.1) atTop atTop} := by
          have hpre_t : {p : Ω₁ × ℝ≥0 |
              Tendsto (fun n ↦ TauCeti.Probability.arrival W n p.1) atTop atTop} =
              Prod.fst ⁻¹'
                {ω : Ω₁ |
                  IsLocallyFiniteMeasure (TauCeti.Probability.renewalArrivalMeasure W ω)} := by
            ext p
            simp [TauCeti.Probability.isLocallyFiniteMeasure_renewalArrivalMeasure_iff]
          have hm_lf : MeasurableSet
              {ω : Ω₁ |
                IsLocallyFiniteMeasure (TauCeti.Probability.renewalArrivalMeasure W ω)} := by
            have heq_lf : {ω : Ω₁ |
                IsLocallyFiniteMeasure (TauCeti.Probability.renewalArrivalMeasure W ω)} =
                ⋂ k : ℕ, {ω : Ω₁ |
                  TauCeti.Probability.renewalArrivalMeasure W ω (Set.Iic (k : ℝ≥0)) < ∞} := by
              ext ω
              simp only [TauCeti.Probability.isLocallyFiniteMeasure_renewalArrivalMeasure_iff,
                TauCeti.Probability.tendsto_arrival_atTop_iff, Set.mem_iInter, Set.mem_ofPred_eq,
                TauCeti.Probability.renewalArrivalMeasure_Iic]
              exact ⟨fun h k ↦ h k, fun h t ↦
                (TauCeti.Probability.monotone_renewalCount ω (Nat.le_ceil t)).trans_lt (h ⌈t⌉₊)⟩
            rw [heq_lf]
            refine MeasurableSet.iInter fun k ↦ ?_
            exact (measurableSet_lt (Measure.measurable_coe measurableSet_Iic) measurable_const)
              |>.preimage (TauCeti.Probability.measurable_renewalArrivalMeasure hW_meas)
          rw [hpre_t]
          exact hm_lf.preimage measurable_fst
        refine Measurable.ite hm_tend ?_ measurable_const
        refine Nat.measurable_floor.comp (ENNReal.measurable_toReal.comp ?_)
        refine Measurable.tsum fun n ↦ Measurable.ite ?_ measurable_const measurable_const
        exact measurableSet_le
          ((TauCeti.Probability.measurable_arrival hW_meas (n + 1)).comp measurable_fst)
          measurable_snd
      exact measurable_const.pow hcnt
    have hjoint_int : Integrable
        (fun p : Ω₁ × ℝ≥0 ↦ (1 - z) ^ (TauCeti.Probability.renewalCountNat W p.2 p.1))
        (P₁.prod (TauCeti.Probability.nnrealExpMeasure θ)) := by
      refine (integrable_const (1 : ℝ)).mono' hjoint_meas.aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_of_nonneg (pow_nonneg (by linarith) _)]
      exact pow_le_one₀ (by linarith) (by linarith)
    rw [← integral_prod_symm _ hjoint_int]
    have hinner_ω : ∀ᵐ ω ∂P₁,
        (∫ t : ℝ≥0, (1 - z) ^ (TauCeti.Probability.renewalCountNat W t ω)
          ∂TauCeti.Probability.nnrealExpMeasure θ) =
        1 - z * ∑' k : ℕ,
          (1 - z) ^ k * Real.exp (-(θ * (TauCeti.Probability.arrival W (k + 1) ω : ℝ))) := by
      filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop hW_indep hW_id hW0_lt1]
        with ω hω
      have hpt_sum : ∀ t : ℝ≥0,
          1 - (1 - z) ^ (TauCeti.Probability.renewalCountNat W t ω) =
            z * ∑' k : ℕ,
              (Set.Ici (TauCeti.Probability.arrival W (k + 1) ω)).indicator
                (fun _ ↦ (1 - z) ^ k) t := by
        intro t
        rw [htelesc]
        congr 1
        have hfin_eq : (∑' k : ℕ,
            (Set.Ici (TauCeti.Probability.arrival W (k + 1) ω)).indicator
              (fun _ ↦ (1 - z) ^ k) t) =
            ∑ k ∈ Finset.range (TauCeti.Probability.renewalCountNat W t ω), (1 - z) ^ k := by
          rw [tsum_eq_sum (s := Finset.range (TauCeti.Probability.renewalCountNat W t ω))]
          · refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hle : TauCeti.Probability.arrival W (k + 1) ω ≤ t :=
              (TauCeti.Probability.le_renewalCountNat_iff hω).mp
                (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
            exact Set.indicator_of_mem hle _
          · intro k hk
            have hnle : ¬ TauCeti.Probability.arrival W (k + 1) ω ≤ t := fun hle ↦
              hk (Finset.mem_range.mpr (Nat.lt_of_succ_le
                ((TauCeti.Probability.le_renewalCountNat_iff hω).mpr hle)))
            exact Set.indicator_of_notMem hnle _
        exact hfin_eq.symm
      have hint_pow : Integrable
          (fun t : ℝ≥0 ↦ (1 - z) ^ (TauCeti.Probability.renewalCountNat W t ω))
          (TauCeti.Probability.nnrealExpMeasure θ) := by
        refine (integrable_const (1 : ℝ)).mono'
          ((hjoint_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
          (ae_of_all _ fun t ↦ ?_)
        rw [Real.norm_of_nonneg (pow_nonneg (by linarith) _)]
        exact pow_le_one₀ (by linarith) (by linarith)
      have h1_sub : 1 - ∫ t : ℝ≥0, (1 - z) ^ (TauCeti.Probability.renewalCountNat W t ω)
          ∂TauCeti.Probability.nnrealExpMeasure θ =
          ∫ t : ℝ≥0, (1 - (1 - z) ^ (TauCeti.Probability.renewalCountNat W t ω))
            ∂TauCeti.Probability.nnrealExpMeasure θ := by
        rw [integral_sub (integrable_const 1) hint_pow, integral_const, probReal_univ, one_smul]
      have hsum_int : ∫ t : ℝ≥0,
          (1 - (1 - z) ^ (TauCeti.Probability.renewalCountNat W t ω))
            ∂TauCeti.Probability.nnrealExpMeasure θ =
          z * ∑' k : ℕ,
            (1 - z) ^ k * Real.exp (-(θ * (TauCeti.Probability.arrival W (k + 1) ω : ℝ))) := by
        simp_rw [hpt_sum]
        rw [integral_const_mul]
        congr 1
        let Fk : ℕ → ℝ≥0 → ℝ := fun k ↦
          (Set.Ici (TauCeti.Probability.arrival W (k + 1) ω)).indicator fun _ ↦ (1 - z) ^ k
        have hFk_int : ∀ k, Integrable (Fk k) (TauCeti.Probability.nnrealExpMeasure θ) :=
          fun k ↦ (integrable_const ((1 - z) ^ k)).indicator measurableSet_Ici
        have hFk_sum : Summable fun k ↦
            ∫ t : ℝ≥0, ‖Fk k t‖ ∂TauCeti.Probability.nnrealExpMeasure θ := by
          refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
            (fun k ↦ ?_) (summable_geometric_of_lt_one (r := 1 - z) (by linarith) (by linarith))
          calc ∫ t : ℝ≥0, ‖Fk k t‖ ∂TauCeti.Probability.nnrealExpMeasure θ
              ≤ ∫ _ : ℝ≥0, (1 - z) ^ k ∂TauCeti.Probability.nnrealExpMeasure θ := by
                refine integral_mono (hFk_int k).norm (integrable_const _) fun t ↦ ?_
                by_cases ht : TauCeti.Probability.arrival W (k + 1) ω ≤ t
                · simp only [Fk, Set.mem_Ici, ht, Set.indicator_of_mem]
                  rw [Real.norm_of_nonneg (pow_nonneg (by linarith) _)]
                · simp only [Fk, Set.mem_Ici, ht, not_false_eq_true, Set.indicator_of_notMem,
                    norm_zero]
                  exact pow_nonneg (by linarith) _
            _ = (1 - z) ^ k := by rw [integral_const, probReal_univ, one_smul]
        rw [← integral_tsum_of_summable_integral_norm hFk_int hFk_sum]
        refine tsum_congr fun k ↦ ?_
        dsimp only [Fk]
        rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul,
          measureReal_Ici_nnrealExpMeasure hθ, mul_comm]
      linarith
    rw [integral_prod _ hjoint_int, integral_congr_ae hinner_ω]
    let Gk : ℕ → Ω₁ → ℝ := fun k ω ↦
      (1 - z) ^ k * Real.exp (-(θ * (TauCeti.Probability.arrival W (k + 1) ω : ℝ)))
    have hGk_int : ∀ k, Integrable (Gk k) P₁ := fun k ↦ by
      refine (integrable_const ((1 - z) ^ k)).mono'
        (measurable_const.mul (Real.continuous_exp.measurable.comp
          (Measurable.neg (measurable_const.mul (measurable_coe_nnreal_real.comp
            (TauCeti.Probability.measurable_arrival hW_meas (k + 1))))))).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      have hnn : 0 ≤ Gk k ω := mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le
      rw [Real.norm_of_nonneg hnn]
      exact mul_le_of_le_one_right (pow_nonneg (by linarith) _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hθ.le (NNReal.coe_nonneg _))))
    have hGk_sum : Summable fun k ↦ ∫ ω, ‖Gk k ω‖ ∂P₁ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun k ↦ ?_) (summable_geometric_of_lt_one (r := 1 - z) (by linarith) (by linarith))
      calc ∫ ω, ‖Gk k ω‖ ∂P₁ ≤ ∫ _ : Ω₁, (1 - z) ^ k ∂P₁ := by
            refine integral_mono (hGk_int k).norm (integrable_const _) fun ω ↦ ?_
            have hnn : 0 ≤ Gk k ω := mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le
            rw [Real.norm_of_nonneg hnn]
            exact mul_le_of_le_one_right (pow_nonneg (by linarith) _)
              (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hθ.le (NNReal.coe_nonneg _))))
        _ = (1 - z) ^ k := by rw [integral_const, probReal_univ, one_smul]
    have htsum_int : Integrable (fun ω ↦ ∑' k, Gk k ω) P₁ := by
      have hae_sum : ∀ ω, Summable fun k ↦ ‖Gk k ω‖ := fun ω ↦ by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
          (summable_geometric_of_lt_one (r := 1 - z) (by linarith) (by linarith))
        have hnn : 0 ≤ Gk k ω := mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le
        rw [Real.norm_of_nonneg hnn]
        exact mul_le_of_le_one_right (pow_nonneg (by linarith) _)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hθ.le (NNReal.coe_nonneg _))))
      refine (integrable_const ((∑' k : ℕ, (1 - z) ^ k : ℝ))).mono'
        (Measurable.aestronglyMeasurable (by
          refine Measurable.tsum fun k ↦ measurable_const.mul (Real.continuous_exp.measurable.comp
            (Measurable.neg (measurable_const.mul (measurable_coe_nnreal_real.comp
              (TauCeti.Probability.measurable_arrival hW_meas (k + 1)))))) ))
        (ae_of_all _ fun ω ↦ ?_)
      have hnn_sum : 0 ≤ ∑' k, Gk k ω :=
        tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le
      rw [Real.norm_of_nonneg hnn_sum]
      exact Summable.tsum_le_tsum (fun k ↦ mul_le_of_le_one_right (pow_nonneg (by linarith) _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hθ.le (NNReal.coe_nonneg _)))))
        (Summable.of_norm (hae_sum ω))
        (summable_geometric_of_lt_one (by linarith) (by linarith))
    rw [integral_sub (integrable_const 1) (htsum_int.const_mul z), integral_const, probReal_univ,
      one_smul, integral_const_mul, ← integral_tsum_of_summable_integral_norm hGk_int hGk_sum]
    have hgeom_eq : (∑' k : ℕ, ∫ ω, Gk k ω ∂P₁) = φ θ / (1 - (1 - z) * φ θ) := by
      have hterm : ∀ k : ℕ, ∫ ω, Gk k ω ∂P₁ = φ θ * ((1 - z) * φ θ) ^ k := fun k ↦ by
        dsimp only [Gk]
        rw [integral_const_mul, harr_lap θ hθ (k + 1), pow_succ, mul_pow]
        ring
      simp_rw [hterm]
      have hr_nn : 0 ≤ (1 - z) * φ θ := mul_nonneg (by linarith) (hφ_pos_nn θ hθ.le).le
      have hr_lt1 : (1 - z) * φ θ < 1 := by nlinarith [hφ_pos_nn θ hθ.le, hφ_lt1 θ hθ]
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt1, ← div_eq_mul_inv]
    rw [hgeom_eq]
    dsimp only [ψ]
    have hφ_ne : φ θ ≠ 0 := (hφ_pos_nn θ hθ.le).ne'
    have hden1 : 1 - (1 - z) * φ θ ≠ 0 := by
      have hr_lt1 : (1 - z) * φ θ < 1 := by nlinarith [hφ_pos_nn θ hθ.le, hφ_lt1 θ hθ]
      linarith
    have hden2 : (1 - φ θ) / φ θ + z ≠ 0 := by
      have hpos := hψ_pos θ hθ
      dsimp only [ψ] at hpos
      linarith
    have h1 : 1 - z * (φ θ / (1 - (1 - z) * φ θ)) = (1 - φ θ) / (1 - (1 - z) * φ θ) := by
      rw [eq_div_iff hden1, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hden1]
      ring
    have h2 : (1 - φ θ) / φ θ / ((1 - φ θ) / φ θ + z) = (1 - φ θ) / (1 - (1 - z) * φ θ) := by
      rw [div_eq_iff hden2]
      calc (1 - φ θ) / φ θ
          = (1 - φ θ) / (1 - (1 - z) * φ θ) * ((1 - (1 - z) * φ θ) / φ θ) := by
              rw [div_mul_div_cancel₀ hden1]
        _ = (1 - φ θ) / (1 - (1 - z) * φ θ) * ((1 - φ θ) / φ θ + z) := by
              congr 1; rw [div_eq_iff hφ_ne, add_mul, div_mul_cancel₀ _ hφ_ne]; ring
    rw [h1, h2]
  have hψ_ge : ∀ θ : ℝ, 0 < θ → θ / L ≤ ψ θ := by
    intro θ hθ
    let _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hθ
    let _ := isProbabilityMeasure_expMeasure hθ
    have hhalf := hlap_Ioo θ hθ (1 / 2) (by norm_num) (by norm_num)
    have hpt_lb : ∀ t : ℝ≥0,
        Real.exp (-((1 / 2) * L) * (t : ℝ)) ≤
          ∫ ω, Real.exp (-(1 / 2 : ℝ) * cumIntensity Λ t ω) ∂P := by
      intro t
      have hint : Integrable (fun ω ↦ Real.exp (-(1 / 2 : ℝ) * cumIntensity Λ t ω)) P := by
        refine (integrable_const (1 : ℝ)).mono'
          ((Real.continuous_exp.measurable.comp
            (measurable_const.mul (hA_meas_t t))).aestronglyMeasurable)
          (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
          (cumIntensity_bounds hΛ_meas hL.le hΛ_nonneg hΛ_le t ω).1
      calc Real.exp (-((1 / 2) * L) * (t : ℝ))
          = ∫ _ : Ω, Real.exp (-((1 / 2) * L) * (t : ℝ)) ∂P := by
              rw [integral_const, probReal_univ, one_smul]
        _ ≤ ∫ ω, Real.exp (-(1 / 2 : ℝ) * cumIntensity Λ t ω) ∂P := by
              refine integral_mono (integrable_const _) hint fun ω ↦ Real.exp_le_exp.mpr ?_
              have hub := (cumIntensity_bounds hΛ_meas hL.le hΛ_nonneg hΛ_le t ω).2
              linarith
    have hint_lhs : Integrable (fun t : ℝ≥0 ↦ Real.exp (-((1 / 2) * L) * (t : ℝ)))
        (TauCeti.Probability.nnrealExpMeasure θ) := by
      refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun t ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) t.coe_nonneg
    have hint_rhs : Integrable
        (fun t : ℝ≥0 ↦ ∫ ω, Real.exp (-(1 / 2 : ℝ) * cumIntensity Λ t ω) ∂P)
        (TauCeti.Probability.nnrealExpMeasure θ) := by
      have hprod_int : Integrable
          (fun p : Ω × ℝ≥0 ↦ Real.exp (-(1 / 2 : ℝ) * cumIntensity Λ p.2 p.1))
          (P.prod (TauCeti.Probability.nnrealExpMeasure θ)) := by
        refine (integrable_const (1 : ℝ)).mono'
          ((Real.continuous_exp.measurable.comp (measurable_const.mul
            (measurable_cumIntensity_uncurry hΛ_meas))).aestronglyMeasurable)
          (ae_of_all _ fun p ↦ ?_)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
          (cumIntensity_bounds hΛ_meas hL.le hΛ_nonneg hΛ_le p.2 p.1).1
      exact hprod_int.integral_prod_right
    have hle_int := integral_mono hint_lhs hint_rhs hpt_lb
    rw [hhalf] at hle_int
    have hlhs_eval : ∫ t : ℝ≥0, Real.exp (-((1 / 2) * L) * (t : ℝ))
        ∂TauCeti.Probability.nnrealExpMeasure θ = θ / (θ + (1 / 2) * L) := by
      have hc : Continuous fun x : ℝ ↦ Real.exp (-((1 / 2) * L) * x) := by fun_prop
      rw [← integral_map measurable_coe_nnreal_real.aemeasurable hc.aestronglyMeasurable,
        map_coe_nnrealExpMeasure θ]
      have hmgf := TauCeti.Probability.mgf_id_expMeasure hθ (t := -((1 / 2) * L)) (by linarith)
      rw [mgf] at hmgf
      simpa [sub_neg_eq_add] using hmgf
    rw [hlhs_eval] at hle_int
    have hd1 : 0 < θ + (1 / 2) * L := by positivity
    have hd2 : 0 < ψ θ + 1 / 2 := by linarith [hψ_pos θ hθ]
    rw [div_le_div_iff₀ hd1 hd2] at hle_int
    rw [div_le_iff₀ hL]
    nlinarith
  have hana_all : ∀ θ : ℝ, 0 < θ → ∀ z : ℝ, -θ / L < z →
      Integrable (fun p : Ω × ℝ≥0 ↦ Real.exp (-z * cumIntensity Λ p.2 p.1))
        (P.prod (TauCeti.Probability.nnrealExpMeasure θ)) ∧
      ∫ t : ℝ≥0, (∫ ω, Real.exp (-z * cumIntensity Λ t ω) ∂P)
          ∂TauCeti.Probability.nnrealExpMeasure θ =
        ψ θ / (ψ θ + z) := by
    intro θ hθ
    let _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hθ
    let _ := isProbabilityMeasure_expMeasure hθ
    let Q := P.prod (TauCeti.Probability.nnrealExpMeasure θ)
    let X : Ω × ℝ≥0 → ℝ := fun p ↦ -cumIntensity Λ p.2 p.1
    have hX_meas : Measurable X := (measurable_cumIntensity_uncurry hΛ_meas).neg
    have hint_z : ∀ z : ℝ, -θ / L < z → Integrable (fun p ↦ Real.exp (z * X p)) Q := by
      intro z hz
      by_cases hz_nn : 0 ≤ z
      · refine (integrable_const (1 : ℝ)).mono'
          ((Real.continuous_exp.measurable.comp
            (measurable_const.mul hX_meas)).aestronglyMeasurable)
          (ae_of_all _ fun p ↦ ?_)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact mul_nonpos_of_nonneg_of_nonpos hz_nn
          (neg_nonpos.mpr (cumIntensity_bounds hΛ_meas hL.le hΛ_nonneg hΛ_le p.2 p.1).1)
      · have hz_neg : z < 0 := not_le.mp hz_nn
        have hlt_θ : (-z) * L < θ := by
          have h1 : -z < θ / L := by rw [neg_div] at hz; linarith
          rwa [lt_div_iff₀ hL] at h1
        have hexp_t : Integrable (fun t : ℝ≥0 ↦ Real.exp (((-z) * L) * (t : ℝ)))
            (TauCeti.Probability.nnrealExpMeasure θ) := by
          have hc : Continuous fun x : ℝ ↦ Real.exp (((-z) * L) * x) := by fun_prop
          have hexp_r : Integrable (fun x : ℝ ↦ Real.exp (((-z) * L) * x))
              ((TauCeti.Probability.nnrealExpMeasure θ).map NNReal.toReal) := by
            rw [map_coe_nnrealExpMeasure θ]
            exact (TauCeti.Probability.integrable_exp_mul_expMeasure_iff hθ).mpr hlt_θ
          exact (integrable_map_measure hc.aestronglyMeasurable
            measurable_coe_nnreal_real.aemeasurable).mp hexp_r
        refine ((integrable_const (1 : ℝ)).mul_prod hexp_t).mono'
          ((Real.continuous_exp.measurable.comp
            (measurable_const.mul hX_meas)).aestronglyMeasurable)
          (ae_of_all _ fun p ↦ ?_)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
        refine Real.exp_le_exp.mpr ?_
        dsimp only [X]
        have hub := (cumIntensity_bounds hΛ_meas hL.le hΛ_nonneg hΛ_le p.2 p.1).2
        have hpos_nz : 0 < -z := neg_pos.mpr hz_neg
        calc z * -cumIntensity Λ p.2 p.1 = (-z) * cumIntensity Λ p.2 p.1 := by ring
          _ ≤ (-z) * (L * (p.2 : ℝ)) := mul_le_mul_of_nonneg_left hub hpos_nz.le
          _ = ((-z) * L) * (p.2 : ℝ) := by ring
    have hana_lhs : AnalyticOnNhd ℝ (mgf X Q) (Set.Ioi (-θ / L)) := by
      refine ProbabilityTheory.analyticOnNhd_mgf.mono ?_
      exact isOpen_Ioi.subset_interior_iff.mpr fun z hz ↦ hint_z z hz
    have hana_rhs : AnalyticOnNhd ℝ (fun z ↦ ψ θ / (ψ θ + z)) (Set.Ioi (-θ / L)) := by
      refine analyticOnNhd_const.div (analyticOnNhd_const.add analyticOnNhd_id) fun z hz ↦ ?_
      have hge := hψ_ge θ hθ
      have hz' : -θ / L < z := hz
      rw [neg_div] at hz'
      linarith
    have hev : mgf X Q =ᶠ[𝓝 (1 / 2 : ℝ)] fun z ↦ ψ θ / (ψ θ + z) := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)] with z hz
      have hint_cur := hint_z z (by
        have hneg : -θ / L < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hθ) hL
        linarith [hz.1])
      have hconv : (fun p : Ω × ℝ≥0 ↦ Real.exp (z * X p)) =
          fun p ↦ Real.exp (-z * cumIntensity Λ p.2 p.1) := by
        ext p; dsimp only [X]; ring_nf
      rw [mgf, hconv]
      rw [hconv] at hint_cur
      rw [integral_prod_symm _ hint_cur, hlap_Ioo θ hθ z hz.1 hz.2]
    have hmem_half : (1 / 2 : ℝ) ∈ Set.Ioi (-θ / L) := by
      rw [Set.mem_Ioi]
      have hneg : -θ / L < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hθ) hL
      linarith
    have heq_on := hana_lhs.eqOn_of_preconnected_of_eventuallyEq hana_rhs isPreconnected_Ioi
      hmem_half hev
    intro z hz
    have hint_cur := hint_z z hz
    have hconv : (fun p : Ω × ℝ≥0 ↦ Real.exp (z * X p)) =
        fun p ↦ Real.exp (-z * cumIntensity Λ p.2 p.1) := by
      ext p; dsimp only [X]; ring_nf
    rw [hconv] at hint_cur
    refine ⟨hint_cur, ?_⟩
    have hz_eq := heq_on (Set.mem_Ioi.mpr hz)
    rw [mgf, hconv, integral_prod_symm _ hint_cur] at hz_eq
    exact hz_eq
  have hcm_res : ∀ z : ℝ, 0 < z → TauCeti.IsCompletelyMonotoneOnIoi (fun θ ↦ z / (ψ θ + z)) := by
    intro z hz
    let _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hz
    let R_z : Measure (Ω × ℝ≥0) := P.prod (TauCeti.Probability.nnrealExpMeasure z)
    let τ : Ω × ℝ≥0 → ℝ≥0∞ :=
      fun p ↦ ⨅ (t : ℝ≥0) (_ : (p.2 : ℝ) ≤ cumIntensity Λ t p.1), (t : ℝ≥0∞)
    have hτ_le : ∀ (p : Ω × ℝ≥0) (t : ℝ≥0),
        τ p ≤ (t : ℝ≥0∞) ↔ (p.2 : ℝ) ≤ cumIntensity Λ t p.1 := by
      intro p t
      refine ⟨fun hle ↦ ?_, fun h ↦ iInf₂_le t h⟩
      by_contra hlt
      push Not at hlt
      have hcont_p := (continuous_cumIntensity hΛ_meas hL.le hΛ_nonneg hΛ_le p.1).continuousAt
        (x := t)
      rw [Metric.continuousAt_iff] at hcont_p
      obtain ⟨ε, hε, hball⟩ := hcont_p ((p.2 : ℝ) - cumIntensity Λ t p.1) (sub_pos.mpr hlt)
      let δ : ℝ≥0 := ⟨ε / 2, div_nonneg hε.le zero_le_two⟩
      have hδ_val : (δ : ℝ) = ε / 2 := rfl
      have hδ_pos : (0 : ℝ≥0) < δ := NNReal.coe_pos.mp (by rw [hδ_val]; linarith)
      have hdist : dist (t + δ) t < ε := by
        change |((t + δ : ℝ≥0) : ℝ) - (t : ℝ)| < ε
        rw [NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg δ.coe_nonneg, hδ_val]
        linarith
      have hlt_δ : cumIntensity Λ (t + δ) p.1 < (p.2 : ℝ) := by
        have hb := hball hdist
        rw [Real.dist_eq] at hb
        linarith [(abs_lt.mp hb).2]
      have hge_δ : ((t + δ : ℝ≥0) : ℝ≥0∞) ≤ τ p := by
        refine le_iInf₂ fun s hs ↦ ?_
        have hts : t + δ ≤ s := by
          by_contra hlt_s
          push Not at hlt_s
          have hmono := monotone_cumIntensity hΛ_meas hL.le hΛ_nonneg hΛ_le p.1 hlt_s.le
          linarith
        exact ENNReal.coe_le_coe.mpr hts
      have hle_t : t + δ ≤ t := ENNReal.coe_le_coe.mp (hge_δ.trans hle)
      exact lt_irrefl t (lt_of_lt_of_le (lt_add_of_pos_right t hδ_pos) hle_t)
    have hτ_meas : Measurable τ := by
      refine measurable_of_Iic fun c ↦ ?_
      rcases eq_or_ne c ∞ with rfl | hc_ne
      · have huniv : τ ⁻¹' Set.Iic ∞ = Set.univ := by ext p; simp
        rw [huniv]; exact MeasurableSet.univ
      · lift c to ℝ≥0 using hc_ne
        have hpre : τ ⁻¹' Set.Iic (c : ℝ≥0∞) =
            {p : Ω × ℝ≥0 | (p.2 : ℝ) ≤ cumIntensity Λ c p.1} := Set.ext fun p ↦ hτ_le p c
        rw [hpre]
        exact measurableSet_le (measurable_coe_nnreal_real.comp measurable_snd)
          ((hA_meas_t c).comp measurable_fst)
    let S_fin : Set (Ω × ℝ≥0) := {p | τ p < ∞}
    let μ_z : Measure ℝ≥0 := (R_z.restrict S_fin).map (ENNReal.toNNReal ∘ τ)
    have hμ_fin : IsFiniteMeasure μ_z := by
      refine ⟨?_⟩
      dsimp only [μ_z]
      rw [Measure.map_apply (ENNReal.measurable_toNNReal.comp hτ_meas) MeasurableSet.univ]
      exact measure_lt_top _ _
    have hμ_Iic : ∀ t : ℝ≥0,
        μ_z.real (Set.Iic t) = 1 - ∫ ω, Real.exp (-z * cumIntensity Λ t ω) ∂P := by
      intro t
      have hm_to : Measurable (ENNReal.toNNReal ∘ τ) :=
        ENNReal.measurable_toNNReal.comp hτ_meas
      rw [map_measureReal_apply hm_to measurableSet_Iic, measureReal_def,
        Measure.restrict_apply (measurableSet_Iic.preimage hm_to), ← measureReal_def]
      have hset_eq : ((ENNReal.toNNReal ∘ τ) ⁻¹' Set.Iic t) ∩ S_fin =
          {p : Ω × ℝ≥0 | (p.2 : ℝ) ≤ cumIntensity Λ t p.1} := by
        ext p
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, S_fin, Set.mem_ofPred_eq]
        refine ⟨fun ⟨hle_nn, hlt_top⟩ ↦ ?_, fun h ↦ ?_⟩
        · refine (hτ_le p t).mp ?_
          rw [← ENNReal.coe_toNNReal hlt_top.ne]
          exact ENNReal.coe_le_coe.mpr hle_nn
        · have hle := (hτ_le p t).mpr h
          exact ⟨by simpa using ENNReal.toNNReal_mono ENNReal.coe_ne_top hle,
            hle.trans_lt ENNReal.coe_lt_top⟩
      rw [hset_eq]
      let E_t : Set (Ω × ℝ≥0) := {p | (p.2 : ℝ) ≤ cumIntensity Λ t p.1}
      have hEt_meas : MeasurableSet E_t :=
        measurableSet_le (measurable_coe_nnreal_real.comp measurable_snd)
          ((hA_meas_t t).comp measurable_fst)
      have hind_eq : R_z.real E_t = ∫ p, E_t.indicator (fun _ ↦ (1 : ℝ)) p ∂R_z := by
        rw [integral_indicator hEt_meas, setIntegral_const, smul_eq_mul, mul_one]
      rw [hind_eq, integral_prod _ ((integrable_const (1 : ℝ)).indicator hEt_meas)]
      have hslice : ∀ ω : Ω,
          (∫ e : ℝ≥0, E_t.indicator (fun _ ↦ (1 : ℝ)) (ω, e)
            ∂TauCeti.Probability.nnrealExpMeasure z) =
            1 - Real.exp (-z * cumIntensity Λ t ω) := by
        intro ω
        have hpt : (fun e : ℝ≥0 ↦ E_t.indicator (fun _ ↦ (1 : ℝ)) (ω, e)) =
            {e : ℝ≥0 | (e : ℝ) ≤ cumIntensity Λ t ω}.indicator (fun _ ↦ (1 : ℝ)) := by
          ext e; rfl
        have hm_e : MeasurableSet {e : ℝ≥0 | (e : ℝ) ≤ cumIntensity Λ t ω} :=
          measurableSet_le measurable_coe_nnreal_real measurable_const
        rw [hpt, integral_indicator hm_e, setIntegral_const, smul_eq_mul, mul_one,
          measureReal_Iic_nnrealExpMeasure hz _
            (cumIntensity_bounds hΛ_meas hL.le hΛ_nonneg hΛ_le t ω).1,
          neg_mul]
      simp_rw [hslice]
      have hint_exp : Integrable (fun ω ↦ Real.exp (-z * cumIntensity Λ t ω)) P := by
        refine (integrable_const (1 : ℝ)).mono'
          ((Real.continuous_exp.measurable.comp
            (measurable_const.mul (hA_meas_t t))).aestronglyMeasurable)
          (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.le)
          (cumIntensity_bounds hΛ_meas hL.le hΛ_nonneg hΛ_le t ω).1
      rw [integral_sub (integrable_const 1) hint_exp, integral_const, probReal_univ, one_smul]
    refine (TauCeti.isContinuousCompletelyMonotoneOnIoi_laplaceTransform μ_z)
      |>.isCompletelyMonotoneOnIoi.congr fun θ (hθ : 0 < θ) ↦ ?_
    let _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hθ
    let K : ℝ≥0 × ℝ≥0 → ℝ := {q : ℝ≥0 × ℝ≥0 | q.1 ≤ q.2}.indicator fun _ ↦ 1
    have hK_meas : MeasurableSet {q : ℝ≥0 × ℝ≥0 | q.1 ≤ q.2} :=
      measurableSet_le measurable_fst measurable_snd
    have hK_int : Integrable K (μ_z.prod (TauCeti.Probability.nnrealExpMeasure θ)) :=
      (integrable_const (1 : ℝ)).indicator hK_meas
    have hlhs_K : ∫ u : ℝ≥0, (∫ t : ℝ≥0, K (u, t) ∂TauCeti.Probability.nnrealExpMeasure θ) ∂μ_z =
        TauCeti.laplaceTransform μ_z θ := by
      rw [TauCeti.laplaceTransform_apply]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      have hpt : (fun t : ℝ≥0 ↦ K (u, t)) = (Set.Ici u).indicator fun _ ↦ (1 : ℝ) := by
        ext t; rfl
      dsimp only
      rw [hpt, integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_Ici_nnrealExpMeasure hθ u]
    have hrhs_K : ∫ t : ℝ≥0, (∫ u : ℝ≥0, K (u, t) ∂μ_z) ∂TauCeti.Probability.nnrealExpMeasure θ =
        z / (ψ θ + z) := by
      have hinner_u : ∀ t : ℝ≥0, (∫ u : ℝ≥0, K (u, t) ∂μ_z) = μ_z.real (Set.Iic t) := fun t ↦ by
        have hpt : (fun u : ℝ≥0 ↦ K (u, t)) = (Set.Iic t).indicator fun _ ↦ (1 : ℝ) := by
          ext u; rfl
        rw [hpt, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]
      simp_rw [hinner_u, hμ_Iic]
      have hz_gt : -θ / L < z := lt_trans (div_neg_of_neg_of_pos (neg_neg_of_pos hθ) hL) hz
      obtain ⟨hint_prod, heval_prod⟩ := hana_all θ hθ z hz_gt
      rw [integral_sub (integrable_const 1) hint_prod.integral_prod_right, integral_const,
        probReal_univ, one_smul, heval_prod]
      have hden : ψ θ + z ≠ 0 := by linarith [hψ_pos θ hθ]
      field_simp
      ring
    have hfub := integral_prod K hK_int
    have hfub_symm := integral_prod_symm K hK_int
    linarith
  have hφ_ccm := TauCeti.isContinuousCompletelyMonotoneOnIoi_laplaceTransform F
  have hψ_cont : ContinuousOn ψ (Set.Ici 0) :=
    (continuousOn_const.sub hφ_ccm.continuousOn).div hφ_ccm.continuousOn
      fun θ hθ ↦ (hφ_pos_nn θ hθ).ne'
  have hψ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) ψ (Set.Ioi 0) :=
    (contDiffOn_const.sub hφ_ccm.isCompletelyMonotoneOnIoi.contDiffOn).div
      hφ_ccm.isCompletelyMonotoneOnIoi.contDiffOn fun θ hθ ↦ (hφ_pos_nn θ hθ.le).ne'
  have hψ_nn : ∀ θ : ℝ, 0 ≤ θ → 0 ≤ ψ θ := fun θ hθ ↦ by
    rcases eq_or_lt_of_le hθ with rfl | hpos
    · dsimp only [ψ, φ]
      rw [TauCeti.laplaceTransform_zero, probReal_univ, sub_self, zero_div]
    · exact (hψ_pos θ hpos).le
  have hdψ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (deriv ψ) (Set.Ioi 0) := by
    have hd := ((contDiffOn_infty_iff_derivWithin isOpen_Ioi.uniqueDiffOn).mp hψ_smooth).2
    exact hd.congr fun u hu ↦ (derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hu)).symm
  have hdψ_cm : TauCeti.IsCompletelyMonotoneOnIoi (deriv ψ) := by
    refine TauCeti.isCompletelyMonotoneOnIoi_of_forall_comp_add_const fun a ha ↦ ?_
    have hshift_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ deriv ψ (s + a)) (Set.Ici 0) :=
      hdψ_smooth.comp (contDiffOn_id.add contDiffOn_const) fun s hs ↦
        Set.mem_Ioi.mpr (by linarith [Set.mem_Ici.mp hs])
    refine ((TauCeti.isCompletelyMonotone_iff_isDifferenceCompletelyMonotone hshift_smooth).mpr
      ?_).isCompletelyMonotoneOnIoi
    let Fm : ℕ → ℝ → ℝ := fun m s ↦
      ((m : ℝ) + 1) *
        (-derivWithin (fun u : ℝ ↦ ((m : ℝ) + 1) / (ψ (u + a) + ((m : ℝ) + 1))) (Set.Ici 0) s)
    refine TauCeti.isDifferenceCompletelyMonotone_of_tendsto (L := atTop) (F := Fm)
      (Eventually.of_forall fun m ↦ ?_) (fun s hs ↦ ?_)
    · have hzm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hgm_cm := (hcm_res ((m : ℝ) + 1) hzm_pos).isCompletelyMonotone_comp_add_const ha
      have hgm_dcm := hgm_cm.isDifferenceCompletelyMonotone
      exact (hgm_dcm.neg_derivWithin (hgm_cm.contDiffOn.differentiableOn (by simp))).const_mul
        hzm_pos.le
    · have hsa_pos : 0 < s + a := by linarith
      have hψ_diff : DifferentiableAt ℝ ψ (s + a) :=
        (hψ_smooth.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds hsa_pos)
      have hFeq : ∀ m : ℕ,
          Fm m s = deriv ψ (s + a) * (((m : ℝ) + 1) / (ψ (s + a) + ((m : ℝ) + 1))) ^ 2 := by
        intro m
        let zm : ℝ := (m : ℝ) + 1
        have hzm_pos : 0 < zm := by positivity
        have hden_ne : ψ (s + a) + zm ≠ 0 := by linarith [hψ_pos (s + a) hsa_pos]
        have hder_at : HasDerivAt (fun u : ℝ ↦ zm / (ψ (u + a) + zm))
            (-(zm * deriv ψ (s + a)) / (ψ (s + a) + zm) ^ 2) s := by
          have hd_num : HasDerivAt (fun _ : ℝ ↦ zm) 0 s := hasDerivAt_const s zm
          have hd_psi : HasDerivAt (fun u : ℝ ↦ ψ (u + a)) (deriv ψ (s + a)) s :=
            hψ_diff.hasDerivAt.comp_add_const s a
          have hd_den : HasDerivAt (fun u : ℝ ↦ ψ (u + a) + zm) (deriv ψ (s + a)) s := by
            simpa using hd_psi.add_const zm
          convert hd_num.div hd_den hden_ne using 1
          ring
        have hd_within : derivWithin (fun u : ℝ ↦ zm / (ψ (u + a) + zm)) (Set.Ici 0) s =
            -(zm * deriv ψ (s + a)) / (ψ (s + a) + zm) ^ 2 := by
          rw [hder_at.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 s hs)]
        dsimp only [Fm]
        change zm * (-derivWithin (fun u : ℝ ↦ zm / (ψ (u + a) + zm)) (Set.Ici 0) s) =
          deriv ψ (s + a) * (zm / (ψ (s + a) + zm)) ^ 2
        rw [hd_within]
        field_simp
      simp_rw [hFeq]
      have hrat_lim : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) / (ψ (s + a) + ((m : ℝ) + 1)))
          atTop (𝓝 1) := by
        have hrew : (fun m : ℕ ↦ ((m : ℝ) + 1) / (ψ (s + a) + ((m : ℝ) + 1))) =
            fun m : ℕ ↦ 1 / (ψ (s + a) / ((m : ℝ) + 1) + 1) := by
          ext m
          have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
          field_simp
        rw [hrew]
        have hdiv0' : Tendsto (fun m : ℕ ↦ ψ (s + a) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hden_lim : Tendsto (fun m : ℕ ↦ ψ (s + a) / ((m : ℝ) + 1) + 1) atTop (𝓝 (0 + 1)) :=
          hdiv0'.add tendsto_const_nhds
        have hinv := hden_lim.inv₀ (by norm_num : (0 : ℝ) + 1 ≠ 0)
        simpa [one_div] using hinv
      simpa using tendsto_const_nhds.mul (hrat_lim.pow 2)
  have hψ_bern : TauCeti.IsBernsteinFunction ψ :=
    TauCeti.isBernsteinFunction_iff.mpr ⟨hψ_cont, hψ_smooth, hψ_nn, hdψ_cm⟩
  obtain ⟨a₀, b, ν, _, _, hν, heq_lk⟩ := hψ_bern.exists_eqOn_bernsteinLevyKhintchineExponent
  have ha₀_zero : a₀ = 0 := by
    have h0 := heq_lk (Set.mem_Ici.mpr le_rfl)
    dsimp only [ψ, φ] at h0
    rw [TauCeti.laplaceTransform_zero, probReal_univ, sub_self, zero_div,
      TauCeti.bernsteinLevyKhintchineExponent_apply, mul_zero, add_zero,
      TauCeti.bernsteinLevyJumpExponent_zero, add_zero] at h0
    exact h0.symm
  have hb_ge : 1 / L ≤ b := by
    have hlim_rhs : Tendsto (fun θ : ℝ ↦ b + TauCeti.bernsteinLevyJumpExponent ν θ / θ)
        atTop (𝓝 (b + 0)) :=
      tendsto_const_nhds.add (tendsto_bernsteinLevyJumpExponent_div_atTop hν)
    rw [add_zero] at hlim_rhs
    refine ge_of_tendsto hlim_rhs ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with θ hθ
    have hlk := heq_lk (Set.mem_Ici.mpr hθ.le)
    rw [ha₀_zero, TauCeti.bernsteinLevyKhintchineExponent_apply, zero_add] at hlk
    have hdiv : ψ θ / θ = b + TauCeti.bernsteinLevyJumpExponent ν θ / θ := by
      rw [hlk, add_div, mul_div_cancel_right₀ b hθ.ne']
    rw [← hdiv, div_le_div_iff₀ hL hθ]
    have hge := hψ_ge θ hθ
    rw [div_le_iff₀ hL] at hge
    linarith
  have hb_pos : 0 < b := lt_of_lt_of_le (div_pos zero_lt_one hL) hb_ge
  refine ⟨1 / b, ν, div_pos zero_lt_one hb_pos, hν,
    fun θ hθ ↦ ⟨hφ_pos_nn θ hθ.le, hφ_lt1 θ hθ⟩,
    fun θ hθ ↦ ?_,
    fun θ hθ z hz ↦ hana_all θ hθ z hz⟩
  have hlk := heq_lk (Set.mem_Ici.mpr hθ)
  rw [ha₀_zero, TauCeti.bernsteinLevyKhintchineExponent_apply, zero_add] at hlk
  rw [one_div_one_div]
  exact hlk

end LevyKhintchineNecessity

end Papers.arxiv_2409_18362

end

end
