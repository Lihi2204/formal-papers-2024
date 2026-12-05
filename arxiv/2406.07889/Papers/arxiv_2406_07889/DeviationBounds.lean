module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. L. S. Prakasa Rao, "Nonparametric
   estimation of linear multiplier for processes driven by a bifractional Brownian motion",
   arXiv:2406.07889, https://arxiv.org/abs/2406.07889. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by or affiliation with the original authors is implied. See
   Papers/arxiv-2406.07889/README.md.
-/

public import Papers.arxiv_2406_07889.Defs

import PaperLib.Analysis.ODE.MonotoneWeightGronwall
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Papers.arxiv_2406_07889.LimitingODE
import Papers.arxiv_2406_07889.LinearSDE

/-!
# Pathwise Maximal and $L^2$ Deviation Bounds for the Linear Bifractional SDE

Formalization of Lemma 3.1 of the source paper together with the $L^2$ maximal deviation bound
obtained by combining the repaired Grönwall estimate with the $L^2$ maximal inequality for
bifractional Brownian motion.

## Main declarations

* `Papers.«arxiv-2406.07889».abs_sub_limitingODE_le_exp_mul_sSup`: repaired pathwise Grönwall
  deviation bound `|X_t - x_t| ≤ exp (L * t) * |ε| * sup_{0 ≤ s ≤ t} |W_s|` a.s. on `[0, T]`.
* `Papers.«arxiv-2406.07889».exists_integral_sSup_sub_limitingODE_sq_le`: $L^2$ maximal deviation
  inequality `∫ ω, (sup_{0 ≤ t ≤ T} |X_t - x_t|)^2 dP ≤ C exp (2 L T) ε^2 T^{2 H K}` when
  `1 / 2 < H * K`.
* `Papers.«arxiv-2406.07889».integral_sub_limitingODE_sq_le` and
  `Papers.«arxiv-2406.07889».sSup_integral_sub_limitingODE_sq_le`: unconditional pointwise and
  supremum $L^2(P)$ deviation bounds `sup_{0 ≤ t ≤ T} E[(X_t - x_t)^2] ≤ exp (2 L T) ε^2 T^{2HK}`
  via Duhamel approximation and Fatou's lemma.

## Source correspondence

* `main.tex` (arXiv:2406.07889v1), Section 3, Lemma 3.1
  (equations (3.3)–(3.4)).

## Formalization notes

* Display (3.3) in Lemma 3.1(a) writes `|X_t - x_t| < e^{Lt} ε |W_t^{H,K}|`, omitting absolute
  value on `ε`, using strict inequality `<` (which fails at `t = 0`, at `ε = 0`, and at zeros of
  `W_t^{H,K}`), and using the instantaneous value `|W_t^{H,K}|` rather than the running supremum
  required for Grönwall comparison. `abs_sub_limitingODE_le_exp_mul_sSup` states the sharp
  non-strict running-supremum bound, while `sSup_integral_sub_limitingODE_sq_le` establishes
  (3.4) unconditionally via Duhamel representation.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2406_07889

/-! ### Pathwise Grönwall bound and $L^2$ maximal deviation -/

/-- Repaired pathwise Grönwall deviation bound for `X_t - x_t`:
`|X_t - x_t| ≤ exp (L * t) * |ε| * sup_{0 ≤ s ≤ t} |W_s|` `P`-almost surely on `[0, T]`. -/
theorem abs_sub_limitingODE_le_exp_mul_sSup {Ω : Type*} [MeasurableSpace Ω]
    {H K x₀ ε T L : ℝ} {θ : ℝ → ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X : ℝ → Ω → ℝ}
    (hT : 0 ≤ T) (hL : 0 ≤ L) (hθ_meas : AEStronglyMeasurable θ (volume.restrict (Icc 0 T)))
    (hθ_bdd : ∀ s ∈ Icc 0 T, |θ s| ≤ L) (hW : IsBifractionalBrownianMotion H K W P)
    (hX : IsLinearBifbmSDESolution x₀ ε T θ W P X) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T,
      |X t ω - limitingODE x₀ θ t| ≤
        Real.exp (L * t) * |ε| * sSup ((fun s : ℝ ↦ |W s.toNNReal ω|) '' Icc 0 t) := by
  have hODE_cont : ContinuousOn (limitingODE x₀ θ) (Icc 0 T) :=
    limitingODE_continuousOn hT hθ_meas hθ_bdd
  filter_upwards [hW.ae_continuous, hX.ae_continuousOn, hX.ae_eq_integral] with ω hWc hXc hXi
  have hw_cont : Continuous (fun s : ℝ ↦ |W s.toNNReal ω|) :=
    (hWc.comp continuous_real_toNNReal).abs
  intro t₀ ht₀
  let u : ℝ → ℝ := fun t ↦ |X t ω - limitingODE x₀ θ t|
  let M₀ : ℝ := |ε| * sSup ((fun s : ℝ ↦ |W s.toNNReal ω|) '' Icc 0 t₀)
  have hbdd : BddAbove ((fun s : ℝ ↦ |W s.toNNReal ω|) '' Icc 0 t₀) :=
    (isCompact_Icc.image_of_continuousOn hw_cont.continuousOn).bddAbove
  have hM₀ : 0 ≤ M₀ := by
    have h0_mem : |W (0 : ℝ).toNNReal ω| ∈ (fun s : ℝ ↦ |W s.toNNReal ω|) '' Icc 0 t₀ :=
      ⟨0, left_mem_Icc.mpr ht₀.1, rfl⟩
    exact mul_nonneg (abs_nonneg ε) ((abs_nonneg _).trans (le_csSup hbdd h0_mem))
  have hint_prod (Z : ℝ → ℝ) (hZc : ContinuousOn Z (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 t₀) :
      IntervalIntegrable (fun s ↦ θ s * Z s) volume 0 t :=
    ((intervalIntegrable_of_aestronglyMeasurable_bdd hT hθ_meas hθ_bdd).mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]
      exact Icc_subset_Icc_right (ht.2.trans ht₀.2))).mul_continuousOn (by
      rw [uIcc_of_le ht.1]
      exact hZc.mono (Icc_subset_Icc_right (ht.2.trans ht₀.2)))
  have hgron_le : ∀ t ∈ Icc 0 t₀, u t ≤ M₀ + L * ∫ s in (0 : ℝ)..t, u s := fun t ht ↦ by
    have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans ht₀.2⟩
    have hsub_eq : X t ω - limitingODE x₀ θ t =
        (∫ s in (0 : ℝ)..t, θ s * (X s ω - limitingODE x₀ θ s)) + ε * W t.toNNReal ω := by
      rw [hXi t htT, limitingODE_eq_integral hT hθ_meas hθ_bdd htT]
      have h1 := hint_prod (X · ω) hXc ht
      have h2 := hint_prod (limitingODE x₀ θ) hODE_cont ht
      rw [show (x₀ + (∫ s in (0 : ℝ)..t, θ s * X s ω) + ε * W t.toNNReal ω) -
            (x₀ + ∫ s in (0 : ℝ)..t, θ s * limitingODE x₀ θ s) =
            ((∫ s in (0 : ℝ)..t, θ s * X s ω) -
              ∫ s in (0 : ℝ)..t, θ s * limitingODE x₀ θ s) + ε * W t.toNNReal ω by ring,
        ← intervalIntegral.integral_sub h1 h2]
      congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ by ring
    have hsub_int := hint_prod (fun s ↦ X s ω - limitingODE x₀ θ s) (hXc.sub hODE_cont) ht
    have hu_int : IntervalIntegrable u volume 0 t := by
      have hc := (hXc.sub hODE_cont).abs.mono (Icc_subset_Icc_right htT.2)
      rw [← uIcc_of_le ht.1] at hc
      exact hc.intervalIntegrable
    have hw_le : |ε * W t.toNNReal ω| ≤ M₀ := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨t, ht, rfl⟩) (abs_nonneg ε)
    have hint_le : |∫ s in (0 : ℝ)..t, θ s * (X s ω - limitingODE x₀ θ s)| ≤
        L * ∫ s in (0 : ℝ)..t, u s := by
      calc |∫ s in (0 : ℝ)..t, θ s * (X s ω - limitingODE x₀ θ s)|
          ≤ ∫ s in (0 : ℝ)..t, |θ s * (X s ω - limitingODE x₀ θ s)| :=
            intervalIntegral.abs_integral_le_integral_abs ht.1
        _ ≤ ∫ s in (0 : ℝ)..t, L * u s :=
            intervalIntegral.integral_mono_on ht.1 hsub_int.abs (hu_int.const_mul L) fun s hs ↦ by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right
                (hθ_bdd s ⟨hs.1, hs.2.trans htT.2⟩) (abs_nonneg _)
        _ = L * ∫ s in (0 : ℝ)..t, u s := intervalIntegral.integral_const_mul _ _
    calc u t ≤ |∫ s in (0 : ℝ)..t, θ s * (X s ω - limitingODE x₀ θ s)| + |ε * W t.toNNReal ω| := by
            dsimp only [u]; rw [hsub_eq]; exact abs_add_le _ _
      _ ≤ L * (∫ s in (0 : ℝ)..t, u s) + M₀ := add_le_add hint_le hw_le
      _ = M₀ + L * ∫ s in (0 : ℝ)..t, u s := by ring
  have hgron := ODE.le_mul_exp_mul_sub_of_le_add_mul_integral_of_init_nonneg
    ((hXc.sub hODE_cont).abs.mono (Icc_subset_Icc_right ht₀.2))
    continuousOn_const monotoneOn_const continuousOn_const monotoneOn_const
    (fun _ _ ↦ hL) hM₀ hgron_le t₀ (right_mem_Icc.mpr ht₀.1)
  simpa only [Pi.sub_apply, sub_zero, M₀, mul_comm (|ε| * _), mul_assoc] using hgron

private lemma aestronglyMeasurable_sSup_abs_Icc_of_continuousOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℝ} (hT : 0 ≤ T) {Y : ℝ → Ω → ℝ}
    (hY_meas : ∀ t ∈ Icc 0 T, AEMeasurable (Y t) P)
    (hY_cont : ∀ᵐ ω ∂P, ContinuousOn (Y · ω) (Icc 0 T)) :
    AEStronglyMeasurable (fun ω ↦ sSup ((fun t : ℝ ↦ |Y t ω|) '' Icc 0 T)) P := by
  let grid : ℕ × ℕ → ℝ := fun p ↦ dyadicNode T p.1 (min p.2 (2 ^ p.1))
  have hgrid_mem (p : ℕ × ℕ) : grid p ∈ Icc 0 T := dyadicNode_mem_Icc hT p.1 (min_le_right _ _)
  let Z : Ω → ℝ≥0∞ := fun ω ↦ ⨆ p : ℕ × ℕ, ENNReal.ofReal |Y (grid p) ω|
  have hZ_meas : AEMeasurable Z P := AEMeasurable.iSup fun p ↦
    ENNReal.measurable_ofReal.comp_aemeasurable
      (continuous_abs.measurable.comp_aemeasurable (hY_meas (grid p) (hgrid_mem p)))
  have hZ_eq : (fun ω ↦ sSup ((fun t : ℝ ↦ |Y t ω|) '' Icc 0 T)) =ᵐ[P] fun ω ↦ (Z ω).toReal := by
    filter_upwards [hY_cont] with ω hω
    obtain ⟨t₀, ht₀, ht₀_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), left_mem_Icc.mpr hT⟩ hω.abs
    have hsup_eq : sSup ((fun t : ℝ ↦ |Y t ω|) '' Icc 0 T) = |Y t₀ ω| :=
      le_antisymm
        (csSup_le ⟨|Y t₀ ω|, ⟨t₀, ht₀, rfl⟩⟩ fun _ ⟨t, ht, htx⟩ ↦ htx ▸ ht₀_max ht)
        (le_csSup ⟨|Y t₀ ω|, fun _ ⟨t, ht, htx⟩ ↦ htx ▸ ht₀_max ht⟩ ⟨t₀, ht₀, rfl⟩)
    have hZ_val : Z ω = ENNReal.ofReal |Y t₀ ω| := by
      refine le_antisymm (iSup_le fun p ↦ ENNReal.ofReal_le_ofReal (ht₀_max (hgrid_mem p))) ?_
      have hseq_le (m : ℕ) : ENNReal.ofReal (|Y t₀ ω| - ((m : ℝ) + 1)⁻¹) ≤ Z ω := by
        obtain ⟨δ, hδ_pos, hδ⟩ :=
          Metric.continuousWithinAt_iff.mp (hω.abs.continuousWithinAt ht₀) (((m : ℝ) + 1)⁻¹)
            (by positivity)
        rcases hT.eq_or_lt with rfl | hT_pos
        · have ht0 : t₀ = 0 := le_antisymm ht₀.2 ht₀.1
          have hg0 : grid (0, 0) = 0 := by simp [grid, dyadicNode_def]
          have hm_pos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
          have hsub_le : |Y t₀ ω| - ((m : ℝ) + 1)⁻¹ ≤ |Y (grid (0, 0)) ω| := by
            rw [hg0, ht0]; linarith
          exact (ENNReal.ofReal_le_ofReal hsub_le).trans (le_iSup_of_le (0, 0) le_rfl)
        · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hδ_pos hT_pos)
            (by norm_num : (2⁻¹ : ℝ) < 1)
          have hstep_pos : 0 < T * (2⁻¹ : ℝ) ^ N := by positivity
          have hstep_lt : T * (2⁻¹ : ℝ) ^ N < δ := by
            rw [mul_comm]; exact (lt_div_iff₀ hT_pos).mp hN
          let k : ℕ := Nat.floor (t₀ / (T * (2⁻¹ : ℝ) ^ N))
          have hk_le : k ≤ 2 ^ N := by
            have hdiv : t₀ / (T * (2⁻¹ : ℝ) ^ N) ≤ (2 : ℝ) ^ N := by
              rw [div_le_iff₀ hstep_pos]
              calc t₀ ≤ T := ht₀.2
                _ = (2 : ℝ) ^ N * (T * (2⁻¹ : ℝ) ^ N) := by
                    rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]
            exact_mod_cast (Nat.floor_le (div_nonneg ht₀.1 hstep_pos.le)).trans hdiv
          have hnode_eq : dyadicNode T N k = (k : ℝ) * (T * (2⁻¹ : ℝ) ^ N) := by
            simp only [dyadicNode_def, div_eq_mul_inv, inv_pow]; ring
          have hk_lo : dyadicNode T N k ≤ t₀ := by
            rw [hnode_eq]
            exact (le_div_iff₀ hstep_pos).mp (Nat.floor_le (div_nonneg ht₀.1 hstep_pos.le))
          have hk_hi : t₀ < ((k : ℝ) + 1) * (T * (2⁻¹ : ℝ) ^ N) :=
            (div_lt_iff₀ hstep_pos).mp (Nat.lt_floor_add_one _)
          have hdist : dist (dyadicNode T N k) t₀ < δ := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hk_lo), neg_sub, hnode_eq]
            linarith
          have hnode_mem : dyadicNode T N k ∈ Icc 0 T := dyadicNode_mem_Icc hT N hk_le
          have hval_le : |Y t₀ ω| - ((m : ℝ) + 1)⁻¹ ≤ |Y (dyadicNode T N k) ω| := by
            have hd := hδ hnode_mem hdist
            rw [Real.dist_eq] at hd
            linarith [(abs_lt.mp hd).1]
          have hgrid_eq : grid (N, k) = dyadicNode T N k := by simp [grid, min_eq_left hk_le]
          exact (ENNReal.ofReal_le_ofReal hval_le).trans (le_iSup_of_le (N, k) (by rw [hgrid_eq]))
      have htend : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (|Y t₀ ω| - ((m : ℝ) + 1)⁻¹))
          atTop (𝓝 (ENNReal.ofReal |Y t₀ ω|)) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (by simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      exact le_of_tendsto htend (.of_forall hseq_le)
    rw [hsup_eq, hZ_val, ENNReal.toReal_ofReal (abs_nonneg _)]
  exact (ENNReal.measurable_toReal.comp_aemeasurable hZ_meas).aestronglyMeasurable.congr hZ_eq.symm

/-- $L^2$ maximal deviation inequality for `X_t - x_t` (`1 / 2 < H * K`):
for a constant `C > 0` depending only on `H, K, W, P`,
`∫ ω, (sup_{0 ≤ t ≤ T} |X_t - x_t|)^2 dP ≤ C exp(2 L T) ε^2 T^{2 H K}`. -/
theorem exists_integral_sSup_sub_limitingODE_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {H K : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hH0 : 0 < H) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (hW : IsBifractionalBrownianMotion H K W P) :
    ∃ C > 0, ∀ {x₀ ε T L : ℝ} {θ : ℝ → ℝ} {X : ℝ → Ω → ℝ},
      0 ≤ T → 0 ≤ L → AEStronglyMeasurable θ (volume.restrict (Icc 0 T)) →
      (∀ s ∈ Icc 0 T, |θ s| ≤ L) → IsLinearBifbmSDESolution x₀ ε T θ W P X →
      AEStronglyMeasurable
        (fun ω ↦ sSup ((fun t : ℝ ↦ |X t ω - limitingODE x₀ θ t|) '' Icc 0 T)) P ∧
      Integrable
        (fun ω ↦ (sSup ((fun t : ℝ ↦ |X t ω - limitingODE x₀ θ t|) '' Icc 0 T)) ^ 2) P ∧
      ∫ ω, (sSup ((fun t : ℝ ↦ |X t ω - limitingODE x₀ θ t|) '' Icc 0 T)) ^ 2 ∂P ≤
        C * Real.exp (2 * L * T) * ε ^ 2 * T ^ (2 * H * K) := by
  have := hW.isProbabilityMeasure
  obtain ⟨C, hC_pos, hC⟩ := hW.exists_integral_sSup_abs_Icc_sq_le hH0 hK0 hK1 hHK
  refine ⟨C, hC_pos, fun {x₀ ε T L} {θ X} hT hL hθ_meas hθ_bdd hX ↦ ?_⟩
  have hWT := hC T.toNNReal
  have hODE_cont : ContinuousOn (limitingODE x₀ θ) (Icc 0 T) :=
    limitingODE_continuousOn hT hθ_meas hθ_bdd
  have hS_meas :
      AEStronglyMeasurable
        (fun ω ↦ sSup ((fun t : ℝ ↦ |X t ω - limitingODE x₀ θ t|) '' Icc 0 T)) P := by
    refine aestronglyMeasurable_sSup_abs_Icc_of_continuousOn hT
      (fun t ht ↦ (hX.aemeasurable t ht).sub_const _) ?_
    filter_upwards [hX.ae_continuousOn] with ω hXc
    exact hXc.sub hODE_cont
  have hpath := abs_sub_limitingODE_le_exp_mul_sSup hT hL hθ_meas hθ_bdd hW hX
  have hbound_ae : ∀ᵐ ω ∂P,
      (sSup ((fun t : ℝ ↦ |X t ω - limitingODE x₀ θ t|) '' Icc 0 T)) ^ 2 ≤
        Real.exp (2 * L * T) * ε ^ 2 *
          (sSup ((fun t : ℝ≥0 ↦ |W t ω|) '' Icc 0 T.toNNReal)) ^ 2 := by
    filter_upwards [hW.ae_continuous, hX.ae_continuousOn, hpath] with ω hWc hXc hω
    have hw_cont : Continuous (fun s : ℝ ↦ |W s.toNNReal ω|) :=
      (hWc.comp continuous_real_toNNReal).abs
    have hbdd_W : BddAbove ((fun s : ℝ ↦ |W s.toNNReal ω|) '' Icc 0 T) :=
      (isCompact_Icc.image_of_continuousOn hw_cont.continuousOn).bddAbove
    have himg_eq :
        (fun t : ℝ≥0 ↦ |W t ω|) '' Icc 0 T.toNNReal =
          (fun s : ℝ ↦ |W s.toNNReal ω|) '' Icc 0 T := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t, ⟨t.coe_nonneg, (Real.coe_toNNReal T hT) ▸ ht.2⟩, by simp⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨s.toNNReal, ⟨bot_le, Real.toNNReal_le_toNNReal hs.2⟩, rfl⟩
    rw [himg_eq]
    have hsup_nonneg :
        0 ≤ sSup ((fun t : ℝ ↦ |X t ω - limitingODE x₀ θ t|) '' Icc 0 T) := by
      have hbdd_X : BddAbove ((fun t : ℝ ↦ |X t ω - limitingODE x₀ θ t|) '' Icc 0 T) :=
        (isCompact_Icc.image_of_continuousOn (hXc.sub hODE_cont).abs).bddAbove
      exact (abs_nonneg _).trans (le_csSup hbdd_X ⟨0, left_mem_Icc.mpr hT, rfl⟩)
    have hsup_le :
        sSup ((fun t : ℝ ↦ |X t ω - limitingODE x₀ θ t|) '' Icc 0 T) ≤
          Real.exp (L * T) * |ε| * sSup ((fun s : ℝ ↦ |W s.toNNReal ω|) '' Icc 0 T) := by
      refine csSup_le ⟨_, ⟨0, left_mem_Icc.mpr hT, rfl⟩⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      have h1 := hω t ht
      have hexp_le : Real.exp (L * t) ≤ Real.exp (L * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hL)
      have hW_le :
          sSup ((fun s : ℝ ↦ |W s.toNNReal ω|) '' Icc 0 t) ≤
            sSup ((fun s : ℝ ↦ |W s.toNNReal ω|) '' Icc 0 T) :=
        csSup_le ⟨|W (0 : ℝ).toNNReal ω|, ⟨0, left_mem_Icc.mpr ht.1, rfl⟩⟩ fun y hy ↦ by
          rcases hy with ⟨s, hs, rfl⟩
          exact le_csSup hbdd_W ⟨s, ⟨hs.1, hs.2.trans ht.2⟩, rfl⟩
      have hW_nn : 0 ≤ sSup ((fun s : ℝ ↦ |W s.toNNReal ω|) '' Icc 0 t) := by
        have hbdd_t : BddAbove ((fun s : ℝ ↦ |W s.toNNReal ω|) '' Icc 0 t) :=
          (isCompact_Icc (a := (0 : ℝ)) (b := t)).image_of_continuousOn hw_cont.continuousOn
            |>.bddAbove
        exact (abs_nonneg _).trans (le_csSup hbdd_t ⟨0, left_mem_Icc.mpr ht.1, rfl⟩)
      calc |X t ω - limitingODE x₀ θ t|
          ≤ Real.exp (L * t) * |ε| * sSup ((fun s : ℝ ↦ |W s.toNNReal ω|) '' Icc 0 t) := h1
        _ ≤ Real.exp (L * T) * |ε| * sSup ((fun s : ℝ ↦ |W s.toNNReal ω|) '' Icc 0 T) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hexp_le (abs_nonneg ε)) hW_le hW_nn
              (mul_nonneg (Real.exp_pos _).le (abs_nonneg ε))
    have hsq := pow_le_pow_left₀ hsup_nonneg hsup_le 2
    refine hsq.trans_eq ?_
    rw [mul_pow, mul_pow, sq_abs, ← Real.exp_nat_mul]
    push_cast
    ring_nf
  have hdom_int :
      Integrable (fun ω ↦ Real.exp (2 * L * T) * ε ^ 2 *
        (sSup ((fun t : ℝ≥0 ↦ |W t ω|) '' Icc 0 T.toNNReal)) ^ 2) P :=
    hWT.2.1.const_mul _
  have hS_sq_int :
      Integrable
        (fun ω ↦ (sSup ((fun t : ℝ ↦ |X t ω - limitingODE x₀ θ t|) '' Icc 0 T)) ^ 2) P := by
    refine hdom_int.mono' (hS_meas.pow 2) ?_
    filter_upwards [hbound_ae] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hω
  refine ⟨hS_meas, hS_sq_int, ?_⟩
  have hint_le :
      ∫ ω, (sSup ((fun t : ℝ ↦ |X t ω - limitingODE x₀ θ t|) '' Icc 0 T)) ^ 2 ∂P ≤
        Real.exp (2 * L * T) * ε ^ 2 *
          ∫ ω, (sSup ((fun t : ℝ≥0 ↦ |W t ω|) '' Icc 0 T.toNNReal)) ^ 2 ∂P := by
    calc ∫ ω, (sSup ((fun t : ℝ ↦ |X t ω - limitingODE x₀ θ t|) '' Icc 0 T)) ^ 2 ∂P
        ≤ ∫ ω, Real.exp (2 * L * T) * ε ^ 2 *
            (sSup ((fun t : ℝ≥0 ↦ |W t ω|) '' Icc 0 T.toNNReal)) ^ 2 ∂P :=
          integral_mono_ae hS_sq_int hdom_int hbound_ae
      _ = Real.exp (2 * L * T) * ε ^ 2 *
            ∫ ω, (sSup ((fun t : ℝ≥0 ↦ |W t ω|) '' Icc 0 T.toNNReal)) ^ 2 ∂P :=
          integral_const_mul _ _
  calc ∫ ω, (sSup ((fun t : ℝ ↦ |X t ω - limitingODE x₀ θ t|) '' Icc 0 T)) ^ 2 ∂P
      ≤ Real.exp (2 * L * T) * ε ^ 2 * (C * (T.toNNReal : ℝ) ^ (2 * H * K)) :=
        hint_le.trans (mul_le_mul_of_nonneg_left hWT.2.2 (by positivity))
    _ = C * Real.exp (2 * L * T) * ε ^ 2 * T ^ (2 * H * K) := by
        rw [Real.coe_toNNReal T hT]; ring

/-! ### Unconditional $L^2(P)$ deviation bounds -/

private lemma eLpNorm_two_bifbm_eval {Ω : Type*} [MeasurableSpace Ω] {H K : ℝ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hH0 : 0 < H) (hK0 : 0 < K)
    (hW : IsBifractionalBrownianMotion H K W P) (s : ℝ≥0) :
    eLpNorm (W s) 2 P = ENNReal.ofReal ((s : ℝ) ^ (H * K)) := by
  have := hW.isProbabilityMeasure
  have hvar := variance_eq_sub (hW.memLp_two_eval s)
  rw [hW.variance_eval hH0.ne' hK0.ne' s, hW.integral_eval s] at hvar
  have hint_sq : ∫ ω, (W s ω) ^ 2 ∂P = (s : ℝ) ^ (2 * H * K) := by
    simpa only [Pi.pow_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
      using hvar.symm
  have hlint : ∫⁻ ω, ‖W s ω‖ₑ ^ (2 : ℝ) ∂P = ENNReal.ofReal ((s : ℝ) ^ (2 * H * K)) := by
    have heq : (fun ω ↦ ‖W s ω‖ₑ ^ (2 : ℝ)) = fun ω ↦ ENNReal.ofReal ((W s ω) ^ 2) :=
      funext fun ω ↦ by
        rw [Real.eNorm_eq_ofReal_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal (hW.memLp_two_eval s).integrable_sq
      (.of_forall fun ω ↦ sq_nonneg _), hint_sq]
  have heLp_sq : eLpNorm (W s) 2 P ^ (2 : ℝ) = ENNReal.ofReal ((s : ℝ) ^ (2 * H * K)) := by
    rw [← hlint]
    exact eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) two_ne_zero
      (hW.aemeasurable s).aestronglyMeasurable
  calc eLpNorm (W s) 2 P
      = (eLpNorm (W s) 2 P ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one]
    _ = (ENNReal.ofReal ((s : ℝ) ^ (2 * H * K))) ^ (1 / 2 : ℝ) := by rw [heLp_sq]
    _ = ENNReal.ofReal ((s : ℝ) ^ (H * K)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg s.coe_nonneg _) (by norm_num),
          ← Real.rpow_mul s.coe_nonneg, show 2 * H * K * (1 / 2 : ℝ) = H * K by ring]

/-- Unconditional $L^2(P)$ deviation bound on `[0, T]`: for all `t ∈ [0, T]`,
`X_t - x_t ∈ L²(P)` and `E[(X_t - x_t)^2] ≤ exp(2 L T) ε^2 T^{2 H K}`. -/
theorem integral_sub_limitingODE_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {H K x₀ ε T L : ℝ} {θ : ℝ → ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X : ℝ → Ω → ℝ}
    (hH0 : 0 < H) (hK0 : 0 < K) (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hθ_meas : AEStronglyMeasurable θ (volume.restrict (Icc 0 T)))
    (hθ_bdd : ∀ s ∈ Icc 0 T, |θ s| ≤ L)
    (hW : IsBifractionalBrownianMotion H K W P)
    (hX : IsLinearBifbmSDESolution x₀ ε T θ W P X) :
    ∀ t ∈ Icc 0 T,
      MemLp (fun ω ↦ X t ω - limitingODE x₀ θ t) 2 P ∧
      ∫ ω, (X t ω - limitingODE x₀ θ t) ^ 2 ∂P ≤
        Real.exp (2 * L * T) * ε ^ 2 * T ^ (2 * H * K) := by
  have hint : IntervalIntegrable θ volume 0 T :=
    intervalIntegrable_of_aestronglyMeasurable_bdd hT hθ_meas hθ_bdd
  have hF_ac : AbsolutelyContinuousOnInterval (fun s ↦ ∫ r in (0 : ℝ)..s, θ r) 0 T :=
    hint.absolutelyContinuousOnInterval_intervalIntegral
      (by rw [uIcc_of_le hT]; exact left_mem_Icc.mpr hT)
  have hF_cont : ContinuousOn (fun s ↦ ∫ r in (0 : ℝ)..s, θ r) (Icc 0 T) := by
    rw [← uIcc_of_le hT]; exact hF_ac.continuousOn
  have hdu_ae := eq_duhamel_of_isLinearBifbmSDESolution hT hθ_meas hθ_bdd hW hX
  intro t ht
  have ht0 : 0 ≤ t := ht.1
  let g : ℝ → ℝ := fun s ↦ θ s * Real.exp (∫ r in s..t, θ r)
  have hg_cont_exp : ContinuousOn (fun s ↦ Real.exp (∫ r in s..t, θ r)) (Icc 0 t) := by
    have hsub_eq : EqOn (fun s ↦ Real.exp (∫ r in s..t, θ r))
        (fun s ↦ Real.exp ((∫ r in (0 : ℝ)..t, θ r) - ∫ r in (0 : ℝ)..s, θ r)) (Icc 0 t) := by
      intro s hs
      have hint_t : IntervalIntegrable θ volume 0 t :=
        hint.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
      have hint_s : IntervalIntegrable θ volume 0 s :=
        hint_t.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le ht.1]; exact Icc_subset_Icc_right hs.2)
      dsimp only
      rw [intervalIntegral.integral_interval_sub_left hint_t hint_s]
    exact (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.sub (hF_cont.mono (Icc_subset_Icc_right ht.2)))).congr hsub_eq
  have hint_t : IntervalIntegrable θ volume 0 t :=
    hint.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
  have hg_int : IntervalIntegrable g volume 0 t :=
    hint_t.mul_continuousOn (by rw [uIcc_of_le ht.1]; exact hg_cont_exp)
  have hg_exp_bdd : ∀ s ∈ Icc 0 t, |g s| ≤ L * Real.exp (L * (t - s)) := fun s hs ↦ by
    have hexp_le : Real.exp (∫ r in s..t, θ r) ≤ Real.exp (L * (t - s)) := by
      refine Real.exp_le_exp.mpr ?_
      have habs := abs_integral_le_mul_of_bdd hs.2 fun r hr ↦
        hθ_bdd r ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
      exact (abs_le.mp habs).2
    rw [show g s = θ s * Real.exp (∫ r in s..t, θ r) from rfl, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hθ_bdd s ⟨hs.1, hs.2.trans ht.2⟩) hexp_le (Real.exp_pos _).le hL
  have hg_bdd : ∀ s ∈ Icc 0 t, |g s| ≤ L * Real.exp (L * t) := fun s hs ↦
    (hg_exp_bdd s hs).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.1]) hL)) hL)
  let c (n k : ℕ) : ℝ := ε * ∫ s in dyadicNode t n k..dyadicNode t n (k + 1), g s
  let D (n : ℕ) (ω : Ω) : ℝ :=
    ε * W t.toNNReal ω + ∑ k ∈ Finset.range (2 ^ n), c n k * W (dyadicNode t n k).toNNReal ω
  have hD_meas (n : ℕ) : AEStronglyMeasurable (D n) P :=
    ((hW.aemeasurable t.toNNReal).aestronglyMeasurable.const_mul ε).add
      (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
        ((hW.aemeasurable (dyadicNode t n k).toNNReal).aestronglyMeasurable.const_mul (c n k)))
  have heLp_D (n : ℕ) :
      eLpNorm (D n) 2 P ≤ ENNReal.ofReal (|ε| * Real.exp (L * t) * t ^ (H * K)) := by
    have hD_eq : D n = (fun ω ↦ ε • W t.toNNReal ω) +
        ∑ k ∈ Finset.range (2 ^ n), fun ω ↦ (c n k) • W (dyadicNode t n k).toNNReal ω := by
      ext ω; simp [D, smul_eq_mul]
    have hterm_eLp (s : ℝ≥0) (a : ℝ) :
        eLpNorm (fun ω ↦ a • W s ω) 2 P = ENNReal.ofReal (|a| * (s : ℝ) ^ (H * K)) := by
      change eLpNorm (a • W s) 2 P = _
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, eLpNorm_two_bifbm_eval hH0 hK0 hW s,
        ← ENNReal.ofReal_mul (abs_nonneg a)]
    have hc_sum : ∑ k ∈ Finset.range (2 ^ n), |c n k| ≤ |ε| * (Real.exp (L * t) - 1) := by
      let fexp : ℝ → ℝ := fun s ↦ L * Real.exp (L * (t - s))
      have hfexp_cont : Continuous fexp :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.sub continuous_id)))
      have hterm_le (k : ℕ) (hk : k ∈ Finset.range (2 ^ n)) :
          |c n k| ≤ |ε| * ∫ s in dyadicNode t n k..dyadicNode t n (k + 1), fexp s := by
        have hk' : k < 2 ^ n := Finset.mem_range.mp hk
        have hle_node := dyadicNode_mono ht.1 n k.le_succ
        have hk_mem := dyadicNode_mem_Icc ht.1 n hk'.le
        have hk1_mem := dyadicNode_mem_Icc ht.1 n hk'
        have hsub_int : IntervalIntegrable g volume (dyadicNode t n k) (dyadicNode t n (k + 1)) :=
          hg_int.mono_set (by
            rw [uIcc_of_le hle_node, uIcc_of_le ht.1]
            exact Icc_subset_Icc hk_mem.1 hk1_mem.2)
        have hexp_int :
            IntervalIntegrable fexp volume (dyadicNode t n k) (dyadicNode t n (k + 1)) :=
          hfexp_cont.continuousOn.intervalIntegrable
        rw [show c n k = ε * ∫ s in dyadicNode t n k..dyadicNode t n (k + 1), g s from rfl, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ε)
        calc |∫ s in dyadicNode t n k..dyadicNode t n (k + 1), g s|
            ≤ ∫ s in dyadicNode t n k..dyadicNode t n (k + 1), |g s| :=
              intervalIntegral.abs_integral_le_integral_abs hle_node
          _ ≤ ∫ s in dyadicNode t n k..dyadicNode t n (k + 1), fexp s :=
              intervalIntegral.integral_mono_on hle_node hsub_int.abs hexp_int fun s hs ↦
                hg_exp_bdd s ⟨hk_mem.1.trans hs.1, hs.2.trans hk1_mem.2⟩
      have hsum_int :
          ∑ k ∈ Finset.range (2 ^ n),
              ∫ s in dyadicNode t n k..dyadicNode t n (k + 1), fexp s =
            ∫ s in (0 : ℝ)..t, fexp s := by
        have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := 2 ^ n) fun k _ ↦
          hfexp_cont.intervalIntegrable (μ := volume) (dyadicNode t n k) (dyadicNode t n (k + 1))
        rwa [dyadicNode_zero, dyadicNode_two_pow] at hsum
      have hcalc_int : ∫ s in (0 : ℝ)..t, fexp s = Real.exp (L * t) - 1 := by
        have hP : ∀ s ∈ uIcc 0 t,
            HasDerivAt (fun r ↦ -Real.exp (L * (t - r))) (fexp s) s :=
          fun s _ ↦ ((show HasDerivAt (fun r ↦ L * (t - r)) (-L) s by
            simpa using ((hasDerivAt_id s).const_sub t).const_mul L).exp.neg).congr_deriv
            (by simp only [fexp]; ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP
          hfexp_cont.continuousOn.intervalIntegrable]
        simp only [sub_self, sub_zero, mul_zero, Real.exp_zero]
        ring
      calc ∑ k ∈ Finset.range (2 ^ n), |c n k|
          ≤ ∑ k ∈ Finset.range (2 ^ n),
              |ε| * ∫ s in dyadicNode t n k..dyadicNode t n (k + 1), fexp s :=
            Finset.sum_le_sum hterm_le
        _ = |ε| * ∑ k ∈ Finset.range (2 ^ n),
              ∫ s in dyadicNode t n k..dyadicNode t n (k + 1), fexp s :=
            (Finset.mul_sum _ _ _).symm
        _ = |ε| * (Real.exp (L * t) - 1) := by rw [hsum_int, hcalc_int]
    have hHK_nn : 0 ≤ H * K := mul_nonneg hH0.le hK0.le
    have hterm_nn (k : ℕ) (hk : k ∈ Finset.range (2 ^ n)) :
        0 ≤ |c n k| * (dyadicNode t n k) ^ (H * K) :=
      mul_nonneg (abs_nonneg _)
        (Real.rpow_nonneg (dyadicNode_mem_Icc ht.1 n (Finset.mem_range.mp hk).le).1 _)
    have hpow_sum_nn : 0 ≤ ∑ k ∈ Finset.range (2 ^ n), |c n k| * t ^ (H * K) :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (Real.rpow_nonneg ht.1 _)
    have hfirst_nn : 0 ≤ |ε| * t ^ (H * K) := by positivity
    calc eLpNorm (D n) 2 P
        ≤ eLpNorm (fun ω ↦ ε • W t.toNNReal ω) 2 P +
            eLpNorm (∑ k ∈ Finset.range (2 ^ n),
              fun ω ↦ (c n k) • W (dyadicNode t n k).toNNReal ω) 2 P := by
          rw [hD_eq]; exact eLpNorm_add_le one_le_two
      _ ≤ ENNReal.ofReal (|ε| * t ^ (H * K)) +
            ∑ k ∈ Finset.range (2 ^ n),
              eLpNorm (fun ω ↦ (c n k) • W (dyadicNode t n k).toNNReal ω) 2 P := by
          refine add_le_add ?_ (eLpNorm_sum_le one_le_two)
          rw [hterm_eLp t.toNNReal ε, Real.coe_toNNReal t ht.1]
      _ = ENNReal.ofReal (|ε| * t ^ (H * K)) +
            ∑ k ∈ Finset.range (2 ^ n),
              ENNReal.ofReal (|c n k| * (dyadicNode t n k) ^ (H * K)) := by
          congr 1
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk_nn : 0 ≤ dyadicNode t n k :=
            (dyadicNode_mem_Icc ht.1 n (Finset.mem_range.mp hk).le).1
          rw [hterm_eLp (dyadicNode t n k).toNNReal (c n k), Real.coe_toNNReal _ hk_nn]
      _ ≤ ENNReal.ofReal (|ε| * t ^ (H * K)) +
            ENNReal.ofReal (∑ k ∈ Finset.range (2 ^ n), |c n k| * t ^ (H * K)) := by
          refine add_le_add le_rfl ?_
          rw [← ENNReal.ofReal_sum_of_nonneg hterm_nn]
          refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun k hk ↦ ?_)
          have hk_mem := dyadicNode_mem_Icc ht.1 n (Finset.mem_range.mp hk).le
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hk_mem.1 hk_mem.2 hHK_nn) (abs_nonneg _)
      _ ≤ ENNReal.ofReal (|ε| * Real.exp (L * t) * t ^ (H * K)) := by
          rw [← ENNReal.ofReal_add hfirst_nn hpow_sum_nn]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Finset.sum_mul]
          have hmul := mul_le_mul_of_nonneg_right hc_sum (Real.rpow_nonneg ht.1 (H * K))
          linarith
  let Y : Ω → ℝ := fun ω ↦ X t ω - limitingODE x₀ θ t
  have hY_meas : AEStronglyMeasurable Y P :=
    ((hX.aemeasurable t ht).sub_const _).aestronglyMeasurable
  have hD_tendsto : ∀ᵐ ω ∂P, Tendsto (fun n ↦ D n ω) atTop (𝓝 (Y ω)) := by
    filter_upwards [hW.ae_continuous, hdu_ae] with ω hWc hXdu
    have htend := tendsto_dyadicRiemannSum ht.1 hg_int hg_bdd
      (hWc.comp continuous_real_toNNReal).continuousOn
    have hD_eq : (fun n ↦ D n ω) = fun n ↦
        ε * W t.toNNReal ω +
          ε * ∑ k ∈ Finset.range (2 ^ n),
            (∫ s in dyadicNode t n k..dyadicNode t n (k + 1), g s) *
              W (dyadicNode t n k).toNNReal ω := funext fun n ↦ by
      simp only [D, c, Finset.mul_sum, mul_assoc]
    have hlim_eq : Y ω = ε * W t.toNNReal ω + ε * ∫ s in (0 : ℝ)..t, g s * W s.toNNReal ω := by
      dsimp only [Y]
      rw [hXdu t ht, linearBifbmSDESolution_apply]
      dsimp only [g]
      ring
    rw [hD_eq, hlim_eq]
    exact tendsto_const_nhds.add (htend.const_mul ε)
  have hlint_D (n : ℕ) :
      ∫⁻ ω, ‖D n ω‖ₑ ^ (2 : ℝ) ∂P ≤
        ENNReal.ofReal (Real.exp (2 * L * t) * ε ^ 2 * t ^ (2 * H * K)) := by
    have hpow_eq : eLpNorm (D n) 2 P ^ (2 : ℝ) = ∫⁻ ω, ‖D n ω‖ₑ ^ (2 : ℝ) ∂P := by
      simpa using eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) two_ne_zero (hD_meas n)
    have hprod_nn : 0 ≤ |ε| * Real.exp (L * t) * t ^ (H * K) := by positivity
    rw [← hpow_eq]
    calc eLpNorm (D n) 2 P ^ (2 : ℝ)
        ≤ (ENNReal.ofReal (|ε| * Real.exp (L * t) * t ^ (H * K))) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow (heLp_D n) (by norm_num)
      _ = ENNReal.ofReal ((|ε| * Real.exp (L * t) * t ^ (H * K)) ^ 2) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hprod_nn (by norm_num), Real.rpow_two]
      _ = ENNReal.ofReal (Real.exp (2 * L * t) * ε ^ 2 * t ^ (2 * H * K)) := by
          congr 1
          have ht_sq : (t ^ (H * K)) ^ 2 = t ^ (2 * H * K) := by
            rw [← Real.rpow_two (t ^ (H * K)), ← Real.rpow_mul ht.1]
            congr 1; ring
          have hexp_sq : (Real.exp (L * t)) ^ 2 = Real.exp (2 * L * t) := by
            rw [← Real.exp_nat_mul]; push_cast; ring_nf
          rw [mul_pow, mul_pow, sq_abs, hexp_sq, ht_sq]
          ring
  have hlint_Y :
      ∫⁻ ω, ‖Y ω‖ₑ ^ (2 : ℝ) ∂P ≤
        ENNReal.ofReal (Real.exp (2 * L * t) * ε ^ 2 * t ^ (2 * H * K)) := by
    have hle_liminf :
        ∫⁻ ω, ‖Y ω‖ₑ ^ (2 : ℝ) ∂P ≤
          liminf (fun n ↦ ∫⁻ ω, ‖D n ω‖ₑ ^ (2 : ℝ) ∂P) atTop := by
      have hcongr :
          (fun ω ↦ ‖Y ω‖ₑ ^ (2 : ℝ)) =ᵐ[P]
            fun ω ↦ liminf (fun n ↦ ‖D n ω‖ₑ ^ (2 : ℝ)) atTop := by
        filter_upwards [hD_tendsto] with ω hω
        have htend_enorm :
            Tendsto (fun n ↦ ‖D n ω‖ₑ ^ (2 : ℝ)) atTop (𝓝 (‖Y ω‖ₑ ^ (2 : ℝ))) :=
          ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt.tendsto.comp
            (continuous_eNorm.continuousAt.tendsto.comp hω))
        exact htend_enorm.liminf_eq.symm
      rw [lintegral_congr_ae hcongr]
      exact lintegral_liminf_le' fun n ↦ (hD_meas n).aemeasurable.eNorm.pow_const 2
    exact hle_liminf.trans (liminf_le_of_frequently_le' (Frequently.of_forall hlint_D))
  have heLp_Y_sq :
      eLpNorm Y 2 P ^ (2 : ℝ) = ∫⁻ ω, ‖Y ω‖ₑ ^ (2 : ℝ) ∂P := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) two_ne_zero hY_meas
  have hY_memLp : MemLp Y 2 P := by
    rw [memLp_iff]
    by_contra htop
    have hnot : eLpNorm Y 2 P = ⊤ := eq_top_iff.mpr (not_lt.mp htop)
    have hpow_top : eLpNorm Y 2 P ^ (2 : ℝ) = ⊤ := by rw [hnot]; simp
    rw [← heLp_Y_sq, hpow_top] at hlint_Y
    exact ENNReal.ofReal_lt_top.not_ge hlint_Y
  have hY_sq_int : Integrable (fun ω ↦ (Y ω) ^ 2) P := hY_memLp.integrable_sq
  have hlint_eq : ENNReal.ofReal (∫ ω, (Y ω) ^ 2 ∂P) = ∫⁻ ω, ‖Y ω‖ₑ ^ (2 : ℝ) ∂P := by
    rw [ofReal_integral_eq_lintegral_ofReal hY_sq_int (.of_forall fun ω ↦ sq_nonneg _)]
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hrhs_nn : 0 ≤ Real.exp (2 * L * t) * ε ^ 2 * t ^ (2 * H * K) := by positivity
  have hint_t_le :
      ∫ ω, (Y ω) ^ 2 ∂P ≤ Real.exp (2 * L * t) * ε ^ 2 * t ^ (2 * H * K) := by
    rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nn, hlint_eq]
    exact hlint_Y
  have hT_mon :
      Real.exp (2 * L * t) * ε ^ 2 * t ^ (2 * H * K) ≤
        Real.exp (2 * L * T) * ε ^ 2 * T ^ (2 * H * K) :=
    mul_le_mul
      (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))) (sq_nonneg ε))
      (Real.rpow_le_rpow ht.1 ht.2 (by positivity))
      (Real.rpow_nonneg ht.1 _) (by positivity)
  exact ⟨hY_memLp, hint_t_le.trans hT_mon⟩

/-- Unconditional supremum $L^2(P)$ deviation bound on `[0, T]`:
`sup_{0 ≤ t ≤ T} E[(X_t - x_t)^2] ≤ exp(2 L T) ε^2 T^{2 H K}`. -/
theorem sSup_integral_sub_limitingODE_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {H K x₀ ε T L : ℝ} {θ : ℝ → ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X : ℝ → Ω → ℝ}
    (hH0 : 0 < H) (hK0 : 0 < K) (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hθ_meas : AEStronglyMeasurable θ (volume.restrict (Icc 0 T)))
    (hθ_bdd : ∀ s ∈ Icc 0 T, |θ s| ≤ L)
    (hW : IsBifractionalBrownianMotion H K W P)
    (hX : IsLinearBifbmSDESolution x₀ ε T θ W P X) :
    sSup ((fun t : ℝ ↦ ∫ ω, (X t ω - limitingODE x₀ θ t) ^ 2 ∂P) '' Icc 0 T) ≤
      Real.exp (2 * L * T) * ε ^ 2 * T ^ (2 * H * K) := by
  refine csSup_le ⟨_, ⟨0, left_mem_Icc.mpr hT, rfl⟩⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact (integral_sub_limitingODE_sq_le hH0 hK0 hT hL hθ_meas hθ_bdd hW hX t ht).2

end Papers.arxiv_2406_07889
