module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Logachov, O. Logachova, A. Yambartsev,
   "Moderate, large and super large deviations principles for Poisson process with uniform
   catastrophes", arXiv:2411.19255, https://arxiv.org/abs/2411.19255, DOI:
   https://doi.org/10.46298/cm.14900. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19255.RegimesAndRates
public import PaperLib.Probability.LargeDeviations.GartnerEllis

import TauCeti.Data.EReal.Operations

/-!
# Local-to-Full LDP Upgrade, Tail-to-LDP Master Theorem, Rate Regularity, and Lemma 4.3

This module formalizes the rate-function regularity, variational bounds, local-to-global large
deviation machinery, and Poisson-increment large deviation principle in Logachov, Logachova, and
Yambartsev (`arXiv:2411.19255`, `cimart.tex:160-164, 619-623, 670-708, 760, 796-811`):

1. **Standard implication `LLDP and ET ⇒ LDP` (`cimart.tex:160-164`, Dembo–Zeitouni Lemma 4.1.23)**:
   `SatisfiesLLDP.lowerSemicontinuous`, `SatisfiesLLDP.hasWeakLDP`, `hasWeakLDP_of_satisfiesLLDP`,
   `satisfiesLDP_of_satisfiesLLDP_of_isExpTight`.
2. **Master Tail-to-LLDP-ET-LDP Theorem for Nonnegative Families (`cimart.tex:681-707, 760`)**:
   `isExpTight_of_nonneg_tail_bounds`, `satisfiesLLDP_of_nonneg_tail_bounds`,
   `hasLDP_of_nonneg_tail_bounds`, `satisfiesLDP_of_nonneg_tail_bounds`.
3. **Regularity and Variational Bounds for `moderateRate`, `superRate`, and `linearRate`**:
   `isGoodRateFunction_moderateRate`, `isGoodRateFunction_superRate`,
   `isGoodRateFunction_linearRate`, `linearRate_le_variational_of_mem_Ioc`,
   `linearRate_variational_eq_of_le`, `linearRate_variational_eq_of_ge`.
4. **Lemma 4.3 (`\label{l5.3}`, `cimart.tex:796-811`)**:
   `gartnerEllisRate_poisson_cgf_eq_poissonIncrementRate`,
   `isGoodRateFunction_poissonIncrementRate`, `lemma_5_3_poisson_increment_hasLDP`,
   `lemma_5_3_poisson_increment_ldp`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_19255

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

variable {Ω : Type*}

/-! ### Section 1: Standard Implication `LLDP and ET ⇒ LDP` (`cimart.tex:160-164`) -/

/-- Any rate function `I : ℝ → ℝ≥0∞` governing a local large deviation principle (`SatisfiesLLDP`)
is automatically lower semicontinuous. -/
theorem SatisfiesLLDP.lowerSemicontinuous [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} {I : ℝ → ℝ≥0∞} (h : SatisfiesLLDP P Y ψ I) :
    LowerSemicontinuous I := by
  rw [lowerSemicontinuous_iff]
  intro x y hy
  have hy_ereal : -(I x : EReal) < -(y : EReal) :=
    EReal.neg_lt_neg_iff.mpr (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hy)
  have hev := (tendsto_order.mp (h.local_limsup x)).2 (-(y : EReal)) hy_ereal
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε₀, hε₀, hspec⟩ := hev
  let ε : ℝ := ε₀ / 2
  have hε : 0 < ε := half_pos hε₀
  have hbound : limsup (fun T : ℝ ↦ ((invNormSpeed ψ T : ℝ) : EReal) *
      ENNReal.log (P {ω | Y T ω ∈ Metric.ball x ε})) atTop < -(y : EReal) :=
    hspec (by rw [Real.dist_eq, sub_zero, abs_of_pos hε]; exact half_lt_self hε₀) hε
  filter_upwards [Metric.ball_mem_nhds x (half_pos hε)] with x' hx'
  have hle : -(I x' : EReal) ≤ limsup (fun T : ℝ ↦ ((invNormSpeed ψ T : ℝ) : EReal) *
      ENNReal.log (P {ω | Y T ω ∈ Metric.ball x ε})) atTop := by
    refine le_of_tendsto (h.local_limsup x') ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hε)] with δ hδ
    have hsub : Metric.ball x' δ ⊆ Metric.ball x ε := fun z hz ↦ by
      rw [Metric.mem_ball] at hx' hz ⊢; linarith [dist_triangle z x' x, hδ.2]
    refine limsup_le_limsup (Eventually.of_forall fun T ↦ ?_)
    exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono (preimage_mono hsub)))
      (by exact_mod_cast (invNormSpeed ψ T).coe_nonneg)
  exact EReal.coe_ennreal_lt_coe_ennreal_iff.mp (EReal.neg_lt_neg_iff.mp (hle.trans_lt hbound))

/-- Definition 2.1 (`SatisfiesLLDP`) implies the canonical weak large deviation principle
`TauCeti.Probability.HasWeakLDP` on the pushforward laws `P.map (Y T)`. -/
theorem SatisfiesLLDP.hasWeakLDP [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} (hY : ∀ T, Measurable (Y T)) {ψ : ℝ → ℝ} {I : ℝ → ℝ≥0∞}
    (h : SatisfiesLLDP P Y ψ I) :
    TauCeti.Probability.HasWeakLDP atTop (invNormSpeed ψ) (fun T : ℝ ↦ P.map (Y T)) I where
  lowerSemicontinuous := h.lowerSemicontinuous
  lower_bound G hG := by
    have heq : (fun T : ℝ ↦ ((invNormSpeed ψ T : ℝ) : EReal) * ENNReal.log (P.map (Y T) G)) =
        (fun T : ℝ ↦ ((invNormSpeed ψ T : ℝ) : EReal) * ENNReal.log (P {ω | Y T ω ∈ G})) := by
      funext T; rw [Measure.map_apply (hY T) hG.measurableSet]; rfl
    rw [heq, EReal.neg_le, sInf_image, EReal.coe_ennreal_iInf]
    simp_rw [EReal.coe_ennreal_iInf, le_iInf_iff, EReal.neg_le]
    intro x hxG
    obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.mp hG x hxG
    refine le_of_tendsto (h.local_liminf x) ?_
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    have hsub : Metric.ball x ε ⊆ G := (Metric.ball_subset_ball hε.2.le).trans hball
    exact liminf_le_liminf (Eventually.of_forall fun T ↦ mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone (measure_mono (preimage_mono hsub)))
      (by exact_mod_cast (invNormSpeed ψ T).coe_nonneg))
  upper_bound K hK := by
    refine EReal.le_of_forall_lt_iff_le.1 fun r hr ↦ ?_
    have hball : ∀ x : K, ∃ ε : ℝ, 0 < ε ∧ limsup (fun T : ℝ ↦ ((invNormSpeed ψ T : ℝ) : EReal) *
        ENNReal.log (P.map (Y T) (Metric.ball (x : ℝ) ε))) atTop ≤ (r : EReal) := by
      intro ⟨x, hxK⟩
      have hxr : -(I x : EReal) < (r : EReal) :=
        (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
          (sInf_le (mem_image_of_mem I hxK)))).trans_lt hr
      have hev := (tendsto_order.mp (h.local_limsup x)).2 (r : EReal) hxr
      obtain ⟨ε, hε_bound, hε_pos⟩ := (hev.and self_mem_nhdsWithin).exists
      refine ⟨ε, hε_pos, ?_⟩
      have heq : (fun T : ℝ ↦ ((invNormSpeed ψ T : ℝ) : EReal) *
          ENNReal.log (P.map (Y T) (Metric.ball x ε))) =
          (fun T : ℝ ↦ ((invNormSpeed ψ T : ℝ) : EReal) *
            ENNReal.log (P {ω | Y T ω ∈ Metric.ball x ε})) := by
        funext T; rw [Measure.map_apply (hY T) Metric.isOpen_ball.measurableSet]; rfl
      rw [heq]; exact hε_bound.le
    choose ε hε_pos hε_bound using hball
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K ↦ Metric.ball (x : ℝ) (ε x))
      (fun _ ↦ Metric.isOpen_ball)
      (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hε_pos ⟨x, hx⟩)⟩)
    refine ((limsup_le_limsup (Eventually.of_forall fun T ↦ mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone (measure_mono hs))
      (by exact_mod_cast (invNormSpeed ψ T).coe_nonneg))).trans_eq
      (TauCeti.Probability.limsup_mul_log_measure_biUnion_finset
        (tendsto_invNormSpeed_zero h.tendsto_ψ) (eventually_invNormSpeed_pos h.tendsto_ψ)
        (fun T : ℝ ↦ P.map (Y T)) s (fun x : K ↦ Metric.ball (x : ℝ) (ε x)))).trans ?_
    exact Finset.sup_le fun x _ ↦ hε_bound x

/-- Functional alias for `SatisfiesLLDP.hasWeakLDP`. -/
theorem hasWeakLDP_of_satisfiesLLDP [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} (hY : ∀ T, Measurable (Y T)) {ψ : ℝ → ℝ} {I : ℝ → ℝ≥0∞}
    (h : SatisfiesLLDP P Y ψ I) :
    TauCeti.Probability.HasWeakLDP atTop (invNormSpeed ψ) (fun T : ℝ ↦ P.map (Y T)) I :=
  h.hasWeakLDP hY

/-- **Standard implication `LLDP and ET ⇒ LDP` (`cimart.tex:160-164`, `\cite[Lemma 4.1.23]{DZ}`)**:
If a family of real random variables `Y T` satisfies the local large deviation principle
(`SatisfiesLLDP P Y ψ I`) and is exponentially tight (`IsExpTight P Y ψ`), then `I` is a good
rate function and `Y T` satisfies the full large deviation principle (`SatisfiesLDP P Y ψ I`). -/
theorem satisfiesLDP_of_satisfiesLLDP_of_isExpTight [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} (hY : ∀ T, Measurable (Y T)) {ψ : ℝ → ℝ} {I : ℝ → ℝ≥0∞}
    (hLLDP : SatisfiesLLDP P Y ψ I) (hET : IsExpTight P Y ψ) :
    SatisfiesLDP P Y ψ I := by
  have hw := hLLDP.hasWeakLDP hY
  have ht := (isExpTight_iff_isExponentiallyTight hY ψ).mp hET
  exact satisfiesLDP_of_hasLDP hY hLLDP.tendsto_ψ
    (hw.isGoodRateFunction_of_isExponentiallyTight ht)
    (hw.hasLDP_of_isExponentiallyTight (tendsto_invNormSpeed_zero hLLDP.tendsto_ψ) ht)

/-! ### Section 2: Master Tail-to-LLDP-ET-LDP Theorem for Nonnegative Families -/

/-- Logarithmic lower-limit difference lemma: if `a T ≤ b T + c T` eventually, `liminf` of the
scaled log of `a T` is at least `r`, and `limsup` of the scaled log of `c T` is strictly below `r`,
then `liminf` of the scaled log of `b T` is at least `r` (`cimart.tex:684-703`). -/
private theorem le_liminf_mul_log_of_le_add {ψ : ℝ → ℝ} (hψ : Tendsto ψ atTop atTop)
    {a b c : ℝ → ℝ≥0∞} (hle : ∀ᶠ T : ℝ in atTop, a T ≤ b T + c T) {r : ℝ}
    (ha : (r : EReal) ≤
      liminf (fun T : ℝ ↦ ((invNormSpeed ψ T : ℝ) : EReal) * ENNReal.log (a T)) atTop)
    (hc : limsup (fun T : ℝ ↦ ((invNormSpeed ψ T : ℝ) : EReal) * ENNReal.log (c T)) atTop <
      (r : EReal)) :
    (r : EReal) ≤
      liminf (fun T : ℝ ↦ ((invNormSpeed ψ T : ℝ) : EReal) * ENNReal.log (b T)) atTop := by
  refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz ↦ ?_
  obtain ⟨z₁, hmax_z₁, hz₁_r⟩ := EReal.exists_between_coe_real (max_lt hc hz)
  have hc₁ := (max_lt_iff.mp hmax_z₁).1
  have hzz₁ : z < z₁ := EReal.coe_lt_coe_iff.mp (max_lt_iff.mp hmax_z₁).2
  have hz₁r : z₁ < r := EReal.coe_lt_coe_iff.mp hz₁_r
  let z' : ℝ := (z₁ + r) / 2
  have hz₁z' : z₁ < z' := by dsimp [z']; linarith
  have hz'r : (z' : EReal) < (r : EReal) := EReal.coe_lt_coe_iff.mpr (by dsimp [z']; linarith)
  have hlog2 : Tendsto (fun T : ℝ ↦ (invNormSpeed ψ T : ℝ) * Real.log 2) atTop (𝓝 0) := by
    simpa using (NNReal.tendsto_coe.2 (tendsto_invNormSpeed_zero hψ)).mul_const (Real.log 2)
  have hev_log2 : ∀ᶠ T : ℝ in atTop, (invNormSpeed ψ T : ℝ) * Real.log 2 < (z' - z₁) / 2 :=
    (tendsto_order.1 hlog2).2 _ (by linarith)
  refine le_liminf_of_le (h := ?_)
  filter_upwards [hle, eventually_lt_of_lt_liminf (hz'r.trans_le ha),
    eventually_lt_of_limsup_lt hc₁, hev_log2] with T hT haT hcT h2T
  set c_T : ℝ := (invNormSpeed ψ T : ℝ) * Real.log 2
  set b_T : EReal := ((invNormSpeed ψ T : ℝ) : EReal) * ENNReal.log (b T)
  set d_T : EReal := ((invNormSpeed ψ T : ℝ) : EReal) * ENNReal.log (c T)
  have hmax : (z' : EReal) < (c_T : EReal) + max b_T d_T :=
    haT.trans_le ((mul_le_mul_of_nonneg_left (ENNReal.log_monotone hT)
      (by exact_mod_cast (invNormSpeed ψ T).coe_nonneg)).trans
      (TauCeti.Probability.mul_log_add_le_coe_add_max (invNormSpeed ψ T) (b T) (c T)))
  rcases le_total b_T d_T with hbd | hdb
  · rw [max_eq_right hbd] at hmax
    have hbad : (c_T : EReal) + d_T < (z' : EReal) := by
      refine (add_le_add (EReal.coe_le_coe_iff.2 h2T.le) hcT.le).trans_lt ?_
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith
    exact absurd (hmax.trans hbad) (lt_irrefl _)
  · rw [max_eq_left hdb] at hmax
    have hgood : (c_T : EReal) + (z : EReal) < (z' : EReal) := by
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith
    exact le_of_not_gt fun hcontr ↦
      not_le_of_gt (hgood.trans hmax) (add_le_add_right hcontr.le (c_T : EReal))

/-- For any eventually nonnegative family `Y T` whose right-tail upper limits are bounded by `-I(x)`
where `I(x) = g(x) → ∞` as `x → ∞`, `Y T` is exponentially tight (`cimart.tex:707`). -/
theorem isExpTight_of_nonneg_tail_bounds [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (hnonneg : ∀ᶠ T : ℝ in atTop, ∀ ω, 0 ≤ Y T ω)
    {I : ℝ → ℝ≥0∞} {g : ℝ → ℝ} (hI_nonneg : ∀ x ≥ 0, I x = ENNReal.ofReal (g x))
    (hg_top : Tendsto g atTop atTop)
    (htail_upper : ∀ x > 0, limsup (fun T : ℝ ↦
      ((invNormSpeed ψ T : ℝ) : EReal) * ENNReal.log (P {ω | x ≤ Y T ω})) atTop ≤
      -(I x : EReal)) :
    IsExpTight P Y ψ := by
  rw [isExpTight_def]; intro c
  obtain ⟨R, hR_pos, hR_ge⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (hg_top.eventually_ge_atTop ((c : ℝ) + 1))).exists
  refine ⟨Icc 0 R, isCompact_Icc, ?_⟩
  have hle : limsup (fun T : ℝ ↦ ((invNormSpeed ψ T : ℝ) : EReal) *
      ENNReal.log (P {ω | Y T ω ∉ Icc 0 R})) atTop ≤
      limsup (fun T : ℝ ↦ ((invNormSpeed ψ T : ℝ) : EReal) *
        ENNReal.log (P {ω | R ≤ Y T ω})) atTop := by
    refine limsup_le_limsup ?_
    filter_upwards [hnonneg] with T hT
    refine mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono fun ω hω ↦ ?_))
      (by exact_mod_cast (invNormSpeed ψ T).coe_nonneg)
    simp only [mem_ofPred_eq, mem_Icc, not_and] at hω ⊢
    exact (not_le.mp (hω (hT ω))).le
  have hgR_nonneg : 0 ≤ g R := by linarith [c.coe_nonneg]
  have hIR : -(I R : EReal) = ((-g R : ℝ) : EReal) := by
    rw [hI_nonneg R hR_pos.le, EReal.coe_ennreal_ofReal, max_eq_left hgR_nonneg, EReal.coe_neg]
  refine (hle.trans (htail_upper R hR_pos)).trans_lt ?_
  rw [hIR, ← EReal.coe_neg, EReal.coe_lt_coe_iff]; linarith

/-- **Master Tail-to-LLDP Theorem for Nonnegative Families (`cimart.tex:681-705, 760`)**:
If `Y T` is eventually nonnegative and its right tails `P(Y_T ≥ x)` (`x > 0`) have matching scaled
logarithmic upper and lower limits `-I(x) = -g(x)`, where `g` is continuous and strictly increasing
on `[0, ∞)` with `g(0) = 0` and `I(x) = ∞` for `x < 0`, then `Y T` satisfies the local large
deviation principle (`SatisfiesLLDP P Y ψ I`). -/
theorem satisfiesLLDP_of_nonneg_tail_bounds [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (hψ : Tendsto ψ atTop atTop)
    (hnonneg : ∀ᶠ T : ℝ in atTop, ∀ ω, 0 ≤ Y T ω)
    {I : ℝ → ℝ≥0∞} {g : ℝ → ℝ} (hI_neg : ∀ x < 0, I x = ∞)
    (hI_nonneg : ∀ x ≥ 0, I x = ENNReal.ofReal (g x)) (hg0 : g 0 = 0)
    (hg_cont : ContinuousOn g (Ici 0)) (hg_mono : StrictMonoOn g (Ici 0))
    (htail_upper : ∀ x > 0, limsup (fun T : ℝ ↦
      ((invNormSpeed ψ T : ℝ) : EReal) * ENNReal.log (P {ω | x ≤ Y T ω})) atTop ≤ -(I x : EReal))
    (htail_lower : ∀ x > 0, -(I x : EReal) ≤ liminf (fun T : ℝ ↦
      ((invNormSpeed ψ T : ℝ) : EReal) * ENNReal.log (P {ω | x ≤ Y T ω})) atTop) :
    SatisfiesLLDP P Y ψ I := by
  have hg_nonneg : ∀ x ≥ 0, 0 ≤ g x := fun x hx ↦
    (eq_or_lt_of_le hx).elim (fun h ↦ h ▸ hg0.ge)
      (fun hpos ↦ hg0 ▸ (hg_mono (mem_Ici.mpr le_rfl) hx hpos).le)
  have hI_ereal : ∀ x ≥ 0, -(I x : EReal) = ((-g x : ℝ) : EReal) := fun x hx ↦ by
    rw [hI_nonneg x hx, EReal.coe_ennreal_ofReal, max_eq_left (hg_nonneg x hx), EReal.coe_neg]
  have hboth : ∀ x : ℝ,
      Tendsto (fun ε : ℝ ↦ limsup (fun T : ℝ ↦ ((invNormSpeed ψ T : ℝ) : EReal) *
        ENNReal.log (P {ω | Y T ω ∈ Metric.ball x ε})) atTop) (𝓝[>] 0) (𝓝 (-(I x : EReal))) ∧
      Tendsto (fun ε : ℝ ↦ liminf (fun T : ℝ ↦ ((invNormSpeed ψ T : ℝ) : EReal) *
        ENNReal.log (P {ω | Y T ω ∈ Metric.ball x ε})) atTop) (𝓝[>] 0) (𝓝 (-(I x : EReal))) := by
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [hI_neg x hx, EReal.coe_ennreal_top, EReal.neg_top]
      have hev_bot : ∀ᶠ ε : ℝ in 𝓝[>] 0, (fun T : ℝ ↦ ((invNormSpeed ψ T : ℝ) : EReal) *
          ENNReal.log (P {ω | Y T ω ∈ Metric.ball x ε})) =ᶠ[atTop] fun _ ↦ (⊥ : EReal) := by
        filter_upwards [Ioo_mem_nhdsGT (neg_pos.mpr hx)] with ε hε
        filter_upwards [hnonneg, eventually_invNormSpeed_pos hψ] with T hT hpos
        have hemp : {ω | Y T ω ∈ Metric.ball x ε} = ∅ := by
          ext ω; simp only [mem_ofPred_eq, Metric.mem_ball, Real.dist_eq, mem_empty_iff_false,
            iff_false, not_lt]
          have h0 := hT ω; rw [abs_of_pos (by linarith [hε.1])]; linarith [hε.2]
        rw [hemp, measure_empty, ENNReal.log_zero]
        exact EReal.mul_bot_of_pos (EReal.coe_pos.mpr (NNReal.coe_pos.mpr hpos))
      exact ⟨tendsto_const_nhds.congr' (hev_bot.mono fun _ hε ↦ by
        dsimp only; rw [limsup_congr hε, limsup_const_bot]),
        tendsto_const_nhds.congr' (hev_bot.mono fun _ hε ↦ by
          dsimp only; rw [liminf_congr hε, liminf_const])⟩
    · rw [hI_ereal 0 le_rfl, hg0, neg_zero, EReal.coe_zero]
      have hev_zero : ∀ᶠ ε : ℝ in 𝓝[>] 0,
          limsup (fun T : ℝ ↦ ((invNormSpeed ψ T : ℝ) : EReal) *
            ENNReal.log (P {ω | Y T ω ∈ Metric.ball 0 ε})) atTop = 0 ∧
          liminf (fun T : ℝ ↦ ((invNormSpeed ψ T : ℝ) : EReal) *
            ENNReal.log (P {ω | Y T ω ∈ Metric.ball 0 ε})) atTop = 0 := by
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have hsup_le : limsup (fun T : ℝ ↦ ((invNormSpeed ψ T : ℝ) : EReal) *
            ENNReal.log (P {ω | Y T ω ∈ Metric.ball 0 ε})) atTop ≤ 0 := by
          refine (limsup_le_limsup (Eventually.of_forall fun T ↦ ?_)).trans_eq (limsup_const 0)
          have hlog : ENNReal.log (P {ω | Y T ω ∈ Metric.ball 0 ε}) ≤ 0 := by
            simpa using ENNReal.log_monotone (prob_le_one (μ := P))
          exact (mul_le_mul_of_nonneg_left hlog
            (by exact_mod_cast (invNormSpeed ψ T).coe_nonneg)).trans_eq (mul_zero _)
        have hinf_ge : (0 : EReal) ≤ liminf (fun T : ℝ ↦ ((invNormSpeed ψ T : ℝ) : EReal) *
            ENNReal.log (P {ω | Y T ω ∈ Metric.ball 0 ε})) atTop := by
          refine le_liminf_mul_log_of_le_add hψ (a := fun _ ↦ P univ)
            (b := fun T ↦ P {ω | Y T ω ∈ Metric.ball 0 ε})
            (c := fun T ↦ P {ω | ε ≤ Y T ω}) ?_ (by simp [measure_univ]) ?_
          · filter_upwards [hnonneg] with T hT
            refine (measure_mono fun ω _ ↦ ?_).trans (measure_union_le _ _)
            simp only [mem_union, mem_ofPred_eq, Metric.mem_ball, Real.dist_eq, sub_zero,
              abs_of_nonneg (hT ω)]
            exact lt_or_ge (Y T ω) ε
          · refine (htail_upper ε hε).trans_lt ?_
            rw [hI_ereal ε hε.le, EReal.coe_lt_coe_iff, neg_lt_zero, ← hg0]
            exact hg_mono (mem_Ici.mpr le_rfl) hε.le hε
        have hle_sup : liminf (fun T : ℝ ↦ ((invNormSpeed ψ T : ℝ) : EReal) *
            ENNReal.log (P {ω | Y T ω ∈ Metric.ball 0 ε})) atTop ≤
            limsup (fun T : ℝ ↦ ((invNormSpeed ψ T : ℝ) : EReal) *
              ENNReal.log (P {ω | Y T ω ∈ Metric.ball 0 ε})) atTop := liminf_le_limsup
        exact ⟨le_antisymm hsup_le (hinf_ge.trans hle_sup),
          le_antisymm (hle_sup.trans hsup_le) hinf_ge⟩
      exact ⟨tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.1.symm),
        tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.2.symm)⟩
    · rw [hI_ereal x hx.le]
      have hcont_x : ContinuousAt g x := (hg_cont x hx.le).continuousAt (Ici_mem_nhds hx)
      have hlim_left : Tendsto (fun ε : ℝ ↦ ((-g (x - ε / 2) : ℝ) : EReal))
          (𝓝[>] 0) (𝓝 ((-g x : ℝ) : EReal)) := by
        refine EReal.tendsto_coe.mpr (Tendsto.neg ?_)
        have hc : Continuous (fun ε : ℝ ↦ x - ε / 2) := by fun_prop
        exact (hcont_x.tendsto.comp (by simpa using hc.tendsto 0)).mono_left nhdsWithin_le_nhds
      have hlim_right : Tendsto (fun ε : ℝ ↦ ((-g (x - ε) : ℝ) : EReal))
          (𝓝[>] 0) (𝓝 ((-g x : ℝ) : EReal)) := by
        refine EReal.tendsto_coe.mpr (Tendsto.neg ?_)
        have hc : Continuous (fun ε : ℝ ↦ x - ε) := by fun_prop
        exact (hcont_x.tendsto.comp (by simpa using hc.tendsto 0)).mono_left nhdsWithin_le_nhds
      have hev_bounds : ∀ᶠ ε : ℝ in 𝓝[>] 0,
          ((-g (x - ε / 2) : ℝ) : EReal) ≤ liminf (fun T : ℝ ↦ ((invNormSpeed ψ T : ℝ) : EReal) *
            ENNReal.log (P {ω | Y T ω ∈ Metric.ball x ε})) atTop ∧
          limsup (fun T : ℝ ↦ ((invNormSpeed ψ T : ℝ) : EReal) *
            ENNReal.log (P {ω | Y T ω ∈ Metric.ball x ε})) atTop ≤ ((-g (x - ε) : ℝ) : EReal) := by
        filter_upwards [Ioo_mem_nhdsGT hx] with ε hε
        have hxε : 0 < x - ε := sub_pos.mpr hε.2
        have hxε2 : 0 < x - ε / 2 := by linarith [hε.1, hε.2]
        have hxadd : 0 < x + ε := by linarith [hx, hε.1]
        refine ⟨?_, ?_⟩
        · refine le_liminf_mul_log_of_le_add hψ (a := fun T ↦ P {ω | x - ε / 2 ≤ Y T ω})
            (b := fun T ↦ P {ω | Y T ω ∈ Metric.ball x ε})
            (c := fun T ↦ P {ω | x + ε ≤ Y T ω}) ?_ ?_ ?_
          · refine Eventually.of_forall fun T ↦ (measure_mono fun ω hω ↦ ?_).trans
              (measure_union_le _ _)
            simp only [mem_ofPred_eq, mem_union, Metric.mem_ball, Real.dist_eq] at hω ⊢
            exact (lt_or_ge (Y T ω) (x + ε)).imp
              (fun hlt ↦ abs_lt.mpr ⟨by linarith [hε.1], by linarith⟩) id
          · rw [← hI_ereal (x - ε / 2) hxε2.le]; exact htail_lower (x - ε / 2) hxε2
          · refine (htail_upper (x + ε) hxadd).trans_lt ?_
            rw [hI_ereal (x + ε) hxadd.le, EReal.coe_lt_coe_iff, neg_lt_neg_iff]
            exact hg_mono hxε2.le hxadd.le (by linarith [hε.1])
        · rw [← hI_ereal (x - ε) hxε.le]
          refine (limsup_le_limsup (Eventually.of_forall fun T ↦ ?_)).trans
            (htail_upper (x - ε) hxε)
          refine mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono fun ω hω ↦ ?_))
            (by exact_mod_cast (invNormSpeed ψ T).coe_nonneg)
          simp only [mem_ofPred_eq, Metric.mem_ball, Real.dist_eq] at hω ⊢
          linarith [(abs_lt.mp hω).1]
      exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_left hlim_right
          (hev_bounds.mono fun _ h ↦ h.1.trans liminf_le_limsup) (hev_bounds.mono fun _ h ↦ h.2),
        tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_left hlim_right
          (hev_bounds.mono fun _ h ↦ h.1) (hev_bounds.mono fun _ h ↦ le_trans liminf_le_limsup h.2)⟩
  exact ⟨hψ, fun x ↦ (hboth x).1, fun x ↦ (hboth x).2⟩

/-- **Master Tail-to-LDP Theorem for Nonnegative Families (`cimart.tex:681-707, 760`)**:
Under the hypotheses of `satisfiesLLDP_of_nonneg_tail_bounds` plus `Tendsto g atTop atTop`,
`Y T` satisfies the full large deviation principle `SatisfiesLDP P Y ψ I`. -/
theorem satisfiesLDP_of_nonneg_tail_bounds [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℝ → Ω → ℝ} (hY : ∀ T, Measurable (Y T))
    {ψ : ℝ → ℝ} (hψ : Tendsto ψ atTop atTop) (hnonneg : ∀ᶠ T : ℝ in atTop, ∀ ω, 0 ≤ Y T ω)
    {I : ℝ → ℝ≥0∞} {g : ℝ → ℝ} (hI_neg : ∀ x < 0, I x = ∞)
    (hI_nonneg : ∀ x ≥ 0, I x = ENNReal.ofReal (g x)) (hg0 : g 0 = 0)
    (hg_cont : ContinuousOn g (Ici 0)) (hg_mono : StrictMonoOn g (Ici 0))
    (hg_top : Tendsto g atTop atTop)
    (htail_upper : ∀ x > 0, limsup (fun T : ℝ ↦
      ((invNormSpeed ψ T : ℝ) : EReal) * ENNReal.log (P {ω | x ≤ Y T ω})) atTop ≤ -(I x : EReal))
    (htail_lower : ∀ x > 0, -(I x : EReal) ≤ liminf (fun T : ℝ ↦
      ((invNormSpeed ψ T : ℝ) : EReal) * ENNReal.log (P {ω | x ≤ Y T ω})) atTop) :
    SatisfiesLDP P Y ψ I :=
  satisfiesLDP_of_satisfiesLLDP_of_isExpTight hY
    (satisfiesLLDP_of_nonneg_tail_bounds hψ hnonneg hI_neg hI_nonneg hg0 hg_cont hg_mono
      htail_upper htail_lower)
    (isExpTight_of_nonneg_tail_bounds hnonneg hI_nonneg hg_top htail_upper)

/-- Canonical `TauCeti.Probability.HasLDP` form of `satisfiesLDP_of_nonneg_tail_bounds`. -/
theorem hasLDP_of_nonneg_tail_bounds [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℝ → Ω → ℝ} (hY : ∀ T, Measurable (Y T))
    {ψ : ℝ → ℝ} (hψ : Tendsto ψ atTop atTop) (hnonneg : ∀ᶠ T : ℝ in atTop, ∀ ω, 0 ≤ Y T ω)
    {I : ℝ → ℝ≥0∞} {g : ℝ → ℝ} (hI_neg : ∀ x < 0, I x = ∞)
    (hI_nonneg : ∀ x ≥ 0, I x = ENNReal.ofReal (g x)) (hg0 : g 0 = 0)
    (hg_cont : ContinuousOn g (Ici 0)) (hg_mono : StrictMonoOn g (Ici 0))
    (hg_top : Tendsto g atTop atTop)
    (htail_upper : ∀ x > 0, limsup (fun T : ℝ ↦
      ((invNormSpeed ψ T : ℝ) : EReal) * ENNReal.log (P {ω | x ≤ Y T ω})) atTop ≤ -(I x : EReal))
    (htail_lower : ∀ x > 0, -(I x : EReal) ≤ liminf (fun T : ℝ ↦
      ((invNormSpeed ψ T : ℝ) : EReal) * ENNReal.log (P {ω | x ≤ Y T ω})) atTop) :
    TauCeti.Probability.HasLDP atTop (invNormSpeed ψ) (fun T : ℝ ↦ P.map (Y T)) I :=
  (satisfiesLDP_of_nonneg_tail_bounds hY hψ hnonneg hI_neg hI_nonneg hg0 hg_cont hg_mono
    hg_top htail_upper htail_lower).hasLDP hY

/-! ### Section 3: Rate-Function Regularity and Variational Properties -/

/-- Any rate function `I : ℝ → ℝ≥0∞` that equals `∞` on `(-∞, 0)` and `ENNReal.ofReal (g x)` on
`[0, ∞)` for a continuous, coercive `g : ℝ → ℝ` is a good rate function. -/
theorem isGoodRateFunction_of_nonneg_continuous_coercive {I : ℝ → ℝ≥0∞} {g : ℝ → ℝ}
    (hI_neg : ∀ x < 0, I x = ∞) (hI_nonneg : ∀ x ≥ 0, I x = ENNReal.ofReal (g x))
    (hg_cont : ContinuousOn g (Ici 0)) (hg_top : Tendsto g atTop atTop) :
    TauCeti.Probability.IsGoodRateFunction I := by
  refine isGoodRateFunction_of_isCompact_sublevel fun c hc ↦ ?_
  lift c to ℝ≥0 using hc
  obtain ⟨R, hR_spec⟩ := eventually_atTop.mp (hg_top.eventually_gt_atTop (c : ℝ))
  have hsub : {x : ℝ | I x ≤ c} ⊆ Icc 0 (max R 0) := fun x hx ↦ by
    simp only [mem_ofPred_eq] at hx
    have hx0 : 0 ≤ x := by
      by_contra hlt; push Not at hlt; rw [hI_neg x hlt] at hx
      exact ENNReal.coe_ne_top (top_le_iff.mp hx)
    refine ⟨hx0, ?_⟩
    by_contra hgt; push Not at hgt
    have hgx : (c : ℝ) < g x := hR_spec x ((le_max_left R 0).trans hgt.le)
    rw [hI_nonneg x hx0, ← ENNReal.ofReal_coe_nnreal] at hx
    linarith [(ENNReal.ofReal_le_ofReal_iff c.coe_nonneg).mp hx]
  refine isCompact_Icc.of_isClosed_subset ?_ hsub
  have heq : {x : ℝ | I x ≤ c} = Ici (0 : ℝ) ∩ g ⁻¹' Iic (c : ℝ) := by
    ext x; simp only [mem_ofPred_eq, mem_inter_iff, mem_Ici, mem_preimage, mem_Iic]
    rcases lt_or_ge x 0 with hx | hx
    · simp [hI_neg x hx, not_le.mpr hx]
    · simp [hx, hI_nonneg x hx, ENNReal.ofReal_le_coe]
  rw [heq]
  exact hg_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic

/-- For `lam > 0` and `mu > 0`, `0 < Real.log ((lam + mu) / lam)`. -/
private theorem log_add_div_pos {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    0 < Real.log ((lam + mu) / lam) :=
  Real.log_pos ((one_lt_div hlam).mpr (by linarith))

/-- `moderateRate lam mu` (`I_1`) is a good rate function whenever `lam > 0` and `mu > 0`. -/
theorem isGoodRateFunction_moderateRate {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    TauCeti.Probability.IsGoodRateFunction (moderateRate lam mu) :=
  isGoodRateFunction_of_nonneg_continuous_coercive
    (fun _ hx ↦ moderateRate_of_neg lam mu hx) (fun _ hx ↦ moderateRate_of_nonneg lam mu hx)
    (continuous_id.mul continuous_const).continuousOn
    (tendsto_id.atTop_mul_const (log_add_div_pos hlam hmu))

/-- Specialization of `satisfiesLDP_of_nonneg_tail_bounds` to `moderateRate lam mu` (`I_1`). -/
theorem satisfiesLDP_moderateRate_of_tail_bounds [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {Y : ℝ → Ω → ℝ} (hY : ∀ T, Measurable (Y T)) {ψ : ℝ → ℝ} (hψ : Tendsto ψ atTop atTop)
    (hnonneg : ∀ᶠ T : ℝ in atTop, ∀ ω, 0 ≤ Y T ω)
    (htail_upper : ∀ x > 0, limsup (fun T : ℝ ↦ ((invNormSpeed ψ T : ℝ) : EReal) *
      ENNReal.log (P {ω | x ≤ Y T ω})) atTop ≤ -(moderateRate lam mu x : EReal))
    (htail_lower : ∀ x > 0, -(moderateRate lam mu x : EReal) ≤ liminf (fun T : ℝ ↦
      ((invNormSpeed ψ T : ℝ) : EReal) * ENNReal.log (P {ω | x ≤ Y T ω})) atTop) :
    SatisfiesLDP P Y ψ (moderateRate lam mu) :=
  satisfiesLDP_of_nonneg_tail_bounds hY hψ hnonneg
    (g := fun x : ℝ ↦ x * Real.log ((lam + mu) / lam))
    (fun _ hx ↦ moderateRate_of_neg lam mu hx) (fun _ hx ↦ moderateRate_of_nonneg lam mu hx)
    (zero_mul _) (continuous_id.mul continuous_const).continuousOn
    (fun _ _ _ _ hxy ↦ mul_lt_mul_of_pos_right hxy (log_add_div_pos hlam hmu))
    (tendsto_id.atTop_mul_const (log_add_div_pos hlam hmu)) htail_upper htail_lower

/-- `superRate` (`I_2`) is a good rate function. -/
theorem isGoodRateFunction_superRate :
    TauCeti.Probability.IsGoodRateFunction superRate :=
  isGoodRateFunction_of_nonneg_continuous_coercive
    (fun _ hx ↦ superRate_of_neg hx) (fun _ hx ↦ superRate_of_nonneg hx)
    continuous_id.continuousOn tendsto_id

/-- Specialization of `satisfiesLDP_of_nonneg_tail_bounds` to `superRate` (`I_2`). -/
theorem satisfiesLDP_superRate_of_tail_bounds [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℝ → Ω → ℝ} (hY : ∀ T, Measurable (Y T))
    {ψ : ℝ → ℝ} (hψ : Tendsto ψ atTop atTop) (hnonneg : ∀ᶠ T : ℝ in atTop, ∀ ω, 0 ≤ Y T ω)
    (htail_upper : ∀ x > 0, limsup (fun T : ℝ ↦ ((invNormSpeed ψ T : ℝ) : EReal) *
      ENNReal.log (P {ω | x ≤ Y T ω})) atTop ≤ -(superRate x : EReal))
    (htail_lower : ∀ x > 0, -(superRate x : EReal) ≤ liminf (fun T : ℝ ↦
      ((invNormSpeed ψ T : ℝ) : EReal) * ENNReal.log (P {ω | x ≤ Y T ω})) atTop) :
    SatisfiesLDP P Y ψ superRate :=
  satisfiesLDP_of_nonneg_tail_bounds hY hψ hnonneg (g := id)
    (fun _ hx ↦ superRate_of_neg hx) (fun _ hx ↦ superRate_of_nonneg hx)
    rfl continuous_id.continuousOn (fun _ _ _ _ hxy ↦ hxy) tendsto_id htail_upper htail_lower

/-- Real-valued formula for `linearRate alpha lam mu k` on `[0, ∞)` (`cimart.tex:252-258`). -/
def linearRateReal (alpha lam mu k x : ℝ) : ℝ :=
  if x < alpha / k then
    x * Real.log ((lam + mu) / lam)
  else
    x * Real.log (k * x * (lam + mu) / (alpha * lam)) - x + alpha / k

theorem linearRateReal_def (alpha lam mu k x : ℝ) :
    linearRateReal alpha lam mu k x =
      if x < alpha / k then x * Real.log ((lam + mu) / lam)
      else x * Real.log (k * x * (lam + mu) / (alpha * lam)) - x + alpha / k := by
  rfl

theorem linearRate_eq_ofReal_linearRateReal (alpha lam mu k : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    linearRate alpha lam mu k x = ENNReal.ofReal (linearRateReal alpha lam mu k x) := by
  simp only [linearRate_def, linearRateReal_def, not_lt.mpr hx, ↓reduceIte]
  split_ifs <;> rfl

/-- On `[alpha / k, ∞)`, the super-threshold branch of `linearRateReal` has increments bounded below
by `(y - x) * Real.log ((lam + mu) / lam)`. -/
private theorem linearRateReal_ge_branch_sub_ge {alpha lam mu k x y : ℝ}
    (halpha : 0 < alpha) (hlam : 0 < lam) (hmu : 0 < mu) (hk : 0 < k)
    (hx : alpha / k ≤ x) (hxy : x ≤ y) :
    (y - x) * Real.log ((lam + mu) / lam) ≤
      (y * Real.log (k * y * (lam + mu) / (alpha * lam)) - y + alpha / k) -
        (x * Real.log (k * x * (lam + mu) / (alpha * lam)) - x + alpha / k) := by
  have hx_pos : 0 < x := (div_pos halpha hk).trans_le hx
  have hy_pos : 0 < y := hx_pos.trans_le hxy
  have hlm_pos : 0 < lam + mu := by linarith
  have hCx_pos : 0 < k * x * (lam + mu) / (alpha * lam) := by positivity
  have hCy_eq : k * y * (lam + mu) / (alpha * lam) =
      (k * x * (lam + mu) / (alpha * lam)) * (y / x) := by
    field_simp [halpha.ne', hlam.ne', hx_pos.ne']
  have hlog_Cy : Real.log (k * y * (lam + mu) / (alpha * lam)) =
      Real.log (k * x * (lam + mu) / (alpha * lam)) + Real.log (y / x) := by
    rw [hCy_eq, Real.log_mul hCx_pos.ne' (div_pos hy_pos hx_pos).ne']
  have hlog_xy : 1 - x / y ≤ Real.log (y / x) := by
    have hle := Real.log_le_sub_one_of_pos (div_pos hx_pos hy_pos)
    have hinv : Real.log (x / y) = -Real.log (y / x) := by rw [← Real.log_inv, inv_div]
    linarith
  have hterm2 : 0 ≤ y * (Real.log (y / x) + x / y - 1) := mul_nonneg hy_pos.le (by linarith)
  have hlog_Cx : Real.log ((lam + mu) / lam) ≤ Real.log (k * x * (lam + mu) / (alpha * lam)) := by
    refine Real.log_le_log (div_pos hlm_pos hlam) ?_
    have hkx : 1 ≤ k * x / alpha := by
      rw [mul_comm k x]; exact (one_le_div halpha).mpr ((div_le_iff₀ hk).mp hx)
    calc (lam + mu) / lam = 1 * ((lam + mu) / lam) := (one_mul _).symm
      _ ≤ (k * x / alpha) * ((lam + mu) / lam) :=
          mul_le_mul_of_nonneg_right hkx (div_pos hlm_pos hlam).le
      _ = k * x * (lam + mu) / (alpha * lam) := by ring
  have hid : (y * Real.log (k * y * (lam + mu) / (alpha * lam)) - y + alpha / k) -
      (x * Real.log (k * x * (lam + mu) / (alpha * lam)) - x + alpha / k) =
      (y - x) * Real.log (k * x * (lam + mu) / (alpha * lam)) +
        y * (Real.log (y / x) + x / y - 1) := by
    rw [hlog_Cy]
    have hyx : y * (x / y) = x := mul_div_cancel₀ x hy_pos.ne'
    linear_combination -hyx
  rw [hid]
  exact (mul_le_mul_of_nonneg_left hlog_Cx (sub_nonneg.mpr hxy)).trans
    (le_add_of_nonneg_right hterm2)

/-- Matching of the two branches of `linearRateReal` at the threshold `x = alpha / k`. -/
private theorem linearRateReal_branch_eq_at_threshold {alpha lam mu k : ℝ}
    (halpha : 0 < alpha) (hk : 0 < k) :
    (alpha / k) * Real.log (k * (alpha / k) * (lam + mu) / (alpha * lam)) -
        alpha / k + alpha / k = (alpha / k) * Real.log ((lam + mu) / lam) := by
  have hcancel : k * (alpha / k) * (lam + mu) / (alpha * lam) = (lam + mu) / lam := by
    field_simp [halpha.ne', hk.ne']
  rw [hcancel, sub_add_cancel]

/-- Uniform linear increment lower bound for `linearRateReal` on `[0, ∞)`. -/
theorem mul_log_le_linearRateReal_sub {alpha lam mu k x y : ℝ}
    (halpha : 0 < alpha) (hlam : 0 < lam) (hmu : 0 < mu) (hk : 0 < k) (hxy : x ≤ y) :
    (y - x) * Real.log ((lam + mu) / lam) ≤
      linearRateReal alpha lam mu k y - linearRateReal alpha lam mu k x := by
  unfold linearRateReal
  split_ifs with hy_lt hx_lt hx_lt
  · linarith
  · exact absurd (hxy.trans_lt hy_lt) (not_lt.mpr (not_lt.mp hx_lt))
  · have h1 : (y - alpha / k) * Real.log ((lam + mu) / lam) ≤
        (y * Real.log (k * y * (lam + mu) / (alpha * lam)) - y + alpha / k) -
          (alpha / k) * Real.log ((lam + mu) / lam) := by
      rw [← linearRateReal_branch_eq_at_threshold halpha hk]
      exact linearRateReal_ge_branch_sub_ge halpha hlam hmu hk le_rfl (not_lt.mp hy_lt)
    linarith
  · exact linearRateReal_ge_branch_sub_ge halpha hlam hmu hk (not_lt.mp hx_lt) hxy

@[simp]
theorem linearRateReal_zero {alpha lam mu k : ℝ} (halpha : 0 < alpha) (hk : 0 < k) :
    linearRateReal alpha lam mu k 0 = 0 := by
  simp [linearRateReal, div_pos halpha hk]

theorem mul_log_le_linearRateReal {alpha lam mu k x : ℝ}
    (halpha : 0 < alpha) (hlam : 0 < lam) (hmu : 0 < mu) (hk : 0 < k) (hx : 0 ≤ x) :
    x * Real.log ((lam + mu) / lam) ≤ linearRateReal alpha lam mu k x := by
  simpa [linearRateReal_zero halpha hk] using
    mul_log_le_linearRateReal_sub halpha hlam hmu hk hx

theorem strictMonoOn_linearRateReal {alpha lam mu k : ℝ}
    (halpha : 0 < alpha) (hlam : 0 < lam) (hmu : 0 < mu) (hk : 0 < k) :
    StrictMonoOn (linearRateReal alpha lam mu k) (Ici 0) := fun x _ y _ hxy ↦ by
  have hpos : 0 < (y - x) * Real.log ((lam + mu) / lam) :=
    mul_pos (sub_pos.mpr hxy) (log_add_div_pos hlam hmu)
  linarith [mul_log_le_linearRateReal_sub halpha hlam hmu hk hxy.le]

theorem tendsto_linearRateReal_atTop {alpha lam mu k : ℝ}
    (halpha : 0 < alpha) (hlam : 0 < lam) (hmu : 0 < mu) (hk : 0 < k) :
    Tendsto (linearRateReal alpha lam mu k) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_mul_const (log_add_div_pos hlam hmu))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact mul_log_le_linearRateReal halpha hlam hmu hk hx

theorem continuousOn_linearRateReal {alpha lam mu k : ℝ}
    (halpha : 0 < alpha) (hlam : 0 < lam) (hmu : 0 < mu) (hk : 0 < k) :
    ContinuousOn (linearRateReal alpha lam mu k) (Ici 0) := by
  refine ContinuousOn.if ?_ (continuous_id.mul continuous_const).continuousOn ?_
  · intro x hx
    have hfrontier : frontier {z : ℝ | z < alpha / k} = {alpha / k} := by
      change frontier (Iio (alpha / k)) = {alpha / k}; exact frontier_Iio
    rw [hfrontier] at hx; rcases hx with ⟨_, rfl⟩
    exact (linearRateReal_branch_eq_at_threshold halpha hk).symm
  · intro x hx
    have hcl : closure {z : ℝ | ¬z < alpha / k} = Ici (alpha / k) := by
      simp only [not_lt]; exact isClosed_Ici.closure_eq
    rw [hcl] at hx
    have hx_pos : 0 < x := (div_pos halpha hk).trans_le hx.2
    have hlm_pos : 0 < lam + mu := by linarith
    refine (((continuousAt_id.mul (ContinuousAt.log (by fun_prop) ?_)).sub continuousAt_id).add
      continuousAt_const).continuousWithinAt
    exact (div_pos (mul_pos (mul_pos hk hx_pos) hlm_pos) (mul_pos halpha hlam)).ne'

/-- `linearRate alpha lam mu k` (`J_k`) is a good rate function whenever `alpha, lam, mu, k > 0`. -/
theorem isGoodRateFunction_linearRate {alpha lam mu k : ℝ}
    (halpha : 0 < alpha) (hlam : 0 < lam) (hmu : 0 < mu) (hk : 0 < k) :
    TauCeti.Probability.IsGoodRateFunction (linearRate alpha lam mu k) :=
  isGoodRateFunction_of_nonneg_continuous_coercive
    (fun _ hx ↦ linearRate_of_neg alpha lam mu k hx)
    (fun _ hx ↦ linearRate_eq_ofReal_linearRateReal alpha lam mu k hx)
    (continuousOn_linearRateReal halpha hlam hmu hk)
    (tendsto_linearRateReal_atTop halpha hlam hmu hk)

/-- Specialization of `satisfiesLDP_of_nonneg_tail_bounds` to `linearRate alpha lam mu k`
(`J_k`). -/
theorem satisfiesLDP_linearRate_of_tail_bounds [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {alpha lam mu k : ℝ}
    (halpha : 0 < alpha) (hlam : 0 < lam) (hmu : 0 < mu) (hk : 0 < k)
    {Y : ℝ → Ω → ℝ} (hY : ∀ T, Measurable (Y T)) {ψ : ℝ → ℝ} (hψ : Tendsto ψ atTop atTop)
    (hnonneg : ∀ᶠ T : ℝ in atTop, ∀ ω, 0 ≤ Y T ω)
    (htail_upper : ∀ x > 0, limsup (fun T : ℝ ↦ ((invNormSpeed ψ T : ℝ) : EReal) *
      ENNReal.log (P {ω | x ≤ Y T ω})) atTop ≤ -(linearRate alpha lam mu k x : EReal))
    (htail_lower : ∀ x > 0, -(linearRate alpha lam mu k x : EReal) ≤ liminf (fun T : ℝ ↦
      ((invNormSpeed ψ T : ℝ) : EReal) * ENNReal.log (P {ω | x ≤ Y T ω})) atTop) :
    SatisfiesLDP P Y ψ (linearRate alpha lam mu k) :=
  satisfiesLDP_of_nonneg_tail_bounds hY hψ hnonneg (g := linearRateReal alpha lam mu k)
    (fun _ hx ↦ linearRate_of_neg alpha lam mu k hx)
    (fun _ hx ↦ linearRate_eq_ofReal_linearRateReal alpha lam mu k hx)
    (linearRateReal_zero halpha hk) (continuousOn_linearRateReal halpha hlam hmu hk)
    (strictMonoOn_linearRateReal halpha hlam hmu hk)
    (tendsto_linearRateReal_atTop halpha hlam hmu hk) htail_upper htail_lower

/-- **Variational bound for `linearRateReal` (`cimart.tex:619-623, 673-679`)**:
For `x > 0` and `c ∈ (0, 1 / k]`, `linearRateReal alpha lam mu k x` is at most
`x * Real.log (x * (lam + mu) / (alpha * lam * c)) - x + alpha * c`. -/
theorem linearRateReal_le_variational_of_mem_Ioc {alpha lam mu k x c : ℝ}
    (halpha : 0 < alpha) (hlam : 0 < lam) (hmu : 0 < mu) (hk : 0 < k)
    (hx : 0 < x) (hc : c ∈ Ioc 0 (1 / k)) :
    linearRateReal alpha lam mu k x ≤
      x * Real.log (x * (lam + mu) / (alpha * lam * c)) - x + alpha * c := by
  have hc_pos : 0 < c := hc.1
  have hkc_le : k * c ≤ 1 := (le_div_iff₀' hk).mp hc.2
  have hlm_pos : 0 < lam + mu := by linarith
  unfold linearRateReal
  split_ifs with hx_lt
  · have hu_pos : 0 < alpha * c / x := by positivity
    have hdiv_eq : x * (lam + mu) / (alpha * lam * c) = ((lam + mu) / lam) / (alpha * c / x) := by
      field_simp [halpha.ne', hlam.ne', hc_pos.ne', hx.ne']
    have hlog_eq : Real.log (x * (lam + mu) / (alpha * lam * c)) =
        Real.log ((lam + mu) / lam) - Real.log (alpha * c / x) := by
      rw [hdiv_eq, Real.log_div (div_pos hlm_pos hlam).ne' hu_pos.ne']
    have hlog_u := Real.log_le_sub_one_of_pos hu_pos
    have hdiff : 0 ≤ x * (alpha * c / x - 1 - Real.log (alpha * c / x)) :=
      mul_nonneg hx.le (by linarith)
    have hid : (x * Real.log (x * (lam + mu) / (alpha * lam * c)) - x + alpha * c) -
        x * Real.log ((lam + mu) / lam) = x * (alpha * c / x - 1 - Real.log (alpha * c / x)) := by
      rw [hlog_eq]
      have hxc : x * (alpha * c / x) = alpha * c := mul_div_cancel₀ (alpha * c) hx.ne'
      linear_combination -hxc
    linarith
  · have hx_ge : alpha / k ≤ x := not_lt.mp hx_lt
    have hv_pos : 0 < k * c := mul_pos hk hc_pos
    have hdiv_eq : x * (lam + mu) / (alpha * lam * c) =
        (k * x * (lam + mu) / (alpha * lam)) / (k * c) := by
      field_simp [halpha.ne', hlam.ne', hc_pos.ne', hk.ne']
    have hlog_eq : Real.log (x * (lam + mu) / (alpha * lam * c)) =
        Real.log (k * x * (lam + mu) / (alpha * lam)) - Real.log (k * c) := by
      rw [hdiv_eq, Real.log_div (by positivity) hv_pos.ne']
    have hlog_v : 1 - k * c ≤ -Real.log (k * c) := by linarith [Real.log_le_sub_one_of_pos hv_pos]
    have h1 : (alpha / k) * (1 - k * c) ≤ x * (1 - k * c) :=
      mul_le_mul_of_nonneg_right hx_ge (by linarith)
    have h2 : x * (1 - k * c) ≤ x * (-Real.log (k * c)) := mul_le_mul_of_nonneg_left hlog_v hx.le
    have hkc_cancel : (alpha / k) * (k * c) = alpha * c := by field_simp [hk.ne']
    rw [hlog_eq]; linarith

/-- `ℝ≥0∞`-valued variational bound for `linearRate alpha lam mu k` (`cimart.tex:619-623`). -/
theorem linearRate_le_variational_of_mem_Ioc {alpha lam mu k x c : ℝ}
    (halpha : 0 < alpha) (hlam : 0 < lam) (hmu : 0 < mu) (hk : 0 < k)
    (hx : 0 < x) (hc : c ∈ Ioc 0 (1 / k)) :
    linearRate alpha lam mu k x ≤
      ENNReal.ofReal (x * Real.log (x * (lam + mu) / (alpha * lam * c)) - x + alpha * c) := by
  rw [linearRate_eq_ofReal_linearRateReal alpha lam mu k hx.le]
  exact ENNReal.ofReal_le_ofReal
    (linearRateReal_le_variational_of_mem_Ioc halpha hlam hmu hk hx hc)

/-- Attainment of the variational formula at `c = x / alpha` (`cimart.tex:676-679`). -/
theorem linearRate_variational_eq_of_le {alpha lam mu : ℝ}
    (halpha : 0 < alpha) {x : ℝ} (hx : 0 < x) :
    x * Real.log (x * (lam + mu) / (alpha * lam * (x / alpha))) -
        x + alpha * (x / alpha) = x * Real.log ((lam + mu) / lam) := by
  have h1 : alpha * (x / alpha) = x := mul_div_cancel₀ x halpha.ne'
  have h2 : x * (lam + mu) / (alpha * lam * (x / alpha)) = (lam + mu) / lam := by
    field_simp [halpha.ne', hx.ne']
  rw [h1, h2, sub_add_cancel]

/-- Attainment of `linearRate alpha lam mu k x` at `c = 1 / k` when `alpha / k ≤ x`. -/
theorem linearRate_variational_eq_of_ge {alpha lam mu k x : ℝ}
    (halpha : 0 < alpha) (hk : 0 < k) (hx : alpha / k ≤ x) :
    ENNReal.ofReal
        (x * Real.log (x * (lam + mu) / (alpha * lam * (1 / k))) - x + alpha * (1 / k)) =
      linearRate alpha lam mu k x := by
  have hx0 : 0 ≤ x := (div_pos halpha hk).le.trans hx
  rw [linearRate_of_ge alpha lam mu k hx0 hx]; congr 1
  have h1 : alpha * (1 / k) = alpha / k := mul_one_div alpha k
  have h2 : x * (lam + mu) / (alpha * lam * (1 / k)) = k * x * (lam + mu) / (alpha * lam) := by
    field_simp [hk.ne']
  rw [h1, h2]

/-! ### Section 4: Lemma 4.3 (`\label{l5.3}`, `cimart.tex:796-811`) -/

/-- The Gärtner–Ellis Legendre–Fenchel transform of the Poisson cumulant-generating function
`t ↦ (alpha * lam * c / (lam + mu)) * (Real.exp t - 1)` is `poissonIncrementRate alpha lam mu c`
(`cimart.tex:800-805`). -/
theorem gartnerEllisRate_poisson_cgf_eq_poissonIncrementRate {alpha lam mu c : ℝ}
    (halpha : 0 < alpha) (hlam : 0 < lam) (hmu : 0 < mu) (hc : 0 < c) :
    gartnerEllisRate (fun t : ℝ ↦ (alpha * lam * c / (lam + mu)) * (Real.exp t - 1)) =
      poissonIncrementRate alpha lam mu c := by
  ext x
  set β : ℝ := alpha * lam * c / (lam + mu)
  have hlm_pos : 0 < lam + mu := by linarith
  have hβ : 0 < β := div_pos (mul_pos (mul_pos halpha hlam) hc) hlm_pos
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [poissonIncrementRate_of_neg alpha lam mu c hx]
    by_contra hne
    set r : ℝ := (gartnerEllisRate (fun t : ℝ ↦ β * (Real.exp t - 1)) x).toReal + 1
    have hr_pos : 0 < r := by positivity
    let t : ℝ := r / x
    have ht_neg : t < 0 := div_neg_of_pos_of_neg hr_pos hx
    have hexp_le : Real.exp t - 1 ≤ 0 := by linarith [Real.exp_lt_one_iff.mpr ht_neg]
    have htx : t * x = r := div_mul_cancel₀ r hx.ne
    have hle : ENNReal.ofReal r ≤ gartnerEllisRate (fun t : ℝ ↦ β * (Real.exp t - 1)) x := by
      refine (ENNReal.ofReal_le_ofReal ?_).trans
        (le_gartnerEllisRate (fun t : ℝ ↦ β * (Real.exp t - 1)) t x)
      have hβ_np : β * (Real.exp t - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ.le hexp_le
      linarith
    have hlt : gartnerEllisRate (fun t : ℝ ↦ β * (Real.exp t - 1)) x < ENNReal.ofReal r := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hne]
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (by dsimp [r]; linarith)
    exact (hle.trans_lt hlt).false
  · rw [poissonIncrementRate_of_nonneg alpha lam mu c le_rfl]
    simp only [zero_mul, sub_zero, zero_add]
    change gartnerEllisRate (fun t : ℝ ↦ β * (Real.exp t - 1)) 0 = ENNReal.ofReal β
    refine le_antisymm (gartnerEllisRate_le_iff.mpr fun t ↦ ENNReal.ofReal_le_ofReal ?_) ?_
    · linarith [mul_pos hβ (Real.exp_pos t)]
    · refine le_of_tendsto (x := 𝓝[>] (0 : ℝ))
        (f := fun ε : ℝ ↦ ENNReal.ofReal (β - ε)) ?_ ?_
      · have hc_tend : Continuous (fun ε : ℝ ↦ ENNReal.ofReal (β - ε)) :=
          ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id)
        simpa using (hc_tend.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT hβ] with ε hε
        let t : ℝ := Real.log (ε / β)
        have hval : t * 0 - β * (Real.exp t - 1) = β - ε := by
          dsimp [t]; rw [Real.exp_log (div_pos hε.1 hβ), mul_sub, mul_div_cancel₀ ε hβ.ne']; ring
        rw [← hval]
        exact le_gartnerEllisRate (fun t : ℝ ↦ β * (Real.exp t - 1)) t 0
  · rw [poissonIncrementRate_of_nonneg alpha lam mu c hx.le]
    have hdiv_eq : x * (lam + mu) / (alpha * lam * c) = x / β := by
      dsimp [β]; field_simp [halpha.ne', hlam.ne', hc.ne', hlm_pos.ne']
    rw [hdiv_eq]
    change gartnerEllisRate (fun t : ℝ ↦ β * (Real.exp t - 1)) x =
      ENNReal.ofReal (x * Real.log (x / β) - x + β)
    refine le_antisymm (gartnerEllisRate_le_iff.mpr fun t ↦ ENNReal.ofReal_le_ofReal ?_) ?_
    · set u : ℝ := (β / x) * Real.exp t
      have hu_pos : 0 < u := mul_pos (div_pos hβ hx) (Real.exp_pos t)
      have hlog_u : Real.log u = -Real.log (x / β) + t := by
        dsimp [u]
        rw [Real.log_mul (div_pos hβ hx).ne' (Real.exp_pos t).ne', Real.log_exp,
          ← Real.log_inv (x / β), inv_div]
      have hle_u := Real.log_le_sub_one_of_pos hu_pos
      have hxu : x * u = β * Real.exp t := by dsimp [u]; field_simp [hx.ne']
      have hmul : x * (u - 1 - Real.log u) ≥ 0 := mul_nonneg hx.le (by linarith)
      rw [hlog_u] at hmul; linarith
    · let t₀ : ℝ := Real.log (x / β)
      have ht₀ : t₀ * x - β * (Real.exp t₀ - 1) = x * Real.log (x / β) - x + β := by
        dsimp [t₀]; rw [Real.exp_log (div_pos hx hβ), mul_sub, mul_div_cancel₀ x hβ.ne']; ring
      rw [← ht₀]
      exact le_gartnerEllisRate (fun t : ℝ ↦ β * (Real.exp t - 1)) t₀ x

/-- `poissonIncrementRate alpha lam mu c` (`\tilde{I}`) is a good rate function whenever
`alpha, lam, mu, c > 0`. -/
theorem isGoodRateFunction_poissonIncrementRate {alpha lam mu c : ℝ}
    (halpha : 0 < alpha) (hlam : 0 < lam) (hmu : 0 < mu) (hc : 0 < c) :
    TauCeti.Probability.IsGoodRateFunction (poissonIncrementRate alpha lam mu c) := by
  rw [← gartnerEllisRate_poisson_cgf_eq_poissonIncrementRate halpha hlam hmu hc]
  exact isGoodRateFunction_gartnerEllisRate _

/-- Measurability of the scaled Poisson increment `(ν₁(T) - ν₁(T - c φ(T))) / φ(T)`. -/
private theorem measurable_scaled_ν₁_sub [MeasurableSpace Ω] {P : Measure Ω}
    {alpha lam mu : ℝ} (M : UniformCatastropheModel Ω P alpha lam mu)
    (c : ℝ) (φ : ℝ → ℝ) (T : ℝ) :
    Measurable (fun ω ↦ ((M.ν₁ T ω - M.ν₁ (T - c * φ T) ω : ℕ) : ℝ) / φ T) :=
  (measurable_from_nat.comp
    ((M.measurable_ν₁ T).sub (M.measurable_ν₁ (T - c * φ T)))).div_const (φ T)

/-- **Lemma 4.3 (`\label{l5.3}`, `cimart.tex:796-811`, canonical `HasLDP` form)**:
For any `UniformCatastropheModel`, `c > 0`, and scaling `φ(T) → ∞` with `c * φ(T) ≤ T` eventually,
the scaled Poisson increment `(ν₁(T) - ν₁(T - c φ(T))) / φ(T)` satisfies
`TauCeti.Probability.HasLDP` at speed `invNormSpeed φ` with rate function
`poissonIncrementRate alpha lam mu c`. -/
theorem lemma_5_3_poisson_increment_hasLDP [MeasurableSpace Ω] {P : Measure Ω}
    {alpha lam mu : ℝ} (M : UniformCatastropheModel Ω P alpha lam mu)
    {c : ℝ} (hc : 0 < c) {φ : ℝ → ℝ} (hφ : Tendsto φ atTop atTop)
    (hcφ : ∀ᶠ T : ℝ in atTop, c * φ T ≤ T) :
    TauCeti.Probability.HasLDP atTop (invNormSpeed φ)
      (fun T : ℝ ↦ P.map (fun ω ↦ ((M.ν₁ T ω - M.ν₁ (T - c * φ T) ω : ℕ) : ℝ) / φ T))
      (poissonIncrementRate alpha lam mu c) := by
  have : IsProbabilityMeasure P := M.isProbabilityMeasure
  let Y : ℝ → Ω → ℝ := fun T ω ↦ ((M.ν₁ T ω - M.ν₁ (T - c * φ T) ω : ℕ) : ℝ) / φ T
  have hY_meas : ∀ T : ℝ, Measurable (Y T) := measurable_scaled_ν₁_sub M c φ
  have : ∀ T : ℝ, IsProbabilityMeasure (P.map (Y T)) := fun T ↦
    (Measure.isProbabilityMeasure_map_iff (hY_meas T).aemeasurable).mpr inferInstance
  rw [← gartnerEllisRate_poisson_cgf_eq_poissonIncrementRate M.alpha_pos M.lam_pos M.mu_pos hc]
  refine hasLDP_of_tendsto_cgf (eventually_invNormSpeed_pos hφ) (tendsto_invNormSpeed_zero hφ)
    (by fun_prop) (fun t ↦ ?_) (fun t ↦ ?_)
  · filter_upwards [hφ.eventually_gt_atTop 0, hcφ] with T hφT hcφT
    have hs : 0 ≤ T - c * φ T := sub_nonneg.mpr hcφT
    have hst : T - c * φ T ≤ T := sub_le_self T (mul_pos hc hφT).le
    have hlaw_nat := M.hasLaw_ν₁_sub hs hst
    let rT : ℝ≥0 := Real.toNNReal (alpha * lam / (lam + mu) * (T - (T - c * φ T)))
    have hm_sub : Measurable (fun ω ↦ M.ν₁ T ω - M.ν₁ (T - c * φ T) ω) :=
      (M.measurable_ν₁ T).sub (M.measurable_ν₁ (T - c * φ T))
    have hlaw_real :
        HasLaw (fun ω ↦ ((M.ν₁ T ω - M.ν₁ (T - c * φ T) ω : ℕ) : ℝ))
          ((poissonMeasure rT).map Nat.cast) P :=
      { aemeasurable := (measurable_from_nat.comp hm_sub).aemeasurable
        map_eq := by rw [← hlaw_nat.map_eq, Measure.map_map measurable_from_nat hm_sub]; rfl }
    rw [integrable_map_measure (by fun_prop) (hY_meas T).aemeasurable]
    have hcomp :
        (fun x : ℝ ↦ Real.exp (t / (invNormSpeed φ T : ℝ) * x)) ∘ Y T =
          (fun x : ℝ ↦ Real.exp (t * x)) ∘
            (fun ω ↦ ((M.ν₁ T ω - M.ν₁ (T - c * φ T) ω : ℕ) : ℝ)) := by
      ext ω
      simp only [Function.comp_apply, Y, invNormSpeed_apply, NNReal.coe_inv,
        Real.coe_toNNReal _ hφT.le, div_inv_eq_mul]
      congr 1; field_simp [hφT.ne']
    rw [hcomp]
    exact hlaw_real.integrable_comp
      (TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure rT t)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hφ.eventually_gt_atTop 0, hcφ] with T hφT hcφT
    have hs : 0 ≤ T - c * φ T := sub_nonneg.mpr hcφT
    have hst : T - c * φ T ≤ T := sub_le_self T (mul_pos hc hφT).le
    have hlaw_nat := M.hasLaw_ν₁_sub hs hst
    let rT : ℝ≥0 := Real.toNNReal (alpha * lam / (lam + mu) * (T - (T - c * φ T)))
    have hm_sub : Measurable (fun ω ↦ M.ν₁ T ω - M.ν₁ (T - c * φ T) ω) :=
      (M.measurable_ν₁ T).sub (M.measurable_ν₁ (T - c * φ T))
    have hmap_eq :
        P.map (fun ω ↦ ((M.ν₁ T ω - M.ν₁ (T - c * φ T) ω : ℕ) : ℝ)) =
          (poissonMeasure rT).map Nat.cast := by
      rw [← hlaw_nat.map_eq, Measure.map_map measurable_from_nat hm_sub]; rfl
    have hcgf_eq :
        cgf id (P.map (Y T)) (t / (invNormSpeed φ T : ℝ)) =
          cgf (fun x : ℝ ↦ x) ((poissonMeasure rT).map Nat.cast) t := by
      rw [cgf, mgf_id_map (hY_meas T).aemeasurable]
      have hmgf_eq :
          mgf (Y T) P (t / (invNormSpeed φ T : ℝ)) =
            mgf (fun ω ↦ ((M.ν₁ T ω - M.ν₁ (T - c * φ T) ω : ℕ) : ℝ)) P t := by
        simp only [mgf, Y, invNormSpeed_apply, NNReal.coe_inv, Real.coe_toNNReal _ hφT.le,
          div_inv_eq_mul]
        congr 1; ext ω; congr 1; field_simp [hφT.ne']
      rw [hmgf_eq, ← hmap_eq, cgf]
      congr 1
      exact (congrFun (mgf_id_map (measurable_from_nat.comp hm_sub).aemeasurable) t).symm
    rw [hcgf_eq]
    have hpois := congrFun (TauCeti.Probability.cgf_id_map_cast_poissonMeasure rT) t
    rw [hpois]
    have hlm_pos : 0 < lam + mu := by linarith [M.lam_pos, M.mu_pos]
    have hrT_coe : (rT : ℝ) = alpha * lam / (lam + mu) * (c * φ T) := by
      dsimp only [rT]
      rw [sub_sub_cancel, Real.coe_toNNReal]
      exact mul_nonneg (div_nonneg (mul_pos M.alpha_pos M.lam_pos).le hlm_pos.le)
        (mul_pos hc hφT).le
    rw [hrT_coe]
    simp only [invNormSpeed_apply, NNReal.coe_inv, Real.coe_toNNReal _ hφT.le]
    field_simp [hφT.ne', hlm_pos.ne']

/-- **Lemma 4.3 (`\label{l5.3}`, `cimart.tex:796-811`, `SatisfiesLDP` form)**:
The family of scaled Poisson increments `(ν₁(T) - ν₁(T - c φ(T))) / φ(T)` satisfies Definition 2.3
(`SatisfiesLDP`) with normalizing function `φ` and rate function
`poissonIncrementRate alpha lam mu c` (`\tilde{I}`). -/
theorem lemma_5_3_poisson_increment_ldp [MeasurableSpace Ω] {P : Measure Ω}
    {alpha lam mu : ℝ} (M : UniformCatastropheModel Ω P alpha lam mu)
    {c : ℝ} (hc : 0 < c) {φ : ℝ → ℝ} (hφ : Tendsto φ atTop atTop)
    (hcφ : ∀ᶠ T : ℝ in atTop, c * φ T ≤ T) :
    SatisfiesLDP P (fun T ω ↦ ((M.ν₁ T ω - M.ν₁ (T - c * φ T) ω : ℕ) : ℝ) / φ T)
      φ (poissonIncrementRate alpha lam mu c) :=
  satisfiesLDP_of_hasLDP (measurable_scaled_ν₁_sub M c φ) hφ
    (isGoodRateFunction_poissonIncrementRate M.alpha_pos M.lam_pos M.mu_pos hc)
    (lemma_5_3_poisson_increment_hasLDP M hc hφ hcφ)

end Papers.arxiv_2411_19255

end
