module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Guillermo Garrido, Pedro Pérez-Aros,
   Emilio Vilches, "A Newton-Like Dynamical System for Nonsmooth and Nonconvex Optimization",
   arXiv:2412.05952, https://arxiv.org/abs/2412.05952. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05952.Defs

import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Preliminaries and Variational Analysis Tools (`arXiv:2412.05952`, Appendix A)

Appendix A variational-analysis results for *A Newton-Like Dynamical System for Nonsmooth and
Nonconvex Optimization* (`arXiv:2412.05952`):
the hypomonotonicity characterization of primal lower regular functions (`hypo_plr`),
lower-definiteness of strongly locally monotone operators (`lem_smm_ld`), the contingent-derivative
chain rule for locally Lipschitz maps (`lemma_cotingent_lips`), and the strong metric regularity
criterion via lower-definiteness (`prop_s_m_r`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2412_05952

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
lemma innerLimitingSubdiff_subset_innerErealClarkeSubdiff (f : E → EReal) (x : E) :
    VariationalAnalysis.innerLimitingSubdiff f x ⊆
      VariationalAnalysis.innerErealClarkeSubdiff f x := by
  intro ζ hζ
  have hbot : f x ≠ ⊥ := hζ.1
  have htop : f x ≠ ⊤ := hζ.2.1
  refine ⟨hbot, htop, ?_⟩
  have hr : f x = ((f x).toReal : EReal) := (EReal.coe_toReal htop hbot).symm
  have hnorm : VariationalAnalysis.epigraphLinear (innerSL ℝ ζ) ∈
      VariationalAnalysis.limitingNormalCone (VariationalAnalysis.epigraph f)
        (x, (f x).toReal) :=
    (VariationalAnalysis.mem_limitingSubdiff_iff_epigraphLinear_mem_limitingNormalCone hr).1 hζ
  exact subset_closure (subset_convexHull ℝ _ hnorm)

omit [FiniteDimensional ℝ E] in
lemma innerFrechetSubdiff_subset_innerErealClarkeSubdiff (f : E → EReal) (x : E) :
    VariationalAnalysis.innerFrechetSubdiff f x ⊆
      VariationalAnalysis.innerErealClarkeSubdiff f x :=
  (VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff f x).trans
    (innerLimitingSubdiff_subset_innerErealClarkeSubdiff f x)

omit [FiniteDimensional ℝ E] in
lemma innerErealClarkeSubdiff_ne_bot {f : E → EReal} {x ζ : E}
    (hζ : ζ ∈ VariationalAnalysis.innerErealClarkeSubdiff f x) : f x ≠ ⊥ := hζ.1

omit [FiniteDimensional ℝ E] in
lemma innerErealClarkeSubdiff_ne_top {f : E → EReal} {x ζ : E}
    (hζ : ζ ∈ VariationalAnalysis.innerErealClarkeSubdiff f x) : f x ≠ ⊤ := hζ.2.1

omit [FiniteDimensional ℝ E] in
/-- `IsC1PlusAt` implies `ContDiffAt ℝ 1` near `x`. -/
theorem IsC1PlusAt.contDiffAt [CompleteSpace E] {f : E → ℝ} {x : E} (hf : IsC1PlusAt f x) :
    ContDiffAt ℝ 1 f x := by
  rw [isC1PlusAt_iff] at hf
  rcases hf with ⟨hdiff, L, U, hU, hLip⟩
  refine contDiffAt_one_iff.2 ⟨fun y ↦ innerSL ℝ (gradient f y),
    {y | DifferentiableAt ℝ f y} ∩ U, Filter.inter_mem hdiff hU, ?_, ?_⟩
  · exact ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous.comp_continuousOn
      (hLip.continuousOn.mono Set.inter_subset_right))
  · intro y hy
    have hgrad := hy.1.hasGradientAt.hasFDerivAt
    rwa [show InnerProductSpace.toDual ℝ E (gradient f y) = innerSL ℝ (gradient f y) from
      by ext v; rfl] at hgrad

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Helper: adding a continuous real-valued function to a lower semicontinuous `EReal` function
preserves lower semicontinuity at a point where `f z ≠ ⊥`. -/
lemma lowerSemicontinuousAt_add_continuousAt_coe {f : E → EReal} {q : E → ℝ} {z : E}
    (hf : LowerSemicontinuousAt f z) (hq : ContinuousAt q z) (hbot : ∀ u, f u ≠ ⊥) :
    LowerSemicontinuousAt (fun u ↦ f u + (q u : EReal)) z := by
  intro a ha
  by_cases ha_bot : a = ⊥
  · subst ha_bot
    exact Eventually.of_forall fun u ↦ bot_lt_iff_ne_bot.2 (by simp [hbot u])
  have ha_top : a ≠ ⊤ := ne_top_of_lt ha
  have ha_coe : a = (a.toReal : EReal) := (EReal.coe_toReal ha_top ha_bot).symm
  have ha' : ((a.toReal - q z : ℝ) : EReal) < f z := by
    by_cases hfz_top : f z = ⊤
    · rw [hfz_top]; exact EReal.coe_lt_top _
    · have hfz_coe : f z = ((f z).toReal : EReal) := (EReal.coe_toReal hfz_top (hbot z)).symm
      dsimp only at ha
      rw [hfz_coe, ha_coe, ← EReal.coe_add, gt_iff_lt, EReal.coe_lt_coe_iff] at ha
      rw [hfz_coe, EReal.coe_lt_coe_iff]
      linarith
  obtain ⟨b, hb_lt, hb_fz⟩ := EReal.exists_between_coe_real ha'
  rw [EReal.coe_lt_coe_iff] at hb_lt
  set eps : ℝ := (b - (a.toReal - q z)) / 2
  have heps : 0 < eps := by dsimp [eps]; linarith
  have h1 : ∀ᶠ u in 𝓝 z, (b : EReal) < f u := hf b hb_fz
  have h2 : ∀ᶠ u in 𝓝 z, q z - eps < q u := hq.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [h1, h2] with u hu1 hu2
  have hsum : a < ((b : ℝ) : EReal) + ((q z - eps : ℝ) : EReal) := by
    rw [ha_coe, ← EReal.coe_add, EReal.coe_lt_coe_iff]; dsimp [eps]; linarith
  exact hsum.trans (EReal.add_lt_add_of_lt_of_le hu1 (EReal.coe_le_coe_iff.2 hu2.le)
    (EReal.coe_ne_bot _) (EReal.coe_ne_top _))

end Helpers

section HypomonotonicityPlr

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Helper: if `p` minimizes `z ↦ f z + (1/(2λ)) ‖z - w‖²` locally at `p` in `B`, then
`λ⁻¹ • (w - p) ∈ innerFrechetSubdiff f p`. -/
private lemma proximal_min_mem_innerFrechetSubdiff
    {f : E → EReal} {xBar p w : E} {r₁ lam : ℝ} (hlam : 0 < lam)
    (hp_ball : p ∈ ball xBar r₁)
    (hfp_bot : f p ≠ ⊥) (hfp_top : f p ≠ ⊤)
    (hmin : ∀ z ∈ closedBall xBar r₁,
      f p + (((1 / (2 * lam)) * ‖p - w‖ ^ 2 : ℝ) : EReal) ≤
        f z + (((1 / (2 * lam)) * ‖z - w‖ ^ 2 : ℝ) : EReal)) :
    lam⁻¹ • (w - p) ∈ VariationalAnalysis.innerFrechetSubdiff f p := by
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
  refine ⟨hfp_bot, hfp_top, fun eps heps ↦ ?_⟩
  obtain ⟨delta, hdelta, hsub_ball⟩ :=
    Metric.mem_nhds_iff.1 (Metric.isOpen_ball.mem_nhds hp_ball)
  refine ⟨min delta (2 * lam * eps), lt_min hdelta (by positivity), fun y hy ↦ ?_⟩
  have hy_cb : y ∈ closedBall xBar r₁ :=
    Metric.ball_subset_closedBall (hsub_ball (Metric.mem_ball.2 <| by
      rw [dist_eq_norm]; exact hy.trans_le (min_le_left _ _)))
  have hmy := hmin y hy_cb
  by_cases hfy_top : f y = ⊤
  · simp [hfy_top]
  by_cases hfy_bot : f y = ⊥
  · rw [hfy_bot, EReal.bot_add, le_bot_iff, EReal.add_eq_bot_iff] at hmy
    rcases hmy with h | h
    · exact False.elim (hfp_bot h)
    · exact False.elim (EReal.coe_ne_bot _ h)
  have hfp_coe : f p = ((f p).toReal : EReal) := (EReal.coe_toReal hfp_top hfp_bot).symm
  have hfy_coe : f y = ((f y).toReal : EReal) := (EReal.coe_toReal hfy_top hfy_bot).symm
  rw [hfp_coe, hfy_coe, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmy
  rw [hfy_coe, EReal.coe_le_coe_iff]
  have hsq : ‖p - w‖ ^ 2 - ‖y - w‖ ^ 2 =
      2 * ⟪w - p, y - p⟫_ℝ - ‖y - p‖ ^ 2 := by
    have h1 : ‖y - w‖ ^ 2 = ‖(y - p) - (w - p)‖ ^ 2 := by congr 1; abel
    rw [h1, norm_sub_sq_real (y - p) (w - p), norm_sub_rev p w, real_inner_comm (y - p) (w - p)]
    ring
  have hquad : (1 / (2 * lam)) * (‖p - w‖ ^ 2 - ‖y - w‖ ^ 2) =
      ⟪lam⁻¹ • (w - p), y - p⟫_ℝ - (1 / (2 * lam)) * ‖y - p‖ ^ 2 := by
    rw [hsq, real_inner_smul_left]
    field_simp [hlam.ne']
  have hbound : (1 / (2 * lam)) * ‖y - p‖ ≤ eps := by
    rw [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 2 * lam), mul_comm (2 * lam) eps]
    linarith [hy.trans_le (min_le_right delta (2 * lam * eps))]
  have hquad_eps : (1 / (2 * lam)) * ‖y - p‖ ^ 2 ≤ eps * ‖y - p‖ := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
  linarith

/-- **Appendix A (`hypo_plr` / [MR3108443, Theorem 25.7])**:
Let `f : E → EReal` take values in `ℝ ∪ {∞}` (`∀ z, f z ≠ ⊥`), be finite at `xBar`, and be
lower semicontinuous near `xBar`. Then `f` is primal lower regular at `xBar` if and only if
`∂f` is locally hypomonotone near `xBar`. -/
theorem hypo_plr {f : E → EReal} {xBar : E}
    (hbot : ∀ z, f z ≠ ⊥) (htop : f xBar ≠ ⊤)
    (hlsc : ∀ᶠ z in 𝓝 xBar, LowerSemicontinuousAt f z) :
    IsPlrAt f xBar ↔
      ∃ ε > (0 : ℝ), ∃ c ≥ (0 : ℝ),
        ∀ x₁ x₂ : E, ‖x₁ - xBar‖ ≤ ε → ‖x₂ - xBar‖ ≤ ε →
          ∀ ζ₁ ∈ VariationalAnalysis.innerErealClarkeSubdiff f x₁,
          ∀ ζ₂ ∈ VariationalAnalysis.innerErealClarkeSubdiff f x₂,
            -c * (1 + ‖ζ₁‖ + ‖ζ₂‖) * ‖x₁ - x₂‖ ^ 2 ≤ ⟪ζ₁ - ζ₂, x₁ - x₂⟫_ℝ := by
  rw [isPlrAt_iff]
  simp only [isPlrAtWith_iff]
  constructor
  · rintro ⟨c, hc, ε, hε, _, _, hplr⟩
    refine ⟨ε / 2, half_pos hε, 2 * c, by positivity, fun x₁ x₂ hx₁ hx₂ ζ₁ hζ₁ ζ₂ hζ₂ ↦ ?_⟩
    have hx₁B : x₁ ∈ ball xBar ε :=
      Metric.mem_ball.2 (by rw [dist_eq_norm]; exact hx₁.trans_lt (half_lt_self hε))
    have hx₂B : x₂ ∈ ball xBar ε :=
      Metric.mem_ball.2 (by rw [dist_eq_norm]; exact hx₂.trans_lt (half_lt_self hε))
    have h1 := hplr x₁ hx₁B ζ₁ hζ₁ x₂ hx₂B
    have h2 := hplr x₂ hx₂B ζ₂ hζ₂ x₁ hx₁B
    have hf₁_eq : f x₁ = ((f x₁).toReal : EReal) :=
      (EReal.coe_toReal (innerErealClarkeSubdiff_ne_top hζ₁) (hbot x₁)).symm
    have hf₂_eq : f x₂ = ((f x₂).toReal : EReal) :=
      (EReal.coe_toReal (innerErealClarkeSubdiff_ne_top hζ₂) (hbot x₂)).symm
    rw [hf₂_eq, EReal.coe_le_coe_iff] at h1
    rw [hf₁_eq, EReal.coe_le_coe_iff] at h2
    have hlin : ⟪ζ₁, x₂ - x₁⟫_ℝ + ⟪ζ₂, x₁ - x₂⟫_ℝ = -⟪ζ₁ - ζ₂, x₁ - x₂⟫_ℝ := by
      rw [inner_sub_left, ← neg_sub x₁ x₂, inner_neg_right]; ring
    have hsum : 0 ≤ ⟪ζ₁ - ζ₂, x₁ - x₂⟫_ℝ +
        c * (2 + ‖ζ₁‖ + ‖ζ₂‖) * ‖x₁ - x₂‖ ^ 2 := by
      rw [norm_sub_rev x₂ x₁] at h1
      linarith
    have hle : c * (2 + ‖ζ₁‖ + ‖ζ₂‖) * ‖x₁ - x₂‖ ^ 2 ≤
        2 * c * (1 + ‖ζ₁‖ + ‖ζ₂‖) * ‖x₁ - x₂‖ ^ 2 := by
      have hnonneg : 0 ≤ c * ‖x₁ - x₂‖ ^ 2 := mul_nonneg hc (sq_nonneg _)
      nlinarith [norm_nonneg ζ₁, norm_nonneg ζ₂]
    linarith
  · rintro ⟨ε, hε, c, hc, hhypo⟩
    obtain ⟨δlsc, hδlsc, hball_lsc⟩ := Metric.mem_nhds_iff.1 hlsc
    have hlt_xBar : (((f xBar).toReal - 1 : ℝ) : EReal) < f xBar := by
      conv_rhs => rw [← EReal.coe_toReal htop (hbot xBar)]
      exact EReal.coe_lt_coe_iff.2 (by linarith)
    obtain ⟨δlow, hδlow, hball_low⟩ :=
      Metric.mem_nhds_iff.1 ((hball_lsc (Metric.mem_ball_self hδlsc)) _ hlt_xBar)
    set r₁ : ℝ := min ε (min (δlsc / 2) (min (δlow / 2) (1 / (32 * (c + 1)))))
    have hr₁_pos : 0 < r₁ :=
      lt_min hε (lt_min (half_pos hδlsc) (lt_min (half_pos hδlow) (by positivity)))
    have hr₁_ε : r₁ ≤ ε := min_le_left _ _
    have hr₁_lsc : r₁ < δlsc :=
      (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδlsc))
    have hr₁_low : r₁ < δlow :=
      (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt
        ((min_le_left _ _).trans_lt (half_lt_self hδlow)))
    have hr₁_c : 4 * c * r₁ < 1 / 4 := by
      have hle : r₁ ≤ 1 / (32 * (c + 1)) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      calc 4 * c * r₁ ≤ 4 * c * (1 / (32 * (c + 1))) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ < 1 / 4 := by
            rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
            linarith
    set c₀ : ℝ := min (r₁ / 8) (min ((r₁ / 4) ^ 2 / 4) (1 / (16 * (c + 1))))
    have hc₀_pos : 0 < c₀ :=
      lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have hc₀_r₁ : c₀ ≤ r₁ / 8 := min_le_left _ _
    have hc₀_sq : c₀ ≤ (r₁ / 4) ^ 2 / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hc₀_c : 2 * c * c₀ < 1 / 4 := by
      have hle : c₀ ≤ 1 / (16 * (c + 1)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      calc 2 * c * c₀ ≤ 2 * c * (1 / (16 * (c + 1))) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ < 1 / 4 := by
            rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
            linarith
    refine ⟨1 / (2 * c₀), by positivity, r₁ / 8, by positivity,
      fun z _ ↦ hbot z, fun z hz ↦ ?_, fun x hx ζ hζ y hy ↦ ?_⟩
    · exact hball_lsc (Metric.ball_subset_ball ((by linarith : r₁ / 8 ≤ r₁).trans hr₁_lsc.le) hz)
    · have hx_top : f x ≠ ⊤ := innerErealClarkeSubdiff_ne_top hζ
      set lam : ℝ := c₀ / (1 + ‖ζ‖)
      have hlam_pos : 0 < lam := div_pos hc₀_pos (by positivity)
      have hlam_le : lam ≤ c₀ := div_le_self hc₀_pos.le (by linarith [norm_nonneg ζ])
      set w : E := x + lam • ζ
      let g : E → EReal := fun z ↦ f z + (((1 / (2 * lam)) * ‖z - w‖ ^ 2 : ℝ) : EReal)
      have hg_lsc : LowerSemicontinuousOn g (closedBall xBar r₁) := by
        intro z hz
        have hzlsc : LowerSemicontinuousAt f z :=
          hball_lsc (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hz).trans_lt hr₁_lsc))
        have hq : ContinuousAt (fun u : E ↦ (1 / (2 * lam)) * ‖u - w‖ ^ 2) z :=
          (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).continuousAt
        exact (lowerSemicontinuousAt_add_continuousAt_coe hzlsc hq hbot).lowerSemicontinuousWithinAt
          (closedBall xBar r₁)
      obtain ⟨p, hp_cb, hp_min⟩ :=
        hg_lsc.exists_isMinOn ⟨xBar, Metric.mem_closedBall_self hr₁_pos.le⟩
          (isCompact_closedBall xBar r₁)
      have hp_eq_x : p = x := by
        have hwx : ‖w - x‖ < r₁ / 8 := by
          rw [show w - x = lam • ζ by simp [w], norm_smul, Real.norm_of_nonneg hlam_pos.le]
          calc lam * ‖ζ‖ = c₀ * (‖ζ‖ / (1 + ‖ζ‖)) := by simp [lam]; ring
            _ < c₀ * 1 := mul_lt_mul_of_pos_left
                ((div_lt_one (by positivity)).2 (by linarith)) hc₀_pos
            _ = c₀ := mul_one c₀
            _ ≤ r₁ / 8 := hc₀_r₁
        have hxxBar : ‖x - xBar‖ < r₁ / 8 := by
          simpa [dist_eq_norm] using Metric.mem_ball.1 hx
        have hwxBar : ‖xBar - w‖ < r₁ / 4 := by
          calc ‖xBar - w‖ ≤ ‖xBar - x‖ + ‖x - w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ = ‖x - xBar‖ + ‖w - x‖ := by rw [norm_sub_rev xBar x, norm_sub_rev x w]
            _ < r₁ / 8 + r₁ / 8 := add_lt_add hxxBar hwx
            _ = r₁ / 4 := by ring
        have hfp_low : (((f xBar).toReal - 1 : ℝ) : EReal) ≤ f p :=
          (hball_low (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hp_cb).trans_lt hr₁_low))).le
        have hfp_min_xBar : g p ≤ g xBar := hp_min (Metric.mem_closedBall_self hr₁_pos.le)
        have hfp_top : f p ≠ ⊤ := by
          intro hpT
          have hgT : g p = ⊤ := by
            dsimp [g]; rw [hpT]; exact EReal.top_add_coe _
          rw [hgT, top_le_iff] at hfp_min_xBar
          have hgxBar : g xBar ≠ ⊤ := by
            dsimp [g]; exact EReal.add_ne_top htop (EReal.coe_ne_top _)
          exact hgxBar hfp_min_xBar
        have hfp_coe : f p = ((f p).toReal : EReal) :=
          (EReal.coe_toReal hfp_top (hbot p)).symm
        have hfxBar_coe : f xBar = ((f xBar).toReal : EReal) :=
          (EReal.coe_toReal htop (hbot xBar)).symm
        rw [hfp_coe, EReal.coe_le_coe_iff] at hfp_low
        dsimp [g] at hfp_min_xBar
        rw [hfp_coe, hfxBar_coe, ← EReal.coe_mul (1 / (2 * lam)), ← EReal.coe_mul (1 / (2 * lam)),
          ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hfp_min_xBar
        have hpw_sq : ‖p - w‖ ^ 2 ≤ 2 * lam + ‖xBar - w‖ ^ 2 := by
          have h1 : (1 / (2 * lam)) * ‖p - w‖ ^ 2 ≤ 1 + (1 / (2 * lam)) * ‖xBar - w‖ ^ 2 := by
            linarith
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * lam)
          have h3 : 2 * lam * ((1 / (2 * lam)) * ‖p - w‖ ^ 2) = ‖p - w‖ ^ 2 := by
            field_simp [hlam_pos.ne']
          have h4 : 2 * lam * (1 + (1 / (2 * lam)) * ‖xBar - w‖ ^ 2) =
              2 * lam + ‖xBar - w‖ ^ 2 := by
            field_simp [hlam_pos.ne']
          linarith
        have hpw_sq_lt : ‖p - w‖ ^ 2 < (3 * r₁ / 8) ^ 2 := by
          have h1 : 2 * lam ≤ (r₁ / 4) ^ 2 / 2 := by linarith [hlam_le, hc₀_sq]
          have h2 : ‖xBar - w‖ ^ 2 < (r₁ / 4) ^ 2 := by
            nlinarith [norm_nonneg (xBar - w)]
          nlinarith
        have hpw_lt : ‖p - w‖ < 3 * r₁ / 8 := by nlinarith [norm_nonneg (p - w)]
        have hpxBar : ‖p - xBar‖ < 3 * r₁ / 4 := by
          calc ‖p - xBar‖ ≤ ‖p - w‖ + ‖w - xBar‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ = ‖p - w‖ + ‖xBar - w‖ := by rw [norm_sub_rev w xBar]
            _ < 3 * r₁ / 8 + r₁ / 4 := add_lt_add hpw_lt hwxBar
            _ < 3 * r₁ / 4 := by linarith
        have hp_ball : p ∈ ball xBar r₁ :=
          Metric.mem_ball.2 (by rw [dist_eq_norm]; linarith)
        set eta : E := lam⁻¹ • (w - p)
        have heta_mem : eta ∈ VariationalAnalysis.innerErealClarkeSubdiff f p :=
          innerFrechetSubdiff_subset_innerErealClarkeSubdiff f p
            (proximal_min_mem_innerFrechetSubdiff hlam_pos hp_ball (hbot p) hfp_top hp_min)
        by_contra hne
        have hpx_pos : 0 < ‖p - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
        have hhypo_px := hhypo x p (by linarith : ‖x - xBar‖ ≤ ε)
          (by linarith [Metric.mem_closedBall.1 hp_cb] : ‖p - xBar‖ ≤ ε) ζ hζ eta heta_mem
        have heta_eq : eta = lam⁻¹ • (x - p) + ζ := by
          dsimp [eta, w]
          rw [add_sub_right_comm, smul_add, smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul]
        have hζ_sub_eta : ζ - eta = lam⁻¹ • (p - x) := by
          rw [heta_eq, add_comm _ ζ, sub_add_eq_sub_sub, sub_self, zero_sub, ← smul_neg, neg_sub]
        have hinner_eq : ⟪ζ - eta, x - p⟫_ℝ = -lam⁻¹ * ‖p - x‖ ^ 2 := by
          rw [hζ_sub_eta, real_inner_smul_left, ← neg_sub p x, inner_neg_right,
            real_inner_self_eq_norm_sq]
          ring
        have heta_norm : ‖eta‖ ≤ lam⁻¹ * ‖p - x‖ + ‖ζ‖ := by
          rw [heta_eq]
          refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam_pos.le), norm_sub_rev]
        have h1 : lam⁻¹ * ‖p - x‖ ^ 2 ≤ c * (1 + ‖ζ‖ + (lam⁻¹ * ‖p - x‖ + ‖ζ‖)) *
            ‖x - p‖ ^ 2 := by
          have hnonneg : 0 ≤ c * ‖x - p‖ ^ 2 := mul_nonneg hc (sq_nonneg _)
          nlinarith only [hhypo_px, hinner_eq, heta_norm, hnonneg]
        rw [norm_sub_rev x p] at h1
        have h2 : lam⁻¹ ≤ c * (1 + 2 * ‖ζ‖ + lam⁻¹ * ‖p - x‖) := by
          have hpos2 : 0 < ‖p - x‖ ^ 2 := sq_pos_of_pos hpx_pos
          nlinarith only [h1, hpos2]
        have h3 : 1 ≤ c * lam * (1 + 2 * ‖ζ‖) + c * ‖p - x‖ := by
          have := mul_le_mul_of_nonneg_left h2 hlam_pos.le
          rw [mul_inv_cancel₀ hlam_pos.ne'] at this
          calc (1 : ℝ) ≤ lam * (c * (1 + 2 * ‖ζ‖ + lam⁻¹ * ‖p - x‖)) := this
            _ = c * lam * (1 + 2 * ‖ζ‖) + c * ‖p - x‖ := by
                have hne' : lam ≠ 0 := hlam_pos.ne'
                field_simp
        have h4 : c * lam * (1 + 2 * ‖ζ‖) ≤ 2 * c * c₀ := by
          have : lam * (1 + 2 * ‖ζ‖) ≤ 2 * c₀ := by
            calc lam * (1 + 2 * ‖ζ‖) ≤ lam * (2 * (1 + ‖ζ‖)) :=
                  mul_le_mul_of_nonneg_left (by linarith [norm_nonneg ζ]) hlam_pos.le
              _ = 2 * c₀ := by
                  dsimp [lam]; field_simp [show (1 + ‖ζ‖) ≠ 0 by positivity]
          calc c * lam * (1 + 2 * ‖ζ‖) = c * (lam * (1 + 2 * ‖ζ‖)) := mul_assoc _ _ _
            _ ≤ c * (2 * c₀) := mul_le_mul_of_nonneg_left this hc
            _ = 2 * c * c₀ := by ring
        have h5 : c * ‖p - x‖ ≤ 2 * c * r₁ := by
          have : ‖p - x‖ ≤ 2 * r₁ := by
            calc ‖p - x‖ ≤ ‖p - xBar‖ + ‖xBar - x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
              _ = ‖p - xBar‖ + ‖x - xBar‖ := by rw [norm_sub_rev xBar x]
              _ ≤ 3 * r₁ / 4 + r₁ / 8 := add_le_add hpxBar.le hxxBar.le
              _ ≤ 2 * r₁ := by linarith only [hr₁_pos]
          exact (mul_le_mul_of_nonneg_left this hc).trans_eq (by ring)
        linarith only [h3, h4, h5, hr₁_c, hc₀_c]
      have hy_cb : y ∈ closedBall xBar r₁ :=
        Metric.mem_closedBall.2 <| by
          have := Metric.mem_ball.1 hy
          rw [dist_eq_norm] at this ⊢
          linarith
      have hx_min := hp_min hy_cb
      rw [hp_eq_x] at hx_min
      by_cases hfy_top : f y = ⊤
      · simp [hfy_top]
      have hfx_coe : f x = ((f x).toReal : EReal) := (EReal.coe_toReal hx_top (hbot x)).symm
      have hfy_coe : f y = ((f y).toReal : EReal) := (EReal.coe_toReal hfy_top (hbot y)).symm
      dsimp [g] at hx_min
      rw [hfx_coe, hfy_coe, ← EReal.coe_mul (1 / (2 * lam)), ← EReal.coe_mul (1 / (2 * lam)),
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hx_min
      rw [hfy_coe, EReal.coe_le_coe_iff]
      have hsq : ‖x - w‖ ^ 2 - ‖y - w‖ ^ 2 =
          2 * ⟪w - x, y - x⟫_ℝ - ‖y - x‖ ^ 2 := by
        have h1 : ‖y - w‖ ^ 2 = ‖(y - x) - (w - x)‖ ^ 2 := by congr 1; abel
        rw [h1, norm_sub_sq_real (y - x) (w - x), norm_sub_rev x w,
          real_inner_comm (y - x) (w - x)]
        ring
      have hquad : (1 / (2 * lam)) * (‖x - w‖ ^ 2 - ‖y - w‖ ^ 2) =
          ⟪ζ, y - x⟫_ℝ - (1 / (2 * lam)) * ‖y - x‖ ^ 2 := by
        rw [hsq, show w - x = lam • ζ by simp [w], real_inner_smul_left]
        field_simp [hlam_pos.ne']
      have hcoeff : 1 / (2 * lam) = (1 / (2 * c₀)) * (1 + ‖ζ‖) := by
        simp only [lam]
        have hne' : (1 + ‖ζ‖) ≠ 0 := by positivity
        field_simp [hc₀_pos.ne']
      have hdiff_le : (1 / (2 * lam)) * (‖x - w‖ ^ 2 - ‖y - w‖ ^ 2) ≤
          (f y).toReal - (f x).toReal := by
        linarith
      rw [hquad, hcoeff] at hdiff_le
      linarith

end HypomonotonicityPlr

section GraphicalDerivAndRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- **Lemma `lem-smm-ld`**: If `F : E → Set E` is strongly locally monotone at
`(xBar, yBar) ∈ gph F` with modulus `ρ > 0`, then `DF(xBar, yBar)` is `ρ`-lower-definite. -/
theorem lem_smm_ld {F : E → Set E} {xBar yBar : E} {ρ : ℝ}
    (hmem : yBar ∈ F xBar) (hsmm : IsStronglyLocallyMonotoneAtWith F xBar yBar ρ) :
    VariationalAnalysis.IsLowerDefinite (VariationalAnalysis.graphicalDeriv F xBar yBar) ρ := by
  rw [isStronglyLocallyMonotoneAtWith_iff] at hsmm
  rcases hsmm with ⟨hρ, U, hU, V, hV, hmon⟩
  intro z d hd
  rw [VariationalAnalysis.mem_graphicalDeriv_iff,
    VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos] at hd
  rcases hd with ⟨s, w, hs_pos, hs0, hw_lim, hgraph⟩
  have hx_lim : Tendsto (fun k ↦ xBar + s k • (w k).1) atTop (𝓝 xBar) := by
    simpa using tendsto_const_nhds.add (hs0.smul ((continuous_fst.tendsto (z, d)).comp hw_lim))
  have hy_lim : Tendsto (fun k ↦ yBar + s k • (w k).2) atTop (𝓝 yBar) := by
    simpa using tendsto_const_nhds.add (hs0.smul ((continuous_snd.tendsto (z, d)).comp hw_lim))
  have hev : ∀ᶠ k in atTop, ρ * ‖(w k).1‖ ^ 2 ≤ ⟪(w k).2, (w k).1⟫_ℝ := by
    filter_upwards [hx_lim.eventually hU, hy_lim.eventually hV] with k hkU hkV
    have hfk : yBar + s k • (w k).2 ∈ F (xBar + s k • (w k).1) := hgraph k
    have hineq := hmon (xBar + s k • (w k).1) (yBar + s k • (w k).2) hfk hkU hkV
      xBar yBar hmem (mem_of_mem_nhds hU) (mem_of_mem_nhds hV)
    simp only [add_sub_cancel_left] at hineq
    rw [norm_smul, Real.norm_of_nonneg (hs_pos k).le, mul_pow,
      real_inner_smul_left, real_inner_smul_right] at hineq
    have hs2 : 0 < s k * s k := mul_pos (hs_pos k) (hs_pos k)
    nlinarith
  have hw1 : Tendsto (fun k ↦ (w k).1) atTop (𝓝 z) :=
    (continuous_fst.tendsto (z, d)).comp hw_lim
  have hw2 : Tendsto (fun k ↦ (w k).2) atTop (𝓝 d) :=
    (continuous_snd.tendsto (z, d)).comp hw_lim
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (hw1.norm.pow 2))
    (hw2.inner hw1) hev

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Helper: a locally Lipschitz map on an open set `U` is globally Lipschitz on any compact
subset `K ⊆ U`. -/
lemma isLocallyLipschitzOn_lipschitzOnWith_of_isCompact
    {F : Type*} [NormedAddCommGroup F] {f : E → F} {U K : Set E}
    (hf : IsLocallyLipschitzOn f U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ L : ℝ≥0, LipschitzOnWith L f K := by
  have hcover : ∀ z ∈ K, ∃ L : ℝ≥0, ∃ V ∈ 𝓝 z, LipschitzOnWith L f V :=
    fun z hz ↦ (isLocallyLipschitzOn_iff.1 hf) z (hKU hz)
  choose L V hV hLip using hcover
  have hF_cont : ContinuousOn f K := fun z hz ↦
    ((hLip z hz).continuousOn.continuousAt (hV z hz)).continuousWithinAt
  have hopen (y : K) : IsOpen (interior (V y.1 y.2)) := isOpen_interior
  have hmem (z : K) : z.1 ∈ ⋃ y : K, interior (V y.1 y.2) :=
    mem_iUnion.2 ⟨z, mem_interior_iff_mem_nhds.2 (hV z.1 z.2)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun y : K ↦ interior (V y.1 y.2)) hopen
    fun z hz ↦ hmem ⟨z, hz⟩
  by_cases hne : s.Nonempty
  · obtain ⟨δ₀, hδ₀, hleb⟩ := lebesgue_number_lemma_of_metric hK
      (c := fun y : {y : K // y ∈ s} ↦ interior (V y.1.1 y.1.2)) (fun _ ↦ isOpen_interior)
      fun z hz ↦ by
        obtain ⟨y, hy, hyz⟩ := mem_iUnion₂.1 (hs hz)
        exact mem_iUnion.2 ⟨⟨y, hy⟩, hyz⟩
    have hM_bdd : BddAbove ((fun p : E × E ↦ ‖f p.1 - f p.2‖) '' (K ×ˢ K)) :=
      (hK.prod hK).image_of_continuousOn
        ((hF_cont.comp continuousOn_fst (fun p hp ↦ (mem_prod.1 hp).1)).sub
          (hF_cont.comp continuousOn_snd (fun p hp ↦ (mem_prod.1 hp).2))).norm |>.bddAbove
    obtain ⟨M, hM⟩ := hM_bdd
    set K₀ : ℝ := max 0 (max (M / (δ₀ / 2)) ((s.sup (fun y ↦ L y.1 y.2) : ℝ≥0) : ℝ))
    refine ⟨⟨K₀, le_max_left _ _⟩, LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    by_cases hclose : dist z₁ z₂ < δ₀
    · obtain ⟨⟨y, hy_s⟩, hy_sub⟩ := hleb z₁ hz₁
      have hz₁V : z₁ ∈ V y.1 y.2 := interior_subset (hy_sub (Metric.mem_ball_self hδ₀))
      have hz₂V : z₂ ∈ V y.1 y.2 :=
        interior_subset (hy_sub (Metric.mem_ball.2 (by rwa [dist_comm])))
      have h1 := (hLip y.1 y.2).dist_le_mul z₁ hz₁V z₂ hz₂V
      rw [dist_eq_norm, dist_eq_norm] at h1
      have hLK : (L y.1 y.2 : ℝ) ≤ K₀ :=
        (NNReal.coe_le_coe.2 (Finset.le_sup (f := fun u : K ↦ L u.1 u.2) hy_s)).trans
          (le_trans (le_max_right _ _) (le_max_right _ _))
      exact h1.trans (mul_le_mul_of_nonneg_right hLK (norm_nonneg _))
    · have hdist_ge : δ₀ / 2 ≤ ‖z₁ - z₂‖ := by
        rw [not_lt, dist_eq_norm] at hclose; linarith
      have hFz : ‖f z₁ - f z₂‖ ≤ M := hM ⟨(z₁, z₂), ⟨hz₁, hz₂⟩, rfl⟩
      have hMK : M / (δ₀ / 2) ≤ K₀ := (le_max_left _ _).trans (le_max_right _ _)
      calc ‖f z₁ - f z₂‖ ≤ M := hFz
        _ = (M / (δ₀ / 2)) * (δ₀ / 2) := by field_simp [hδ₀.ne']
        _ ≤ K₀ * ‖z₁ - z₂‖ := mul_le_mul hMK hdist_ge (by positivity) (le_max_left _ _)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hK_empty : K = ∅ := by
      rw [← subset_empty_iff]
      intro z hz; simpa [hne] using hs hz
    subst hK_empty
    exact ⟨0, LipschitzOnWith.of_dist_le_mul fun z hz ↦ (notMem_empty z hz).elim⟩

omit [FiniteDimensional ℝ E] in
/-- Helper: composition of a locally Lipschitz map on `U` with an AC curve into `U`
is AC on `[a, b]`. -/
lemma isAbsolutelyContinuousOn_comp_of_locallyLipschitzOn
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {U : Set E} (hf : IsLocallyLipschitzOn f U)
    {x : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hx_ac : ODE.IsAbsolutelyContinuousOn x a b)
    (hx_mem : ∀ t ∈ Icc a b, x t ∈ U) :
    ODE.IsAbsolutelyContinuousOn (f ∘ x) a b := by
  have hx_cont : ContinuousOn x (Icc a b) := hx_ac.continuousOn hab
  obtain ⟨K, hK⟩ := isLocallyLipschitzOn_lipschitzOnWith_of_isCompact hf
    (isCompact_Icc.image_of_continuousOn hx_cont) (image_subset_iff.2 hx_mem)
  exact ODE.isAbsolutelyContinuousOn_comp_lipschitz hab hK (fun t ht ↦ mem_image_of_mem x ht) hx_ac

omit [FiniteDimensional ℝ E] in
/-- Pointwise graphical derivative chain rule at a differentiability point. -/
theorem graphicalDerivSingle_comp_hasDerivAt {F : E → E} {x : ℝ → E} {t : ℝ} {x' y' : E}
    (hF : ∃ L : ℝ≥0, ∃ V ∈ 𝓝 (x t), LipschitzOnWith L F V)
    (hx : HasDerivAt x x' t) (hFx : HasDerivAt (F ∘ x) y' t) :
    VariationalAnalysis.graphicalDeriv (fun z ↦ {F z}) (x t) (F (x t)) x' = {y'} := by
  obtain ⟨L, V, hV, hLip⟩ := hF
  ext d
  rw [mem_singleton_iff, VariationalAnalysis.mem_graphicalDeriv_iff]
  constructor
  · intro hd
    rw [VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos] at hd
    rcases hd with ⟨s, w, hs_pos, hs0, hw_lim, hgraph⟩
    have hx_lim : Tendsto (fun k ↦ x t + s k • (w k).1) atTop (𝓝 (x t)) := by
      simpa using tendsto_const_nhds.add (hs0.smul ((continuous_fst.tendsto (x', d)).comp hw_lim))
    have hxt_lim : Tendsto (fun k ↦ x (t + s k)) atTop (𝓝 (x t)) :=
      hx.continuousAt.tendsto.comp (by simpa using (tendsto_const_nhds (x := t)).add hs0)
    have hdiff_slope : Tendsto (fun k ↦ (s k)⁻¹ • (F (x (t + s k)) - F (x t))) atTop (𝓝 y') := by
      have h1 := (hasDerivAt_iff_tendsto_slope.1 hFx).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun k ↦ t + s k)
          (by simpa using (tendsto_const_nhds (x := t)).add hs0)
          (Eventually.of_forall fun k ↦ (lt_add_of_pos_right t (hs_pos k)).ne'))
      refine h1.congr fun k ↦ ?_
      simp [slope_def_module, add_sub_cancel_left]
    have hx_slope : Tendsto (fun k ↦ (s k)⁻¹ • (x (t + s k) - x t)) atTop (𝓝 x') := by
      have h1 := (hasDerivAt_iff_tendsto_slope.1 hx).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun k ↦ t + s k)
          (by simpa using (tendsto_const_nhds (x := t)).add hs0)
          (Eventually.of_forall fun k ↦ (lt_add_of_pos_right t (hs_pos k)).ne'))
      refine h1.congr fun k ↦ ?_
      simp [slope_def_module, add_sub_cancel_left]
    have hw1 : Tendsto (fun k ↦ (w k).1) atTop (𝓝 x') :=
      (continuous_fst.tendsto (x', d)).comp hw_lim
    have hw2 : Tendsto (fun k ↦ (w k).2) atTop (𝓝 d) :=
      (continuous_snd.tendsto (x', d)).comp hw_lim
    have hnorm_zero : Tendsto (fun k ↦ ‖(s k)⁻¹ • (F (x (t + s k)) - F (x t)) - (w k).2‖)
        atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa [mul_zero] using (hx_slope.sub hw1).norm.const_mul (L : ℝ))
      filter_upwards [hxt_lim.eventually hV, hx_lim.eventually hV] with k hk1 hk2
      have hfk : F (x t) + s k • (w k).2 = F (x t + s k • (w k).1) := by
        simpa [SetValuedMap.mem_graph_iff] using hgraph k
      have hwk2 : (w k).2 = (s k)⁻¹ • (F (x t + s k • (w k).1) - F (x t)) := by
        rw [← hfk, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (hs_pos k).ne', one_smul]
      rw [hwk2, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (hs_pos k).le)]
      have hlip_k := hLip.dist_le_mul (x (t + s k)) hk1 (x t + s k • (w k).1) hk2
      rw [dist_eq_norm, dist_eq_norm] at hlip_k
      calc (s k)⁻¹ * ‖F (x (t + s k)) - F (x t + s k • (w k).1)‖
          ≤ (s k)⁻¹ * ((L : ℝ) * ‖x (t + s k) - (x t + s k • (w k).1)‖) :=
            mul_le_mul_of_nonneg_left hlip_k (inv_nonneg.2 (hs_pos k).le)
        _ = (L : ℝ) * ‖(s k)⁻¹ • (x (t + s k) - x t) - (w k).1‖ := by
            have h1 : (s k)⁻¹ • (x (t + s k) - x t) - (w k).1 =
                (s k)⁻¹ • (x (t + s k) - (x t + s k • (w k).1)) := by
              rw [smul_sub, sub_sub, smul_sub (s k)⁻¹, smul_add (s k)⁻¹, smul_smul,
                inv_mul_cancel₀ (hs_pos k).ne', one_smul]
            rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hs_pos k).le)]
            ring
    have hdiff_zero := tendsto_zero_iff_norm_tendsto_zero.2 hnorm_zero
    have h_lim_d : Tendsto (fun k ↦ (s k)⁻¹ • (F (x (t + s k)) - F (x t))) atTop (𝓝 d) := by
      simpa [sub_add_cancel, zero_add] using hdiff_zero.add hw2
    exact (tendsto_nhds_unique hdiff_slope h_lim_d).symm
  · rintro rfl
    rw [VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos]
    let h : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)
    have hh_pos : ∀ n, 0 < h n := fun n ↦ by positivity
    have hh0 : Tendsto h atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨h, fun n ↦ ((h n)⁻¹ • (x (t + h n) - x t), (h n)⁻¹ • (F (x (t + h n)) - F (x t))),
      hh_pos, hh0, ?_, fun n ↦ ?_⟩
    · have h1 : Tendsto (fun n ↦ (h n)⁻¹ • (x (t + h n) - x t)) atTop (𝓝 x') := by
        have ht := (hasDerivAt_iff_tendsto_slope.1 hx).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun n ↦ t + h n)
            (by simpa using (tendsto_const_nhds (x := t)).add hh0)
            (Eventually.of_forall fun n ↦ (lt_add_of_pos_right t (hh_pos n)).ne'))
        exact ht.congr fun n ↦ by simp [slope_def_module, add_sub_cancel_left]
      have h2 : Tendsto (fun n ↦ (h n)⁻¹ • (F (x (t + h n)) - F (x t))) atTop (𝓝 d) := by
        have ht := (hasDerivAt_iff_tendsto_slope.1 hFx).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun n ↦ t + h n)
            (by simpa using (tendsto_const_nhds (x := t)).add hh0)
            (Eventually.of_forall fun n ↦ (lt_add_of_pos_right t (hh_pos n)).ne'))
        exact ht.congr fun n ↦ by simp [slope_def_module, add_sub_cancel_left]
      exact h1.prodMk_nhds h2
    · simp [SetValuedMap.mem_graph_iff, smul_smul, mul_inv_cancel₀ (hh_pos n).ne']

/-- **Lemma `lemma_cotingent_lips` ([MR2458436, Theorem 5.3.2])**:
If `F : E → E` is locally Lipschitz on an open set `U` and `x : ℝ → E` is locally absolutely
continuous on `[0, ∞)` with `x([0, ∞)) ⊆ U`, then for a.e. `t > 0`,
`DF(x(t))(ẋ(t)) = {d/dt (F ∘ x)(t)}`. -/
theorem lemma_cotingent_lips {F : E → E} {U : Set E}
    (hF : IsLocallyLipschitzOn F U) {x : ℝ → E}
    (hx_ac : ∀ b ≥ (0 : ℝ), ODE.IsAbsolutelyContinuousOn x 0 b)
    (hx_mem : ∀ t ≥ (0 : ℝ), x t ∈ U) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      VariationalAnalysis.graphicalDeriv (fun z ↦ {F z}) (x t) (F (x t)) (deriv x t) =
        {deriv (F ∘ x) t} := by
  have hx_ae : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      HasDerivAt x (deriv x t) t ∧ HasDerivAt (F ∘ x) (deriv (F ∘ x) t) t := by
    have hIoi : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioo (0 : ℝ) ((n : ℝ) + 1) := by
      ext t; simp only [mem_Ioi, mem_iUnion, mem_Ioo]
      exact ⟨fun ht ↦ ⟨Nat.floor t, ht, Nat.lt_floor_add_one t⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
    rw [hIoi, ae_restrict_iUnion_iff]
    intro n
    have hFx_ac : ODE.IsAbsolutelyContinuousOn (F ∘ x) 0 ((n : ℝ) + 1) :=
      isAbsolutelyContinuousOn_comp_of_locallyLipschitzOn hF (by positivity)
        (hx_ac _ (by positivity)) fun t ht ↦ hx_mem t ht.1
    have h1 := ((hx_ac ((n : ℝ) + 1) (by positivity)).ae_hasDerivAt_deriv (by positivity))
    have h2 := (hFx_ac.ae_hasDerivAt_deriv (by positivity))
    exact ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self (h1.and h2)
  filter_upwards [hx_ae, ae_restrict_mem measurableSet_Ioi] with t ⟨hx_d, hFx_d⟩ ht
  exact graphicalDerivSingle_comp_hasDerivAt
    ((isLocallyLipschitzOn_iff.1 hF) (x t) (hx_mem t ht.le)) hx_d hFx_d

/-- Finite-interval version of `lemma_cotingent_lips` on `[a, b]`. -/
theorem lemma_cotingent_lips_Icc {F : E → E} {U : Set E}
    (hF : IsLocallyLipschitzOn F U) {x : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hx_ac : ODE.IsAbsolutelyContinuousOn x a b)
    (hx_mem : ∀ t ∈ Icc a b, x t ∈ U) :
    ∀ᵐ t ∂(volume.restrict (Icc a b)),
      VariationalAnalysis.graphicalDeriv (fun z ↦ {F z}) (x t) (F (x t)) (deriv x t) =
        {deriv (F ∘ x) t} := by
  have hFx_ac : ODE.IsAbsolutelyContinuousOn (F ∘ x) a b :=
    isAbsolutelyContinuousOn_comp_of_locallyLipschitzOn hF hab hx_ac hx_mem
  filter_upwards [hx_ac.ae_hasDerivAt_deriv hab, hFx_ac.ae_hasDerivAt_deriv hab,
    ae_restrict_mem measurableSet_Icc] with t hx_d hFx_d ht
  exact graphicalDerivSingle_comp_hasDerivAt
    ((isLocallyLipschitzOn_iff.1 hF) (x t) (hx_mem t ht)) hx_d hFx_d

/-- **Proposition `prop-s-m-r`**: If `F : E → E` is locally Lipschitz around `xBar` and `DF` is
`ρ`-lower-definite around `xBar` (`ρ > 0`), then `F` is strongly metrically regular around
`(xBar, F xBar)`. -/
theorem prop_s_m_r {F : E → E} {xBar : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hF_lip : ∃ U ∈ 𝓝 xBar, IsLocallyLipschitzOn F U)
    (hF_ld : ∃ V ∈ 𝓝 xBar, IsLowerDefiniteOn F V ρ) :
    VariationalAnalysis.IsStronglyMetricallyRegularAround (fun z ↦ {F z}) xBar (F xBar) := by
  simp only [isLocallyLipschitzOn_iff, isLowerDefiniteOn_iff] at hF_lip hF_ld
  rcases hF_lip with ⟨U, hU, hLipU⟩
  rcases hF_ld with ⟨V, hV, hLdV⟩
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU hV)
  have h_smon : ∀ x₁ ∈ ball xBar δ, ∀ x₂ ∈ ball xBar δ,
      ρ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪F x₁ - F x₂, x₁ - x₂⟫_ℝ := by
    intro x₁ hx₁ x₂ hx₂
    let α : ℝ → E := fun t ↦ x₂ + t • (x₁ - x₂)
    have hα_deriv (t : ℝ) : HasDerivAt α (x₁ - x₂) t := by
      simpa [α] using ((hasDerivAt_id t).smul_const (x₁ - x₂)).const_add x₂
    have hα_mem : ∀ t ∈ Icc (0 : ℝ) 1, α t ∈ ball xBar δ := fun t ht ↦ by
      have : α t = (1 - t) • x₂ + t • x₁ := by
        dsimp [α]; rw [sub_smul, one_smul, smul_sub]; abel
      rw [this]
      exact (convex_ball xBar δ) hx₂ hx₁ (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    have hα_ac : ODE.IsAbsolutelyContinuousOn α 0 1 :=
      ⟨fun _ ↦ x₁ - x₂, intervalIntegrable_const, fun t _ ↦ by
        dsimp [α]; rw [intervalIntegral.integral_const, sub_zero, zero_smul, add_zero]⟩
    have hFα_ac : ODE.IsAbsolutelyContinuousOn (F ∘ α) 0 1 :=
      isAbsolutelyContinuousOn_comp_of_locallyLipschitzOn
        (isLocallyLipschitzOn_iff.2 fun z hz ↦ hLipU z (hδ_sub hz).1) zero_le_one hα_ac hα_mem
    have hcot := lemma_cotingent_lips_Icc
      (isLocallyLipschitzOn_iff.2 fun z hz ↦ hLipU z (hδ_sub hz).1) zero_le_one hα_ac hα_mem
    have h_ae : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
        ρ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪deriv (F ∘ α) t, x₁ - x₂⟫_ℝ := by
      filter_upwards [hcot, ae_restrict_mem measurableSet_Icc] with t ht_cot ht_mem
      have hd_mem : deriv (F ∘ α) t ∈ graphicalDerivSingle F (α t) (x₁ - x₂) := by
        rw [(hα_deriv t).deriv] at ht_cot
        rw [graphicalDerivSingle_def, ht_cot]
        exact mem_singleton _
      exact hLdV (α t) (hδ_sub (hα_mem t ht_mem)).2 (x₁ - x₂) (deriv (F ∘ α) t) hd_mem
    have hint_g : IntervalIntegrable (fun t ↦ ⟪deriv (F ∘ α) t, x₁ - x₂⟫_ℝ) volume 0 1 := by
      have h1 : IntervalIntegrable (deriv (F ∘ α)) volume 0 1 :=
        hFα_ac.intervalIntegrable_deriv zero_le_one
      exact ⟨((innerSL ℝ (x₁ - x₂)).integrable_comp h1.1).congr
        (Eventually.of_forall fun _ ↦ real_inner_comm _ _),
        ((innerSL ℝ (x₁ - x₂)).integrable_comp h1.2).congr
        (Eventually.of_forall fun _ ↦ real_inner_comm _ _)⟩
    have hint_const : IntervalIntegrable (fun _ : ℝ ↦ ρ * ‖x₁ - x₂‖ ^ 2) volume 0 1 :=
      intervalIntegrable_const
    have hineq_int : (∫ _ in (0 : ℝ)..1, ρ * ‖x₁ - x₂‖ ^ 2) ≤
        ∫ t in (0 : ℝ)..1, ⟪deriv (F ∘ α) t, x₁ - x₂⟫_ℝ :=
      intervalIntegral.integral_mono_ae_restrict zero_le_one hint_const hint_g h_ae
    have hftc : ∫ t in (0 : ℝ)..1, deriv (F ∘ α) t = F x₁ - F x₂ := by
      have := hFα_ac.integral_deriv_eq_sub zero_le_one
      simpa [α] using this
    have hcomm : ∫ t in (0 : ℝ)..1, ⟪deriv (F ∘ α) t, x₁ - x₂⟫_ℝ =
        ⟪∫ t in (0 : ℝ)..1, deriv (F ∘ α) t, x₁ - x₂⟫_ℝ := by
      have hc := (innerSL ℝ (x₁ - x₂)).intervalIntegral_comp_comm
        (hFα_ac.intervalIntegrable_deriv zero_le_one)
      simpa only [innerSL_apply_apply, real_inner_comm] using hc
    rw [hcomm, hftc, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hineq_int
    exact hineq_int
  have hnorm_lb : ∀ x₁ ∈ ball xBar δ, ∀ x₂ ∈ ball xBar δ, ρ * ‖x₁ - x₂‖ ≤ ‖F x₁ - F x₂‖ := by
    intro x₁ hx₁ x₂ hx₂
    by_cases heq : x₁ = x₂
    · simp [heq]
    · have hpos : 0 < ‖x₁ - x₂‖ := norm_pos_iff.2 (sub_ne_zero.2 heq)
      have h1 := h_smon x₁ hx₁ x₂ hx₂
      have h2 := real_inner_le_norm (F x₁ - F x₂) (x₁ - x₂)
      nlinarith
  have hinj : InjOn F (ball xBar δ) := fun x₁ hx₁ x₂ hx₂ hFx ↦ by
    have hle := hnorm_lb x₁ hx₁ x₂ hx₂
    rw [hFx, sub_self, norm_zero] at hle
    have : ‖x₁ - x₂‖ ≤ 0 := by nlinarith
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have hcont : ContinuousOn F (ball xBar δ) := fun z hz ↦ by
    obtain ⟨L, V', hV', hLip⟩ := hLipU z (hδ_sub hz).1
    exact ((hLip.continuousOn.continuousAt hV').continuousWithinAt)
  have himg_open : IsOpen (F '' ball xBar δ) :=
    @IsOpen.image_of_continuousOn_of_injOn E E E E _ _ _ _ _ _ (chartedSpaceSelf E) _
      (chartedSpaceSelf E) F (ball xBar δ) Metric.isOpen_ball hcont hinj rfl
  obtain ⟨r', hr', hr'_sub⟩ :=
    Metric.mem_nhds_iff.1 (himg_open.mem_nhds (mem_image_of_mem F (Metric.mem_ball_self hδ)))
  classical
  let h : E → E := fun y ↦
    if hy : y ∈ F '' ball xBar δ then Classical.choose hy else xBar
  have hh_spec {y : E} (hy : y ∈ F '' ball xBar δ) :
      h y ∈ ball xBar δ ∧ F (h y) = y := by
    dsimp [h]; split_ifs; exact Classical.choose_spec hy
  refine ⟨rfl, δ, hδ, r', hr', h, ⟨ρ⁻¹, by positivity⟩, ?_, ?_, ?_, ?_⟩
  · refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
    obtain ⟨hy₁_ball, hFy₁⟩ := hh_spec (hr'_sub hy₁)
    obtain ⟨hy₂_ball, hFy₂⟩ := hh_spec (hr'_sub hy₂)
    rw [dist_eq_norm, dist_eq_norm]
    have hlb := hnorm_lb (h y₁) hy₁_ball (h y₂) hy₂_ball
    rw [hFy₁, hFy₂] at hlb
    calc ‖h y₁ - h y₂‖ = ρ⁻¹ * (ρ * ‖h y₁ - h y₂‖) := by field_simp [hρ.ne']
      _ ≤ ρ⁻¹ * ‖y₁ - y₂‖ := mul_le_mul_of_nonneg_left hlb (inv_nonneg.2 hρ.le)
  · exact hinj (hh_spec (hr'_sub (Metric.mem_ball_self hr'))).1 (Metric.mem_ball_self hδ)
      (hh_spec (hr'_sub (Metric.mem_ball_self hr'))).2
  · intro y hy
    obtain ⟨hball, hFy⟩ := hh_spec (hr'_sub hy)
    exact ⟨hball, hFy.symm⟩
  · intro x hx y hy hFx
    rw [Set.mem_singleton_iff] at hFx
    obtain ⟨hball, hFy⟩ := hh_spec (hr'_sub hy)
    exact hinj hx hball (hFx.symm.trans hFy.symm)

end GraphicalDerivAndRegularity

end Papers.arxiv_2412_05952
