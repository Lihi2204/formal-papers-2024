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

public import Papers.arxiv_2412_05952.ChainRules
public import PaperLib.Analysis.Variational.MoreauDecomposition

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Moreau Envelope Properties and Value Continuity (`arXiv:2412.05952`, Appendix A)

Moreau envelope regularization of primal lower regular functions (`envelope_lemma`,
`[MR2252239, Prop 2.8]`), local Lipschitz continuity of locally bounded-above plr functions
(`[MR3108443, Prop 25.5]`), subdifferential value continuity (`[MR2252239, Cor 1.7]`), and
local cutoff indicators for *A Newton-Like Dynamical System for Nonsmooth and Nonconvex
Optimization* (`arXiv:2412.05952`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2412_05952

section Cutoff

variable {E : Type*} [PseudoMetricSpace E]

/-- Cutoff of `h : E → EReal` to the closed ball `closedBall xBar r`, equal to `h z` inside
`closedBall xBar r` and `⊤` outside. -/
noncomputable def localCutoff (h : E → EReal) (xBar : E) (r : ℝ) : E → EReal := by
  classical exact fun z ↦ if z ∈ closedBall xBar r then h z else ⊤

lemma localCutoff_def (h : E → EReal) (xBar : E) (r : ℝ) :
    localCutoff h xBar r =
      (by classical exact fun z ↦ if z ∈ closedBall xBar r then h z else ⊤) :=
  (rfl)

lemma localCutoff_apply (h : E → EReal) (xBar : E) (r : ℝ) (z : E) :
    localCutoff h xBar r z = (by classical exact if z ∈ closedBall xBar r then h z else ⊤) :=
  (rfl)

@[simp] lemma localCutoff_of_mem {h : E → EReal} {xBar : E} {r : ℝ} {z : E}
    (hz : z ∈ closedBall xBar r) : localCutoff h xBar r z = h z := by
  classical simp [localCutoff_apply, hz]

@[simp] lemma localCutoff_of_notMem {h : E → EReal} {xBar : E} {r : ℝ} {z : E}
    (hz : z ∉ closedBall xBar r) : localCutoff h xBar r z = ⊤ := by
  classical simp [localCutoff_apply, hz]

lemma localCutoff_ne_bot {h : E → EReal} (hbot : ∀ z, h z ≠ ⊥) (xBar : E) (r : ℝ) (z : E) :
    localCutoff h xBar r z ≠ ⊥ := by
  by_cases hz : z ∈ closedBall xBar r
  · rw [localCutoff_of_mem hz]; exact hbot z
  · rw [localCutoff_of_notMem hz]; exact top_ne_bot

lemma le_localCutoff (h : E → EReal) (xBar : E) (r : ℝ) (z : E) :
    h z ≤ localCutoff h xBar r z := by
  by_cases hz : z ∈ closedBall xBar r
  · rw [localCutoff_of_mem hz]
  · rw [localCutoff_of_notMem hz]; exact le_top

lemma lowerSemicontinuous_localCutoff {h : E → EReal} (hlsc : LowerSemicontinuous h)
    (xBar : E) (r : ℝ) : LowerSemicontinuous (localCutoff h xBar r) := by
  intro z a ha
  by_cases hz : z ∈ closedBall xBar r
  · rw [localCutoff_of_mem hz] at ha
    exact (hlsc z a ha).mono fun w hw ↦ hw.trans_le (le_localCutoff h xBar r w)
  · filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
    rwa [localCutoff_of_notMem hw, ← localCutoff_of_notMem hz]

end Cutoff

section ProximalHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma isLocalMin_quad_mem_innerFrechetSubdiff {f : E → EReal} {p w : E} {lam : ℝ}
    (hlam : 0 < lam) (hp_bot : f p ≠ ⊥) (hp_top : f p ≠ ⊤)
    (hmin : IsLocalMin (fun z ↦ f z + (((1 / (2 * lam)) * ‖z - w‖ ^ 2 : ℝ) : EReal)) p) :
    lam⁻¹ • (w - p) ∈ VariationalAnalysis.innerFrechetSubdiff f p := by
  let g : E → ℝ := fun z ↦ (1 / (2 * lam)) * ‖z - w‖ ^ 2
  have hg_fderiv : HasFDerivAt g (innerSL ℝ (lam⁻¹ • (p - w))) p := by
    have h1 := ((hasStrictFDerivAt_norm_sq (p - w)).comp p
      ((hasStrictFDerivAt_id p).sub_const w)).const_mul (1 / (2 * lam))
    refine h1.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, real_inner_smul_left, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp [hlam.ne']
  have hsum_bot : f p + (g p : EReal) ≠ ⊥ := EReal.add_ne_bot_iff.2 ⟨hp_bot, EReal.coe_ne_bot _⟩
  have hsum_top : f p + (g p : EReal) ≠ ⊤ := EReal.add_ne_top hp_top (EReal.coe_ne_top _)
  have hzero : (0 : E →L[ℝ] ℝ) ∈
      VariationalAnalysis.frechetSubdiff (fun z ↦ f z + (g z : EReal)) p :=
    VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin hsum_bot hsum_top hmin
  have hsub :=
    (VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hg_fderiv).1 hzero
  have heq : (0 : E →L[ℝ] ℝ) - innerSL ℝ (lam⁻¹ • (p - w)) = innerSL ℝ (lam⁻¹ • (w - p)) := by
    ext v
    simp only [sub_apply, zero_apply, innerSL_apply_apply, real_inner_smul_left, ← neg_sub p w,
      inner_neg_left]
    ring
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff, ← heq]
  exact hsub

end ProximalHelpers

section PlrLipschitzAndContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **[MR3108443, Proposition 25.5]**: A primal lower regular function on an open set `Ω` that
is locally bounded above on `Ω` is finite-valued and locally Lipschitz on `Ω`. -/
theorem isLocallyLipschitzOn_toReal_of_isPlrOn_of_locallyBddAbove {f : E → EReal} {Ω : Set E}
    (hΩ : IsOpen Ω) (hbot : ∀ z, f z ≠ ⊥) (hplr : IsPlrOn f Ω)
    (hbdd : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ y ∈ U, f y ≤ (M : EReal)) :
    (∀ x ∈ Ω, f x ≠ ⊤) ∧ IsLocallyLipschitzOn (fun x ↦ (f x).toReal) Ω := by
  have hne_top : ∀ x ∈ Ω, f x ≠ ⊤ := fun x hx ↦ by
    obtain ⟨U, hU, M, hM⟩ := hbdd x hx
    exact ne_top_of_le_ne_top (EReal.coe_ne_top M) (hM x (mem_of_mem_nhds hU))
  refine ⟨hne_top, isLocallyLipschitzOn_iff.2 fun xBar hxBar ↦ ?_⟩
  obtain ⟨c, hplrAt⟩ := isPlrAt_iff.1 (isPlrOn_iff.1 hplr xBar hxBar)
  obtain ⟨hc, ε, hε, _, hlscB, hplrB⟩ := isPlrAtWith_iff.1 hplrAt
  obtain ⟨U₀, hU₀, M, hM⟩ := hbdd xBar hxBar
  have hxBar_top : f xBar ≠ ⊤ := hne_top xBar hxBar
  set m : ℝ := (f xBar).toReal - 1
  have hm_lt : (m : EReal) < f xBar := by
    conv_rhs => rw [← EReal.coe_toReal hxBar_top (hbot xBar)]
    exact EReal.coe_lt_coe_iff.2 (by dsimp [m]; linarith)
  have hV₀ : {z : E | (m : EReal) < f z} ∈ 𝓝 xBar :=
    hlscB xBar (Metric.mem_ball_self hε) m hm_lt
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem (hΩ.mem_nhds hxBar)
      (Filter.inter_mem (Metric.ball_mem_nhds xBar hε) (Filter.inter_mem hU₀ hV₀)))
  set r : ℝ := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hcb_sub : closedBall xBar r ⊆
      Ω ∩ (ball xBar ε ∩ (U₀ ∩ {z : E | (m : EReal) < f z})) :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hr₀_sub
  have hm_le_M : m ≤ M := by
    have h1 := hM xBar (mem_of_mem_nhds hU₀)
    conv_lhs at h1 => rw [← EReal.coe_toReal hxBar_top (hbot xBar)]
    rw [EReal.coe_le_coe_iff] at h1
    dsimp [m]; linarith
  have htop_cb : ∀ z ∈ closedBall xBar r, f z ≠ ⊤ :=
    fun z hz ↦ ne_top_of_le_ne_top (EReal.coe_ne_top M) (hM z (hcb_sub hz).2.2.1)
  have hle_M : ∀ z ∈ closedBall xBar r, (f z).toReal ≤ M := fun z hz ↦ by
    have h1 := hM z (hcb_sub hz).2.2.1
    conv_lhs at h1 => rw [← EReal.coe_toReal (htop_cb z hz) (hbot z)]
    exact EReal.coe_le_coe_iff.1 h1
  have hm_le : ∀ z ∈ closedBall xBar r, m ≤ (f z).toReal := fun z hz ↦ by
    have h1 := (hcb_sub hz).2.2.2
    change (m : EReal) < f z at h1
    conv_rhs at h1 => rw [← EReal.coe_toReal (htop_cb z hz) (hbot z)]
    exact (EReal.coe_lt_coe_iff.1 h1).le
  set lam₀ : ℝ := (r / 4) ^ 2 / (2 * (M - m + 1))
  have hlam₀_pos : 0 < lam₀ := by positivity
  set δ₀ : ℝ := min (r / 4) (1 / (2 * (c + 1)))
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
  set K₀ : ℝ := (M - m + c * δ₀ ^ 2) / (δ₀ / 2)
  have hK₀_nn : 0 ≤ K₀ := by positivity
  have h_prox_bound : ∀ y ∈ ball xBar (r / 4), ∀ lam : ℝ, 0 < lam → lam < lam₀ →
      ∃ p ∈ ball xBar (r / 2),
        (f p).toReal + (1 / (2 * lam)) * ‖p - y‖ ^ 2 ≤ (f y).toReal ∧
        ‖lam⁻¹ • (y - p)‖ ≤ K₀ ∧
        lam⁻¹ • (y - p) ∈ VariationalAnalysis.innerErealClarkeSubdiff f p := by
    intro y hy lam hlam hlam_lt
    let g : E → EReal := fun z ↦ f z + (((1 / (2 * lam)) * ‖z - y‖ ^ 2 : ℝ) : EReal)
    have hg_lsc : LowerSemicontinuousOn g (closedBall xBar r) := by
      intro z hz
      have hzlsc := hlscB z (hcb_sub hz).2.1
      have hq : ContinuousAt (fun u : E ↦ (1 / (2 * lam)) * ‖u - y‖ ^ 2) z :=
        (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).continuousAt
      exact (lowerSemicontinuousAt_add_continuousAt_coe hzlsc hq hbot).lowerSemicontinuousWithinAt
        (closedBall xBar r)
    obtain ⟨p, hp_cb, hp_min⟩ := hg_lsc.exists_isMinOn ⟨xBar, Metric.mem_closedBall_self hr.le⟩
      (isCompact_closedBall xBar r)
    have hy_cb : y ∈ closedBall xBar r :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hy)
    have hp_ineq : (f p).toReal + (1 / (2 * lam)) * ‖p - y‖ ^ 2 ≤ (f y).toReal := by
      have hmin_y : g p ≤ g y := hp_min hy_cb
      dsimp only [g] at hmin_y
      rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, EReal.coe_zero, add_zero,
        ← EReal.coe_toReal (htop_cb p hp_cb) (hbot p),
        ← EReal.coe_toReal (htop_cb y hy_cb) (hbot y), ← EReal.coe_add, EReal.coe_le_coe_iff]
        at hmin_y
      exact hmin_y
    have hpy_sq : ‖p - y‖ ^ 2 < (r / 4) ^ 2 := by
      have h1 : (1 / (2 * lam)) * ‖p - y‖ ^ 2 ≤ M - m := by
        linarith [hle_M y hy_cb, hm_le p hp_cb]
      have h2 : ‖p - y‖ ^ 2 ≤ 2 * lam * (M - m) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * lam)
        rwa [← mul_assoc, mul_one_div_cancel (by positivity : 2 * lam ≠ 0), one_mul] at hmul
      calc ‖p - y‖ ^ 2 ≤ 2 * lam * (M - m) := h2
        _ ≤ 2 * lam * (M - m + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ < 2 * lam₀ * (M - m + 1) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = (r / 4) ^ 2 := by dsimp [lam₀]; field_simp
    have hpy_lt : ‖p - y‖ < r / 4 := by nlinarith [norm_nonneg (p - y)]
    have hy_dist : ‖y - xBar‖ < r / 4 := by simpa [dist_eq_norm] using Metric.mem_ball.1 hy
    have hp_ball2 : p ∈ ball xBar (r / 2) := Metric.mem_ball.2 <| by
      rw [dist_eq_norm]
      calc ‖p - xBar‖ ≤ ‖p - y‖ + ‖y - xBar‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < r / 4 + r / 4 := add_lt_add hpy_lt hy_dist
        _ = r / 2 := by ring
    have hp_ball_r : p ∈ ball xBar r := Metric.ball_subset_ball (by linarith) hp_ball2
    have hmin_loc : IsLocalMin g p :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds p (by
        have hlt : ‖p - xBar‖ < r := by simpa [dist_eq_norm] using hp_ball_r
        exact sub_pos.2 hlt)) fun z hz ↦ hp_min (Metric.ball_subset_closedBall (by
          rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
          have htri := norm_sub_le_norm_sub_add_norm_sub z p xBar
          linarith))
    set ζ : E := lam⁻¹ • (y - p)
    have hζ_fre : ζ ∈ VariationalAnalysis.innerFrechetSubdiff f p :=
      isLocalMin_quad_mem_innerFrechetSubdiff hlam (hbot p) (htop_cb p hp_cb) hmin_loc
    have hζ_clarke : ζ ∈ VariationalAnalysis.innerErealClarkeSubdiff f p :=
      innerFrechetSubdiff_subset_innerErealClarkeSubdiff f p hζ_fre
    have hζ_norm : ‖ζ‖ ≤ K₀ := by
      by_cases hζ0 : ζ = 0
      · rw [hζ0, norm_zero]; exact hK₀_nn
      have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
      set z : E := p + δ₀ • (‖ζ‖⁻¹ • ζ)
      have hzp_norm : ‖z - p‖ = δ₀ := by
        rw [show z - p = δ₀ • (‖ζ‖⁻¹ • ζ) by simp [z], norm_smul, norm_smul,
          Real.norm_of_nonneg hδ₀_pos.le, Real.norm_of_nonneg (inv_nonneg.2 hζ_pos.le),
          inv_mul_cancel₀ hζ_pos.ne', mul_one]
      have hz_cb : z ∈ closedBall xBar r := Metric.mem_closedBall.2 <| by
        rw [dist_eq_norm]
        have hp2 : ‖p - xBar‖ < r / 2 := by simpa [dist_eq_norm] using hp_ball2
        have hδr : δ₀ ≤ r / 4 := min_le_left _ _
        calc ‖z - xBar‖ ≤ ‖z - p‖ + ‖p - xBar‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ δ₀ + r / 2 := add_le_add hzp_norm.le hp2.le
          _ ≤ r := by linarith
      have hplr_z := hplrB p (hcb_sub hp_cb).2.1 ζ hζ_clarke z (hcb_sub hz_cb).2.1
      rw [← EReal.coe_toReal (htop_cb z hz_cb) (hbot z), EReal.coe_le_coe_iff] at hplr_z
      have hinner : ⟪ζ, z - p⟫_ℝ = δ₀ * ‖ζ‖ := by
        rw [show z - p = δ₀ • (‖ζ‖⁻¹ • ζ) by simp [z], real_inner_smul_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq, sq]
        field_simp [hζ_pos.ne']
      have hcδ : c * δ₀ ≤ 1 / 2 := by
        have h1 : δ₀ ≤ 1 / (2 * (c + 1)) := min_le_right _ _
        calc c * δ₀ ≤ c * (1 / (2 * (c + 1))) := mul_le_mul_of_nonneg_left h1 hc
          _ ≤ 1 / 2 := by
              rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
              linarith
      have hquad_le : c * (1 + ‖ζ‖) * δ₀ ^ 2 ≤ (δ₀ / 2) * ‖ζ‖ + c * δ₀ ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right hcδ (mul_nonneg hδ₀_pos.le (norm_nonneg ζ))
        nlinarith [sq_nonneg δ₀]
      have hbound_norm : (δ₀ / 2) * ‖ζ‖ ≤ M - m + c * δ₀ ^ 2 := by
        rw [hinner, hzp_norm] at hplr_z
        linarith [hle_M z hz_cb, hm_le p hp_cb, hquad_le]
      exact (le_div_iff₀ (half_pos hδ₀_pos)).2 (by linarith)
    exact ⟨p, hp_ball2, hp_ineq, hζ_norm, hζ_clarke⟩
  set L : ℝ := K₀ + c * (1 + K₀) * r
  have hL_nn : 0 ≤ L := by positivity
  refine ⟨L.toNNReal, ball xBar (r / 4), Metric.ball_mem_nhds xBar (by positivity),
    LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L hL_nn]
  have hineq_symm : ∀ a ∈ ball xBar (r / 4), ∀ b ∈ ball xBar (r / 4),
      (f a).toReal - (f b).toReal ≤ L * ‖a - b‖ := by
    intro a ha b hb
    let lamSeq : ℕ → ℝ := fun n ↦ lam₀ / ((n : ℝ) + 2)
    have hlam_pos : ∀ n, 0 < lamSeq n := fun n ↦ by positivity
    have hlam_lt : ∀ n, lamSeq n < lam₀ := fun n ↦
      div_lt_self hlam₀_pos (by linarith : (1 : ℝ) < (n : ℝ) + 2)
    have hlam_lim : Tendsto lamSeq atTop (𝓝 0) := by
      have ht := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).const_mul lam₀
      rw [mul_zero] at ht
      exact ht.congr fun n ↦ by dsimp [lamSeq]; push_cast; ring
    choose ps hps_ball hps_ineq hps_norm hps_sub using
      fun n ↦ h_prox_bound a ha (lamSeq n) (hlam_pos n) (hlam_lt n)
    have ha_cb : a ∈ closedBall xBar r :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) ha)
    have hb_cb : b ∈ closedBall xBar r :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hb)
    have hp_lim : Tendsto ps atTop (𝓝 a) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa [mul_zero] using (hlam_lim.const_mul (2 * (M - m + 1))).sqrt)
      have h1 : ‖ps n - a‖ ^ 2 ≤ 2 * (M - m + 1) * lamSeq n := by
        have hp_cb_n : ps n ∈ closedBall xBar r :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) (hps_ball n))
        have h2 := hps_ineq n
        have h3 : (1 / (2 * lamSeq n)) * ‖ps n - a‖ ^ 2 ≤ M - m + 1 := by
          linarith [hle_M a ha_cb, hm_le (ps n) hp_cb_n]
        have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * lamSeq n)
        rw [← mul_assoc, mul_one_div_cancel (by positivity : 2 * lamSeq n ≠ 0), one_mul] at h4
        linarith
      rw [← Real.sqrt_sq (norm_nonneg (ps n - a))]
      exact Real.sqrt_le_sqrt h1
    have hsub_ineq : ∀ n, (f (ps n)).toReal - K₀ * ‖b - ps n‖ - c * (1 + K₀) * ‖b - ps n‖ ^ 2 ≤
        (f b).toReal := fun n ↦ by
      have hp_cb_n : ps n ∈ closedBall xBar r :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) (hps_ball n))
      have hplr_n := hplrB (ps n) (hcb_sub hp_cb_n).2.1 ((lamSeq n)⁻¹ • (a - ps n))
        (hps_sub n) b (hcb_sub hb_cb).2.1
      rw [← EReal.coe_toReal (htop_cb b hb_cb) (hbot b), EReal.coe_le_coe_iff] at hplr_n
      have hcs : -K₀ * ‖b - ps n‖ ≤ ⟪(lamSeq n)⁻¹ • (a - ps n), b - ps n⟫_ℝ := by
        have h1 := abs_real_inner_le_norm ((lamSeq n)⁻¹ • (a - ps n)) (b - ps n)
        have h2 := (neg_le_of_abs_le h1)
        have h3 : ‖(lamSeq n)⁻¹ • (a - ps n)‖ * ‖b - ps n‖ ≤ K₀ * ‖b - ps n‖ :=
          mul_le_mul_of_nonneg_right (hps_norm n) (norm_nonneg _)
        linarith
      have hqc : c * (1 + ‖(lamSeq n)⁻¹ • (a - ps n)‖) * ‖b - ps n‖ ^ 2 ≤
          c * (1 + K₀) * ‖b - ps n‖ ^ 2 := by
        gcongr; exact hps_norm n
      linarith
    have hdelta : ∀ δ > (0 : ℝ),
        (f a).toReal - δ - K₀ * ‖b - a‖ - c * (1 + K₀) * ‖b - a‖ ^ 2 ≤ (f b).toReal := by
      intro δ hδ
      have hlt_a : (((f a).toReal - δ : ℝ) : EReal) < f a := by
        conv_rhs => rw [← EReal.coe_toReal (htop_cb a ha_cb) (hbot a)]
        exact EReal.coe_lt_coe_iff.2 (by linarith)
      have ha_ε : a ∈ ball xBar ε := (hcb_sub ha_cb).2.1
      have hev_a : ∀ᶠ n in atTop, (f a).toReal - δ ≤ (f (ps n)).toReal := by
        filter_upwards [hp_lim.eventually (hlscB a ha_ε _ hlt_a)] with n hn
        have hp_cb_n : ps n ∈ closedBall xBar r :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) (hps_ball n))
        change (((f a).toReal - δ : ℝ) : EReal) < f (ps n) at hn
        rw [← EReal.coe_toReal (htop_cb (ps n) hp_cb_n) (hbot (ps n)),
          EReal.coe_lt_coe_iff] at hn
        exact hn.le
      have hev_b : ∀ᶠ n in atTop,
          (f a).toReal - δ - K₀ * ‖b - ps n‖ - c * (1 + K₀) * ‖b - ps n‖ ^ 2 ≤ (f b).toReal := by
        filter_upwards [hev_a] with n hn
        linarith [hsub_ineq n]
      have hlim_rhs : Tendsto
          (fun n ↦ (f a).toReal - δ - K₀ * ‖b - ps n‖ - c * (1 + K₀) * ‖b - ps n‖ ^ 2)
          atTop (𝓝 ((f a).toReal - δ - K₀ * ‖b - a‖ - c * (1 + K₀) * ‖b - a‖ ^ 2)) := by
        have hbn : Tendsto (fun n ↦ ‖b - ps n‖) atTop (𝓝 ‖b - a‖) :=
          ((continuous_const.sub continuous_id).norm.continuousAt.tendsto).comp hp_lim
        exact ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hbn)).sub
          (tendsto_const_nhds.mul (hbn.pow 2)))
      exact le_of_tendsto hlim_rhs hev_b
    have hquad : (f a).toReal - (f b).toReal ≤ K₀ * ‖b - a‖ + c * (1 + K₀) * ‖b - a‖ ^ 2 := by
      by_contra hlt
      push Not at hlt
      set δ : ℝ := ((f a).toReal - (f b).toReal -
        (K₀ * ‖b - a‖ + c * (1 + K₀) * ‖b - a‖ ^ 2)) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith
      have hd := hdelta δ hδ
      dsimp [δ] at hd; linarith
    have hab_le_r : ‖b - a‖ ≤ r := by
      have ha_n : ‖a - xBar‖ < r / 4 := by simpa [dist_eq_norm] using Metric.mem_ball.1 ha
      have hb_n : ‖b - xBar‖ < r / 4 := by simpa [dist_eq_norm] using Metric.mem_ball.1 hb
      calc ‖b - a‖ ≤ ‖b - xBar‖ + ‖xBar - a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖b - xBar‖ + ‖a - xBar‖ := by rw [norm_sub_rev xBar a]
        _ ≤ r / 4 + r / 4 := add_le_add hb_n.le ha_n.le
        _ ≤ r := by linarith
    have hsq_le : ‖b - a‖ ^ 2 ≤ r * ‖b - a‖ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hab_le_r (norm_nonneg _)
    have hlin : K₀ * ‖b - a‖ + c * (1 + K₀) * ‖b - a‖ ^ 2 ≤ L * ‖b - a‖ := by
      have hmul : c * (1 + K₀) * ‖b - a‖ ^ 2 ≤ c * (1 + K₀) * (r * ‖b - a‖) :=
        mul_le_mul_of_nonneg_left hsq_le (by positivity)
      dsimp [L]; linarith
    have hfinal : (f a).toReal - (f b).toReal ≤ L * ‖b - a‖ := hquad.trans hlin
    rwa [norm_sub_rev b a] at hfinal
  have h1 := hineq_symm y₁ hy₁ y₂ hy₂
  have h2 := hineq_symm y₂ hy₂ y₁ hy₁
  rw [norm_sub_rev y₂ y₁] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

omit [FiniteDimensional ℝ E] in
/-- **[MR2252239, Corollary 1.7]**: Along a sequence `xs n → xStar` where `f` is plr at `xStar`
and admits uniformly bounded Clarke subgradients `ζs n ∈ ∂f(xs n)`, the function values
`(f (xs n)).toReal` converge to `(f xStar).toReal`. -/
theorem tendsto_toReal_of_isPlrAt_of_subdiff_bounded {f : E → EReal} {xStar : E}
    {xs ζs : ℕ → E} (hbot : ∀ z, f z ≠ ⊥) (htop : f xStar ≠ ⊤) (hplr : IsPlrAt f xStar)
    (hlim : Tendsto xs atTop (𝓝 xStar))
    (hsub : ∀ n, ζs n ∈ VariationalAnalysis.innerErealClarkeSubdiff f (xs n))
    (hbdd : ∃ M : ℝ, ∀ n, ‖ζs n‖ ≤ M) :
    (∀ᶠ n in atTop, f (xs n) ≠ ⊤) ∧
      Tendsto (fun n ↦ (f (xs n)).toReal) atTop (𝓝 (f xStar).toReal) := by
  have hfin : ∀ n, f (xs n) ≠ ⊤ := fun n ↦ innerErealClarkeSubdiff_ne_top (hsub n)
  refine ⟨Eventually.of_forall hfin, ?_⟩
  obtain ⟨c, hplrAt⟩ := isPlrAt_iff.1 hplr
  obtain ⟨hc, ε, hε, _, hlscB, hplrB⟩ := isPlrAtWith_iff.1 hplrAt
  obtain ⟨M, hM⟩ := hbdd
  have hM_nn : 0 ≤ M := (norm_nonneg (ζs 0)).trans (hM 0)
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hlt_star : (((f xStar).toReal - δ : ℝ) : EReal) < f xStar := by
    conv_rhs => rw [← EReal.coe_toReal htop (hbot xStar)]
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  have hev_lsc : ∀ᶠ n in atTop, (f xStar).toReal - δ < (f (xs n)).toReal := by
    filter_upwards [hlim.eventually (hlscB xStar (Metric.mem_ball_self hε) _ hlt_star)] with n hn
    change (((f xStar).toReal - δ : ℝ) : EReal) < f (xs n) at hn
    rw [← EReal.coe_toReal (hfin n) (hbot (xs n)), EReal.coe_lt_coe_iff] at hn
    exact hn
  have hev_ub : ∀ᶠ n in atTop, (f (xs n)).toReal < (f xStar).toReal + δ := by
    have hnorm_lim : Tendsto (fun n ↦ M * ‖xStar - xs n‖ + c * (1 + M) * ‖xStar - xs n‖ ^ 2)
        atTop (𝓝 0) := by
      have hdn : Tendsto (fun n ↦ ‖xStar - xs n‖) atTop (𝓝 0) :=
        (tendsto_iff_norm_sub_tendsto_zero.1 hlim).congr fun n ↦ norm_sub_rev _ _
      simpa [mul_zero, add_zero] using
        (tendsto_const_nhds.mul hdn).add (tendsto_const_nhds.mul (hdn.pow 2))
    filter_upwards [hlim.eventually (Metric.ball_mem_nhds xStar hε),
      hnorm_lim.eventually (Iio_mem_nhds hδ)] with n hmem hsmall
    have hineq := hplrB (xs n) hmem (ζs n) (hsub n) xStar (Metric.mem_ball_self hε)
    rw [← EReal.coe_toReal htop (hbot xStar), EReal.coe_le_coe_iff] at hineq
    have hcs : -M * ‖xStar - xs n‖ ≤ ⟪ζs n, xStar - xs n⟫_ℝ := by
      have h1 := abs_real_inner_le_norm (ζs n) (xStar - xs n)
      have h2 := neg_le_of_abs_le h1
      have h3 : ‖ζs n‖ * ‖xStar - xs n‖ ≤ M * ‖xStar - xs n‖ :=
        mul_le_mul_of_nonneg_right (hM n) (norm_nonneg _)
      linarith
    have hqc : c * (1 + ‖ζs n‖) * ‖xStar - xs n‖ ^ 2 ≤ c * (1 + M) * ‖xStar - xs n‖ ^ 2 := by
      gcongr; exact hM n
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hev_lsc.and hev_ub)
  exact ⟨N, fun n hn ↦ by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [(hN n hn).1],
    by linarith [(hN n hn).2]⟩⟩

omit [FiniteDimensional ℝ E] in
/-- Variant of `tendsto_toReal_of_isPlrAt_of_subdiff_bounded` expressed in terms of
`Metric.infDist 0 (innerErealClarkeSubdiff f (xs n))`. -/
theorem tendsto_toReal_objFun_of_infDist_bounded {f : E → EReal} {xStar : E}
    {xs : ℕ → E} (hbot : ∀ z, f z ≠ ⊥) (htop : f xStar ≠ ⊤) (hplr : IsPlrAt f xStar)
    (hlim : Tendsto xs atTop (𝓝 xStar))
    (hne : ∀ n, (VariationalAnalysis.innerErealClarkeSubdiff f (xs n)).Nonempty)
    (hbdd : ∃ M : ℝ, ∀ n,
      Metric.infDist (0 : E) (VariationalAnalysis.innerErealClarkeSubdiff f (xs n)) ≤ M) :
    (∀ᶠ n in atTop, f (xs n) ≠ ⊤) ∧
      Tendsto (fun n ↦ (f (xs n)).toReal) atTop (𝓝 (f xStar).toReal) := by
  obtain ⟨M, hM⟩ := hbdd
  have hex : ∀ n, ∃ ζ ∈ VariationalAnalysis.innerErealClarkeSubdiff f (xs n), ‖ζ‖ ≤ M + 1 := by
    intro n
    obtain ⟨ζ, hζ_mem, hζ_lt⟩ := (Metric.infDist_lt_iff (hne n)).1
      (lt_of_le_of_lt (hM n) (lt_add_one M))
    exact ⟨ζ, hζ_mem, (by simpa [dist_zero_left] using hζ_lt.le)⟩
  choose ζs hsub hnorm using hex
  exact tendsto_toReal_of_isPlrAt_of_subdiff_bounded hbot htop hplr hlim hsub ⟨M + 1, hnorm⟩

end PlrLipschitzAndContinuity

section EnvelopeLemma

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma envelope_res_nonempty [FiniteDimensional ℝ E] {h : E → EReal}
    (hbot : ∀ z, h z ≠ ⊥) (hlsc : LowerSemicontinuous h)
    {xBar : E} {s₀ l : ℝ} (hs₀ : 0 < s₀) (hl : 0 < l) (x : E) :
    (TauCeti.moreauYosidaResolvent (localCutoff h xBar (s₀ / 2)) l.toNNReal x).Nonempty := by
  set hBar := localCutoff h xBar (s₀ / 2)
  set τl : ℝ≥0 := l.toNNReal
  have hτl_pos : 0 < τl := Real.toNNReal_pos.2 hl
  have hBar_bot : ∀ z, hBar z ≠ ⊥ := localCutoff_ne_bot hbot xBar (s₀ / 2)
  have hBar_lsc : LowerSemicontinuous hBar := lowerSemicontinuous_localCutoff hlsc xBar (s₀ / 2)
  let g : E → EReal := fun z ↦ hBar z + (((dist x z ^ 2 / (2 * τl) : ℝ) : EReal))
  have hg_lsc : LowerSemicontinuousOn g (closedBall xBar (s₀ / 2)) := by
    intro z _
    have hq : ContinuousAt (fun u : E ↦ dist x u ^ 2 / (2 * (τl : ℝ))) z :=
      (((continuous_const.dist continuous_id).pow 2).div_const _).continuousAt
    exact (lowerSemicontinuousAt_add_continuousAt_coe (hBar_lsc z) hq
      hBar_bot).lowerSemicontinuousWithinAt (closedBall xBar (s₀ / 2))
  obtain ⟨p, _, hp_min⟩ := hg_lsc.exists_isMinOn
    ⟨xBar, Metric.mem_closedBall_self (by positivity)⟩ (isCompact_closedBall xBar (s₀ / 2))
  refine ⟨p, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn.2 (isMinOn_univ_iff.2 fun z ↦ ?_)⟩
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτl_pos x p,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτl_pos x z]
  by_cases hz_cb : z ∈ closedBall xBar (s₀ / 2)
  · exact hp_min hz_cb
  · have hz_top : hBar z = ⊤ := localCutoff_of_notMem hz_cb
    change g p ≤ hBar z + ((dist x z ^ 2 / (2 * (τl : ℝ)) : ℝ) : EReal)
    rw [hz_top, EReal.top_add_coe]
    exact le_top

private lemma envelope_res_prop {h : E → EReal} (hbot : ∀ z, h z ≠ ⊥)
    {x₀ : E} {O : Set E} {c s₀ : ℝ} (hc : 0 ≤ c) (hs₀ : 0 < s₀)
    (hsubO : closedBall x₀ s₀ ⊆ O) (hplr : IsPlrOnWith c h O)
    {xBar yBar : E} (hyBar : yBar ∈ VariationalAnalysis.innerErealClarkeSubdiff h xBar)
    (hxBar : ‖xBar - x₀‖ < s₀ / 18) {lam₀ l : ℝ} (hl : 0 < l) (hl_lt : l < lam₀)
    (h2lam₀_B₀ : 2 * lam₀ * (‖yBar‖ * (s₀ / 2) + c * (1 + ‖yBar‖) * (s₀ / 2) ^ 2 + 1) ≤
      (9 / 4) * (s₀ / 18) ^ 2)
    (hBar_proper : TauCeti.IsProper (localCutoff h xBar (s₀ / 2)))
    {x p : E} (hx : x ∈ ball x₀ (s₀ / 18))
    (hp : p ∈ TauCeti.moreauYosidaResolvent (localCutoff h xBar (s₀ / 2)) l.toNNReal x) :
    p ∈ closedBall xBar (s₀ / 2) ∧ h p ≠ ⊤ ∧
      ‖x - p‖ < 5 / 2 * (s₀ / 18) ∧ ‖p - x₀‖ < 63 / 8 * (s₀ / 18) ∧ p ∈ ball xBar (s₀ / 2) ∧
      l⁻¹ • (x - p) ∈ VariationalAnalysis.innerFrechetSubdiff h p := by
  set r₀ : ℝ := s₀ / 18
  set B₀ : ℝ := ‖yBar‖ * (s₀ / 2) + c * (1 + ‖yBar‖) * (s₀ / 2) ^ 2 + 1
  set τl : ℝ≥0 := l.toNNReal
  have hB₀_pos : 0 < B₀ := by positivity
  have hτl_pos : 0 < τl := Real.toNNReal_pos.2 hl
  have hτl_coe : (τl : ℝ) = l := Real.coe_toNNReal l hl.le
  have hcb_sub_O : closedBall xBar (s₀ / 2) ⊆ O := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    refine hsubO (Metric.ball_subset_closedBall (Metric.mem_ball.2 ?_))
    rw [dist_eq_norm]
    calc ‖z - x₀‖ ≤ ‖z - xBar‖ + ‖xBar - x₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < s₀ / 2 + s₀ / 18 := add_lt_add_of_le_of_lt hz hxBar
      _ < s₀ := by linarith only [hs₀]
  have hxBar_mem_O : xBar ∈ O := hcb_sub_O (Metric.mem_closedBall_self (by positivity))
  have hxBar_top : h xBar ≠ ⊤ := innerErealClarkeSubdiff_ne_top hyBar
  have hp_bar_top : localCutoff h xBar (s₀ / 2) p ≠ ⊤ :=
    TauCeti.apply_ne_top_of_mem_moreauYosidaResolvent hp
      (TauCeti.moreauYosida_ne_top_of_isProper hBar_proper hτl_pos x)
  have hp_cb : p ∈ closedBall xBar (s₀ / 2) := by
    by_contra hnot
    exact hp_bar_top (localCutoff_of_notMem hnot)
  have hp_top : h p ≠ ⊤ := by rwa [localCutoff_of_mem hp_cb] at hp_bar_top
  have hx_dist : ‖x - xBar‖ < 2 * r₀ := by
    have hx' : ‖x - x₀‖ < r₀ := by simpa [dist_eq_norm] using Metric.mem_ball.1 hx
    calc ‖x - xBar‖ ≤ ‖x - x₀‖ + ‖x₀ - xBar‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖x - x₀‖ + ‖xBar - x₀‖ := by rw [norm_sub_rev x₀ xBar]
      _ < r₀ + s₀ / 18 := add_lt_add hx' hxBar
      _ = 2 * r₀ := by dsimp [r₀]; ring
  have hmin_xBar := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτl_pos hp xBar
  rw [localCutoff_of_mem hp_cb, localCutoff_of_mem (Metric.mem_closedBall_self (by positivity)),
    dist_eq_norm, dist_eq_norm, hτl_coe, ← EReal.coe_toReal hp_top (hbot p),
    ← EReal.coe_toReal hxBar_top (hbot xBar), ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hmin_xBar
  have hplr_xBar := (isPlrOnWith_iff.1 hplr).2.2.2 xBar hxBar_mem_O yBar hyBar p (hcb_sub_O hp_cb)
  rw [← EReal.coe_toReal hp_top (hbot p), EReal.coe_le_coe_iff] at hplr_xBar
  have hp_xBar_le : ‖p - xBar‖ ≤ s₀ / 2 := by
    simpa [dist_eq_norm] using Metric.mem_closedBall.1 hp_cb
  have hdiff_le : (h xBar).toReal - (h p).toReal ≤ B₀ := by
    have hcs : -⟪yBar, p - xBar⟫_ℝ ≤ ‖yBar‖ * (s₀ / 2) := by
      have h1 := (abs_le.1 (abs_real_inner_le_norm yBar (p - xBar))).1
      have h2 := mul_le_mul_of_nonneg_left hp_xBar_le (norm_nonneg yBar)
      linarith only [h1, h2]
    have hqc : c * (1 + ‖yBar‖) * ‖p - xBar‖ ^ 2 ≤ c * (1 + ‖yBar‖) * (s₀ / 2) ^ 2 := by gcongr
    dsimp [B₀]; linarith only [hplr_xBar, hcs, hqc]
  have hxp_sq : ‖x - p‖ ^ 2 < (5 / 2 * r₀) ^ 2 := by
    have h1 : ‖x - p‖ ^ 2 / (2 * l) - ‖x - xBar‖ ^ 2 / (2 * l) ≤ B₀ := by
      linarith only [hmin_xBar, hdiff_le]
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * l)
    rw [mul_sub, mul_div_cancel₀ _ (by positivity), mul_div_cancel₀ _ (by positivity)] at hmul
    have hxx : ‖x - xBar‖ ^ 2 < (2 * r₀) ^ 2 := by
      nlinarith only [hx_dist, norm_nonneg (x - xBar)]
    have h2l : 2 * l * B₀ ≤ (9 / 4) * r₀ ^ 2 :=
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hl_lt.le (by positivity)) hB₀_pos.le).trans h2lam₀_B₀
    nlinarith only [hmul, hxx, h2l]
  have hxp_lt : ‖x - p‖ < 5 / 2 * r₀ := by
    have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
    nlinarith only [hxp_sq, norm_nonneg (x - p), hr₀_pos]
  have hpx₀ : ‖p - x₀‖ < 63 / 8 * r₀ := by
    have hx' : ‖x - x₀‖ < r₀ := by simpa [dist_eq_norm] using Metric.mem_ball.1 hx
    calc ‖p - x₀‖ ≤ ‖p - x‖ + ‖x - x₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖x - p‖ + ‖x - x₀‖ := by rw [norm_sub_rev p x]
      _ < 5 / 2 * r₀ + r₀ := add_lt_add hxp_lt hx'
      _ < 63 / 8 * r₀ := by linarith only [show 0 < r₀ by dsimp [r₀]; positivity]
  have hp_ball_xBar : p ∈ ball xBar (s₀ / 2) := Metric.mem_ball.2 <| by
    rw [dist_eq_norm]
    calc ‖p - xBar‖ ≤ ‖p - x‖ + ‖x - xBar‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖x - p‖ + ‖x - xBar‖ := by rw [norm_sub_rev p x]
      _ < 5 / 2 * r₀ + 2 * r₀ := add_lt_add hxp_lt hx_dist
      _ = s₀ / 4 := by dsimp [r₀]; ring
      _ < s₀ / 2 := by linarith only [hs₀]
  have hmin_loc : IsLocalMin
      (fun z ↦ h z + (((1 / (2 * l)) * ‖z - x‖ ^ 2 : ℝ) : EReal)) p := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hp_ball_xBar] with z hz
    have hmz := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτl_pos hp z
    rw [localCutoff_of_mem hp_cb, localCutoff_of_mem (Metric.ball_subset_closedBall hz),
      dist_eq_norm, dist_eq_norm, hτl_coe] at hmz
    simpa only [div_eq_inv_mul, one_div, one_mul, mul_one, norm_sub_rev x] using hmz
  exact ⟨hp_cb, hp_top, hxp_lt, hpx₀, hp_ball_xBar,
    isLocalMin_quad_mem_innerFrechetSubdiff hl (hbot p) hp_top hmin_loc⟩

private lemma envelope_res_pair {h : E → EReal} (hbot : ∀ z, h z ≠ ⊥)
    {x₀ : E} {O : Set E} {c s₀ : ℝ} (hc : 0 ≤ c) (hs₀ : 0 < s₀)
    (hsubO : closedBall x₀ s₀ ⊆ O) (hplr : IsPlrOnWith c h O)
    {xBar yBar : E} (hyBar : yBar ∈ VariationalAnalysis.innerErealClarkeSubdiff h xBar)
    (hxBar : ‖xBar - x₀‖ < s₀ / 18) {lam₀ l : ℝ} (hl : 0 < l) (hl_lt : l < lam₀)
    (h2c_2lam₀ : 2 * c * (2 * lam₀ + s₀ / 2) < 1)
    (h2lam₀_B₀ : 2 * lam₀ * (‖yBar‖ * (s₀ / 2) + c * (1 + ‖yBar‖) * (s₀ / 2) ^ 2 + 1) ≤
      (9 / 4) * (s₀ / 18) ^ 2)
    (hBar_proper : TauCeti.IsProper (localCutoff h xBar (s₀ / 2)))
    {x₁ p₁ x₂ p₂ : E}
    (hx₁ : x₁ ∈ ball x₀ (s₀ / 18))
    (hp₁ : p₁ ∈ TauCeti.moreauYosidaResolvent (localCutoff h xBar (s₀ / 2)) l.toNNReal x₁)
    (hx₂ : x₂ ∈ ball x₀ (s₀ / 18))
    (hp₂ : p₂ ∈ TauCeti.moreauYosidaResolvent (localCutoff h xBar (s₀ / 2)) l.toNNReal x₂) :
    (1 - 2 * c * (lam₀ + s₀ / 2)) * ‖p₁ - p₂‖ ^ 2 ≤ ‖x₁ - x₂‖ * ‖p₁ - p₂‖ ∧
      ‖l⁻¹ • (x₁ - p₁) - l⁻¹ • (x₂ - p₂)‖ ≤ l⁻¹ * ‖x₁ - x₂‖ := by
  have hcb_sub_O : closedBall xBar (s₀ / 2) ⊆ O := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    refine hsubO (Metric.ball_subset_closedBall (Metric.mem_ball.2 ?_))
    rw [dist_eq_norm]
    calc ‖z - x₀‖ ≤ ‖z - xBar‖ + ‖xBar - x₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < s₀ / 2 + s₀ / 18 := add_lt_add_of_le_of_lt hz hxBar
      _ < s₀ := by linarith only [hs₀]
  obtain ⟨hp₁_cb, _, hxp₁, _, _, hfre₁⟩ :=
    envelope_res_prop hbot hc hs₀ hsubO hplr hyBar hxBar hl hl_lt h2lam₀_B₀ hBar_proper hx₁ hp₁
  obtain ⟨hp₂_cb, _, hxp₂, _, _, hfre₂⟩ :=
    envelope_res_prop hbot hc hs₀ hsubO hplr hyBar hxBar hl hl_lt h2lam₀_B₀ hBar_proper hx₂ hp₂
  set ζ₁ : E := l⁻¹ • (x₁ - p₁)
  set ζ₂ : E := l⁻¹ • (x₂ - p₂)
  have hζ₁ := innerFrechetSubdiff_subset_innerErealClarkeSubdiff h p₁ hfre₁
  have hζ₂ := innerFrechetSubdiff_subset_innerErealClarkeSubdiff h p₂ hfre₂
  have hplr_ineq := (isPlrOnWith_iff.1 hplr).2.2.2
  have h1 := hplr_ineq p₁ (hcb_sub_O hp₁_cb) ζ₁ hζ₁ p₂ (hcb_sub_O hp₂_cb)
  have h2 := hplr_ineq p₂ (hcb_sub_O hp₂_cb) ζ₂ hζ₂ p₁ (hcb_sub_O hp₁_cb)
  rw [← EReal.coe_toReal (innerErealClarkeSubdiff_ne_top hζ₂) (hbot p₂),
    EReal.coe_le_coe_iff] at h1
  rw [← EReal.coe_toReal (innerErealClarkeSubdiff_ne_top hζ₁) (hbot p₁),
    EReal.coe_le_coe_iff] at h2
  have hlin : ⟪ζ₁, p₂ - p₁⟫_ℝ + ⟪ζ₂, p₁ - p₂⟫_ℝ = -⟪ζ₁ - ζ₂, p₁ - p₂⟫_ℝ := by
    rw [inner_sub_left, ← neg_sub p₁ p₂, inner_neg_right]; ring
  rw [norm_sub_rev p₂ p₁] at h1
  have hhypo : -(c * (2 + ‖ζ₁‖ + ‖ζ₂‖)) * ‖p₁ - p₂‖ ^ 2 ≤ ⟪ζ₁ - ζ₂, p₁ - p₂⟫_ℝ := by
    linarith only [h1, h2, hlin]
  have h_l_norms : l * (2 + ‖ζ₁‖ + ‖ζ₂‖) = 2 * l + ‖x₁ - p₁‖ + ‖x₂ - p₂‖ := by
    have hz1 : l * ‖ζ₁‖ = ‖x₁ - p₁‖ := by
      dsimp [ζ₁]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hl.le),
        ← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul]
    have hz2 : l * ‖ζ₂‖ = ‖x₂ - p₂‖ := by
      dsimp [ζ₂]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hl.le),
        ← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul]
    linarith only [hz1, hz2]
  have h_sum_lt : 2 * l + ‖x₁ - p₁‖ + ‖x₂ - p₂‖ ≤ 2 * lam₀ + s₀ / 2 := by
    linarith only [hl_lt, hxp₁, hxp₂, hs₀]
  have h_lip_p : (1 - 2 * c * (lam₀ + s₀ / 2)) * ‖p₁ - p₂‖ ^ 2 ≤ ‖x₁ - x₂‖ * ‖p₁ - p₂‖ := by
    have hmul := mul_le_mul_of_nonneg_left hhypo hl.le
    have hl_inner : l * ⟪ζ₁ - ζ₂, p₁ - p₂⟫_ℝ = ⟪x₁ - x₂, p₁ - p₂⟫_ℝ - ‖p₁ - p₂‖ ^ 2 := by
      rw [← real_inner_smul_left]
      have hsmul : l • (ζ₁ - ζ₂) = (x₁ - x₂) - (p₁ - p₂) := by
        dsimp [ζ₁, ζ₂]
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hl.ne', one_smul, smul_smul,
          mul_inv_cancel₀ hl.ne', one_smul]
        abel
      rw [hsmul, inner_sub_left, real_inner_self_eq_norm_sq]
    have hcs_xx : ⟪x₁ - x₂, p₁ - p₂⟫_ℝ ≤ ‖x₁ - x₂‖ * ‖p₁ - p₂‖ :=
      (abs_le.1 (abs_real_inner_le_norm (x₁ - x₂) (p₁ - p₂))).2
    have hmul_eq : l * (-(c * (2 + ‖ζ₁‖ + ‖ζ₂‖)) * ‖p₁ - p₂‖ ^ 2) =
        -(c * (2 * l + ‖x₁ - p₁‖ + ‖x₂ - p₂‖)) * ‖p₁ - p₂‖ ^ 2 := by
      rw [← h_l_norms]; ring
    have hcoeff : c * (2 * l + ‖x₁ - p₁‖ + ‖x₂ - p₂‖) ≤ 2 * c * (lam₀ + s₀ / 2) := by
      have h1' : 2 * l + ‖x₁ - p₁‖ + ‖x₂ - p₂‖ ≤ 2 * (lam₀ + s₀ / 2) := by
        linarith only [h_sum_lt, hs₀]
      linarith only [mul_le_mul_of_nonneg_left h1' hc]
    have hquad_le : (1 - 2 * c * (lam₀ + s₀ / 2)) * ‖p₁ - p₂‖ ^ 2 ≤
        (1 - c * (2 * l + ‖x₁ - p₁‖ + ‖x₂ - p₂‖)) * ‖p₁ - p₂‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hcoeff]) (sq_nonneg _)
    nlinarith only [hmul, hl_inner, hcs_xx, hmul_eq, hquad_le]
  have h_lip_g : ‖ζ₁ - ζ₂‖ ≤ l⁻¹ * ‖x₁ - x₂‖ := by
    set u : E := ζ₁ - ζ₂
    set v : E := l⁻¹ • (x₁ - x₂)
    have hvu : v - u = l⁻¹ • (p₁ - p₂) := by
      dsimp [u, v, ζ₁, ζ₂]; rw [← smul_sub, ← smul_sub]; congr 1; abel
    have h_id : ‖v‖ ^ 2 = ‖v - u‖ ^ 2 + 2 * ⟪u, v - u⟫_ℝ + ‖u‖ ^ 2 := by
      have h1' : v = (v - u) + u := by abel
      conv_lhs => rw [h1']
      rw [norm_add_sq_real, real_inner_comm (v - u) u]
    have hnv : ‖v - u‖ = l⁻¹ * ‖p₁ - p₂‖ := by
      rw [hvu, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hl.le)]
    have hinner_vu : -(c * (2 * l + ‖x₁ - p₁‖ + ‖x₂ - p₂‖)) * ‖v - u‖ ^ 2 ≤ ⟪u, v - u⟫_ℝ := by
      have hmul := mul_le_mul_of_nonneg_left hhypo (inv_nonneg.2 hl.le)
      have hl' : l⁻¹ * ⟪u, p₁ - p₂⟫_ℝ = ⟪u, v - u⟫_ℝ := by rw [hvu, real_inner_smul_right]
      have hr' : l⁻¹ * (-(c * (2 + ‖ζ₁‖ + ‖ζ₂‖)) * ‖p₁ - p₂‖ ^ 2) =
          -(c * (2 * l + ‖x₁ - p₁‖ + ‖x₂ - p₂‖)) * ‖v - u‖ ^ 2 := by
        rw [hnv, mul_pow, ← h_l_norms]
        field_simp [hl.ne']
      linarith only [hmul, hl', hr']
    have h2c_lt : 2 * c * (2 * l + ‖x₁ - p₁‖ + ‖x₂ - p₂‖) ≤ 1 := by
      have h1' : 2 * c * (2 * l + ‖x₁ - p₁‖ + ‖x₂ - p₂‖) ≤ 2 * c * (2 * lam₀ + s₀ / 2) :=
        mul_le_mul_of_nonneg_left h_sum_lt (by positivity)
      linarith only [h1', h2c_2lam₀]
    have hterm_nn : 0 ≤ (1 - 2 * c * (2 * l + ‖x₁ - p₁‖ + ‖x₂ - p₂‖)) * ‖v - u‖ ^ 2 :=
      mul_nonneg (by linarith only [h2c_lt]) (sq_nonneg _)
    have huv_sq : ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith only [h_id, hinner_vu, hterm_nn]
    have huv_norm : ‖u‖ ≤ ‖v‖ := by nlinarith only [huv_sq, norm_nonneg u, norm_nonneg v]
    have hv_norm : ‖v‖ = l⁻¹ * ‖x₁ - x₂‖ := by
      dsimp [v]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hl.le)]
    rwa [hv_norm] at huv_norm
  exact ⟨h_lip_p, h_lip_g⟩

private lemma envelope_env_diff {h : E → EReal} (hbot : ∀ z, h z ≠ ⊥)
    {x₀ : E} {O : Set E} {c s₀ : ℝ} (hc : 0 ≤ c) (hs₀ : 0 < s₀)
    (hsubO : closedBall x₀ s₀ ⊆ O) (hplr : IsPlrOnWith c h O)
    {xBar yBar : E} (hyBar : yBar ∈ VariationalAnalysis.innerErealClarkeSubdiff h xBar)
    (hxBar : ‖xBar - x₀‖ < s₀ / 18) {lam₀ l : ℝ} (hl : 0 < l) (hl_lt : l < lam₀)
    (h2lam₀_B₀ : 2 * lam₀ * (‖yBar‖ * (s₀ / 2) + c * (1 + ‖yBar‖) * (s₀ / 2) ^ 2 + 1) ≤
      (9 / 4) * (s₀ / 18) ^ 2)
    (hBar_proper : TauCeti.IsProper (localCutoff h xBar (s₀ / 2)))
    (h_nonempty : ∀ x ∈ ball x₀ (s₀ / 18),
      (TauCeti.moreauYosidaResolvent (localCutoff h xBar (s₀ / 2)) l.toNNReal x).Nonempty)
    {a b : E} (ha : a ∈ ball x₀ (s₀ / 18)) (hb : b ∈ ball x₀ (s₀ / 18)) :
    TauCeti.moreauEnvelope (localCutoff h xBar (s₀ / 2)) l.toNNReal b -
        TauCeti.moreauEnvelope (localCutoff h xBar (s₀ / 2)) l.toNNReal a -
        ⟪l⁻¹ • (a - TauCeti.proximalMap (localCutoff h xBar (s₀ / 2)) l.toNNReal a),
          b - a⟫_ℝ ≤
      (1 / (2 * l)) * ‖b - a‖ ^ 2 := by
  set hBar := localCutoff h xBar (s₀ / 2)
  set τl : ℝ≥0 := l.toNNReal
  have hτl_pos : 0 < τl := Real.toNNReal_pos.2 hl
  have hτl_coe : (τl : ℝ) = l := Real.coe_toNNReal l hl.le
  set pa := TauCeti.proximalMap hBar τl a
  set pb := TauCeti.proximalMap hBar τl b
  have hpa := TauCeti.proximalMap_mem_of_nonempty (h_nonempty a ha)
  have hpb := TauCeti.proximalMap_mem_of_nonempty (h_nonempty b hb)
  obtain ⟨hpa_cb, hpa_top, _, _, _, _⟩ :=
    envelope_res_prop hbot hc hs₀ hsubO hplr hyBar hxBar hl hl_lt h2lam₀_B₀ hBar_proper ha hpa
  obtain ⟨hpb_cb, hpb_top, _, _, _, _⟩ :=
    envelope_res_prop hbot hc hs₀ hsubO hplr hyBar hxBar hl hl_lt h2lam₀_B₀ hBar_proper hb hpb
  have henv : ∀ {x p : E}, p ∈ TauCeti.moreauYosidaResolvent hBar τl x →
      p ∈ closedBall xBar (s₀ / 2) → h p ≠ ⊤ →
      TauCeti.moreauEnvelope hBar τl x = (h p).toReal + ‖x - p‖ ^ 2 / (2 * l) :=
    fun hp hpcb hptop ↦ by
      have hmy := (TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida.1 hp).2
      dsimp only [hBar] at hmy
      rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτl_pos _ _, dist_eq_norm,
        localCutoff_of_mem hpcb, ← EReal.coe_toReal hptop (hbot _), ← EReal.coe_add] at hmy
      rw [TauCeti.moreauEnvelope_def, ← hmy, EReal.toReal_coe, hτl_coe]
  have hmin_b := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτl_pos hpb pa
  dsimp only [hBar] at hmin_b
  rw [localCutoff_of_mem hpb_cb, localCutoff_of_mem hpa_cb, dist_eq_norm, dist_eq_norm, hτl_coe,
    ← EReal.coe_toReal hpb_top (hbot pb), ← EReal.coe_toReal hpa_top (hbot pa),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin_b
  have hquad : ‖b - pa‖ ^ 2 - ‖a - pa‖ ^ 2 = 2 * ⟪a - pa, b - a⟫_ℝ + ‖b - a‖ ^ 2 := by
    have h1 : b - pa = (b - a) + (a - pa) := by abel
    rw [h1, norm_add_sq_real, real_inner_comm (b - a) (a - pa)]
    ring
  have hsub_le : TauCeti.moreauEnvelope hBar τl b - TauCeti.moreauEnvelope hBar τl a ≤
      (‖b - pa‖ ^ 2 - ‖a - pa‖ ^ 2) / (2 * l) := by
    rw [henv hpb hpb_cb hpb_top, henv hpa hpa_cb hpa_top]
    dsimp only [hBar, pa, pb] at hmin_b ⊢
    rw [sub_div]
    linarith only [hmin_b]
  have hdiv_eq : (‖b - pa‖ ^ 2 - ‖a - pa‖ ^ 2) / (2 * l) =
      ⟪l⁻¹ • (a - pa), b - a⟫_ℝ + (1 / (2 * l)) * ‖b - a‖ ^ 2 := by
    rw [hquad, real_inner_smul_left]
    field_simp [hl.ne']
  linarith only [hsub_le, hdiv_eq]

private lemma envelope_part_g {h : E → EReal}
    (hbot : ∀ z, h z ≠ ⊥) (hlsc : LowerSemicontinuous h)
    {x₀ : E} {O : Set E} {c s₀ : ℝ} (hc : 0 ≤ c) (hs₀ : 0 < s₀)
    (hsubO : closedBall x₀ s₀ ⊆ O) (hplr : IsPlrOnWith c h O)
    {xBar yBar : E} (hyBar : yBar ∈ VariationalAnalysis.innerErealClarkeSubdiff h xBar)
    (hxBar : ‖xBar - x₀‖ < s₀ / 18) {lam₀ k₀ m : ℝ} (hlam₀ : 0 < lam₀) (hk₀ : 0 ≤ k₀)
    (hm_le_toReal : ∀ z ∈ closedBall xBar (s₀ / 2), h z ≠ ⊤ → m ≤ (h z).toReal)
    (h2lam₀_B₀ : 2 * lam₀ * (‖yBar‖ * (s₀ / 2) + c * (1 + ‖yBar‖) * (s₀ / 2) ^ 2 + 1) ≤
      (9 / 4) * (s₀ / 18) ^ 2)
    (hBar_proper : TauCeti.IsProper (localCutoff h xBar (s₀ / 2)))
    (hb_nonempty : ∀ {l : ℝ}, 0 < l → l < lam₀ → ∀ x ∈ ball x₀ (s₀ / 18),
      (TauCeti.moreauYosidaResolvent (localCutoff h xBar (s₀ / 2)) l.toNNReal x).Nonempty)
    (hb_lip : ∀ {l : ℝ}, 0 < l → l < lam₀ →
      LipschitzOnWith k₀.toNNReal
        (TauCeti.proximalMap (localCutoff h xBar (s₀ / 2)) l.toNNReal) (ball x₀ (s₀ / 18)))
    (h_env_eq : ∀ {l : ℝ}, 0 < l → l < lam₀ → ∀ x ∈ ball x₀ (s₀ / 18),
      TauCeti.moreauEnvelope (localCutoff h xBar (s₀ / 2)) l.toNNReal x =
        (h (TauCeti.proximalMap (localCutoff h xBar (s₀ / 2)) l.toNNReal x)).toReal +
          ‖x - TauCeti.proximalMap (localCutoff h xBar (s₀ / 2)) l.toNNReal x‖ ^ 2 / (2 * l))
    (h_env_le_self : ∀ {l : ℝ} {y : E}, h y ≠ ⊤ → y ∈ closedBall xBar (s₀ / 2) →
      TauCeti.moreauEnvelope (localCutoff h xBar (s₀ / 2)) l.toNNReal y ≤ (h y).toReal)
    {x : E} (hx : x ∈ ball x₀ (s₀ / 18)) :
    (h x ≠ ⊤ →
      Tendsto (fun p : E × ℝ ↦
          TauCeti.proximalMap (localCutoff h xBar (s₀ / 2)) p.2.toNNReal p.1)
        (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 x)) ∧
    (∀ (ys : ℕ → E) (lams : ℕ → ℝ),
      Tendsto ys atTop (𝓝 x) → (∀ n, 0 < lams n) → Tendsto lams atTop (𝓝 0) →
      h x ≤ Filter.liminf
        (fun n ↦ ((TauCeti.moreauEnvelope (localCutoff h xBar (s₀ / 2))
          (lams n).toNNReal (ys n) : ℝ) : EReal)) atTop) ∧
    Tendsto (fun lam : ℝ ↦
        ((TauCeti.moreauEnvelope (localCutoff h xBar (s₀ / 2)) lam.toNNReal x : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 (h x)) ∧
    (h x ≠ ⊤ →
      Tendsto (fun lam : ℝ ↦
          TauCeti.moreauEnvelope (localCutoff h xBar (s₀ / 2)) lam.toNNReal x)
        (𝓝[>] (0 : ℝ)) (𝓝 (h x).toReal)) := by
  set hBar := localCutoff h xBar (s₀ / 2)
  set r₀ : ℝ := s₀ / 18
  have hx_cb : x ∈ closedBall xBar (s₀ / 2) := Metric.ball_subset_closedBall <| by
    rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
    calc ‖x - xBar‖ ≤ ‖x - x₀‖ + ‖x₀ - xBar‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖x - x₀‖ + ‖xBar - x₀‖ := by rw [norm_sub_rev x₀ xBar]
      _ < r₀ + s₀ / 18 := add_lt_add hx hxBar
      _ < s₀ / 2 := by dsimp [r₀]; linarith only [hs₀]
  have h_env_gt : ∀ B : ℝ, (B : EReal) < h x →
      ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ),
        B < TauCeti.moreauEnvelope hBar p.2.toNNReal p.1 := by
    intro B hBx
    obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.mem_nhds_iff.1
      (Filter.inter_mem (Metric.isOpen_ball.mem_nhds hx) (hlsc x B hBx))
    set δ : ℝ := δ₁ / 2
    have hδ_pos : 0 < δ := half_pos hδ₁
    set lam₁ : ℝ := min lam₀ (δ ^ 2 / (2 * (max (B - m) 0 + 1)))
    have hlam₁_pos : 0 < lam₁ := lt_min hlam₀ (by positivity)
    refine Filter.Eventually.mono (Filter.prod_mem_prod (Metric.ball_mem_nhds x hδ_pos)
      (Ioo_mem_nhdsGT hlam₁_pos)) ?_
    rintro ⟨y, l⟩ ⟨hy_ball, hl_pos, hl_lt₁⟩
    have hl_lt : l < lam₀ := hl_lt₁.trans_le (min_le_left _ _)
    have hy_r₀ : y ∈ ball x₀ r₀ :=
      (hδ₁_sub (Metric.ball_subset_ball (by dsimp [δ]; linarith only [hδ₁]) hy_ball)).1
    set p := TauCeti.proximalMap hBar l.toNNReal y
    have hp_mem := TauCeti.proximalMap_mem_of_nonempty (hb_nonempty hl_pos hl_lt y hy_r₀)
    obtain ⟨hp_cb, hp_top, _, _, _, _⟩ :=
      envelope_res_prop hbot hc hs₀ hsubO hplr hyBar hxBar hl_pos hl_lt h2lam₀_B₀ hBar_proper
        hy_r₀ hp_mem
    rw [h_env_eq hl_pos hl_lt y hy_r₀]
    by_cases hyp : ‖y - p‖ < δ
    · have hp_ball : p ∈ ball x δ₁ := Metric.mem_ball.2 <| by
        rw [dist_eq_norm]
        have hyx : ‖y - x‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.1 hy_ball
        calc ‖p - x‖ ≤ ‖p - y‖ + ‖y - x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ = ‖y - p‖ + ‖y - x‖ := by rw [norm_sub_rev p y]
          _ < δ + δ := add_lt_add hyp hyx
          _ = δ₁ := by dsimp [δ]; ring
      have hBp : (B : EReal) < h p := (hδ₁_sub hp_ball).2
      rw [← EReal.coe_toReal hp_top (hbot p), EReal.coe_lt_coe_iff] at hBp
      have hnn : 0 ≤ ‖y - p‖ ^ 2 / (2 * l) := by positivity
      linarith only [hBp, hnn]
    · push Not at hyp
      have hsq : δ ^ 2 ≤ ‖y - p‖ ^ 2 := by nlinarith only [hyp, hδ_pos]
      have hl_b : l < δ ^ 2 / (2 * (max (B - m) 0 + 1)) :=
        hl_lt₁.trans_le (min_le_right _ _)
      have h2l : 2 * l * (max (B - m) 0 + 1) < δ ^ 2 := by
        have hmul := mul_lt_mul_of_pos_right hl_b (by positivity : 0 < 2 * (max (B - m) 0 + 1))
        rw [div_mul_cancel₀ _ (by positivity)] at hmul
        linarith only [hmul]
      have hdiv : B - m < ‖y - p‖ ^ 2 / (2 * l) := by
        have hlt_sq : 2 * l * (B - m) < ‖y - p‖ ^ 2 := by
          have h1 : B - m < max (B - m) 0 + 1 := by linarith only [le_max_left (B - m) 0]
          have h2 : 2 * l * (B - m) < 2 * l * (max (B - m) 0 + 1) :=
            mul_lt_mul_of_pos_left h1 (by positivity)
          linarith only [h2, h2l, hsq]
        exact (lt_div_iff₀ (by positivity : 0 < 2 * l)).2 (by linarith only [hlt_sq])
      linarith only [hdiv, hm_le_toReal p hp_cb hp_top]
  have hg1 : h x ≠ ⊤ →
      Tendsto (fun p : E × ℝ ↦ TauCeti.proximalMap hBar p.2.toNNReal p.1)
        (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 x) := by
    intro hx_top
    rw [Metric.tendsto_nhds]
    intro eps heps
    obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.mem_nhds_iff.1 (Metric.isOpen_ball.mem_nhds hx)
    set δ : ℝ := min δ₁ (eps / (2 * (k₀ + 1)))
    have hδ_pos : 0 < δ := lt_min hδ₁ (by positivity)
    have hm_x : m ≤ (h x).toReal := hm_le_toReal x hx_cb hx_top
    set lam₁ : ℝ := min lam₀ ((eps / 2) ^ 2 / (2 * ((h x).toReal - m + 1)))
    have hlam₁_pos : 0 < lam₁ := lt_min hlam₀ (by positivity)
    refine Filter.Eventually.mono (Filter.prod_mem_prod (Metric.ball_mem_nhds x hδ_pos)
      (Ioo_mem_nhdsGT hlam₁_pos)) ?_
    rintro ⟨y, l⟩ ⟨hy_ball, hl_pos, hl_lt₁⟩
    have hl_lt : l < lam₀ := hl_lt₁.trans_le (min_le_left _ _)
    have hy_r₀ : y ∈ ball x₀ r₀ :=
      hδ₁_sub (Metric.ball_subset_ball (min_le_left _ _) hy_ball)
    set px := TauCeti.proximalMap hBar l.toNNReal x
    have hpx_mem := TauCeti.proximalMap_mem_of_nonempty (hb_nonempty hl_pos hl_lt x hx)
    obtain ⟨hpx_cb, hpx_top, _, _, _, _⟩ :=
      envelope_res_prop hbot hc hs₀ hsubO hplr hyBar hxBar hl_pos hl_lt h2lam₀_B₀ hBar_proper
        hx hpx_mem
    have hpx_sq : ‖x - px‖ ^ 2 ≤ 2 * l * ((h x).toReal - m + 1) := by
      have h1 : (h px).toReal + ‖x - px‖ ^ 2 / (2 * l) ≤ (h x).toReal := by
        rw [← h_env_eq hl_pos hl_lt x hx]
        exact h_env_le_self hx_top hx_cb
      have h2 : ‖x - px‖ ^ 2 / (2 * l) ≤ (h x).toReal - m + 1 := by
        linarith only [h1, hm_le_toReal px hpx_cb hpx_top]
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * l)
      rwa [mul_div_cancel₀ _ (by positivity)] at h3
    have hpx_lt : ‖px - x‖ < eps / 2 := by
      rw [norm_sub_rev px x]
      have h1 : 2 * l * ((h x).toReal - m + 1) < (eps / 2) ^ 2 := by
        have hl_b : l < (eps / 2) ^ 2 / (2 * ((h x).toReal - m + 1)) :=
          hl_lt₁.trans_le (min_le_right _ _)
        have hmul := mul_lt_mul_of_pos_right hl_b (by positivity : 0 < 2 * ((h x).toReal - m + 1))
        rw [div_mul_cancel₀ _ (by positivity)] at hmul
        linarith only [hmul]
      nlinarith only [hpx_sq, h1, norm_nonneg (x - px), heps]
    have hpy_px : ‖TauCeti.proximalMap hBar l.toNNReal y - px‖ < eps / 2 := by
      have hlip := (hb_lip hl_pos hl_lt).dist_le_mul y hy_r₀ x hx
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal k₀ hk₀] at hlip
      have hyx : ‖y - x‖ < eps / (2 * (k₀ + 1)) := by
        simpa [dist_eq_norm] using Metric.ball_subset_ball (min_le_right _ _) hy_ball
      have hmul : k₀ * ‖y - x‖ ≤ k₀ * (eps / (2 * (k₀ + 1))) :=
        mul_le_mul_of_nonneg_left hyx.le hk₀
      have hle : k₀ * (eps / (2 * (k₀ + 1))) < eps / 2 := by
        have hk1 : k₀ / (k₀ + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith only)
        calc k₀ * (eps / (2 * (k₀ + 1))) = (eps / 2) * (k₀ / (k₀ + 1)) := by field_simp
          _ < (eps / 2) * 1 := mul_lt_mul_of_pos_left hk1 (by positivity)
          _ = eps / 2 := mul_one _
      exact (hlip.trans hmul).trans_lt hle
    rw [dist_eq_norm]
    calc ‖TauCeti.proximalMap hBar l.toNNReal y - x‖
        ≤ ‖TauCeti.proximalMap hBar l.toNNReal y - px‖ + ‖px - x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < eps / 2 + eps / 2 := add_lt_add hpy_px hpx_lt
      _ = eps := by ring
  have hg2 : ∀ (ys : ℕ → E) (lams : ℕ → ℝ),
      Tendsto ys atTop (𝓝 x) → (∀ n, 0 < lams n) → Tendsto lams atTop (𝓝 0) →
      h x ≤ Filter.liminf
        (fun n ↦ ((TauCeti.moreauEnvelope hBar (lams n).toNNReal (ys n) : ℝ) : EReal))
        atTop := by
    intro ys lams hys hlpos hllam
    have hprod : Tendsto (fun n ↦ (ys n, lams n)) atTop (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) :=
      hys.prodMk (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hllam
        (Eventually.of_forall hlpos))
    rw [Filter.le_liminf_iff]
    intro b hb
    by_cases hb_bot : b = ⊥
    · subst hb_bot; exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
    have hb_top : b ≠ ⊤ := ne_top_of_lt hb
    have hb' : (b.toReal : EReal) < h x := by rwa [EReal.coe_toReal hb_top hb_bot]
    filter_upwards [hprod.eventually (h_env_gt b.toReal hb')] with n hn
    rw [← EReal.coe_toReal hb_top hb_bot, EReal.coe_lt_coe_iff]
    exact hn
  have h_pair_tend : Tendsto (fun l : ℝ ↦ (x, l)) (𝓝[>] (0 : ℝ)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) :=
    tendsto_const_nhds.prodMk tendsto_id
  have hg4 : h x ≠ ⊤ →
      Tendsto (fun l : ℝ ↦ TauCeti.moreauEnvelope hBar l.toNNReal x)
        (𝓝[>] (0 : ℝ)) (𝓝 (h x).toReal) := by
    intro hx_top
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have ha' : (a : EReal) < h x := by
        rw [← EReal.coe_toReal hx_top (hbot x), EReal.coe_lt_coe_iff]
        exact ha
      exact h_pair_tend.eventually (h_env_gt a ha')
    · filter_upwards [Ioo_mem_nhdsGT hlam₀] with l _
      exact (h_env_le_self hx_top hx_cb).trans_lt hb
  have hg3 :
      Tendsto (fun l : ℝ ↦ ((TauCeti.moreauEnvelope hBar l.toNNReal x : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) (𝓝 (h x)) := by
    by_cases hx_top : h x = ⊤
    · rw [hx_top, EReal.tendsto_nhds_top_iff_real]
      intro B
      have hev := h_pair_tend.eventually (h_env_gt B (hx_top ▸ EReal.coe_lt_top B))
      filter_upwards [hev] with l hl
      exact EReal.coe_lt_coe_iff.2 hl
    · rw [← EReal.coe_toReal hx_top (hbot x), EReal.tendsto_coe]
      exact hg4 hx_top
  exact ⟨hg1, hg2, hg3, hg4⟩

/-- **Lemma `envelope_lemma` (`[MR2252239, Proposition 2.8]`)**:
Local $C^{1,+}$ regularity, single-valued $k_0$-Lipschitz proximal mapping, gradient formula,
range containment, subdifferential inclusion, $k_\lambda$-Lipschitz gradient bound, and
proximal/envelope convergence as $\lambda \searrow 0$ for the localized Moreau envelope of a
primal lower regular function. -/
theorem envelope_lemma [FiniteDimensional ℝ E] {h : E → EReal}
    (hbot : ∀ z, h z ≠ ⊥) (hlsc : LowerSemicontinuous h)
    {x₀ : E} (hx₀ : h x₀ ≠ ⊤) {O : Set E}
    {c s₀ : ℝ} (hc : 0 ≤ c) (hs₀ : 0 < s₀) (hcs₀ : 2 * c * s₀ < 1)
    (hsubO : closedBall x₀ s₀ ⊆ O) (hplr : IsPlrOnWith c h O)
    {xBar yBar : E} (hyBar : yBar ∈ VariationalAnalysis.innerErealClarkeSubdiff h xBar)
    (hxBar : ‖xBar - x₀‖ < s₀ / 18) :
    let r₀ : ℝ := s₀ / 18
    let hBar : E → EReal := localCutoff h xBar (s₀ / 2)
    ∃ lam₀ > (0 : ℝ), 2 * c * (lam₀ * (1 + ‖yBar‖) + s₀ / 2) < 1 ∧
      ∀ lam : ℝ, 0 < lam → lam < lam₀ →
        let τ : ℝ≥0 := lam.toNNReal
        let k₀ : ℝ := 1 + lam₀ + 1 / (1 - 2 * c * (lam₀ + s₀ / 2))
        let k_lam : ℝ := 1 / (lam * (1 - 2 * c * (lam * (1 + ‖yBar‖) + s₀ / 2))) + ‖yBar‖
        IsC1PlusOn (TauCeti.moreauEnvelope hBar τ) (ball x₀ r₀) ∧
        ((∀ x ∈ ball x₀ r₀,
            (TauCeti.moreauYosidaResolvent hBar τ x).Nonempty ∧
            (TauCeti.moreauYosidaResolvent hBar τ x).Subsingleton) ∧
          LipschitzOnWith k₀.toNNReal (TauCeti.proximalMap hBar τ) (ball x₀ r₀)) ∧
        (∀ x ∈ ball x₀ r₀,
          gradient (TauCeti.moreauEnvelope hBar τ) x =
            lam⁻¹ • (x - TauCeti.proximalMap hBar τ x)) ∧
        (TauCeti.proximalMap hBar τ '' ball x₀ r₀ ⊆ ball x₀ (63 / 8 * r₀) ∧
          ball x₀ (63 / 8 * r₀) ⊆ ball x₀ (s₀ / 2)) ∧
        (∀ x ∈ ball x₀ r₀,
          gradient (TauCeti.moreauEnvelope hBar τ) x ∈
            VariationalAnalysis.innerErealClarkeSubdiff h (TauCeti.proximalMap hBar τ x)) ∧
        LipschitzOnWith k_lam.toNNReal
          (gradient (TauCeti.moreauEnvelope hBar τ)) (ball x₀ r₀) ∧
        (∀ x ∈ ball x₀ r₀,
          (h x ≠ ⊤ →
            Tendsto (fun p : E × ℝ ↦ TauCeti.proximalMap hBar p.2.toNNReal p.1)
              (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 x)) ∧
          (∀ (ys : ℕ → E) (lams : ℕ → ℝ),
            Tendsto ys atTop (𝓝 x) → (∀ n, 0 < lams n) → Tendsto lams atTop (𝓝 0) →
            h x ≤ Filter.liminf
              (fun n ↦ ((TauCeti.moreauEnvelope hBar (lams n).toNNReal (ys n) : ℝ) : EReal))
              atTop) ∧
          Tendsto (fun lam : ℝ ↦ ((TauCeti.moreauEnvelope hBar lam.toNNReal x : ℝ) : EReal))
            (𝓝[>] (0 : ℝ)) (𝓝 (h x)) ∧
          (h x ≠ ⊤ →
            Tendsto (fun lam : ℝ ↦ TauCeti.moreauEnvelope hBar lam.toNNReal x)
              (𝓝[>] (0 : ℝ)) (𝓝 (h x).toReal))) := by
  intro r₀ hBar
  have hx₀_cb : x₀ ∈ closedBall xBar (s₀ / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    linarith only [hxBar, hs₀]
  have hBar_bot : ∀ z, hBar z ≠ ⊥ := localCutoff_ne_bot hbot xBar (s₀ / 2)
  have hBar_proper : TauCeti.IsProper hBar :=
    TauCeti.isProper_iff.2
      ⟨hBar_bot, x₀, by dsimp [hBar]; rw [localCutoff_of_mem hx₀_cb]; exact hx₀⟩
  obtain ⟨zMin, hzMin_cb, hzMin_min⟩ :=
    (hlsc.lowerSemicontinuousOn (closedBall xBar (s₀ / 2))).exists_isMinOn
      ⟨xBar, Metric.mem_closedBall_self (by positivity)⟩ (isCompact_closedBall xBar (s₀ / 2))
  have hzMin_top : h zMin ≠ ⊤ := ne_top_of_le_ne_top hx₀ (hzMin_min hx₀_cb)
  set m : ℝ := (h zMin).toReal
  have hm_le : ∀ z ∈ closedBall xBar (s₀ / 2), (m : EReal) ≤ h z := fun z hz ↦ by
    have h1 := hzMin_min hz
    rwa [← EReal.coe_toReal hzMin_top (hbot zMin)] at h1
  have hm_le_toReal : ∀ z ∈ closedBall xBar (s₀ / 2), h z ≠ ⊤ → m ≤ (h z).toReal :=
    fun z hz hz_top ↦ by
      have h1 := hm_le z hz
      rw [← EReal.coe_toReal hz_top (hbot z), EReal.coe_le_coe_iff] at h1
      exact h1
  have hm_le_hBar : ∀ z, (m : EReal) ≤ hBar z := fun z ↦ by
    dsimp [hBar]
    by_cases hz : z ∈ closedBall xBar (s₀ / 2)
    · rw [localCutoff_of_mem hz]; exact hm_le z hz
    · rw [localCutoff_of_notMem hz]; exact le_top
  have h_my_ne_bot : ∀ (l : ℝ) (y : E), TauCeti.moreauYosida hBar l.toNNReal y ≠ ⊥ :=
    fun l y hbot' ↦ by
      have h1 : (m : EReal) ≤ TauCeti.moreauYosida hBar l.toNNReal y :=
        TauCeti.le_moreauYosida_iff.2 fun z _ ↦
          (hm_le_hBar z).trans (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _))
      rw [hbot'] at h1
      exact (EReal.bot_lt_coe m).not_ge h1
  have h_env_le_self : ∀ {l : ℝ} {y : E}, h y ≠ ⊤ → y ∈ closedBall xBar (s₀ / 2) →
      TauCeti.moreauEnvelope hBar l.toNNReal y ≤ (h y).toReal := fun {l y} hy_top hy_cb ↦ by
    have hmy_le := TauCeti.moreauYosida_le_self hBar l.toNNReal y
    dsimp [hBar] at hmy_le
    rw [localCutoff_of_mem hy_cb] at hmy_le
    have htop_my : TauCeti.moreauYosida hBar l.toNNReal y ≠ ⊤ :=
      ne_top_of_le_ne_top hy_top hmy_le
    rw [TauCeti.moreauEnvelope_def]
    rw [← EReal.coe_toReal htop_my (h_my_ne_bot l y), ← EReal.coe_toReal hy_top (hbot y),
      EReal.coe_le_coe_iff] at hmy_le
    exact hmy_le
  set B₀ : ℝ := ‖yBar‖ * (s₀ / 2) + c * (1 + ‖yBar‖) * (s₀ / 2) ^ 2 + 1
  have hB₀_pos : 0 < B₀ := by positivity
  have h1cs₀ : 0 < 1 - c * s₀ := by linarith only [hcs₀, hc, hs₀]
  set lam₀ : ℝ :=
    min ((1 - c * s₀) / (4 * (c + 1) * (1 + ‖yBar‖))) ((9 / 4) * r₀ ^ 2 / (2 * B₀))
  have hlam₀_pos : 0 < lam₀ := lt_min (by positivity) (by positivity)
  have h4c_lam₀ : 4 * c * lam₀ * (1 + ‖yBar‖) < 1 - c * s₀ := by
    have h1 : 4 * (c + 1) * (1 + ‖yBar‖) * lam₀ ≤ 1 - c * s₀ :=
      (le_div_iff₀' (by positivity)).1 (min_le_left _ _)
    have hpos : 0 < 4 * (1 + ‖yBar‖) * lam₀ := by positivity
    linarith only [h1, hpos]
  have h2c_lam₀ : 2 * c * (lam₀ * (1 + ‖yBar‖) + s₀ / 2) < 1 := by
    linarith only [h4c_lam₀, hcs₀]
  have h2c_2lam₀ : 2 * c * (2 * lam₀ + s₀ / 2) < 1 := by
    have h1 : 4 * c * lam₀ ≤ 4 * c * lam₀ * (1 + ‖yBar‖) :=
      le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg yBar])
    linarith only [h1, h4c_lam₀]
  have h2c_lam₀_simple : 2 * c * (lam₀ + s₀ / 2) < 1 := by
    have h1 : 2 * c * (lam₀ + s₀ / 2) ≤ 2 * c * (2 * lam₀ + s₀ / 2) := by
      gcongr; linarith only [hlam₀_pos]
    linarith only [h1, h2c_2lam₀]
  have h2lam₀_B₀ : 2 * lam₀ * B₀ ≤ (9 / 4) * r₀ ^ 2 := by
    have h1 : lam₀ ≤ (9 / 4) * r₀ ^ 2 / (2 * B₀) := min_le_right _ _
    linarith only [(le_div_iff₀' (by positivity)).1 h1]
  set k₀ : ℝ := 1 + lam₀ + 1 / (1 - 2 * c * (lam₀ + s₀ / 2))
  have hden₀_pos : 0 < 1 - 2 * c * (lam₀ + s₀ / 2) := by linarith only [h2c_lam₀_simple]
  have hk₀_nn : 0 ≤ k₀ := by dsimp [k₀]; positivity
  have hb_nonempty_sub : ∀ {l : ℝ}, 0 < l → l < lam₀ → ∀ x ∈ ball x₀ r₀,
      (TauCeti.moreauYosidaResolvent hBar l.toNNReal x).Nonempty ∧
      (TauCeti.moreauYosidaResolvent hBar l.toNNReal x).Subsingleton :=
    fun {l} hl hl_lt x hx ↦ by
      refine ⟨envelope_res_nonempty hbot hlsc hs₀ hl x, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
      have h1 := (envelope_res_pair hbot hc hs₀ hsubO hplr hyBar hxBar hl hl_lt h2c_2lam₀
        h2lam₀_B₀ hBar_proper hx hp₁ hx hp₂).1
      rw [sub_self, norm_zero, zero_mul] at h1
      have hsq0 : ‖p₁ - p₂‖ ^ 2 ≤ 0 := by nlinarith only [h1, hden₀_pos]
      have hnorm0 : ‖p₁ - p₂‖ = 0 := by nlinarith only [hsq0, norm_nonneg (p₁ - p₂)]
      exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
  have hb_lip : ∀ {l : ℝ}, 0 < l → l < lam₀ →
      LipschitzOnWith k₀.toNNReal (TauCeti.proximalMap hBar l.toNNReal) (ball x₀ r₀) :=
    fun {l} hl hl_lt ↦ by
      refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal k₀ hk₀_nn]
      set p₁ := TauCeti.proximalMap hBar l.toNNReal x₁
      set p₂ := TauCeti.proximalMap hBar l.toNNReal x₂
      have hp₁ := TauCeti.proximalMap_mem_of_nonempty (hb_nonempty_sub hl hl_lt x₁ hx₁).1
      have hp₂ := TauCeti.proximalMap_mem_of_nonempty (hb_nonempty_sub hl hl_lt x₂ hx₂).1
      have h1 := (envelope_res_pair hbot hc hs₀ hsubO hplr hyBar hxBar hl hl_lt h2c_2lam₀
        h2lam₀_B₀ hBar_proper hx₁ hp₁ hx₂ hp₂).1
      by_cases hp_eq : p₁ = p₂
      · rw [hp_eq, sub_self, norm_zero]; exact mul_nonneg hk₀_nn (norm_nonneg _)
      · have hp_pos : 0 < ‖p₁ - p₂‖ := norm_pos_iff.2 (sub_ne_zero.2 hp_eq)
        have h2 : (1 - 2 * c * (lam₀ + s₀ / 2)) * ‖p₁ - p₂‖ ≤ ‖x₁ - x₂‖ :=
          le_of_mul_le_mul_right (by nlinarith only [h1, sq ‖p₁ - p₂‖]) hp_pos
        have h3 : ‖p₁ - p₂‖ ≤ (1 / (1 - 2 * c * (lam₀ + s₀ / 2))) * ‖x₁ - x₂‖ := by
          rw [one_div]; exact (le_inv_mul_iff₀ hden₀_pos).2 h2
        have h4 : 1 / (1 - 2 * c * (lam₀ + s₀ / 2)) ≤ k₀ := by
          dsimp [k₀]; linarith only [hlam₀_pos]
        exact h3.trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))
  have h_env_eq : ∀ {l : ℝ}, 0 < l → l < lam₀ → ∀ x ∈ ball x₀ r₀,
      TauCeti.moreauEnvelope hBar l.toNNReal x =
        (h (TauCeti.proximalMap hBar l.toNNReal x)).toReal +
          ‖x - TauCeti.proximalMap hBar l.toNNReal x‖ ^ 2 / (2 * l) :=
    fun {l} hl hl_lt x hx ↦ by
      set τl : ℝ≥0 := l.toNNReal
      set p := TauCeti.proximalMap hBar τl x
      have hp := TauCeti.proximalMap_mem_of_nonempty (hb_nonempty_sub hl hl_lt x hx).1
      obtain ⟨hp_cb, hp_top, _, _, _, _⟩ :=
        envelope_res_prop hbot hc hs₀ hsubO hplr hyBar hxBar hl hl_lt h2lam₀_B₀ hBar_proper hx hp
      have hmy_eq := (TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida.1 hp).2
      dsimp only [hBar] at hmy_eq
      rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div (Real.toNNReal_pos.2 hl) x p, dist_eq_norm,
        localCutoff_of_mem hp_cb, ← EReal.coe_toReal hp_top (hbot p), ← EReal.coe_add] at hmy_eq
      rw [TauCeti.moreauEnvelope_def, ← hmy_eq, EReal.toReal_coe, Real.coe_toNNReal l hl.le]
  refine ⟨lam₀, hlam₀_pos, h2c_lam₀, fun lam hlam hlam_lt ↦ ?_⟩
  set τ : ℝ≥0 := lam.toNNReal
  set k_lam : ℝ := 1 / (lam * (1 - 2 * c * (lam * (1 + ‖yBar‖) + s₀ / 2))) + ‖yBar‖
  have h_grad_at : ∀ x ∈ ball x₀ r₀,
      HasGradientAt (TauCeti.moreauEnvelope hBar τ)
        (lam⁻¹ • (x - TauCeti.proximalMap hBar τ x)) x := fun x hx ↦ by
    set p := TauCeti.proximalMap hBar τ x
    set Cgrad : ℝ := lam⁻¹ * (1 + k₀) + 1 / (2 * lam)
    have hCgrad_nn : 0 ≤ Cgrad := by positivity
    rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro eps heps
    obtain ⟨rb, hrb, hrb_sub⟩ := Metric.mem_nhds_iff.1 (Metric.isOpen_ball.mem_nhds hx)
    refine Filter.eventually_of_mem
      (Metric.ball_mem_nhds x (lt_min hrb (div_pos heps (by positivity : 0 < Cgrad + 1))))
      fun y hy ↦ ?_
    have hy_ball : y ∈ ball x₀ r₀ := hrb_sub (Metric.ball_subset_ball (min_le_left _ _) hy)
    have hyx_lt : ‖y - x‖ < eps / (Cgrad + 1) := by
      simpa [dist_eq_norm] using Metric.ball_subset_ball (min_le_right _ _) hy
    have h1 := envelope_env_diff hbot hc hs₀ hsubO hplr hyBar hxBar hlam hlam_lt h2lam₀_B₀
      hBar_proper (fun z hz ↦ (hb_nonempty_sub hlam hlam_lt z hz).1) hx hy_ball
    have h2 := envelope_env_diff hbot hc hs₀ hsubO hplr hyBar hxBar hlam hlam_lt h2lam₀_B₀
      hBar_proper (fun z hz ↦ (hb_nonempty_sub hlam hlam_lt z hz).1) hy_ball hx
    set py := TauCeti.proximalMap hBar τ y
    have hlip_xy : ‖py - p‖ ≤ k₀ * ‖y - x‖ := by
      have hdist := (hb_lip hlam hlam_lt).dist_le_mul y hy_ball x hx
      simpa [dist_eq_norm, Real.coe_toNNReal k₀ hk₀_nn] using hdist
    have hdiff_in : ⟪lam⁻¹ • (x - p) - lam⁻¹ • (y - py), y - x⟫_ℝ ≤
        lam⁻¹ * (1 + k₀) * ‖y - x‖ ^ 2 := by
      have hvec : lam⁻¹ • (x - p) - lam⁻¹ • (y - py) = lam⁻¹ • ((x - y) + (py - p)) := by
        rw [← smul_sub]; congr 1; abel
      rw [hvec, real_inner_smul_left]
      have hpos_in := (abs_le.1 (abs_real_inner_le_norm ((x - y) + (py - p)) (y - x))).2
      have hnorm_sum : ‖(x - y) + (py - p)‖ ≤ (1 + k₀) * ‖y - x‖ := by
        calc ‖(x - y) + (py - p)‖ ≤ ‖x - y‖ + ‖py - p‖ := norm_add_le _ _
          _ ≤ ‖y - x‖ + k₀ * ‖y - x‖ := by
              rw [norm_sub_rev x y]; exact add_le_add_right hlip_xy _
          _ = (1 + k₀) * ‖y - x‖ := by ring
      have hmul : ⟪(x - y) + (py - p), y - x⟫_ℝ ≤ (1 + k₀) * ‖y - x‖ * ‖y - x‖ := by
        nlinarith only [hpos_in, hnorm_sum, norm_nonneg (y - x)]
      have hmul2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.2 hlam.le)
      linarith only [hmul2, show lam⁻¹ * ((1 + k₀) * ‖y - x‖ * ‖y - x‖) =
        lam⁻¹ * (1 + k₀) * ‖y - x‖ ^ 2 by ring]
    have h_inner_eq : ⟪lam⁻¹ • (y - py), x - y⟫_ℝ = -⟪lam⁻¹ • (y - py), y - x⟫_ℝ := by
      rw [← neg_sub y x, inner_neg_right]
    have h_sub_id : ⟪lam⁻¹ • (x - p), y - x⟫_ℝ - ⟪lam⁻¹ • (y - py), y - x⟫_ℝ =
        ⟪lam⁻¹ • (x - p) - lam⁻¹ • (y - py), y - x⟫_ℝ := (inner_sub_left _ _ _).symm
    rw [h_inner_eq, norm_sub_rev x y] at h2
    have h_abs : |TauCeti.moreauEnvelope hBar τ y - TauCeti.moreauEnvelope hBar τ x -
        ⟪lam⁻¹ • (x - p), y - x⟫_ℝ| ≤ Cgrad * ‖y - x‖ ^ 2 := by
      dsimp only [hBar, τ, p, py] at h1 h2 hdiff_in h_sub_id ⊢
      have hcomb : Cgrad * ‖y - x‖ ^ 2 =
          lam⁻¹ * (1 + k₀) * ‖y - x‖ ^ 2 + (1 / (2 * lam)) * ‖y - x‖ ^ 2 := by
        dsimp [Cgrad]; ring
      refine abs_le.2 ⟨?_, ?_⟩
      · linarith only [h2, hdiff_in, h_sub_id, hcomb]
      · have hnn : 0 ≤ lam⁻¹ * (1 + k₀) * ‖y - x‖ ^ 2 := by positivity
        linarith only [h1, hnn, hcomb]
    rw [Real.norm_eq_abs, InnerProductSpace.toDual_apply_apply]
    calc |TauCeti.moreauEnvelope hBar τ y - TauCeti.moreauEnvelope hBar τ x -
          ⟪lam⁻¹ • (x - p), y - x⟫_ℝ| ≤ Cgrad * ‖y - x‖ ^ 2 := h_abs
      _ = (Cgrad * ‖y - x‖) * ‖y - x‖ := by ring
      _ ≤ (Cgrad * (eps / (Cgrad + 1))) * ‖y - x‖ := by gcongr
      _ ≤ eps * ‖y - x‖ := by
          gcongr
          calc Cgrad * (eps / (Cgrad + 1)) = eps * (Cgrad / (Cgrad + 1)) := by ring
            _ ≤ eps * 1 := mul_le_mul_of_nonneg_left
                ((div_le_one (by positivity)).2 (by linarith only)) heps.le
            _ = eps := mul_one eps
  have hc_grad : ∀ x ∈ ball x₀ r₀,
      gradient (TauCeti.moreauEnvelope hBar τ) x =
        lam⁻¹ • (x - TauCeti.proximalMap hBar τ x) :=
    fun x hx ↦ (h_grad_at x hx).gradient
  have hd_img : TauCeti.proximalMap hBar τ '' ball x₀ r₀ ⊆ ball x₀ (63 / 8 * r₀) ∧
      ball x₀ (63 / 8 * r₀) ⊆ ball x₀ (s₀ / 2) := by
    refine ⟨?_, Metric.ball_subset_ball (by dsimp [r₀]; linarith only [hs₀])⟩
    rintro _ ⟨x, hx, rfl⟩
    have hp := TauCeti.proximalMap_mem_of_nonempty (hb_nonempty_sub hlam hlam_lt x hx).1
    have hpx₀ := (envelope_res_prop hbot hc hs₀ hsubO hplr hyBar hxBar hlam hlam_lt h2lam₀_B₀
      hBar_proper hx hp).2.2.2.1
    simpa [Metric.mem_ball, dist_eq_norm] using hpx₀
  have he_sub : ∀ x ∈ ball x₀ r₀,
      gradient (TauCeti.moreauEnvelope hBar τ) x ∈
        VariationalAnalysis.innerErealClarkeSubdiff h (TauCeti.proximalMap hBar τ x) := by
    intro x hx
    rw [hc_grad x hx]
    have hp := TauCeti.proximalMap_mem_of_nonempty (hb_nonempty_sub hlam hlam_lt x hx).1
    exact innerFrechetSubdiff_subset_innerErealClarkeSubdiff h _
      (envelope_res_prop hbot hc hs₀ hsubO hplr hyBar hxBar hlam hlam_lt h2lam₀_B₀
        hBar_proper hx hp).2.2.2.2.2
  have hf_lip : LipschitzOnWith k_lam.toNNReal
      (gradient (TauCeti.moreauEnvelope hBar τ)) (ball x₀ r₀) := by
    have h_alpha_pos : 0 < 1 - 2 * c * (lam * (1 + ‖yBar‖) + s₀ / 2) := by
      have h1 : 2 * c * (lam * (1 + ‖yBar‖) + s₀ / 2) ≤
          2 * c * (lam₀ * (1 + ‖yBar‖) + s₀ / 2) := by gcongr
      linarith only [h1, h2c_lam₀]
    have h_alpha_le_one : 1 - 2 * c * (lam * (1 + ‖yBar‖) + s₀ / 2) ≤ 1 := by
      have h1 : 0 ≤ 2 * c * (lam * (1 + ‖yBar‖) + s₀ / 2) := by positivity
      linarith only [h1]
    have hk_lam_nn : 0 ≤ k_lam := by dsimp [k_lam]; positivity
    have hinv_le : lam⁻¹ ≤ k_lam := by
      have hden_le : lam * (1 - 2 * c * (lam * (1 + ‖yBar‖) + s₀ / 2)) ≤ lam :=
        mul_le_of_le_one_right hlam.le h_alpha_le_one
      have hden_pos : 0 < lam * (1 - 2 * c * (lam * (1 + ‖yBar‖) + s₀ / 2)) :=
        mul_pos hlam h_alpha_pos
      have h1 : lam⁻¹ ≤ 1 / (lam * (1 - 2 * c * (lam * (1 + ‖yBar‖) + s₀ / 2))) := by
        rw [one_div]; exact inv_anti₀ hden_pos hden_le
      dsimp [k_lam]; linarith only [h1, norm_nonneg yBar]
    refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal k_lam hk_lam_nn,
      hc_grad x₁ hx₁, hc_grad x₂ hx₂]
    have hp₁ := TauCeti.proximalMap_mem_of_nonempty (hb_nonempty_sub hlam hlam_lt x₁ hx₁).1
    have hp₂ := TauCeti.proximalMap_mem_of_nonempty (hb_nonempty_sub hlam hlam_lt x₂ hx₂).1
    exact (envelope_res_pair hbot hc hs₀ hsubO hplr hyBar hxBar hlam hlam_lt h2c_2lam₀
      h2lam₀_B₀ hBar_proper hx₁ hp₁ hx₂ hp₂).2.trans
      (mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _))
  have ha_c1p : IsC1PlusOn (TauCeti.moreauEnvelope hBar τ) (ball x₀ r₀) := by
    rw [isC1PlusOn_iff]
    intro x hx
    refine isC1PlusAt_iff.2
      ⟨?_, k_lam.toNNReal, ball x₀ r₀, Metric.isOpen_ball.mem_nhds hx, hf_lip⟩
    exact Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun y hy ↦
      (h_grad_at y hy).differentiableAt
  refine ⟨ha_c1p, ⟨hb_nonempty_sub hlam hlam_lt, hb_lip hlam hlam_lt⟩,
    hc_grad, hd_img, he_sub, hf_lip, fun x hx ↦ ?_⟩
  exact envelope_part_g hbot hlsc hc hs₀ hsubO hplr hyBar hxBar hlam₀_pos hk₀_nn hm_le_toReal
    h2lam₀_B₀ hBar_proper (fun hl hl_lt z hz ↦ (hb_nonempty_sub hl hl_lt z hz).1) hb_lip h_env_eq
    h_env_le_self hx

end EnvelopeLemma

end Papers.arxiv_2412_05952
