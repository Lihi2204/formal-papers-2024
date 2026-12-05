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

public import Papers.arxiv_2412_05952.Envelope
public import PaperLib.Analysis.ODE.QuasiFejer

import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Asymptotic Behavior of Trajectories (`arXiv:2412.05952`, Section 4.1)

Asymptotic analysis of solutions to the Newton-like dynamical system from
*A Newton-Like Dynamical System for Nonsmooth and Nonconvex Optimization* (`arXiv:2412.05952`,
Theorem `asym_behavior` and Appendix `theorem_asym_behavior`):
- equivalence of `omegaLimitSet` with `ODE.omegaLimitSet` (`omegaLimitSet_eq_ode_omegaLimitSet`);
- Lipschitz norm bound for single-valued graphical derivatives
  (`graphicalDerivSingle_norm_le_of_lipschitzOn`);
- closed-graph property of `innerErealClarkeSubdiff` at primal lower regular points
  (`innerErealClarkeSubdiff_closed_graph_of_isPlrAt`);
- compactness and connectedness of `ω(x)` for bounded trajectories (`asym_behavior_a`);
- stationarity of accumulation points, vanishing-velocity subsequence, objective and residual
  convergence, and convergence from isolated accumulation points (`asym_behavior_b`,
  `asym_behavior`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2412_05952

section BasicTools

/-- Bridge between `Papers.arxiv_2412_05952.omegaLimitSet` and `ODE.omegaLimitSet` on
`[0, ∞)`. -/
theorem omegaLimitSet_eq_ode_omegaLimitSet {E : Type*} [NormedAddCommGroup E]
    (x : ℝ → E) : omegaLimitSet x = ODE.omegaLimitSet x := by
  ext z
  rw [mem_omegaLimitSet_iff, ODE.mem_omegaLimitSet_iff_exists_seq_ge 0]
  rfl

/-- If `F : E → E` is `L`-Lipschitz on a neighborhood of `x`, then every `d ∈ DF(x)(v)` satisfies
`‖d‖ ≤ L * ‖v‖`. -/
theorem graphicalDerivSingle_norm_le_of_lipschitzOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : E → E} {x v d : E} {L : ℝ≥0}
    (hLip : ∃ U ∈ 𝓝 x, LipschitzOnWith L F U) (hd : d ∈ graphicalDerivSingle F x v) :
    ‖d‖ ≤ (L : ℝ) * ‖v‖ := by
  obtain ⟨U, hU, hFLip⟩ := hLip
  rw [mem_graphicalDerivSingle_iff,
    VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos] at hd
  rcases hd with ⟨s, w, hs_pos, hs0, hw_lim, hgraph⟩
  have hw1 : Tendsto (fun k ↦ (w k).1) atTop (𝓝 v) :=
    (continuous_fst.tendsto (v, d)).comp hw_lim
  have hw2 : Tendsto (fun k ↦ (w k).2) atTop (𝓝 d) :=
    (continuous_snd.tendsto (v, d)).comp hw_lim
  have hx_lim : Tendsto (fun k ↦ x + s k • (w k).1) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add (hs0.smul hw1)
  have hev : ∀ᶠ k in atTop, ‖(w k).2‖ ≤ (L : ℝ) * ‖(w k).1‖ := by
    filter_upwards [hx_lim.eventually hU] with k hkU
    have hfk : F x + s k • (w k).2 = F (x + s k • (w k).1) := by
      simpa [SetValuedMap.mem_graph_iff] using hgraph k
    have hwk2 : (w k).2 = (s k)⁻¹ • (F (x + s k • (w k).1) - F x) := by
      rw [← hfk, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (hs_pos k).ne', one_smul]
    have hdist := hFLip.dist_le_mul (x + s k • (w k).1) hkU x (mem_of_mem_nhds hU)
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (hs_pos k).le] at hdist
    rw [hwk2, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hs_pos k).le)]
    calc (s k)⁻¹ * ‖F (x + s k • (w k).1) - F x‖
        ≤ (s k)⁻¹ * ((L : ℝ) * (s k * ‖(w k).1‖)) :=
          mul_le_mul_of_nonneg_left hdist (inv_nonneg.2 (hs_pos k).le)
      _ = (L : ℝ) * ‖(w k).1‖ := by
          have hs_ne : s k ≠ 0 := (hs_pos k).ne'
          field_simp
  exact le_of_tendsto_of_tendsto hw2.norm (tendsto_const_nhds.mul hw1.norm) hev

/-- Closed-graph property of `VariationalAnalysis.innerErealClarkeSubdiff` along sequences where
`f` is primal lower regular at the limit point and values converge in `ℝ`. -/
theorem innerErealClarkeSubdiff_closed_graph_of_isPlrAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → EReal} {xStar vStar : E} {xs vs : ℕ → E}
    (hbot : ∀ z, f z ≠ ⊥) (htop : f xStar ≠ ⊤) (hplr : IsPlrAt f xStar)
    (hxs : Tendsto xs atTop (𝓝 xStar)) (hvs : Tendsto vs atTop (𝓝 vStar))
    (hval : Tendsto (fun n ↦ (f (xs n)).toReal) atTop (𝓝 (f xStar).toReal))
    (hmem : ∀ n, vs n ∈ VariationalAnalysis.innerErealClarkeSubdiff f (xs n)) :
    vStar ∈ VariationalAnalysis.innerErealClarkeSubdiff f xStar := by
  obtain ⟨c, hplrAt⟩ := isPlrAt_iff.1 hplr
  obtain ⟨hc, ε, hε, _, _, hplrB⟩ := isPlrAtWith_iff.1 hplrAt
  refine innerFrechetSubdiff_subset_innerErealClarkeSubdiff f xStar ?_
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
  refine ⟨hbot xStar, htop, fun η hη ↦ ?_⟩
  have hplr_lim : ∀ y ∈ ball xStar ε,
      (((f xStar).toReal + ⟪vStar, y - xStar⟫_ℝ -
        c * (1 + ‖vStar‖) * ‖y - xStar‖ ^ 2 : ℝ) : EReal) ≤ f y := by
    intro y hy
    by_cases hfy_top : f y = ⊤
    · simp [hfy_top]
    have hlim : Tendsto
        (fun n ↦ (f (xs n)).toReal + ⟪vs n, y - xs n⟫_ℝ -
          c * (1 + ‖vs n‖) * ‖y - xs n‖ ^ 2)
        atTop
        (𝓝 ((f xStar).toReal + ⟪vStar, y - xStar⟫_ℝ -
          c * (1 + ‖vStar‖) * ‖y - xStar‖ ^ 2)) := by
      have hdiff : Tendsto (fun n ↦ y - xs n) atTop (𝓝 (y - xStar)) :=
        tendsto_const_nhds.sub hxs
      exact ((hval.add (hvs.inner hdiff)).sub
        (((tendsto_const_nhds.mul (tendsto_const_nhds.add hvs.norm)).mul
          (hdiff.norm.pow 2))))
    have hev : ∀ᶠ n in atTop,
        (f (xs n)).toReal + ⟪vs n, y - xs n⟫_ℝ -
          c * (1 + ‖vs n‖) * ‖y - xs n‖ ^ 2 ≤ (f y).toReal := by
      filter_upwards [hxs.eventually (Metric.ball_mem_nhds xStar hε)] with n hn
      have hineq := hplrB (xs n) hn (vs n) (hmem n) y hy
      rwa [← EReal.coe_toReal hfy_top (hbot y), EReal.coe_le_coe_iff] at hineq
    have hreal : (f xStar).toReal + ⟪vStar, y - xStar⟫_ℝ -
        c * (1 + ‖vStar‖) * ‖y - xStar‖ ^ 2 ≤ (f y).toReal :=
      le_of_tendsto hlim hev
    rw [← EReal.coe_toReal hfy_top (hbot y), EReal.coe_le_coe_iff]
    exact hreal
  set M : ℝ := c * (1 + ‖vStar‖) + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨min ε (η / M), lt_min hε (div_pos hη hM_pos), fun y hy ↦ ?_⟩
  have hy_ball : y ∈ ball xStar ε :=
    Metric.mem_ball.2 (by rw [dist_eq_norm]; exact hy.trans_le (min_le_left _ _))
  have hy_eta : c * (1 + ‖vStar‖) * ‖y - xStar‖ ≤ η := by
    have h1 : c * (1 + ‖vStar‖) ≤ M := by dsimp [M]; linarith
    have h2 : ‖y - xStar‖ ≤ η / M := (hy.trans_le (min_le_right _ _)).le
    calc c * (1 + ‖vStar‖) * ‖y - xStar‖
        ≤ M * (η / M) := mul_le_mul h1 h2 (norm_nonneg _) hM_pos.le
      _ = η := mul_div_cancel₀ _ hM_pos.ne'
  have hsq_le : c * (1 + ‖vStar‖) * ‖y - xStar‖ ^ 2 ≤ η * ‖y - xStar‖ := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hy_eta (norm_nonneg _)
  have hle_coe : (((f xStar).toReal + ⟪vStar, y - xStar⟫_ℝ - η * ‖y - xStar‖ : ℝ) : EReal) ≤
      (((f xStar).toReal + ⟪vStar, y - xStar⟫_ℝ -
        c * (1 + ‖vStar‖) * ‖y - xStar‖ ^ 2 : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.2 (by linarith)
  exact hle_coe.trans (hplr_lim y hy_ball)

end BasicTools

section PrivateHelpers

private lemma continuousOn_Ici_of_ac {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℝ → E} (hx_ac : ∀ b ≥ (0 : ℝ), ODE.IsAbsolutelyContinuousOn x 0 b) :
    ContinuousOn x (Ici (0 : ℝ)) := by
  intro t ht
  have hb : 0 ≤ t + 1 := by linarith [mem_Ici.1 ht]
  have hcont_Icc : ContinuousOn x (Icc 0 (t + 1)) := (hx_ac (t + 1) hb).continuousOn hb
  have hcwa : ContinuousWithinAt x (Icc 0 (t + 1)) t := hcont_Icc t ⟨mem_Ici.1 ht, by linarith⟩
  have hmem : Icc (0 : ℝ) (t + 1) ∈ 𝓝[Ici (0 : ℝ)] t :=
    Filter.mem_of_superset (inter_mem_nhdsWithin (Ici (0 : ℝ)) (Iio_mem_nhds (lt_add_one t)))
      fun s ⟨hs0, hs1⟩ ↦ ⟨hs0, hs1.le⟩
  exact hcwa.mono_left (nhdsWithin_le_iff.2 hmem)

private lemma norm_sub_le_sqrt_mul_sqrt_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {x : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hx_ac : ODE.IsAbsolutelyContinuousOn x a b)
    (hint : IntervalIntegrable (fun τ ↦ ‖deriv x τ‖ ^ 2) volume a b) :
    ‖x b - x a‖ ≤ Real.sqrt (b - a) * Real.sqrt (∫ τ in a..b, ‖deriv x τ‖ ^ 2) := by
  set I : ℝ := ∫ τ in a..b, ‖deriv x τ‖ ^ 2
  have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have h_amgm : ∀ α > (0 : ℝ), ‖x b - x a‖ ≤ (α / 2) * (b - a) + I / (2 * α) := by
    intro α hα
    have hftc : x b - x a = ∫ τ in a..b, deriv x τ := (hx_ac.integral_deriv_eq_sub hab).symm
    have hnorm : ‖x b - x a‖ ≤ ∫ τ in a..b, ‖deriv x τ‖ := by
      rw [hftc]
      exact intervalIntegral.norm_integral_le_integral_norm hab
    have hint1 : IntervalIntegrable (fun τ ↦ ‖deriv x τ‖) volume a b :=
      (hx_ac.intervalIntegrable_deriv hab).norm
    have hint2 : IntervalIntegrable (fun τ ↦ α / 2 + ‖deriv x τ‖ ^ 2 / (2 * α)) volume a b :=
      intervalIntegrable_const.add (hint.div_const _)
    have hmono : (∫ τ in a..b, ‖deriv x τ‖) ≤
        ∫ τ in a..b, (α / 2 + ‖deriv x τ‖ ^ 2 / (2 * α)) := by
      refine intervalIntegral.integral_mono_on hab hint1 hint2 fun τ _ ↦ ?_
      have h2α : 0 < 2 * α := by positivity
      have h1 : 2 * α * ‖deriv x τ‖ ≤ α ^ 2 + ‖deriv x τ‖ ^ 2 := by
        nlinarith [sq_nonneg (α - ‖deriv x τ‖)]
      have h2 := div_le_div_of_nonneg_right h1 h2α.le
      calc ‖deriv x τ‖ = (2 * α * ‖deriv x τ‖) / (2 * α) := by field_simp [h2α.ne']
        _ ≤ (α ^ 2 + ‖deriv x τ‖ ^ 2) / (2 * α) := h2
        _ = α / 2 + ‖deriv x τ‖ ^ 2 / (2 * α) := by field_simp [h2α.ne']
    have heval : ∫ τ in a..b, (α / 2 + ‖deriv x τ‖ ^ 2 / (2 * α)) =
        (α / 2) * (b - a) + I / (2 * α) := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hint.div_const _),
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_div]
      ring
    exact hnorm.trans (hmono.trans_eq heval)
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  rcases hI_nn.eq_or_lt with hI0 | hI_pos
  · rw [← hI0, Real.sqrt_zero, mul_zero]
    by_contra hnot
    push Not at hnot
    set α : ℝ := ‖x b - x a‖ / (b - a)
    have hα_pos : 0 < α := div_pos hnot (sub_pos.2 hlt)
    have h1 := h_amgm α hα_pos
    rw [← hI0, zero_div, add_zero] at h1
    have h2 : (α / 2) * (b - a) = ‖x b - x a‖ / 2 := by
      dsimp [α]; field_simp [(sub_pos.2 hlt).ne']
    linarith
  set α : ℝ := Real.sqrt (I / (b - a))
  have hba_pos : 0 < b - a := sub_pos.2 hlt
  have hα_pos : 0 < α := Real.sqrt_pos.2 (div_pos hI_pos hba_pos)
  have hα_sq : α ^ 2 = I / (b - a) := Real.sq_sqrt (div_pos hI_pos hba_pos).le
  have hid1 : (α / 2) * (b - a) = (Real.sqrt (b - a) * Real.sqrt I) / 2 := by
    have hsq_b : Real.sqrt (b - a) * Real.sqrt (b - a) = b - a := Real.mul_self_sqrt hba_pos.le
    have hrt : Real.sqrt (b - a) ≠ 0 := (Real.sqrt_pos.2 hba_pos).ne'
    dsimp [α]
    rw [Real.sqrt_div hI_nn]
    calc (Real.sqrt I / Real.sqrt (b - a) / 2) * (b - a)
        = (Real.sqrt I / Real.sqrt (b - a) / 2) * (Real.sqrt (b - a) * Real.sqrt (b - a)) := by
          rw [hsq_b]
      _ = (Real.sqrt (b - a) * Real.sqrt I) / 2 := by field_simp [hrt]
  have hid2 : I / (2 * α) = (Real.sqrt (b - a) * Real.sqrt I) / 2 := by
    have h1 : I = α ^ 2 * (b - a) := by rw [hα_sq]; field_simp [hba_pos.ne']
    calc I / (2 * α) = (α ^ 2 * (b - a)) / (2 * α) := by rw [h1]
      _ = (α / 2) * (b - a) := by field_simp [hα_pos.ne']
      _ = (Real.sqrt (b - a) * Real.sqrt I) / 2 := hid1
  have h1 := h_amgm α hα_pos
  linarith [hid1, hid2]

private lemma integrableOn_norm_deriv_sq_Ici {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} {ρ : ℝ} {x : ℝ → E} {xStar : E}
    (hstand : StandingAssumptions φ₁ φ₂ F x₀ Ω)
    (h_en : IsEnergeticWith φ₁ φ₂ F x₀ ρ x)
    (hxStar_top : objFun φ₁ φ₂ xStar ≠ ⊤)
    (t : ℕ → ℝ) (ht_nn : ∀ k, 0 ≤ t k) (ht_top : Tendsto t atTop atTop)
    (hxt_lim : Tendsto (fun k ↦ x (t k)) atTop (𝓝 xStar)) :
    IntegrableOn (fun τ ↦ ‖deriv x τ‖ ^ 2) (Ici (0 : ℝ)) volume := by
  have hxStar_bot : objFun φ₁ φ₂ xStar ≠ ⊥ := objFun_ne_bot (hstand.ne_bot xStar)
  have hlt : (((objFun φ₁ φ₂ xStar).toReal - 1 : ℝ) : EReal) < objFun φ₁ φ₂ xStar := by
    conv_rhs => rw [← EReal.coe_toReal hxStar_top hxStar_bot]
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  have hev_val : ∀ᶠ k in atTop,
      (objFun φ₁ φ₂ xStar).toReal - 1 ≤ (objFun φ₁ φ₂ (x (t k))).toReal := by
    filter_upwards [hxt_lim.eventually (hstand.lsc_objFun xStar _ hlt)] with k hk
    have hkt : objFun φ₁ φ₂ (x (t k)) ≠ ⊤ := h_en.objFun_ne_top hstand.dom_x₀ (ht_nn k)
    have hkb : objFun φ₁ φ₂ (x (t k)) ≠ ⊥ := objFun_ne_bot (hstand.ne_bot (x (t k)))
    change (((objFun φ₁ φ₂ xStar).toReal - 1 : ℝ) : EReal) < objFun φ₁ φ₂ (x (t k)) at hk
    rw [← EReal.coe_toReal hkt hkb, EReal.coe_lt_coe_iff] at hk
    exact hk.le
  have h_en' := isEnergeticWith_iff.1 h_en
  have hx0 : x 0 = x₀ := (isNewtonSolution_iff.1 h_en'.1).1
  have hρ_pos : 0 < ρ := h_en'.2.1
  set C₀ : ℝ := ((objFun φ₁ φ₂ x₀).toReal - (objFun φ₁ φ₂ xStar).toReal + 1) / ρ
  have hbound : ∀ b ≥ (0 : ℝ), ∫ τ in (0 : ℝ)..b, ‖deriv x τ‖ ^ 2 ≤ C₀ := by
    intro b hb
    obtain ⟨k, hbk, hvk⟩ := ((ht_top.eventually (eventually_ge_atTop b)).and hev_val).exists
    have h1 := h_en.integral_le_sub_toReal hstand.ne_bot hstand.dom_x₀ le_rfl (ht_nn k)
    rw [hx0] at h1
    have h2 : ∫ τ in (0 : ℝ)..(t k), ‖deriv x τ‖ ^ 2 ≤ C₀ := by
      have hsub : (objFun φ₁ φ₂ x₀).toReal - (objFun φ₁ φ₂ (x (t k))).toReal ≤
          (objFun φ₁ φ₂ x₀).toReal - (objFun φ₁ φ₂ xStar).toReal + 1 := by linarith
      exact (le_div_iff₀' hρ_pos).2 (h1.trans hsub)
    have hmono : ∫ τ in (0 : ℝ)..b, ‖deriv x τ‖ ^ 2 ≤ ∫ τ in (0 : ℝ)..(t k), ‖deriv x τ‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hb, intervalIntegral.integral_of_le (ht_nn k)]
      exact setIntegral_mono_set
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (ht_nn k)).1
          (h_en.intervalIntegrable_norm_deriv_sq le_rfl (ht_nn k)))
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Ioc_subset_Ioc_right hbk).eventuallySubset
    exact hmono.trans h2
  have hIoi : IntegrableOn (fun τ ↦ ‖deriv x τ‖ ^ 2) (Ioi (0 : ℝ)) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded C₀ (0 : ℝ) (l := atTop)
      (b := fun n : ℕ ↦ (n : ℝ)) ?_ tendsto_natCast_atTop_atTop ?_
    · intro n
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hn).1
        (h_en.intervalIntegrable_norm_deriv_sq le_rfl hn)
    · filter_upwards with n
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      calc ∫ τ in (0 : ℝ)..(n : ℝ), ‖‖deriv x τ‖ ^ 2‖
          = ∫ τ in (0 : ℝ)..(n : ℝ), ‖deriv x τ‖ ^ 2 :=
            intervalIntegral.integral_congr fun τ _ ↦ Real.norm_of_nonneg (sq_nonneg _)
        _ ≤ C₀ := hbound (n : ℝ) hn
  rwa [integrableOn_Ici_iff_integrableOn_Ioi]

end PrivateHelpers

section AsymptoticBehavior

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Theorem `asym_behavior` (part `(a)`)**:
For any bounded solution `x` of the Newton-like dynamical system, the `ω`-limit set
`omegaLimitSet x` is nonempty, compact, and connected. -/
theorem asym_behavior_a {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {x : ℝ → E}
    (hsol : IsNewtonSolution φ₁ φ₂ F x₀ x)
    (hbdd : Bornology.IsBounded (x '' Ici (0 : ℝ))) :
    (omegaLimitSet x).Nonempty ∧ IsCompact (omegaLimitSet x) ∧ IsConnected (omegaLimitSet x) := by
  rw [omegaLimitSet_eq_ode_omegaLimitSet]
  exact ⟨ODE.nonempty_omegaLimitSet_of_isBounded hbdd,
    ODE.isCompact_omegaLimitSet_of_isBounded hbdd,
    ODE.isConnected_omegaLimitSet_of_isBounded
      (continuousOn_Ici_of_ac (isNewtonSolution_iff.1 hsol).2.1) hbdd⟩

/-- **Theorem `asym_behavior` (part `(b)`)**:
If `x` is a `ρ`-energetic solution of the Newton-like dynamical system and
`xStar ∈ omegaLimitSet x`, then `xStar ∈ Ω`, `objFun φ₁ φ₂ xStar` is finite,
`xStar ∈ StationaryPoints φ₁ φ₂`, there exists a sequence `s n → ∞` along which `x (s n) → xStar`,
`deriv x (s n) → 0`, `objFun φ₁ φ₂ (x (s n)) → objFun φ₁ φ₂ xStar`, and
`dist(0, ∂φ₁(x(s n)) + ∂φ₂(x(s n))) → 0`; furthermore, if `xStar` is an isolated point of
`omegaLimitSet x`, then `x t → xStar` as `t → ∞`. -/
theorem asym_behavior_b {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} {ρ : ℝ} {x : ℝ → E} {xStar : E}
    (hstand : StandingAssumptions φ₁ φ₂ F x₀ Ω)
    (h_en : IsEnergeticWith φ₁ φ₂ F x₀ ρ x)
    (hxStar : xStar ∈ omegaLimitSet x) :
    (xStar ∈ Ω ∧ objFun φ₁ φ₂ xStar ≠ ⊥ ∧ objFun φ₁ φ₂ xStar ≠ ⊤ ∧
      xStar ∈ StationaryPoints φ₁ φ₂) ∧
    (∃ s : ℕ → ℝ, (∀ n, 0 ≤ s n) ∧ Tendsto s atTop atTop ∧
      Tendsto (fun n ↦ x (s n)) atTop (𝓝 xStar) ∧
      Tendsto (fun n ↦ deriv x (s n)) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, objFun φ₁ φ₂ (x (s n)) ≠ ⊤) ∧
      Tendsto (fun n ↦ (objFun φ₁ φ₂ (x (s n))).toReal) atTop
        (𝓝 (objFun φ₁ φ₂ xStar).toReal) ∧
      Tendsto (fun n ↦ Metric.infDist (0 : E)
        {v : E | ∃ v₁ ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ (x (s n)),
          ∃ v₂ ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ (x (s n)), v = v₁ + v₂})
        atTop (𝓝 0)) ∧
    ((∃ ε > (0 : ℝ), ball xStar ε ∩ omegaLimitSet x = {xStar}) →
      Tendsto x atTop (𝓝 xStar)) := by
  obtain ⟨t, ht_nn, ht_top, hxt_lim⟩ := mem_omegaLimitSet_iff.1 hxStar
  have hxStar_le : objFun φ₁ φ₂ xStar ≤ objFun φ₁ φ₂ x₀ := by
    by_contra hnot
    push Not at hnot
    obtain ⟨k, hk⟩ := (hxt_lim.eventually (hstand.lsc_objFun xStar _ hnot)).exists
    exact hk.not_ge (h_en.objFun_le_init (ht_nn k))
  have hxStar_Ω : xStar ∈ Ω := hstand.h1 hxStar_le
  have hxStar_top : objFun φ₁ φ₂ xStar ≠ ⊤ := ne_top_of_le_ne_top hstand.dom_x₀ hxStar_le
  have hxStar_bot : objFun φ₁ φ₂ xStar ≠ ⊥ := objFun_ne_bot (hstand.ne_bot xStar)
  have hφ₁_top : φ₁ xStar ≠ ⊤ := objFun_ne_top_iff.1 hxStar_top
  have hL2 : IntegrableOn (fun τ ↦ ‖deriv x τ‖ ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_norm_deriv_sq_Ici hstand h_en hxStar_top t ht_nn ht_top hxt_lim
  set C_L2 : ℝ := ∫ τ in Ici (0 : ℝ), ‖deriv x τ‖ ^ 2
  have hC_L2_nn : 0 ≤ C_L2 := setIntegral_nonneg measurableSet_Ici fun _ _ ↦ sq_nonneg _
  have hstep_nu : ∀ (N : ℕ) (T : ℝ), ∃ m : ℕ, N < m ∧ T ≤ t m := fun N T ↦
    ((eventually_gt_atTop N).and (ht_top.eventually (eventually_ge_atTop T))).exists
  let ν : ℕ → ℕ := Nat.rec
    (Classical.choose (ht_top.eventually (eventually_ge_atTop (2 : ℝ))).exists)
    fun _ prev ↦ Classical.choose (hstep_nu prev (t prev + 2))
  have hν_mono : StrictMono ν := strictMono_nat_of_lt_succ fun k ↦
    (Classical.choose_spec (hstep_nu (ν k) (t (ν k) + 2))).1
  let u : ℕ → ℝ := fun k ↦ t (ν k)
  have hu_base : 2 ≤ u 0 :=
    Classical.choose_spec (ht_top.eventually (eventually_ge_atTop (2 : ℝ))).exists
  have hu_step : ∀ k, u k + 2 ≤ u (k + 1) := fun k ↦
    (Classical.choose_spec (hstep_nu (ν k) (t (ν k) + 2))).2
  have hu_ge_two : ∀ k, 2 ≤ u k := fun k ↦ by
    induction k with
    | zero => exact hu_base
    | succ k ih => linarith [hu_step k]
  have hu_mono : Monotone u := monotone_nat_of_le_succ fun k ↦ by linarith [hu_step k]
  have hu_lim : Tendsto (fun k ↦ x (u k)) atTop (𝓝 xStar) :=
    hxt_lim.comp hν_mono.tendsto_atTop
  let I : ℕ → Set ℝ := fun k ↦ Ioo (u k - 1 / ((k : ℝ) + 1)) (u k + 1 / ((k : ℝ) + 1))
  have hI_meas : ∀ k, MeasurableSet (I k) := fun _ ↦ measurableSet_Ioo
  have hI_sub : ∀ k, I k ⊆ Ici (0 : ℝ) := fun k s hs ↦ by
    dsimp [I] at hs
    have hk1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hs1 : u k - 1 / ((k : ℝ) + 1) < s := hs.1
    rw [mem_Ici]
    linarith [hs1, hu_ge_two k, hk1]
  have hI_disj : Pairwise (Function.onFun Disjoint I) := fun i j hij ↦ by
    wlog hlt : i < j generalizing i j
    · exact (this j i hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)).symm
    refine Set.disjoint_left.2 fun s hsi hsj ↦ ?_
    dsimp [I] at hsi hsj
    have hi1 : (1 : ℝ) / ((i : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hj1 : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hij_step : u i + 2 ≤ u j := (hu_step i).trans (hu_mono (Nat.succ_le_of_lt hlt))
    have hsi2 : s < u i + 1 / ((i : ℝ) + 1) := hsi.2
    have hsj1 : u j - 1 / ((j : ℝ) + 1) < s := hsj.1
    linarith [hsi2, hsj1, hi1, hj1, hij_step]
  obtain ⟨hsol, _, _, _⟩ := isEnergeticWith_iff.1 h_en
  obtain ⟨_, hx_ac, v₁, v₂, _, hv_ae⟩ := isNewtonSolution_iff.1 hsol
  let P : ℝ → Prop := fun s ↦ 0 ≤ s ∧
    v₁ s ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ (x s) ∧
    v₂ s ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ (x s) ∧
    -(v₁ s + v₂ s) ∈ graphicalDerivSingle F (x s) (deriv x s)
  have hP_ae : ∀ᵐ s ∂(volume.restrict (Ici (0 : ℝ))), P s := by
    filter_upwards [ae_restrict_mem measurableSet_Ici, hv_ae] with s hs0 hs
    exact ⟨hs0, hs⟩
  have hclaim1 : ∀ n : ℕ, ∃ k ≥ n, ∃ s ∈ I k,
      P s ∧ ‖deriv x s‖ < 1 / Real.sqrt ((n : ℝ) + 1) := by
    intro n
    by_contra hnot
    push Not at hnot
    have hI_int_lb : ∀ k ≥ n,
        (2 / ((k : ℝ) + 1)) * (1 / ((n : ℝ) + 1)) ≤ ∫ s in I k, ‖deriv x s‖ ^ 2 := by
      intro k hkn
      have hae_k : ∀ᵐ s ∂(volume.restrict (I k)), P s :=
        ae_restrict_of_ae_restrict_of_subset (hI_sub k) hP_ae
      have hae_lb : ∀ᵐ s ∂(volume.restrict (I k)),
          1 / ((n : ℝ) + 1) ≤ ‖deriv x s‖ ^ 2 := by
        filter_upwards [ae_restrict_mem (hI_meas k), hae_k] with s hs hPs
        have hle := hnot k hkn s hs hPs
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hsq : (1 / Real.sqrt ((n : ℝ) + 1)) ^ 2 = 1 / ((n : ℝ) + 1) := by
          rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le]
        rw [← hsq]
        exact pow_le_pow_left₀ (by positivity) hle 2
      have h_int_k : IntegrableOn (fun s ↦ ‖deriv x s‖ ^ 2) (I k) volume :=
        hL2.mono_set (hI_sub k)
      have hvol_k : volume.real (I k) = 2 / ((k : ℝ) + 1) := by
        have hlen_nn : 0 ≤ (u k + 1 / ((k : ℝ) + 1)) - (u k - 1 / ((k : ℝ) + 1)) := by
          have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          linarith
        dsimp [I]
        rw [Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal hlen_nn]
        ring
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ) / ((n : ℝ) + 1)) (I k) volume :=
        integrableOn_const (hs := by
          dsimp [I]; rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      have hmono := setIntegral_mono_ae_restrict hconst_int h_int_k hae_lb
      rw [setIntegral_const, smul_eq_mul, hvol_k] at hmono
      exact hmono
    have hsum_bound : ∀ N : ℕ,
        ∑ k ∈ Finset.Ico n (n + N), (1 : ℝ) / ((k : ℝ) + 1) ≤
          ((n : ℝ) + 1) / 2 * C_L2 := by
      intro N
      have h1 : ∑ k ∈ Finset.Ico n (n + N), (2 / ((k : ℝ) + 1)) * (1 / ((n : ℝ) + 1)) ≤
          ∑ k ∈ Finset.Ico n (n + N), ∫ s in I k, ‖deriv x s‖ ^ 2 :=
        Finset.sum_le_sum fun k hk ↦ hI_int_lb k (Finset.mem_Ico.1 hk).1
      have h2 : ∑ k ∈ Finset.Ico n (n + N), ∫ s in I k, ‖deriv x s‖ ^ 2 =
          ∫ s in ⋃ k ∈ Finset.Ico n (n + N), I k, ‖deriv x s‖ ^ 2 :=
        (integral_biUnion_finset (Finset.Ico n (n + N)) (fun k _ ↦ hI_meas k)
          (hI_disj.set_pairwise _) (fun k _ ↦ hL2.mono_set (hI_sub k))).symm
      have h3 : ∫ s in ⋃ k ∈ Finset.Ico n (n + N), I k, ‖deriv x s‖ ^ 2 ≤ C_L2 :=
        setIntegral_mono_set hL2 (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (iUnion₂_subset fun k _ ↦ hI_sub k).eventuallySubset
      have h4 : ∑ k ∈ Finset.Ico n (n + N), (2 / ((k : ℝ) + 1)) * (1 / ((n : ℝ) + 1)) =
          (2 / ((n : ℝ) + 1)) * ∑ k ∈ Finset.Ico n (n + N), (1 : ℝ) / ((k : ℝ) + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      have h5 : (2 / ((n : ℝ) + 1)) * ∑ k ∈ Finset.Ico n (n + N), (1 : ℝ) / ((k : ℝ) + 1) ≤
          C_L2 := h4 ▸ h1.trans (h2.symm ▸ h3)
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      calc ∑ k ∈ Finset.Ico n (n + N), (1 : ℝ) / ((k : ℝ) + 1)
          = ((n : ℝ) + 1) / 2 * ((2 / ((n : ℝ) + 1)) *
              ∑ k ∈ Finset.Ico n (n + N), (1 : ℝ) / ((k : ℝ) + 1)) := by
            field_simp [hn_pos.ne']
        _ ≤ ((n : ℝ) + 1) / 2 * C_L2 := mul_le_mul_of_nonneg_left h5 (by positivity)
    set B : ℝ := (∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1)) +
      ((n : ℝ) + 1) / 2 * C_L2
    obtain ⟨M, hM⟩ :=
      (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually (eventually_gt_atTop B)).exists
    have hM_le : ∑ k ∈ Finset.range M, (1 : ℝ) / ((k : ℝ) + 1) ≤ B := by
      rcases le_or_gt M n with hMn | hnM
      · have hsub : ∑ k ∈ Finset.range M, (1 : ℝ) / ((k : ℝ) + 1) ≤
            ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMn)
            fun _ _ _ ↦ by positivity
        exact hsub.trans (le_add_of_nonneg_right (by positivity))
      · have hsplit : Finset.range M = Finset.range n ∪ Finset.Ico n M := by
          ext k
          simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
          omega
        have hdisj : Disjoint (Finset.range n) (Finset.Ico n M) :=
          Finset.disjoint_left.2 fun k hk1 hk2 ↦ by
            simp only [Finset.mem_range] at hk1
            simp only [Finset.mem_Ico] at hk2
            omega
        rw [hsplit, Finset.sum_union hdisj]
        have hM_eq : M = n + (M - n) := (Nat.add_sub_cancel' hnM.le).symm
        rw [hM_eq]
        dsimp [B]
        exact add_le_add le_rfl (hsum_bound (M - n))
    exact hM.not_ge hM_le
  have hstep_s : ∀ (n prev : ℕ), ∃ k : ℕ, prev < k ∧ n ≤ k ∧
      ∃ s ∈ I k, P s ∧ ‖deriv x s‖ < 1 / Real.sqrt ((n : ℝ) + 1) := by
    intro n prev
    obtain ⟨k, hk_ge, s, hsI, hPs, hderiv_lt⟩ := hclaim1 (max n (prev + 1))
    refine ⟨k, lt_of_lt_of_le (Nat.lt_succ_self prev) ((le_max_right n (prev + 1)).trans hk_ge),
      (le_max_left n (prev + 1)).trans hk_ge, s, hsI, hPs, hderiv_lt.trans_le ?_⟩
    exact one_div_le_one_div_of_le (by positivity)
      (Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right (le_max_left n (prev + 1)) 1))
  let ς : ℕ → ℕ := Nat.rec
    (Classical.choose (hclaim1 0))
    fun n prev ↦ Classical.choose (hstep_s (n + 1) prev)
  have hς_mono : StrictMono ς := strictMono_nat_of_lt_succ fun n ↦
    (Classical.choose_spec (hstep_s (n + 1) (ς n))).1
  have hς_ge : ∀ n, n ≤ ς n := fun n ↦ by
    cases n with
    | zero => exact Nat.zero_le _
    | succ n => exact (Classical.choose_spec (hstep_s (n + 1) (ς n))).2.1
  have hex_s : ∀ n, ∃ s ∈ I (ς n), P s ∧ ‖deriv x s‖ < 1 / Real.sqrt ((n : ℝ) + 1) := by
    intro n
    cases n with
    | zero => exact (Classical.choose_spec (hclaim1 0)).2
    | succ n => exact (Classical.choose_spec (hstep_s (n + 1) (ς n))).2.2
  choose s hsI hPs hs_deriv using hex_s
  have hs_nn : ∀ n, 0 ≤ s n := fun n ↦ (hPs n).1
  have hs_top : Tendsto s atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
    have h1 : (n : ℝ) ≤ (Nat.cast (ς n) : ℝ) := Nat.cast_le.2 (hς_ge n)
    have h2 : (Nat.cast (ς n) : ℝ) ≤ u (ς n) - 1 := by
      have hinc : ∀ m : ℕ, (m : ℝ) + 2 ≤ u m := fun m ↦ by
        induction m with
        | zero => simpa using hu_base
        | succ m ih => push_cast; linarith [hu_step m]
      linarith [hinc (ς n)]
    have h3 : 1 / ((Nat.cast (ς n) : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith) (by positivity)
    have hs1 : u (ς n) - 1 / ((Nat.cast (ς n) : ℝ) + 1) < s n := (hsI n).1
    linarith [hs1, h1, h2, h3]
  have hs_deriv_lim : Tendsto (fun n ↦ deriv x (s n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact (tendsto_inv_atTop_zero.comp hsq).congr fun n ↦ (one_div _).symm
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hs_deriv n).le) hlim
  have hxs_lim : Tendsto (fun n ↦ x (s n)) atTop (𝓝 xStar) := by
    have hsub_lim : Tendsto (fun n ↦ x (s n) - x (u (ς n))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hrad : Tendsto
          (fun n ↦ Real.sqrt (1 / ((Nat.cast (ς n) : ℝ) + 1)) * Real.sqrt C_L2)
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((Nat.cast (ς n) : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp hς_mono.tendsto_atTop
        simpa [Real.sqrt_zero, zero_mul] using (h1.sqrt).mul_const (Real.sqrt C_L2)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hrad
      set a : ℝ := min (s n) (u (ς n))
      set b : ℝ := max (s n) (u (ς n))
      have ha_nn : 0 ≤ a := le_min (hs_nn n) (by linarith [hu_ge_two (ς n)])
      have hab : a ≤ b := min_le_max
      have hba : b - a ≤ 1 / ((Nat.cast (ς n) : ℝ) + 1) := by
        have hs1 : u (ς n) - 1 / ((Nat.cast (ς n) : ℝ) + 1) < s n := (hsI n).1
        have hs2 : s n < u (ς n) + 1 / ((Nat.cast (ς n) : ℝ) + 1) := (hsI n).2
        have hdiff : |s n - u (ς n)| ≤ 1 / ((Nat.cast (ς n) : ℝ) + 1) :=
          abs_le.2 ⟨by linarith, by linarith⟩
        rcases le_total (s n) (u (ς n)) with h | h
        · dsimp [a, b]; rw [min_eq_left h, max_eq_right h]; linarith [(abs_le.1 hdiff).1]
        · dsimp [a, b]; rw [min_eq_right h, max_eq_left h]; linarith [(abs_le.1 hdiff).2]
      have hcs := norm_sub_le_sqrt_mul_sqrt_integral hab
        ((hx_ac b (ha_nn.trans hab)).mono ha_nn hab le_rfl)
        (h_en.intervalIntegrable_norm_deriv_sq ha_nn hab)
      have hnorm_eq : ‖x (s n) - x (u (ς n))‖ = ‖x b - x a‖ := by
        dsimp [a, b]
        rcases le_total (s n) (u (ς n)) with h | h
        · rw [min_eq_left h, max_eq_right h, norm_sub_rev]
        · rw [min_eq_right h, max_eq_left h]
      have hint_le : ∫ τ in a..b, ‖deriv x τ‖ ^ 2 ≤ C_L2 := by
        rw [intervalIntegral.integral_of_le hab]
        exact setIntegral_mono_set hL2 (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (show Ioc a b ⊆ Ici (0 : ℝ) from fun τ hτ ↦ ha_nn.trans hτ.1.le).eventuallySubset
      rw [hnorm_eq]
      exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hba) (Real.sqrt_le_sqrt hint_le)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    simpa [sub_add_cancel] using hsub_lim.add (hu_lim.comp hς_mono.tendsto_atTop)
  obtain ⟨L_F, U_F, hU_F, hLipF⟩ := isLocallyLipschitzOn_iff.1 hstand.lipF xStar hxStar_Ω
  obtain ⟨L₂, U₂, hU₂, hLip₂⟩ := isLocallyLipschitzOn_iff.1 hstand.lip₂ xStar hxStar_Ω
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU_F hU₂)
  have hF_ball : LipschitzOnWith L_F F (ball xStar δ) :=
    hLipF.mono (hδ_sub.trans inter_subset_left)
  have hφ₂_ball : LipschitzOnWith L₂ φ₂ (ball xStar δ) :=
    hLip₂.mono (hδ_sub.trans inter_subset_right)
  have hv₂_bd : ∀ᶠ n in atTop, ‖v₂ (s n)‖ ≤ (L₂ : ℝ) := by
    filter_upwards [hxs_lim.eventually (Metric.ball_mem_nhds xStar hδ)] with n hn
    have hloc : VariationalAnalysis.IsLocallyLipschitzWithAt (L₂ : ℝ) φ₂ (x (s n)) :=
      VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
        ⟨ball xStar δ, Metric.isOpen_ball.mem_nhds hn, hφ₂_ball⟩
    exact hloc.norm_le_of_mem_clarkeGradSubdiff (hPs n).2.2.1
  have hsum_bd : ∀ᶠ n in atTop, ‖v₁ (s n) + v₂ (s n)‖ ≤ (L_F : ℝ) * ‖deriv x (s n)‖ := by
    filter_upwards [hxs_lim.eventually (Metric.ball_mem_nhds xStar hδ)] with n hn
    have hnd := graphicalDerivSingle_norm_le_of_lipschitzOn
      ⟨ball xStar δ, Metric.isOpen_ball.mem_nhds hn, hF_ball⟩ (hPs n).2.2.2
    simpa only [norm_neg] using hnd
  have hsum_lim : Tendsto (fun n ↦ v₁ (s n) + v₂ (s n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hsum_bd
      (by simpa [mul_zero] using (hs_deriv_lim.norm).const_mul (L_F : ℝ))
  have hinfDist_lim : Tendsto (fun n ↦ Metric.infDist (0 : E)
      {v : E | ∃ a ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ (x (s n)),
        ∃ b ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ (x (s n)), v = a + b})
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun n ↦ ?_)
      (tendsto_zero_iff_norm_tendsto_zero.1 hsum_lim)
    have hmem : v₁ (s n) + v₂ (s n) ∈
        {v : E | ∃ a ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ (x (s n)),
          ∃ b ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ (x (s n)), v = a + b} :=
      ⟨v₁ (s n), (hPs n).2.1, v₂ (s n), (hPs n).2.2.1, rfl⟩
    exact (Metric.infDist_le_dist_of_mem hmem).trans_eq (dist_zero_left _)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hv₂_bd.and hsum_bd)
  have hφ₁_sn_top : ∀ n, φ₁ (x (s n)) ≠ ⊤ := fun n ↦
    innerErealClarkeSubdiff_ne_top (hPs n).2.1
  have hobj_sn_top : ∀ n, objFun φ₁ φ₂ (x (s n)) ≠ ⊤ := fun n ↦
    objFun_ne_top_iff.2 (hφ₁_sn_top n)
  have hφ₁_lim : Tendsto (fun n ↦ (φ₁ (x (s n))).toReal) atTop (𝓝 (φ₁ xStar).toReal) := by
    have hv₁_bd : ∀ n, ‖v₁ (s (n + N₀))‖ ≤ (L_F : ℝ) * 1 + (L₂ : ℝ) := fun n ↦ by
      have h1 := (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).1
      have h2 := (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).2
      have h3 : ‖deriv x (s (n + N₀))‖ ≤ 1 := by
        refine (hs_deriv (n + N₀)).le.trans ?_
        refine div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (((n + N₀ : ℕ) : ℝ) + 1) :=
            Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_pos (n + N₀))
      calc ‖v₁ (s (n + N₀))‖
          = ‖(v₁ (s (n + N₀)) + v₂ (s (n + N₀))) - v₂ (s (n + N₀))‖ := by abel_nf
        _ ≤ ‖v₁ (s (n + N₀)) + v₂ (s (n + N₀))‖ + ‖v₂ (s (n + N₀))‖ := norm_sub_le _ _
        _ ≤ (L_F : ℝ) * ‖deriv x (s (n + N₀))‖ + (L₂ : ℝ) := add_le_add h2 h1
        _ ≤ (L_F : ℝ) * 1 + (L₂ : ℝ) := by gcongr
    have hshift := (tendsto_toReal_of_isPlrAt_of_subdiff_bounded hstand.ne_bot hφ₁_top
      (isPlrOn_iff.1 hstand.plr₁ xStar hxStar_Ω) (hxs_lim.comp (tendsto_add_atTop_nat N₀))
      (fun n ↦ (hPs (n + N₀)).2.1) ⟨(L_F : ℝ) * 1 + (L₂ : ℝ), hv₁_bd⟩).2
    exact (tendsto_add_atTop_iff_nat N₀).1 hshift
  have hφ₂_cont : ContinuousAt φ₂ xStar :=
    (hLip₂.continuousOn.continuousAt hU₂)
  have hobj_lim : Tendsto (fun n ↦ (objFun φ₁ φ₂ (x (s n))).toReal) atTop
      (𝓝 (objFun φ₁ φ₂ xStar).toReal) := by
    have h1 : Tendsto (fun n ↦ (φ₁ (x (s n))).toReal + φ₂ (x (s n))) atTop
        (𝓝 ((φ₁ xStar).toReal + φ₂ xStar)) := hφ₁_lim.add (hφ₂_cont.tendsto.comp hxs_lim)
    rw [← toReal_objFun (hstand.ne_bot xStar) hφ₁_top] at h1
    exact h1.congr fun n ↦ (toReal_objFun (hstand.ne_bot _) (hφ₁_sn_top n)).symm
  have hxStar_stat : xStar ∈ StationaryPoints φ₁ φ₂ := by
    obtain ⟨v₂Star, -, φ, hφ_mono, hv₂_lim⟩ :=
      (isCompact_closedBall (0 : E) (L₂ : ℝ)).isSeqCompact
        (x := fun n ↦ v₂ (s (n + N₀))) fun n ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).1
    have hshift_φ : Tendsto (fun k ↦ φ k + N₀) atTop atTop :=
      (tendsto_add_atTop_nat N₀).comp hφ_mono.tendsto_atTop
    have hv₁_lim : Tendsto (fun k ↦ v₁ (s (φ k + N₀))) atTop (𝓝 (-v₂Star)) := by
      have h0 : Tendsto (fun k ↦ v₁ (s (φ k + N₀)) + v₂ (s (φ k + N₀))) atTop (𝓝 0) :=
        hsum_lim.comp hshift_φ
      simpa [zero_sub] using h0.sub hv₂_lim
    have hLip₂_xStar : VariationalAnalysis.IsLocallyLipschitzAt φ₂ xStar :=
      ⟨(L₂ : ℝ), VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
        ⟨U₂, hU₂, hLip₂⟩⟩
    have hv₂_mem : v₂Star ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ xStar :=
      VariationalAnalysis.mem_clarkeGradSubdiff_of_tendsto hLip₂_xStar (hxs_lim.comp hshift_φ)
        hv₂_lim (Eventually.of_forall fun k ↦ (hPs (φ k + N₀)).2.2.1)
    have hv₁_mem : -v₂Star ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ xStar :=
      innerErealClarkeSubdiff_closed_graph_of_isPlrAt hstand.ne_bot hφ₁_top
        (isPlrOn_iff.1 hstand.plr₁ xStar hxStar_Ω) (hxs_lim.comp hshift_φ) hv₁_lim
        (hφ₁_lim.comp hshift_φ) (fun k ↦ (hPs (φ k + N₀)).2.1)
    exact mem_stationaryPoints_iff.2 ⟨-v₂Star, hv₁_mem, v₂Star, hv₂_mem, neg_add_cancel _⟩
  refine ⟨⟨hxStar_Ω, hxStar_bot, hxStar_top, hxStar_stat⟩,
    ⟨s, hs_nn, hs_top, hxs_lim, hs_deriv_lim, Eventually.of_forall hobj_sn_top,
      hobj_lim, hinfDist_lim⟩, ?_⟩
  rintro ⟨ε, hε, h_iso⟩
  have hcont_x : ContinuousOn x (Ici (0 : ℝ)) := continuousOn_Ici_of_ac hx_ac
  have hbdd : Bornology.IsBounded (x '' Ici (0 : ℝ)) := by
    by_contra hunbdd
    have hfar : ∀ T : ℝ, ∃ w ≥ T, ε / 2 ≤ ‖x w - xStar‖ := by
      intro T
      by_contra hnear
      push Not at hnear
      have hb1 : Bornology.IsBounded (x '' Icc 0 (max 0 T)) :=
        (isCompact_Icc.image_of_continuousOn
          (hcont_x.mono Icc_subset_Ici_self)).isBounded
      have hb2 : Bornology.IsBounded (x '' Ici (max 0 T)) :=
        (Metric.isBounded_ball (x := xStar) (r := ε)).subset fun y hy ↦ by
          rcases hy with ⟨w, hw, rfl⟩
          exact Metric.mem_ball.2 (by
            rw [dist_eq_norm]
            exact lt_trans (hnear w ((le_max_right 0 T).trans hw)) (half_lt_self hε))
      have hsub : x '' Ici (0 : ℝ) ⊆ x '' Icc 0 (max 0 T) ∪ x '' Ici (max 0 T) := by
        rintro _ ⟨w, hw, rfl⟩
        rcases le_or_gt w (max 0 T) with hw_le | hw_gt
        · exact Or.inl ⟨w, ⟨hw, hw_le⟩, rfl⟩
        · exact Or.inr ⟨w, hw_gt.le, rfl⟩
      exact hunbdd ((hb1.union hb2).subset hsub)
    obtain ⟨N₀, hN₀_ball⟩ := eventually_atTop.1
      ((tendsto_iff_norm_sub_tendsto_zero.1 hxt_lim).eventually (Iio_mem_nhds (half_pos hε)))
    have hstep_u : ∀ (k : ℕ) (r : ℝ), 0 ≤ r ∧ ‖x r - xStar‖ < ε / 2 →
        ∃ r' : ℝ, (0 ≤ r' ∧ ‖x r' - xStar‖ < ε / 2) ∧ r + 1 ≤ r' ∧ (k : ℝ) + 1 ≤ r' ∧
          ∃ w ∈ Ioo r r', ε / 2 ≤ ‖x w - xStar‖ := by
      intro k r hr
      obtain ⟨w, hw_ge, hw_far⟩ := hfar (max (r + 1) ((k : ℝ) + 1))
      obtain ⟨m, hm_ge, hmN₀⟩ :=
        ((ht_top.eventually (eventually_ge_atTop (w + 1))).and (eventually_ge_atTop N₀)).exists
      refine ⟨t m, ⟨ht_nn m, hN₀_ball m hmN₀⟩, ?_, ?_, w, ⟨?_, ?_⟩, hw_far⟩ <;>
        linarith [hw_ge, hm_ge, le_max_left (r + 1) ((k : ℝ) + 1),
          le_max_right (r + 1) ((k : ℝ) + 1)]
    let nextU : ∀ (k : ℕ) (p : {r : ℝ // 0 ≤ r ∧ ‖x r - xStar‖ < ε / 2}),
        {r : ℝ // 0 ≤ r ∧ ‖x r - xStar‖ < ε / 2} := fun k p ↦
      ⟨Classical.choose (hstep_u k p.1 p.2),
        (Classical.choose_spec (hstep_u k p.1 p.2)).1⟩
    let pSeq : ℕ → {r : ℝ // 0 ≤ r ∧ ‖x r - xStar‖ < ε / 2} :=
      Nat.rec ⟨t N₀, ht_nn N₀, hN₀_ball N₀ le_rfl⟩ nextU
    let u2 : ℕ → ℝ := fun k ↦ (pSeq k).1
    have hu2_nn : ∀ k, 0 ≤ u2 k := fun k ↦ (pSeq k).2.1
    have hu2_near : ∀ k, ‖x (u2 k) - xStar‖ < ε / 2 := fun k ↦ (pSeq k).2.2
    have hu2_step : ∀ k, u2 k + 1 ≤ u2 (k + 1) := fun k ↦
      (Classical.choose_spec (hstep_u k (pSeq k).1 (pSeq k).2)).2.1
    have hu2_ge_k : ∀ k : ℕ, (k : ℝ) ≤ u2 k := fun k ↦ by
      cases k with
      | zero => simpa using hu2_nn 0
      | succ k =>
        push_cast
        exact (Classical.choose_spec (hstep_u k (pSeq k).1 (pSeq k).2)).2.2.1
    have hu2_w : ∀ k, ∃ w ∈ Ioo (u2 k) (u2 (k + 1)), ε / 2 ≤ ‖x w - xStar‖ := fun k ↦
      (Classical.choose_spec (hstep_u k (pSeq k).1 (pSeq k).2)).2.2.2
    let S : ℕ → Set ℝ := fun k ↦ {t ∈ Icc (u2 k) (u2 (k + 1)) | ε / 2 ≤ ‖x t - xStar‖}
    let τ : ℕ → ℝ := fun k ↦ sInf (S k)
    have hτ_mem : ∀ k, τ k ∈ S k := fun k ↦ by
      have hS_cl : IsClosed (S k) := by
        have hcont_k : ContinuousOn (fun t ↦ ‖x t - xStar‖) (Icc (u2 k) (u2 (k + 1))) :=
          ((hcont_x.mono (fun (t : ℝ) (ht : t ∈ Icc (u2 k) (u2 (k + 1))) ↦
            show (0 : ℝ) ≤ t from (hu2_nn k).trans ht.1)).sub continuousOn_const).norm
        exact hcont_k.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      obtain ⟨w, hwI, hw_far⟩ := hu2_w k
      exact hS_cl.csInf_mem ⟨w, Ioo_subset_Icc_self hwI, hw_far⟩ ⟨u2 k, fun _ ht ↦ ht.1.1⟩
    have hτ_gt : ∀ k, u2 k < τ k := fun k ↦
      lt_of_le_of_ne (hτ_mem k).1.1 fun heq ↦
        (hu2_near k).not_ge (heq ▸ (hτ_mem k).2)
    have hτ_far : ∀ k, ε / 2 ≤ ‖x (τ k) - xStar‖ := fun k ↦ (hτ_mem k).2
    have hIco_near : ∀ k, ∀ t ∈ Ico (u2 k) (τ k), ‖x t - xStar‖ < ε / 2 := by
      intro k t ht
      by_contra hge
      push Not at hge
      have htS : t ∈ S k := ⟨⟨ht.1, ht.2.le.trans (hτ_mem k).1.2⟩, hge⟩
      exact ht.2.not_ge (csInf_le ⟨u2 k, fun _ h ↦ h.1.1⟩ htS)
    let δs : ℕ → ℝ := fun k ↦ min (1 / 2) ((τ k - u2 k) / 2)
    have hδs_pos : ∀ k, 0 < δs k := fun k ↦ lt_min (by norm_num) (half_pos (sub_pos.2 (hτ_gt k)))
    have hδs_le_half : ∀ k, δs k ≤ 1 / 2 := fun k ↦ min_le_left _ _
    have h_mid_mem : ∀ k, τ k - δs k ∈ Ico (u2 k) (τ k) := fun k ↦
      ⟨by linarith [min_le_right (1 / 2) ((τ k - u2 k) / 2), hτ_gt k],
       sub_lt_self (τ k) (hδs_pos k)⟩
    have h_mid_cb : ∀ k, x (τ k - δs k) ∈ closedBall xStar (ε / 2) := fun k ↦
      Metric.mem_closedBall.2 (by
        rw [dist_eq_norm]
        exact (hIco_near k _ (h_mid_mem k)).le)
    obtain ⟨z, hz_cb, φ, hφ_mono, hz_lim⟩ :=
      (isCompact_closedBall xStar (ε / 2)).isSeqCompact h_mid_cb
    have hτ_ge_k : ∀ k : ℕ, (k : ℝ) ≤ τ k := fun k ↦ (hu2_ge_k k).trans (hτ_mem k).1.1
    have h_mid_nn : ∀ k, 0 ≤ τ k - δs k := fun k ↦
      (hu2_nn k).trans (h_mid_mem k).1
    have h_mid_top : Tendsto (fun k ↦ τ (φ k) - δs (φ k)) atTop atTop := by
      refine tendsto_atTop_mono (fun k ↦ ?_)
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
      have h1 : (k : ℝ) ≤ (Nat.cast (φ k) : ℝ) := Nat.cast_le.2 (hφ_mono.id_le k)
      linarith [h1, hτ_ge_k (φ k), hδs_le_half (φ k)]
    have hz_omega : z ∈ omegaLimitSet x :=
      mem_omegaLimitSet_iff.2 ⟨fun k ↦ τ (φ k) - δs (φ k),
        fun k ↦ h_mid_nn (φ k), h_mid_top, hz_lim⟩
    have hz_eq : z = xStar := by
      have hz_mem : z ∈ ball xStar ε ∩ omegaLimitSet x :=
        ⟨Metric.closedBall_subset_ball (half_lt_self hε) hz_cb, hz_omega⟩
      rwa [h_iso, mem_singleton_iff] at hz_mem
    rw [hz_eq] at hz_lim
    have htail_lim : Tendsto (fun k ↦ Real.sqrt (∫ s in Ioi (τ (φ k) - 1), ‖deriv x s‖ ^ 2))
        atTop (𝓝 0) := by
      have hτ_sub_top : Tendsto (fun k ↦ τ (φ k) - 1) atTop atTop := by
        refine tendsto_atTop_mono (fun k ↦ ?_)
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
        have h1 : (k : ℝ) ≤ (Nat.cast (φ k) : ℝ) := Nat.cast_le.2 (hφ_mono.id_le k)
        linarith [h1, hτ_ge_k (φ k)]
      simpa [Real.sqrt_zero] using (tendsto_integral_Ioi_zero hτ_sub_top).sqrt
    have hdiff_lim : Tendsto (fun k ↦ x (τ (φ k)) - x (τ (φ k) - δs (φ k))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htail_lim
      filter_upwards [eventually_ge_atTop 1] with k hk
      set a : ℝ := τ (φ k) - δs (φ k)
      set b : ℝ := τ (φ k)
      have ha_nn : 0 ≤ a := h_mid_nn (φ k)
      have hab : a ≤ b := sub_le_self b (hδs_pos (φ k)).le
      have hcs := norm_sub_le_sqrt_mul_sqrt_integral hab
        ((hx_ac b (ha_nn.trans hab)).mono ha_nn hab le_rfl)
        (h_en.intervalIntegrable_norm_deriv_sq ha_nn hab)
      have hba : b - a ≤ 1 := by dsimp [a, b]; linarith [hδs_le_half (φ k)]
      have htau1_nn : 0 ≤ τ (φ k) - 1 := by
        have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have h2 : (k : ℝ) ≤ (Nat.cast (φ k) : ℝ) := Nat.cast_le.2 (hφ_mono.id_le k)
        linarith [h1, h2, hτ_ge_k (φ k)]
      have hsub_oi : Ioc a b ⊆ Ioi (τ (φ k) - 1) := fun r hr ↦ by
        dsimp [a] at hr
        have hr1 : τ (φ k) - δs (φ k) < r := hr.1
        rw [mem_Ioi]
        linarith [hr1, hδs_le_half (φ k)]
      have hint_oi : IntegrableOn (fun s ↦ ‖deriv x s‖ ^ 2) (Ioi (τ (φ k) - 1)) volume :=
        hL2.mono_set (Ioi_subset_Ici htau1_nn)
      have hint_le : ∫ s in a..b, ‖deriv x s‖ ^ 2 ≤
          ∫ s in Ioi (τ (φ k) - 1), ‖deriv x s‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le hab]
        exact setIntegral_mono_set hint_oi (Eventually.of_forall fun _ ↦ sq_nonneg _)
          hsub_oi.eventuallySubset
      calc ‖x b - x a‖ ≤ Real.sqrt (b - a) * Real.sqrt (∫ s in a..b, ‖deriv x s‖ ^ 2) := hcs
        _ ≤ 1 * Real.sqrt (∫ s in Ioi (τ (φ k) - 1), ‖deriv x s‖ ^ 2) :=
          mul_le_mul (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hba)
            (Real.sqrt_le_sqrt hint_le) (Real.sqrt_nonneg _) zero_le_one
        _ = Real.sqrt (∫ s in Ioi (τ (φ k) - 1), ‖deriv x s‖ ^ 2) := one_mul _
    have hτ_lim : Tendsto (fun k ↦ x (τ (φ k))) atTop (𝓝 xStar) := by
      simpa [sub_add_cancel] using hdiff_lim.add hz_lim
    obtain ⟨K, hK⟩ := ((tendsto_iff_norm_sub_tendsto_zero.1 hτ_lim).eventually
      (Iio_mem_nhds (half_pos hε))).exists
    exact hK.not_ge (hτ_far (φ K))
  have hcomp_conn := asym_behavior_a hsol hbdd
  have h_eq_sing : omegaLimitSet x = {xStar} := by
    by_contra hne
    have hex_other : ∃ y ∈ omegaLimitSet x, y ≠ xStar := by
      by_contra hall
      push Not at hall
      exact hne (Set.Subset.antisymm hall (singleton_subset_iff.2 hxStar))
    obtain ⟨y, hy_mem, hy_ne⟩ := hex_other
    obtain ⟨z, hz_mem, hz_ball, hz_not⟩ := hcomp_conn.2.2.isPreconnected
      (ball xStar ε) ({xStar} : Set E)ᶜ
      isOpen_ball isClosed_singleton.isOpen_compl
      (fun w _ ↦ by
        by_cases hw : w = xStar
        · exact Or.inl (hw ▸ Metric.mem_ball_self hε)
        · exact Or.inr hw)
      ⟨xStar, hxStar, Metric.mem_ball_self hε⟩
      ⟨y, hy_mem, hy_ne⟩
    have hz_eq : z = xStar := by
      have : z ∈ ball xStar ε ∩ omegaLimitSet x := ⟨hz_ball, hz_mem⟩
      rwa [h_iso, mem_singleton_iff] at this
    exact hz_not hz_eq
  have hinf := ODE.tendsto_infDist_omegaLimitSet_zero_of_isBounded (γ := x) (t₀ := 0) hbdd
  rw [← omegaLimitSet_eq_ode_omegaLimitSet, h_eq_sing] at hinf
  exact tendsto_iff_dist_tendsto_zero.2 (hinf.congr fun t ↦ Metric.infDist_singleton)

/-- **Theorem `asym_behavior`**:
Combined asymptotic characterization for solutions and energetic solutions of the Newton-like
dynamical system. -/
theorem asym_behavior {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {x₀ : E} {Ω : Set E} {x : ℝ → E}
    (hstand : StandingAssumptions φ₁ φ₂ F x₀ Ω)
    (hsol : IsNewtonSolution φ₁ φ₂ F x₀ x) :
    (Bornology.IsBounded (x '' Ici (0 : ℝ)) →
      (omegaLimitSet x).Nonempty ∧ IsCompact (omegaLimitSet x) ∧
        IsConnected (omegaLimitSet x)) ∧
    (IsEnergetic φ₁ φ₂ F x₀ x →
      omegaLimitSet x ⊆ StationaryPoints φ₁ φ₂ ∧
      ∀ xStar ∈ omegaLimitSet x,
        (xStar ∈ Ω ∧ objFun φ₁ φ₂ xStar ≠ ⊥ ∧ objFun φ₁ φ₂ xStar ≠ ⊤ ∧
          xStar ∈ StationaryPoints φ₁ φ₂) ∧
        (∃ s : ℕ → ℝ, (∀ n, 0 ≤ s n) ∧ Tendsto s atTop atTop ∧
          Tendsto (fun n ↦ x (s n)) atTop (𝓝 xStar) ∧
          Tendsto (fun n ↦ deriv x (s n)) atTop (𝓝 0) ∧
          (∀ᶠ n in atTop, objFun φ₁ φ₂ (x (s n)) ≠ ⊤) ∧
          Tendsto (fun n ↦ (objFun φ₁ φ₂ (x (s n))).toReal) atTop
            (𝓝 (objFun φ₁ φ₂ xStar).toReal) ∧
          Tendsto (fun n ↦ Metric.infDist (0 : E)
            {v : E | ∃ v₁ ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ (x (s n)),
              ∃ v₂ ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ (x (s n)), v = v₁ + v₂})
            atTop (𝓝 0)) ∧
        ((∃ ε > (0 : ℝ), ball xStar ε ∩ omegaLimitSet x = {xStar}) →
          Tendsto x atTop (𝓝 xStar))) := by
  refine ⟨fun hbdd ↦ asym_behavior_a hsol hbdd, fun h_en ↦ ?_⟩
  obtain ⟨ρ, hρ⟩ := isEnergetic_iff.1 h_en
  refine ⟨fun xStar hxStar ↦ (asym_behavior_b hstand hρ hxStar).1.2.2.2,
    fun xStar hxStar ↦ asym_behavior_b hstand hρ hxStar⟩

end AsymptoticBehavior

end Papers.arxiv_2412_05952
