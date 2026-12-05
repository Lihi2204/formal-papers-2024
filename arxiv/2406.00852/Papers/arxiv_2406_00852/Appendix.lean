module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Ioan Bot, Dang-Khoa Nguyen, "Tikhonov
   regularization of monotone operator flows not only ensures strong convergence of the
   trajectories but also speeds up the vanishing of the residuals", arXiv:2406.00852,
   https://arxiv.org/abs/2406.00852, DOI: https://doi.org/10.1016/j.jco.2026.102029. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00852.Defs

import PaperLib.Analysis.ODE.SquareRootGronwall
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Tikhonov Regularization of Monotone Operator Flows: Appendix Auxiliary Results and Cocoercive Flow

Complete formalization of Appendix A (`\label{secappendix}`, `main.tex:1913–2266`) of Radu Ioan Boț
and Dang-Khoa Nguyen, *Tikhonov regularization of monotone operator flows not only ensures strong
convergence of the trajectories but also speeds up the vanishing of the residuals*
(`arXiv:2406.00852`, `main.tex`), on arbitrary infinite-dimensional
real Hilbert spaces with zero `[FiniteDimensional]` or `[SeparableSpace]` assumptions.

## Main declarations

- `exists_tendsto_of_ae_deriv_le_integrableOn`: convergence of locally absolutely continuous real
  functions bounded below with $L^1$-majorized derivative.
- `tikhonov_exists_mem_zeroSet_tendsto_toWeakSpace_of_integrableOn`,
  `tikhonov_weak_and_derivWithin_convergence_of_integrableOn`: weak convergence and velocity
  vanishing under integrable Tikhonov regularization.
- `cocoercive_add_mul_integral_norm_sq_le`, `cocoercive_mul_integral_norm_sq_le`,
  `cocoercive_integrableOn_norm_sq`, `cocoercive_mul_setIntegral_norm_sq_le`,
  `cocoercive_tendsto_mul_norm_sq_zero`, `cocoercive_tendsto_norm_comp_zero`,
  `cocoercive_norm_comp_isLittleO_inv_sqrt`, `cocoercive_norm_derivWithin_isLittleO_inv_sqrt`,
  `cocoercive_exists_mem_zeroSet_tendsto_toWeakSpace`, `cocoercive_flow_convergence`,
  `cocoercive_lp_nat_two_witness`: $o(1/\sqrt{t})$ rates, weak convergence, and $\ell^2(\mathbb{N})$
  witness for cocoercive flows.
- `gronwall_integral_le_of_continuousOn`, `gronwall_le_mul_exp_of_monotoneOn`,
  `gronwall_signed_weight_counterexample`, `abs_le_add_integral_of_half_sq_le`: integral Grönwall
  and Ou-Iang–Brézis bounds.
- `xu_tendsto_zero_of_improper_sum`, `xu_tendsto_zero_of_summable`,
  `xu_tendsto_zero_of_summable_posPart`, `xu_tendsto_zero_of_isBoundedUnder_of_summable`: discrete
  Xu recurrences.

## Source correspondence

Anchored to `main.tex` (`\label{secappendix}`, lines `1913–2266`):

- `\label{thm:cocoercive}`, `\label{missingproof}`, `\label{eq:cocoer_100}` (`main.tex:1921–1982`):
  `cocoercive_add_mul_integral_norm_sq_le` through `cocoercive_lp_nat_two_witness`.
- `\label{prop:weak}` (`main.tex:1989–2010`):
  `tikhonov_exists_mem_zeroSet_tendsto_toWeakSpace_of_integrableOn`,
  `tikhonov_weak_and_derivWithin_convergence_of_integrableOn`.
- `\label{lem:lim-R}`, `\label{subseca2}` (`main.tex:2016–2023`):
  `exists_tendsto_of_ae_deriv_le_integrableOn`.
- `\label{lem:Opial:cont}`, `\label{lem:Opial:cont:i}`, `\label{lem:Opial:cont:ii}`
  (`main.tex:2027–2041`): `MonotoneEquation.continuous_opial`,
  `MonotoneEquation.continuous_opial_existsUnique`.
- `\label{lem:eint}` (`main.tex:2043–2049`):
  `MonotoneEquation.tendsto_inv_mul_integral_mul_zero`.
- `\label{lem:limsup}` (`main.tex:2052–2059`):
  `MonotoneEquation.bddAbove_image_Ici_of_deriv_add_mul_le`,
  `MonotoneEquation.limsup_ereal_le_of_deriv_add_mul_le`,
  `MonotoneEquation.limsup_le_of_deriv_add_mul_le`,
  `MonotoneEquation.limsup_le_of_deriv_add_mul_le_of_isBounded`,
  `MonotoneEquation.dissipative_limsup_not_bddBelow_witness`.
- `\label{lem:gronwall}` (`main.tex:2063–2077`): `gronwall_integral_le_of_continuousOn`,
  `gronwall_le_mul_exp_of_monotoneOn`, `gronwall_signed_weight_counterexample`.
- `\label{lem:Ou-Iang}`, `\label{Ou-Iang:inq}` (`main.tex:2081–2093`):
  `abs_le_add_integral_of_half_sq_le`.
- `\label{lem:lims-0}`, `\label{subseca3}`, `\label{limsup-0:inq}` (`main.tex:2099–2113`):
  `xu_tendsto_zero_of_improper_sum`, `xu_tendsto_zero_of_summable`,
  `xu_tendsto_zero_of_summable_posPart`, `xu_tendsto_zero_of_isBoundedUnder_of_summable`.
- `\label{lem:rate:0<q<1}`, `\label{rate:0<q<1:inq}` (`main.tex:2116–2131`),
  `\label{lem:rate:q=1}`, `\label{rate:q=1:inq}` (`main.tex:2156–2186`),
  `\label{lem:Suzuki}` (`main.tex:2258–2265`):
  `MonotoneEquation.polyak_isBigO_inv_of_rpow_lt_one`,
  `MonotoneEquation.polyak_isBigO_inv_of_one_lt`,
  `MonotoneEquation.polyak_isBigO_log_div_add_of_eq_one`,
  `MonotoneEquation.polyak_isBigO_inv_rpow_add_of_lt_one`, and
  `MonotoneEquation.suzuki_tendsto_norm_sub_zero`.

See `README.md#formalization-notes` for notes on
`MonotoneEquation.dissipative_limsup_not_bddBelow_witness` and
`gronwall_signed_weight_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2406_00852

open Bornology Filter Finset Function MeasureTheory MonotoneEquation Set
open scoped Topology InnerProductSpace NNReal

/-! ### Section 1: Convergence of Locally Absolutely Continuous Functions on $[t_0, +\infty)$ -/

/-- If $h : \mathbb{R} \to \mathbb{R}$ is locally absolutely continuous and bounded from below on
$[t_0, +\infty)$, $g$ is integrable on $[t_0, +\infty)$, and $h'(t) \le g(t)$ almost everywhere on
$[t_0, +\infty)$, then $\lim_{t \to +\infty} h(t) \in \mathbb{R}$ exists. -/
theorem exists_tendsto_of_ae_deriv_le_integrableOn {t₀ : ℝ} {h g : ℝ → ℝ}
    (hh_ac : ∀ T ≥ t₀, AbsolutelyContinuousOnInterval h t₀ T)
    (hh_bdd : BddBelow (h '' Set.Ici t₀))
    (hg_int : IntegrableOn g (Set.Ici t₀) MeasureTheory.volume)
    (hderiv : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t₀), deriv h t ≤ g t) :
    ∃ L : ℝ, Tendsto h atTop (𝓝 L) := by
  let g_pos : ℝ → ℝ := fun t ↦ max (g t) 0
  have hg_pos_int : IntegrableOn g_pos (Set.Ici t₀) volume := hg_int.pos_part
  have hg_pos_ioi : IntegrableOn g_pos (Set.Ioi t₀) volume :=
    Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hg_pos_int
  have hg_pos_iv : ∀ s t, t₀ ≤ s → s ≤ t → IntervalIntegrable g_pos volume s t :=
    fun s t hs hst ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr
      (hg_pos_int.mono_set fun _ hu ↦ hs.trans hu.1.le)
  let I : ℝ → ℝ := fun t ↦ ∫ u in t₀..t, g_pos u
  let H : ℝ → ℝ := fun t ↦ h t - I t
  have hH_anti : AntitoneOn H (Set.Ici t₀) := fun s hs t ht hst ↦ by
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hg_pos_iv t₀ s le_rfl hs) (hg_pos_iv s t hs hst)
    have hh_st : AbsolutelyContinuousOnInterval h s t :=
      (hh_ac t ht).mono (by rw [uIcc_of_le hst, uIcc_of_le ht]; exact Set.Icc_subset_Icc_left hs)
    have hae_st : deriv h ≤ᵐ[volume.restrict (Set.Icc s t)] g_pos := by
      rw [Filter.EventuallyLE, ← restrict_Ioo_eq_restrict_Icc]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun _ hu ↦ hs.trans hu.1.le)
        hderiv] with u hu using hu.trans (le_max_left (g u) 0)
    have hint_le : h t - h s ≤ ∫ u in s..t, g_pos u := by
      rw [← MonotoneEquation.AbsolutelyContinuousOnInterval.integral_deriv_eq_sub hh_st]
      exact intervalIntegral.integral_mono_ae_restrict hst
        (MonotoneEquation.AbsolutelyContinuousOnInterval.intervalIntegrable_deriv hh_st)
        (hg_pos_iv s t hs hst) hae_st
    dsimp only [H, I]; linarith
  obtain ⟨B, hB⟩ := hh_bdd
  let M_int : ℝ := ∫ u in Set.Ioi t₀, g_pos u
  have hI_le : ∀ t ≥ t₀, I t ≤ M_int := fun t ht ↦ by
    dsimp only [I, M_int]; rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_mono_set hg_pos_ioi (ae_of_all _ fun u ↦ le_max_right (g u) 0)
      Set.Ioc_subset_Ioi_self.eventuallySubset
  let H_ext : ℝ → ℝ := fun t ↦ H (max t t₀)
  have hH_ext_anti : Antitone H_ext := fun s t hst ↦
    hH_anti (le_max_right s t₀) (le_max_right t t₀) (max_le_max_right t₀ hst)
  have hH_ext_bdd : BddBelow (Set.range H_ext) := ⟨B - M_int, by
    rintro _ ⟨t, rfl⟩; have hm : t₀ ≤ max t t₀ := le_max_right t t₀
    dsimp only [H_ext, H]; linarith [hB ⟨max t t₀, hm, rfl⟩, hI_le (max t t₀) hm]⟩
  have hH_lim : Tendsto H atTop (𝓝 (⨅ t, H_ext t)) :=
    (tendsto_atTop_ciInf hH_ext_anti hH_ext_bdd).congr' <| by
      filter_upwards [eventually_ge_atTop t₀] with t ht using by simp [H_ext, max_eq_left ht]
  exact ⟨(⨅ t, H_ext t) + M_int,
    (hH_lim.add (intervalIntegral_tendsto_integral_Ioi t₀ hg_pos_ioi tendsto_id)).congr
      fun t ↦ sub_add_cancel (h t) (I t)⟩

private lemma ae_restrict_Ici_of_forall_Ioo {t₀ : ℝ} {P : ℝ → Prop}
    (h : ∀ T > t₀, ∀ᵐ t ∂volume.restrict (Set.Ioo t₀ T), P t) :
    ∀ᵐ t ∂volume.restrict (Set.Ici t₀), P t := by
  have hiunion : Set.Ioi t₀ = ⋃ n : ℕ, Set.Ioo t₀ (t₀ + (n : ℝ) + 1) := by
    ext t; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioo]
    refine ⟨fun ht ↦ ?_, fun ⟨_, ht, _⟩ ↦ ht⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (t - t₀); exact ⟨n, ht, by linarith⟩
  rw [← restrict_Ioi_eq_restrict_Ici, hiunion]
  exact (ae_restrict_iUnion_iff _ _).mpr fun n ↦
    h (t₀ + (n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-! ### Section 2: Weak Convergence under Integrable Tikhonov Regularization -/

section HilbertFlows

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma tendsto_norm_sub_of_isTikhonovFlowSol_integrableOn {M : H → H} {ε : ℝ → ℝ}
    {t₀ : ℝ} {x₀ ξ : H} {x : ℝ → H} (hM : IsMonotoneOperator M)
    (hξ : ξ ∈ MonotoneEquation.zeroSet M) (hε_nn : ∀ t ≥ t₀, 0 ≤ ε t)
    (hε_int : IntegrableOn ε (Set.Ici t₀) volume) (hx : IsTikhonovFlowSol M ε t₀ x₀ x) :
    ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - ξ‖) atTop (𝓝 l) := by
  obtain ⟨_, hx_ac, _, hx_ode⟩ := isTikhonovFlowSol_iff.mp hx
  have hMξ : M ξ = 0 := MonotoneEquation.mem_zeroSet_iff.mp hξ
  have hphi_ac : ∀ T ≥ t₀, AbsolutelyContinuousOnInterval (tikhonovPhi x ξ) t₀ T := fun T hT ↦
    (MonotoneEquation.AbsolutelyContinuousOnInterval.norm_sq_div_two
      ((hx_ac T hT).sub
        (LipschitzWith.const ξ).lipschitzOnWith.absolutelyContinuousOnInterval)).congr
      fun s _ ↦ (tikhonovPhi_apply x ξ s).symm
  have hae : ∀ᵐ t ∂volume.restrict (Set.Ici t₀),
      deriv (tikhonovPhi x ξ) t ≤ (ε t / 2) * ‖ξ‖ ^ 2 := by
    refine ae_restrict_Ici_of_forall_Ioo fun T hT ↦ ?_
    have hsub_ac : AbsolutelyContinuousOnInterval (fun s ↦ x s - ξ) t₀ T :=
      (hx_ac T hT.le).sub (LipschitzWith.const ξ).lipschitzOnWith.absolutelyContinuousOnInterval
    have hdp_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo t₀ T),
        deriv (tikhonovPhi x ξ) t = ⟪x t - ξ, deriv x t⟫_ℝ := by
      rw [restrict_Ioo_eq_restrict_Icc]
      filter_upwards [MonotoneEquation.AbsolutelyContinuousOnInterval.ae_deriv_norm_sq_div_two
        hsub_ac] with t ht
      have heq : (fun s ↦ ‖x s - ξ‖ ^ 2 / 2) = tikhonovPhi x ξ :=
        funext fun s ↦ (tikhonovPhi_apply x ξ s).symm
      rwa [heq, deriv_sub_const] at ht
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hdp_ae,
      ae_restrict_of_ae_restrict_of_subset (fun _ ht ↦ ht.1.le) hx_ode] with t ht hdp hode
    have hdx : deriv x t = -(M (x t) + ε t • x t) :=
      eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hode)
    have hmono : 0 ≤ ⟪x t - ξ, M (x t)⟫_ℝ := by
      have hm := isMonotoneOperator_iff.mp hM (x t) ξ; rwa [hMξ, sub_zero, real_inner_comm] at hm
    have hid : 2 * ⟪x t - ξ, x t⟫_ℝ = ‖x t - ξ‖ ^ 2 + ‖x t‖ ^ 2 - ‖ξ‖ ^ 2 := by
      have hns := norm_sub_sq_real (x t) (x t - ξ)
      rw [sub_sub_cancel, real_inner_comm] at hns; linarith
    rw [hdp, hdx, inner_neg_right, inner_add_right, real_inner_smul_right]
    nlinarith [hε_nn t ht.1.le, sq_nonneg ‖x t - ξ‖, sq_nonneg ‖x t‖]
  obtain ⟨L, hL⟩ := exists_tendsto_of_ae_deriv_le_integrableOn hphi_ac
    ⟨0, by rintro _ ⟨t, _, rfl⟩; exact tikhonovPhi_nonneg x ξ t⟩
    ((hε_int.div_const 2).mul_const (‖ξ‖ ^ 2)) hae
  refine ⟨Real.sqrt (2 * L), ((Real.continuous_sqrt.continuousAt.tendsto).comp
    (hL.const_mul 2)).congr fun t ↦ ?_⟩
  simp only [Function.comp_apply, tikhonovPhi_apply]
  rw [mul_div_cancel₀ _ two_ne_zero, Real.sqrt_sq (norm_nonneg _)]

/-- **Weak convergence under integrable Tikhonov regularization**: if $M : H \to H$ is monotone and
continuous with nonempty zero set, $\varepsilon \ge 0$ is integrable on $[t_0, +\infty)$, $x$
solves $\dot{x}(t) + M(x(t)) + \varepsilon(t) x(t) = 0$ on $[t_0, +\infty)$, and
$\|M(x(t))\| \to 0$ as $t \to +\infty$, then $x(t)$ converges weakly to a zero of $M$. -/
theorem tikhonov_exists_mem_zeroSet_tendsto_toWeakSpace_of_integrableOn {M : H → H}
    (hM : IsMonotoneOperator M) (hcont : Continuous M) (hne : (MonotoneEquation.zeroSet M).Nonempty)
    {ε : ℝ → ℝ} {t₀ : ℝ} {x₀ : H} {x : ℝ → H} (hε_nn : ∀ t ≥ t₀, 0 ≤ ε t)
    (hε_int : IntegrableOn ε (Set.Ici t₀) MeasureTheory.volume)
    (hx : IsTikhonovFlowSol M ε t₀ x₀ x) (hM_zero : Tendsto (fun t ↦ ‖M (x t)‖) atTop (𝓝 0)) :
    ∃ x_star ∈ MonotoneEquation.zeroSet M,
      Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H x_star)) :=
  MonotoneEquation.continuous_opial hne
    (fun _ hξ ↦ tendsto_norm_sub_of_isTikhonovFlowSol_integrableOn hM hξ hε_nn hε_int hx)
    fun _ hu _ hw ↦ mem_zeroSet_of_tendsto_toWeakSpace_of_tendsto_norm_zero hM hcont hw
      (hM_zero.comp hu)

/-- Under the hypotheses of `tikhonov_exists_mem_zeroSet_tendsto_toWeakSpace_of_integrableOn`
together with continuity of $\varepsilon$ on $[t_0, +\infty)$ and $\varepsilon(t) \to 0$ as
$t \to +\infty$, the right velocity norm $\|\mathrm{derivWithin}\,x\,[t_0, +\infty)(t)\|$ vanishes
and $x(t)$ converges weakly to a zero of $M$. -/
theorem tikhonov_weak_and_derivWithin_convergence_of_integrableOn {M : H → H}
    (hM : IsMonotoneOperator M) (hcont : Continuous M) (hne : (MonotoneEquation.zeroSet M).Nonempty)
    {ε : ℝ → ℝ} {t₀ : ℝ} {x₀ : H} {x : ℝ → H} (hε_cont : ContinuousOn ε (Set.Ici t₀))
    (hε_nn : ∀ t ≥ t₀, 0 ≤ ε t) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hε_int : IntegrableOn ε (Set.Ici t₀) MeasureTheory.volume)
    (hx : IsTikhonovFlowSol M ε t₀ x₀ x) (hM_zero : Tendsto (fun t ↦ ‖M (x t)‖) atTop (𝓝 0)) :
    Tendsto (fun t ↦ ‖derivWithin x (Set.Ici t₀) t‖) atTop (𝓝 0) ∧
      ∃ x_star ∈ MonotoneEquation.zeroSet M,
        Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H x_star)) := by
  refine ⟨?_, tikhonov_exists_mem_zeroSet_tendsto_toWeakSpace_of_integrableOn hM hcont hne
    hε_nn hε_int hx hM_zero⟩
  obtain ⟨ξ₀, hξ₀⟩ := hne
  obtain ⟨l₀, hl₀⟩ := tendsto_norm_sub_of_isTikhonovFlowSol_integrableOn hM hξ₀ hε_nn hε_int hx
  obtain ⟨T₁, hbdd⟩ := MonotoneEquation.isBounded_image_Ici_of_tendsto_norm_sub
    (Set.singleton_nonempty ξ₀) fun ξ hξ ↦ ⟨l₀, Set.mem_singleton_iff.mp hξ ▸ hl₀⟩
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hεx_zero : Tendsto (fun t ↦ ‖ε t • x t‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using (hε_zero.norm).mul_const (max R 0))
    filter_upwards [eventually_ge_atTop (max t₀ T₁)] with t ht
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left
      ((hR (x t) ⟨t, (le_max_right t₀ T₁).trans ht, rfl⟩).trans (le_max_left R 0)) (norm_nonneg _)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using hM_zero.add hεx_zero)
  filter_upwards [eventually_ge_atTop t₀] with t ht
  rw [hx.derivWithin_Ici hε_cont ht, norm_neg]; exact norm_add_le (M (x t)) (ε t • x t)

/-! ### Section 3: Unregularized Cocoercive Monotone Operator Flow -/

/-- Explicit energy inequality $\frac{1}{2}\|x(T) - \xi\|^2 + \rho \int_{t_0}^T \|M(x(s))\|^2\,ds
\le \frac{1}{2}\|x_0 - \xi\|^2$ for a $\rho$-cocoercive flow $\dot{x}(t) + M(x(t)) = 0$. -/
theorem cocoercive_add_mul_integral_norm_sq_le {M : H → H} {ρ t₀ : ℝ} {x₀ : H} {x : ℝ → H}
    (hM : IsCocoercive ρ M) (hx : IsMonotoneFlowSol M t₀ x₀ x)
    {ξ : H} (hξ : ξ ∈ MonotoneEquation.zeroSet M) {T : ℝ} (hT : t₀ ≤ T) :
    ‖x T - ξ‖ ^ 2 / 2 + ρ * ∫ s in t₀..T, ‖M (x s)‖ ^ 2 ≤ ‖x₀ - ξ‖ ^ 2 / 2 := by
  obtain ⟨hx₀, hx_ac, _, hx_ode⟩ := isMonotoneFlowSol_iff.mp hx
  have hMξ : M ξ = 0 := MonotoneEquation.mem_zeroSet_iff.mp hξ
  have hsub_ac : AbsolutelyContinuousOnInterval (fun s ↦ x s - ξ) t₀ T :=
    (hx_ac T hT).sub (LipschitzWith.const ξ).lipschitzOnWith.absolutelyContinuousOnInterval
  have hphi_ac : AbsolutelyContinuousOnInterval (fun s ↦ ‖x s - ξ‖ ^ 2 / 2) t₀ T :=
    MonotoneEquation.AbsolutelyContinuousOnInterval.norm_sq_div_two hsub_ac
  have hMx_sq_int : IntervalIntegrable (fun s ↦ ‖M (x s)‖ ^ 2) volume t₀ T :=
    ((hx.continuousOn_comp.norm.pow 2).mono
      (by rw [uIcc_of_le hT]; exact Set.Icc_subset_Ici_self)).intervalIntegrable
  have hae : (deriv fun s ↦ ‖x s - ξ‖ ^ 2 / 2) ≤ᵐ[volume.restrict (Set.Icc t₀ T)]
      fun s ↦ -(ρ * ‖M (x s)‖ ^ 2) := by
    rw [Filter.EventuallyLE, ← restrict_Ioo_eq_restrict_Icc]
    have hd_phi := MonotoneEquation.AbsolutelyContinuousOnInterval.ae_deriv_norm_sq_div_two hsub_ac
    rw [← restrict_Ioo_eq_restrict_Icc] at hd_phi
    filter_upwards [hd_phi, ae_restrict_of_ae_restrict_of_subset (s := Set.Ioo t₀ T)
      (fun _ hs ↦ hs.1.le) hx_ode] with s hds hodes
    rw [deriv_sub_const] at hds
    have hcoco := isCocoercive_iff.mp hM (x s) ξ; rw [hMξ, sub_zero] at hcoco
    rw [hds, eq_neg_of_add_eq_zero_left hodes, inner_neg_right, real_inner_comm]; linarith
  have hint_le := intervalIntegral.integral_mono_ae_restrict hT
    (MonotoneEquation.AbsolutelyContinuousOnInterval.intervalIntegrable_deriv hphi_ac)
    (hMx_sq_int.const_mul (-ρ)) (hae.trans_eq (Eventually.of_forall fun _ ↦ by ring))
  rw [MonotoneEquation.AbsolutelyContinuousOnInterval.integral_deriv_eq_sub hphi_ac,
    intervalIntegral.integral_const_mul, hx₀] at hint_le
  linarith

/-- Finite-horizon dissipation bound $\rho \int_{t_0}^T \|M(x(s))\|^2\,ds \le
\frac{1}{2}\|x_0 - \xi\|^2$ for a $\rho$-cocoercive monotone operator flow. -/
theorem cocoercive_mul_integral_norm_sq_le {M : H → H} {ρ t₀ : ℝ} {x₀ : H} {x : ℝ → H}
    (hM : IsCocoercive ρ M) (hx : IsMonotoneFlowSol M t₀ x₀ x)
    {ξ : H} (hξ : ξ ∈ MonotoneEquation.zeroSet M) {T : ℝ} (hT : t₀ ≤ T) :
    ρ * ∫ s in t₀..T, ‖M (x s)‖ ^ 2 ≤ ‖x₀ - ξ‖ ^ 2 / 2 := by
  linarith [cocoercive_add_mul_integral_norm_sq_le hM hx hξ hT,
    show 0 ≤ ‖x T - ξ‖ ^ 2 / 2 by positivity]

/-- Square-integrability $\int_{t_0}^{+\infty} \|M(x(s))\|^2\,ds < +\infty$ along a
$\rho$-cocoercive flow ($\rho > 0$) with nonempty zero set. -/
theorem cocoercive_integrableOn_norm_sq {M : H → H} {ρ t₀ : ℝ} {x₀ : H} {x : ℝ → H}
    (hρ : 0 < ρ) (hM : IsCocoercive ρ M) (hne : (MonotoneEquation.zeroSet M).Nonempty)
    (hx : IsMonotoneFlowSol M t₀ x₀ x) :
    IntegrableOn (fun s ↦ ‖M (x s)‖ ^ 2) (Set.Ici t₀) MeasureTheory.volume := by
  obtain ⟨ξ, hξ⟩ := hne
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  have hloc : ∀ t : ℝ, IntegrableOn (fun s ↦ ‖M (x s)‖ ^ 2) (Set.Ioc t₀ t) volume := fun t ↦
    (le_or_gt t₀ t).elim
      (fun ht ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
        (((hx.continuousOn_comp.norm.pow 2).mono
          (by rw [uIcc_of_le ht]; exact Set.Icc_subset_Ici_self)).intervalIntegrable))
      fun ht ↦ Set.Ioc_eq_empty (not_lt.mpr ht.le) ▸ integrableOn_empty
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (‖x₀ - ξ‖ ^ 2 / (2 * ρ)) t₀ hloc
    tendsto_id ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  rw [intervalIntegral.integral_congr fun s _ ↦ Real.norm_of_nonneg (sq_nonneg _),
    le_div_iff₀ (by positivity : 0 < 2 * ρ)]
  linarith [cocoercive_mul_integral_norm_sq_le hM hx hξ ht]

/-- Infinite-horizon dissipation bound $\rho \int_{t_0}^{+\infty} \|M(x(s))\|^2\,ds \le
\frac{1}{2}\|x_0 - \xi\|^2$ for a $\rho$-cocoercive flow with $\rho > 0$. -/
theorem cocoercive_mul_setIntegral_norm_sq_le {M : H → H} {ρ t₀ : ℝ} {x₀ : H} {x : ℝ → H}
    (hρ : 0 < ρ) (hM : IsCocoercive ρ M) (hx : IsMonotoneFlowSol M t₀ x₀ x)
    {ξ : H} (hξ : ξ ∈ MonotoneEquation.zeroSet M) :
    ρ * (∫ s in Set.Ici t₀, ‖M (x s)‖ ^ 2) ≤ ‖x₀ - ξ‖ ^ 2 / 2 := by
  have hioi : IntegrableOn (fun s ↦ ‖M (x s)‖ ^ 2) (Set.Ioi t₀) volume :=
    Iff.mp integrableOn_Ici_iff_integrableOn_Ioi
      (cocoercive_integrableOn_norm_sq hρ hM ⟨ξ, hξ⟩ hx)
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  refine le_of_tendsto ((intervalIntegral_tendsto_integral_Ioi t₀ hioi tendsto_id).const_mul ρ) ?_
  filter_upwards [eventually_ge_atTop t₀] with T hT
  exact cocoercive_mul_integral_norm_sq_le hM hx hξ hT

/-- Asymptotic limit $\lim_{t \to +\infty} t \|M(x(t))\|^2 = 0$ along a $\rho$-cocoercive flow
($\rho > 0$) with nonempty zero set. -/
theorem cocoercive_tendsto_mul_norm_sq_zero {M : H → H} {ρ t₀ : ℝ} {x₀ : H} {x : ℝ → H}
    (hρ : 0 < ρ) (hM : IsCocoercive ρ M) (hne : (MonotoneEquation.zeroSet M).Nonempty)
    (hx : IsMonotoneFlowSol M t₀ x₀ x) :
    Tendsto (fun t ↦ t * ‖M (x t)‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨_, hx_ac, hMx_ac, hx_ode⟩ := isMonotoneFlowSol_iff.mp hx
  have hM_mono : IsMonotoneOperator M := hM.isMonotoneOperator hρ.le
  set t₁ : ℝ := max t₀ 0
  have ht₀_t₁ : t₀ ≤ t₁ := le_max_left t₀ 0
  have ht₁_nn : 0 ≤ t₁ := le_max_right t₀ 0
  let w : ℝ → ℝ := fun t ↦ t * (‖M (x t)‖ ^ 2 / 2)
  have hw_ac : ∀ T ≥ t₁, AbsolutelyContinuousOnInterval w t₁ T := fun T hT ↦ by
    have hT₀ : t₀ ≤ T := ht₀_t₁.trans hT
    have hsub : uIcc t₁ T ⊆ uIcc t₀ T := by
      rw [uIcc_of_le hT, uIcc_of_le hT₀]; exact Set.Icc_subset_Icc_left ht₀_t₁
    exact LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval.mul
      (MonotoneEquation.AbsolutelyContinuousOnInterval.norm_sq_div_two ((hMx_ac T hT₀).mono hsub))
  have hw_bdd : BddBelow (w '' Set.Ici t₁) := ⟨0, by
    rintro _ ⟨t, ht, rfl⟩; have ht0 : 0 ≤ t := ht₁_nn.trans ht; dsimp only [w]; positivity⟩
  have hsq_int : IntegrableOn (fun t ↦ ‖M (x t)‖ ^ 2) (Set.Ici t₀) volume :=
    cocoercive_integrableOn_norm_sq hρ hM hne hx
  have hw_deriv : ∀ᵐ t ∂volume.restrict (Set.Ici t₁), deriv w t ≤ ‖M (x t)‖ ^ 2 / 2 := by
    refine ae_restrict_Ici_of_forall_Ioo fun T hT ↦ ?_
    have hT₀ : t₀ ≤ T := ht₀_t₁.trans hT.le
    have hsub_u : uIcc t₁ T ⊆ uIcc t₀ T := by
      rw [uIcc_of_le hT.le, uIcc_of_le hT₀]; exact Set.Icc_subset_Icc_left ht₀_t₁
    have hx_t₁ : AbsolutelyContinuousOnInterval x t₁ T := (hx_ac T hT₀).mono hsub_u
    have hMx_t₁ : AbsolutelyContinuousOnInterval (M ∘ x) t₁ T := (hMx_ac T hT₀).mono hsub_u
    have hhd_sq : ∀ᵐ t ∂volume.restrict (Set.Ioo t₁ T),
        HasDerivAt (fun s ↦ ‖M (x s)‖ ^ 2 / 2) ⟪M (x t), deriv (M ∘ x) t⟫_ℝ t := by
      rw [restrict_Ioo_eq_restrict_Icc]
      filter_upwards [MonotoneEquation.AbsolutelyContinuousOnInterval.ae_hasDerivAt_half_norm_sq
        hMx_t₁] with t ht
      refine ht.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ ?_)
      simp only [Function.comp_apply]; ring
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      MonotoneEquation.AbsolutelyContinuousOnInterval.ae_differentiableAt_Ioo hx_t₁,
      MonotoneEquation.AbsolutelyContinuousOnInterval.ae_differentiableAt_Ioo hMx_t₁,
      hhd_sq, ae_restrict_of_ae_restrict_of_subset (fun _ ht ↦ ht₀_t₁.trans ht.1.le) hx_ode]
      with t ht hxd hMxd hhds hode
    have hdw : HasDerivAt w
        (1 * (‖M (x t)‖ ^ 2 / 2) + t * ⟪M (x t), deriv (M ∘ x) t⟫_ℝ) t :=
      (hasDerivAt_id' t).mul hhds
    rw [hdw.deriv, one_mul, eq_neg_of_add_eq_zero_right hode, inner_neg_left]
    have hinn := MonotoneEquation.inner_deriv_nonneg_of_isMonotoneOperator hM_mono hxd hMxd
    nlinarith [ht₁_nn.trans ht.1.le]
  obtain ⟨L, hL⟩ := exists_tendsto_of_ae_deriv_le_integrableOn hw_ac hw_bdd
    ((hsq_int.mono_set (Set.Ici_subset_Ici.mpr ht₀_t₁)).div_const 2) hw_deriv
  have hlim : Tendsto (fun t ↦ t * ‖M (x t)‖ ^ 2) atTop (𝓝 (2 * L)) :=
    (hL.const_mul 2).congr fun t ↦ by dsimp only [w]; ring
  have h2L_nn : 0 ≤ 2 * L := ge_of_tendsto hlim <| by
    filter_upwards [eventually_ge_atTop t₁] with t ht
    have ht0 : 0 ≤ t := ht₁_nn.trans ht; positivity
  suffices hzero : 2 * L = 0 by rwa [hzero] at hlim
  by_contra hne_zero
  have hpos : 0 < 2 * L := lt_of_le_of_ne h2L_nn (Ne.symm hne_zero)
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (hlim.eventually (Ioi_mem_nhds (by linarith : L < 2 * L)))
  set T₃ : ℝ := max (max t₀ 1) T₂
  have hT₃_t₀ : t₀ ≤ T₃ := (le_max_left t₀ 1).trans (le_max_left _ _)
  have hT₃_one : 1 ≤ T₃ := (le_max_right t₀ 1).trans (le_max_left _ _)
  have hinv_int : IntegrableOn (fun t : ℝ ↦ L * t⁻¹) (Set.Ici T₃) volume := by
    refine (hsq_int.mono_set (Set.Ici_subset_Ici.mpr hT₃_t₀)).mono'
      (measurable_inv.const_mul L).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ici]
    refine Eventually.of_forall fun t (ht : T₃ ≤ t) ↦ ?_
    have ht_pos : 0 < t := zero_lt_one.trans_le (hT₃_one.trans ht)
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (inv_nonneg.mpr ht_pos.le)), ← div_eq_mul_inv]
    exact (div_le_iff₀' ht_pos).mpr (hT₂ t ((le_max_right _ _).trans ht)).le
  exact not_integrableOn_Ici_inv (IntegrableOn.congr_fun (hinv_int.const_mul L⁻¹)
    (fun t _ ↦ inv_mul_cancel_left₀ (by linarith) t⁻¹) measurableSet_Ici)

/-- Residual vanishing $\lim_{t \to +\infty} \|M(x(t))\| = 0$ along a $\rho$-cocoercive flow with
$\rho > 0$ and nonempty zero set. -/
theorem cocoercive_tendsto_norm_comp_zero {M : H → H} {ρ t₀ : ℝ} {x₀ : H} {x : ℝ → H}
    (hρ : 0 < ρ) (hM : IsCocoercive ρ M) (hne : (MonotoneEquation.zeroSet M).Nonempty)
    (hx : IsMonotoneFlowSol M t₀ x₀ x) : Tendsto (fun t ↦ ‖M (x t)‖) atTop (𝓝 0) := by
  have hsq_zero : Tendsto (fun t ↦ ‖M (x t)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
      (cocoercive_tendsto_mul_norm_sq_zero hρ hM hne hx)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht; nlinarith [sq_nonneg ‖M (x t)‖]
  have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto).comp hsq_zero
  rw [Function.comp_def, Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)

/-- Operator residual rate $\|M(x(t))\| = o(1 / \sqrt{t})$ as $t \to +\infty$ for a
$\rho$-cocoercive monotone operator flow with $\rho > 0$ and nonempty zero set. -/
theorem cocoercive_norm_comp_isLittleO_inv_sqrt {M : H → H} {ρ t₀ : ℝ} {x₀ : H} {x : ℝ → H}
    (hρ : 0 < ρ) (hM : IsCocoercive ρ M) (hne : (MonotoneEquation.zeroSet M).Nonempty)
    (hx : IsMonotoneFlowSol M t₀ x₀ x) :
    (fun t ↦ ‖M (x t)‖) =o[atTop] (fun t ↦ 1 / Real.sqrt t) := by
  have hsqrt_lim : Tendsto (fun t ↦ Real.sqrt (t * ‖M (x t)‖ ^ 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto).comp
        (cocoercive_tendsto_mul_norm_sq_zero hρ hM hne hx)
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [eventually_ge_atTop (1 : ℝ), hsqrt_lim.eventually (Iio_mem_nhds hc)] with t ht hlt
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  rw [Real.sqrt_mul ht_pos.le, Real.sqrt_sq (norm_nonneg _)] at hlt
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity), mul_one_div]
  exact (le_div_iff₀' (Real.sqrt_pos.mpr ht_pos)).mpr hlt.le

/-- Right-velocity rate $\|\mathrm{derivWithin}\,x\,[t_0, +\infty)(t)\| = o(1 / \sqrt{t})$ as
$t \to +\infty$ for a $\rho$-cocoercive monotone operator flow with $\rho > 0$ and nonempty zero
set. -/
theorem cocoercive_norm_derivWithin_isLittleO_inv_sqrt {M : H → H} {ρ t₀ : ℝ} {x₀ : H}
    {x : ℝ → H} (hρ : 0 < ρ) (hM : IsCocoercive ρ M)
    (hne : (MonotoneEquation.zeroSet M).Nonempty) (hx : IsMonotoneFlowSol M t₀ x₀ x) :
    (fun t ↦ ‖derivWithin x (Set.Ici t₀) t‖) =o[atTop] (fun t ↦ 1 / Real.sqrt t) := by
  refine (cocoercive_norm_comp_isLittleO_inv_sqrt hρ hM hne hx).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop t₀] with t ht; rw [hx.derivWithin_Ici ht, norm_neg]

/-- Weak convergence of $x(t)$ to an element of $\mathrm{zer}\,M$ as $t \to +\infty$ for a
$\rho$-cocoercive monotone operator flow with $\rho > 0$ and nonempty zero set. -/
theorem cocoercive_exists_mem_zeroSet_tendsto_toWeakSpace {M : H → H} {ρ t₀ : ℝ} {x₀ : H}
    {x : ℝ → H} (hρ : 0 < ρ) (hM : IsCocoercive ρ M)
    (hne : (MonotoneEquation.zeroSet M).Nonempty) (hx : IsMonotoneFlowSol M t₀ x₀ x) :
    ∃ x_star ∈ MonotoneEquation.zeroSet M,
      Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H x_star)) :=
  tikhonov_exists_mem_zeroSet_tendsto_toWeakSpace_of_integrableOn
    (hM.isMonotoneOperator hρ.le) (hM.lipschitzWith hρ).continuous hne (fun _ _ ↦ le_rfl)
    integrableOn_zero (isMonotoneFlowSol_iff_isTikhonovFlowSol_zero.mp hx)
    (cocoercive_tendsto_norm_comp_zero hρ hM hne hx)

/-- **Asymptotic convergence and residual rate for cocoercive monotone operator flows**: if
$M : H \to H$ is $\rho$-cocoercive ($\rho > 0$) with $\mathrm{zer}\,M \ne \emptyset$ and $x$ solves
$\dot{x}(t) + M(x(t)) = 0$ on $[t_0, +\infty)$ with $x(t_0) = x_0$, then
$\|M(x(t))\| = o(1 / \sqrt{t})$ and $x(t)$ converges weakly to an element of $\mathrm{zer}\,M$. -/
theorem cocoercive_flow_convergence {M : H → H} {ρ t₀ : ℝ} {x₀ : H} {x : ℝ → H}
    (hρ : 0 < ρ) (hM : IsCocoercive ρ M) (hne : (MonotoneEquation.zeroSet M).Nonempty)
    (hx : IsMonotoneFlowSol M t₀ x₀ x) :
    ((fun t ↦ ‖M (x t)‖) =o[atTop] (fun t ↦ 1 / Real.sqrt t)) ∧
      ∃ x_star ∈ MonotoneEquation.zeroSet M,
        Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H x_star)) :=
  ⟨cocoercive_norm_comp_isLittleO_inv_sqrt hρ hM hne hx,
    cocoercive_exists_mem_zeroSet_tendsto_toWeakSpace hρ hM hne hx⟩

/-- Infinite-dimensional witness on $\ell^2(\mathbb{N})$ under standard Lean axioms certifying joint
satisfiability of all hypotheses of `cocoercive_flow_convergence` by a nontrivial trajectory. -/
theorem cocoercive_lp_nat_two_witness :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ∃ (M : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2)
        (x₀ : lp (fun _ : ℕ ↦ ℝ) 2) (x : ℝ → lp (fun _ : ℕ ↦ ℝ) 2),
        x₀ ≠ 0 ∧ IsCocoercive 1 M ∧ (MonotoneEquation.zeroSet M).Nonempty ∧
          IsMonotoneFlowSol M 0 x₀ x ∧
          ((fun t ↦ ‖M (x t)‖) =o[atTop] (fun t ↦ 1 / Real.sqrt t)) ∧
          ∃ x_star ∈ MonotoneEquation.zeroSet M,
            Tendsto (fun t ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (x t)) atTop
              (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) x_star)) := by
  refine ⟨MonotoneEquation.not_finiteDimensional_lp_nat_two, ?_⟩
  obtain ⟨_, u, _, _, _, _, hu_pos⟩ := MonotoneEquation.komura_lp_nat_two_witness
  let E := lp (fun _ : ℕ ↦ ℝ) 2
  let x₀ : E := u 1
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
    have hcoord : (x₀ : ℕ → ℝ) 0 = 0 := by simp [h0]
    linarith [hu_pos 0]
  have hid_coco : IsCocoercive 1 (id : E → E) :=
    isCocoercive_iff.mpr fun z w ↦ by rw [id_eq, id_eq, real_inner_self_eq_norm_sq, one_mul]
  have hzero_ne : (MonotoneEquation.zeroSet (id : E → E)).Nonempty :=
    ⟨0, MonotoneEquation.mem_zeroSet_iff.mpr rfl⟩
  obtain ⟨x, hx, -⟩ :=
    existsUnique_isMonotoneFlowSol_of_lipschitzWith (t₀ := 0) LipschitzWith.id x₀
  obtain ⟨ho, hw⟩ := cocoercive_flow_convergence zero_lt_one hid_coco hzero_ne hx
  exact ⟨id, x₀, x, hx₀_ne, hid_coco, hzero_ne, hx, ho, hw⟩

end HilbertFlows

/-! ### Section 4: Continuous-Time Integral Grönwall and Ou-Iang–Brézis Inequalities -/

private lemma integrableOn_mul_of_integrableOn_of_continuousOn {k φ : ℝ → ℝ} {a b : ℝ}
    (hk : IntegrableOn k (Set.Icc a b) volume) (hφ : ContinuousOn φ (Set.Icc a b)) :
    IntegrableOn (fun u ↦ k u * φ u) (Set.Icc a b) volume := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  refine (hk.norm.mul_const (max M 0)).mono'
    (hk.aestronglyMeasurable.mul (hφ.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM u hu).trans (le_max_left M 0)) (norm_nonneg _)

private lemma hasDerivAt_intervalIntegral_Ici {f : ℝ → ℝ} {t₀ u : ℝ}
    (hf : ContinuousOn f (Set.Ici t₀)) (hu : t₀ < u) :
    HasDerivAt (fun s ↦ ∫ r in t₀..s, f r) (f u) u :=
  intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (by rw [uIcc_of_le hu.le]; exact Set.Icc_subset_Ici_self)).intervalIntegrable)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hf.mono Ioi_subset_Ici_self) u hu)
    ((hf u hu.le).continuousAt (Ici_mem_nhds hu))

private lemma continuousOn_intervalIntegral_Ici {f : ℝ → ℝ} {t₀ : ℝ}
    (hf : ContinuousOn f (Set.Ici t₀)) :
    ContinuousOn (fun s ↦ ∫ r in t₀..s, f r) (Set.Ici t₀) := by
  intro s hs
  rcases hs.eq_or_lt with rfl | hs_lt
  · exact (intervalIntegral.integral_hasDerivWithinAt_right IntervalIntegrable.refl
      ((hf.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi t₀)
      ((hf t₀ le_rfl).mono Ioi_subset_Ici_self)).continuousWithinAt
  · exact (hasDerivAt_intervalIntegral_Ici hf hs_lt).continuousAt.continuousWithinAt

private lemma integral_sub_eq_intervalIntegral {g : ℝ → ℝ} {t₀ u t : ℝ}
    (hg : ContinuousOn g (Set.Ici t₀)) (hu : t₀ ≤ u) (hut : u ≤ t) :
    (∫ r in t₀..t, g r) - (∫ r in t₀..u, g r) = ∫ r in u..t, g r := by
  have hg_0u : IntervalIntegrable g volume t₀ u :=
    (hg.mono (by rw [uIcc_of_le hu]; exact Set.Icc_subset_Ici_self)).intervalIntegrable
  have hg_ut : IntervalIntegrable g volume u t :=
    (hg.mono (by rw [uIcc_of_le hut]; exact fun _ hr ↦ hu.trans hr.1)).intervalIntegrable
  linarith [intervalIntegral.integral_add_adjacent_intervals hg_0u hg_ut]

private lemma continuousOn_mul_exp_integral {g : ℝ → ℝ} {t₀ t : ℝ}
    (hg : ContinuousOn g (Set.Ici t₀)) :
    ContinuousOn (fun u ↦ g u * Real.exp (∫ r in u..t, g r)) (Set.Icc t₀ t) :=
  ((hg.mul (Real.continuous_exp.comp_continuousOn ((continuousOn_const (c := ∫ r in t₀..t, g r)).sub
    (continuousOn_intervalIntegral_Ici hg)))).mono Set.Icc_subset_Ici_self).congr fun u hu ↦ by
      simp only [Pi.mul_apply, Function.comp_apply, Pi.sub_apply]
      rw [integral_sub_eq_intervalIntegral hg hu.1 hu.2]

private lemma integral_mul_exp_integral_eq {g : ℝ → ℝ} {t₀ t : ℝ}
    (hg_cont : ContinuousOn g (Set.Ici t₀)) (ht : t₀ ≤ t) :
    ∫ u in t₀..t, g u * Real.exp (∫ r in u..t, g r) = Real.exp (∫ r in t₀..t, g r) - 1 := by
  rcases ht.eq_or_lt with rfl | _
  · simp
  let G : ℝ → ℝ := fun u ↦ ∫ r in t₀..u, g r
  let φ : ℝ → ℝ := fun u ↦ -Real.exp (G t - G u)
  have hφ_cont : ContinuousOn φ (uIcc t₀ t) := (uIcc_of_le ht).symm ▸
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.sub
      (continuousOn_intervalIntegral_Ici hg_cont))).neg.mono Set.Icc_subset_Ici_self
  have hker_int : IntervalIntegrable (fun u ↦ g u * Real.exp (G t - G u)) volume t₀ t :=
    ((uIcc_of_le ht).symm ▸ (continuousOn_mul_exp_integral hg_cont).congr fun u hu ↦ by
      rw [← integral_sub_eq_intervalIntegral hg_cont hu.1 hu.2]).intervalIntegrable
  have hcongr : ∫ u in t₀..t, g u * Real.exp (∫ r in u..t, g r) =
      ∫ u in t₀..t, g u * Real.exp (G t - G u) :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le ht] at hu; rw [← integral_sub_eq_intervalIntegral hg_cont hu.1 hu.2]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right hφ_cont
    (fun u hu ↦ by
      rw [min_eq_left ht, max_eq_right ht] at hu
      have hdφ : HasDerivAt φ (g u * Real.exp (G t - G u)) u := by
        convert (((hasDerivAt_const u (G t)).sub
          (hasDerivAt_intervalIntegral_Ici hg_cont hu.1)).exp).neg using 1
        dsimp only [G, Pi.sub_apply]; ring
      exact hdφ.hasDerivWithinAt) hker_int
  have hφt : φ t = -1 := by simp [φ]
  have hφ0 : φ t₀ = -Real.exp (G t) := by simp [φ, G]
  rw [hcongr, hftc, hφt, hφ0]; ring

/-- **Integral Grönwall inequality for continuous functions**: if $h, g$ are continuous on
$[t_0, +\infty)$, $k$ is integrable on $[t_0, T]$ for every $T \ge t_0$, $g(t) \ge 0$ on
$[t_0, +\infty)$, and $h(t) \le k(t) + \int_{t_0}^t g(u) h(u)\,du$ for all $t \ge t_0$, then
$h(t) \le k(t) + \int_{t_0}^t k(u) g(u) \exp(\int_u^t g(r)\,dr)\,du$ for all $t \ge t_0$. -/
theorem gronwall_integral_le_of_continuousOn {t₀ : ℝ} {h g k : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Set.Ici t₀)) (hg_cont : ContinuousOn g (Set.Ici t₀))
    (hk_int : ∀ T ≥ t₀, IntegrableOn k (Set.Icc t₀ T) MeasureTheory.volume)
    (hg_nn : ∀ t ≥ t₀, 0 ≤ g t)
    (hineq : ∀ t ≥ t₀, h t ≤ k t + ∫ u in t₀..t, g u * h u) :
    ∀ t ≥ t₀, h t ≤ k t + ∫ u in t₀..t, k u * g u * Real.exp (∫ r in u..t, g r) := by
  intro t ht
  rcases ht.eq_or_lt with rfl | _
  · simpa using hineq t₀ le_rfl
  let G : ℝ → ℝ := fun u ↦ ∫ r in t₀..u, g r
  let R : ℝ → ℝ := fun u ↦ ∫ v in t₀..u, g v * h v
  let F : ℝ → ℝ := fun u ↦ R u * Real.exp (-G u)
  let F' : ℝ → ℝ := fun u ↦ (g u * h u - R u * g u) * Real.exp (-G u)
  have hgh_cont : ContinuousOn (fun v ↦ g v * h v) (Set.Ici t₀) := hg_cont.mul hh_cont
  have hG_cont : ContinuousOn G (Set.Ici t₀) := continuousOn_intervalIntegral_Ici hg_cont
  have hR_cont : ContinuousOn R (Set.Ici t₀) := continuousOn_intervalIntegral_Ici hgh_cont
  have hF_cont : ContinuousOn F (uIcc t₀ t) := (uIcc_of_le ht).symm ▸
    (hR_cont.mul (Real.continuous_exp.comp_continuousOn hG_cont.neg)).mono Set.Icc_subset_Ici_self
  have hF'_cont : ContinuousOn F' (uIcc t₀ t) := (uIcc_of_le ht).symm ▸
    ((hgh_cont.sub (hR_cont.mul hg_cont)).mul
      (Real.continuous_exp.comp_continuousOn hG_cont.neg)).mono Set.Icc_subset_Ici_self
  have hF_ftc : ∫ u in t₀..t, F' u = R t * Real.exp (-G t) := by
    have hsub := intervalIntegral.integral_eq_sub_of_hasDeriv_right hF_cont
      (fun u hu ↦ by
        rw [min_eq_left ht, max_eq_right ht] at hu
        exact (((hasDerivAt_intervalIntegral_Ici hgh_cont hu.1).mul
          (hasDerivAt_intervalIntegral_Ici hg_cont hu.1).neg.exp).congr_deriv
          (by dsimp only [F', R, G, Pi.neg_apply]; ring)).hasDerivWithinAt)
      hF'_cont.intervalIntegrable
    have hFt₀ : F t₀ = 0 := by simp [F, R]
    rw [hsub, hFt₀, sub_zero]
  have hg_exp_cont : ContinuousOn (fun u ↦ g u * Real.exp (-G u)) (Set.Icc t₀ t) :=
    (hg_cont.mul (Real.continuous_exp.comp_continuousOn hG_cont.neg)).mono Set.Icc_subset_Ici_self
  have hkge_int : IntervalIntegrable (fun u ↦ k u * g u * Real.exp (-G u)) volume t₀ t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
      ((integrableOn_mul_of_integrableOn_of_continuousOn (hk_int t ht) hg_exp_cont).congr_fun
        (fun _ _ ↦ by dsimp only; ring) measurableSet_Icc)
  have hmono : R t * Real.exp (-G t) ≤ ∫ u in t₀..t, k u * g u * Real.exp (-G u) := by
    rw [← hF_ftc]
    refine intervalIntegral.integral_mono_on ht hF'_cont.intervalIntegrable hkge_int fun u hu ↦ ?_
    calc F' u = (h u - R u) * (g u * Real.exp (-G u)) := by dsimp only [F']; ring
      _ ≤ k u * (g u * Real.exp (-G u)) := mul_le_mul_of_nonneg_right (by linarith [hineq u hu.1])
          (mul_nonneg (hg_nn u hu.1) (Real.exp_nonneg _))
      _ = k u * g u * Real.exp (-G u) := by ring
  have hmul_exp := mul_le_mul_of_nonneg_right hmono (Real.exp_nonneg (G t))
  have hlhs : R t * Real.exp (-G t) * Real.exp (G t) = R t := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hrhs : (∫ u in t₀..t, k u * g u * Real.exp (-G u)) * Real.exp (G t) =
      ∫ u in t₀..t, k u * g u * Real.exp (∫ r in u..t, g r) := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le ht] at hu
    have hdiff : -G u + G t = ∫ r in u..t, g r := by
      linarith [integral_sub_eq_intervalIntegral hg_cont hu.1 hu.2]
    rw [mul_assoc (k u * g u), ← Real.exp_add, hdiff]
  rw [hlhs, hrhs] at hmul_exp; linarith [hineq t ht]

/-- **Exponential integral Grönwall inequality for nondecreasing forcing $k$**: if $h, g$ are
continuous on $[t_0, +\infty)$, $k$ is nondecreasing on $[t_0, +\infty)$, $g(t) \ge 0$ on
$[t_0, +\infty)$, and $h(t) \le k(t) + \int_{t_0}^t g(u) h(u)\,du$ for all $t \ge t_0$, then
$h(t) \le k(t) \exp(\int_{t_0}^t g(u)\,du)$ for all $t \ge t_0$. -/
theorem gronwall_le_mul_exp_of_monotoneOn {t₀ : ℝ} {h g k : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Set.Ici t₀)) (hg_cont : ContinuousOn g (Set.Ici t₀))
    (hk_mono : MonotoneOn k (Set.Ici t₀)) (hg_nn : ∀ t ≥ t₀, 0 ≤ g t)
    (hineq : ∀ t ≥ t₀, h t ≤ k t + ∫ u in t₀..t, g u * h u) :
    ∀ t ≥ t₀, h t ≤ k t * Real.exp (∫ u in t₀..t, g u) := by
  have hk_int : ∀ T ≥ t₀, IntegrableOn k (Set.Icc t₀ T) volume :=
    fun T _ ↦ (hk_mono.mono Set.Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc
  have hbase := gronwall_integral_le_of_continuousOn hh_cont hg_cont hk_int hg_nn hineq
  intro t ht
  have hc_ker : ContinuousOn (fun u ↦ g u * Real.exp (∫ r in u..t, g r)) (Set.Icc t₀ t) :=
    continuousOn_mul_exp_integral hg_cont
  have hker_orig_int : IntervalIntegrable (fun u ↦ g u * Real.exp (∫ r in u..t, g r)) volume t₀ t :=
    ((uIcc_of_le ht).symm ▸ hc_ker).intervalIntegrable
  have hk_ker_int :
      IntervalIntegrable (fun u ↦ k u * g u * Real.exp (∫ r in u..t, g r)) volume t₀ t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
      ((integrableOn_mul_of_integrableOn_of_continuousOn (hk_int t ht) hc_ker).congr_fun
        (fun _ _ ↦ by dsimp only; ring) measurableSet_Icc)
  have hmono_int : (∫ u in t₀..t, k u * g u * Real.exp (∫ r in u..t, g r)) ≤
      k t * ∫ u in t₀..t, g u * Real.exp (∫ r in u..t, g r) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht hk_ker_int (hker_orig_int.const_mul (k t))
      fun u hu ↦ ?_
    calc k u * g u * Real.exp (∫ r in u..t, g r)
        = k u * (g u * Real.exp (∫ r in u..t, g r)) := by ring
      _ ≤ k t * (g u * Real.exp (∫ r in u..t, g r)) :=
          mul_le_mul_of_nonneg_right (hk_mono hu.1 ht hu.2)
            (mul_nonneg (hg_nn u hu.1) (Real.exp_nonneg _))
  calc h t ≤ k t + ∫ u in t₀..t, k u * g u * Real.exp (∫ r in u..t, g r) := hbase t ht
    _ ≤ k t + k t * ∫ u in t₀..t, g u * Real.exp (∫ r in u..t, g r) := by linarith
    _ = k t + k t * (Real.exp (∫ u in t₀..t, g u) - 1) := by
          rw [integral_mul_exp_integral_eq hg_cont ht]
    _ = k t * Real.exp (∫ u in t₀..t, g u) := by ring

/-- Counterexample certifying that nonnegativity `∀ t ≥ t₀, 0 ≤ g t` is essential in both
conclusions of `gronwall_integral_le_of_continuousOn` and `gronwall_le_mul_exp_of_monotoneOn`,
even when $h \ge 0$ is continuous, $g$ is continuous, and $k \equiv 1$ is constant. -/
theorem gronwall_signed_weight_counterexample :
    let h : ℝ → ℝ := fun t ↦ min (max (t - 1) 0) 1
    let g : ℝ → ℝ := fun t ↦ -max (1 - t) 0
    let k : ℝ → ℝ := fun _ ↦ 1
    ContinuousOn h (Set.Ici 0) ∧ ContinuousOn g (Set.Ici 0) ∧ MonotoneOn k (Set.Ici 0) ∧
      (∀ T ≥ (0 : ℝ), IntegrableOn k (Set.Icc 0 T) MeasureTheory.volume) ∧
      (∀ t ≥ (0 : ℝ), 0 ≤ h t) ∧
      (∀ t ≥ (0 : ℝ), h t ≤ k t + ∫ u in (0 : ℝ)..t, g u * h u) ∧
      ¬ (∀ t ≥ (0 : ℝ),
          h t ≤ k t + ∫ u in (0 : ℝ)..t, k u * g u * Real.exp (∫ r in u..t, g r)) ∧
      ¬ (∀ t ≥ (0 : ℝ), h t ≤ k t * Real.exp (∫ u in (0 : ℝ)..t, g u)) := by
  intro h g k
  have hh_cont : Continuous h := ((continuous_id.sub continuous_const).max continuous_const).min
    continuous_const
  have hg_cont : Continuous g := ((continuous_const.sub continuous_id).max continuous_const).neg
  have hg_iv : ∀ a b : ℝ, IntervalIntegrable g volume a b :=
    fun a b ↦ hg_cont.intervalIntegrable a b
  have hprod_zero : ∀ u : ℝ, g u * h u = 0 := fun u ↦
    (le_total u 1).elim
      (fun hu ↦ by
        have hh0 : h u = 0 := by
          dsimp only [h]; rw [max_eq_right (by linarith), min_eq_left zero_le_one]
        rw [hh0, mul_zero])
      fun hu ↦ by
        have hg0 : g u = 0 := by dsimp only [g]; rw [max_eq_right (by linarith), neg_zero]
        rw [hg0, zero_mul]
  have hg_int_neg : (∫ u in (0 : ℝ)..2, g u) < 0 := by
    have hsp := intervalIntegral.integral_add_adjacent_intervals (hg_iv 0 (1 / 2)) (hg_iv (1 / 2) 2)
    have h1 : (∫ u in (0 : ℝ)..(1 / 2), g u) ≤ ∫ _u in (0 : ℝ)..(1 / 2), (-1 / 2 : ℝ) := by
      refine intervalIntegral.integral_mono_on (by norm_num) (hg_iv 0 (1 / 2))
        intervalIntegrable_const fun u hu ↦ ?_
      dsimp only [g]; rw [max_eq_left (by linarith [hu.2])]; linarith [hu.2]
    have h2 : (∫ u in (1 / 2 : ℝ)..2, g u) ≤ 0 := by
      simpa using intervalIntegral.integral_mono_on (by norm_num) (hg_iv (1 / 2) 2)
        intervalIntegrable_const fun u _ ↦ neg_nonpos.mpr (le_max_right _ _)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1; linarith
  have hexp_lt : Real.exp (∫ u in (0 : ℝ)..2, g u) < 1 := Real.exp_lt_one_iff.mpr hg_int_neg
  have hh2 : h 2 = 1 := by dsimp only [h]; norm_num
  refine ⟨hh_cont.continuousOn, hg_cont.continuousOn, monotoneOn_const,
    fun _ _ ↦ integrableOn_const (hs := measure_Icc_lt_top.ne),
    fun t _ ↦ le_min (le_max_right _ _) zero_le_one,
    fun t _ ↦ by simp [hprod_zero, k, h], fun hc1 ↦ ?_, fun hc2 ↦ ?_⟩
  · have h2 := hc1 2 (by norm_num); simp only [hh2, k, one_mul] at h2
    rw [integral_mul_exp_integral_eq hg_cont.continuousOn (by norm_num : (0 : ℝ) ≤ 2)] at h2
    linarith
  · have h2 := hc2 2 (by norm_num); simp only [hh2, k, one_mul] at h2; linarith

/-- **Ou-Iang–Brézis quadratic integral Grönwall inequality**: if $c \ge 0$, $g$ is integrable and
nonnegative on $[t_0, T_0]$, and $h$ is continuous on $[t_0, T_0]$ with
$\frac{1}{2} h(t)^2 \le \frac{1}{2} c^2 + \int_{t_0}^t g(r) h(r)\,dr$ for every
$t \in [t_0, T_0]$, then $|h(t)| \le c + \int_{t_0}^t g(r)\,dr$ for every $t \in [t_0, T_0]$. -/
theorem abs_le_add_integral_of_half_sq_le {t₀ T₀ c : ℝ} (hc : 0 ≤ c) {g h : ℝ → ℝ}
    (hg_int : IntegrableOn g (Set.Icc t₀ T₀) MeasureTheory.volume)
    (hg_nn : ∀ r ∈ Set.Icc t₀ T₀, 0 ≤ g r) (hh_cont : ContinuousOn h (Set.Icc t₀ T₀))
    (hineq : ∀ t ∈ Set.Icc t₀ T₀, h t ^ 2 / 2 ≤ c ^ 2 / 2 + ∫ r in t₀..t, g r * h r) :
    ∀ t ∈ Set.Icc t₀ T₀, |h t| ≤ c + ∫ r in t₀..t, g r := by
  refine TauCeti.brezis_gronwall_le (continuous_abs.comp_continuousOn hh_cont)
    (fun t _ ↦ abs_nonneg (h t)) hc hg_int
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr using hg_nn r hr)
    fun t ht ↦ ?_
  rw [sq_abs]
  have hsub : Set.Icc t₀ t ⊆ Set.Icc t₀ T₀ := Set.Icc_subset_Icc_right ht.2
  have hgh_int : IntervalIntegrable (fun r ↦ g r * h r) volume t₀ t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((integrableOn_mul_of_integrableOn_of_continuousOn hg_int hh_cont).mono_set hsub)
  have hgabs_int : IntervalIntegrable (fun r ↦ g r * |h r|) volume t₀ t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((integrableOn_mul_of_integrableOn_of_continuousOn hg_int
        (continuous_abs.comp_continuousOn hh_cont)).mono_set hsub)
  linarith [hineq t ht, intervalIntegral.integral_mono_on ht.1 hgh_int hgabs_int fun r hr ↦
    mul_le_mul_of_nonneg_left (le_abs_self (h r)) (hg_nn r (hsub hr))]

/-! ### Section 5: Discrete-Time Xu Contraction-Perturbation Recurrences -/

/-- **Xu's contraction-perturbation lemma under improper-series convergence**: if $a_k \ge 0$,
$\alpha_k \in [0, 1]$ is not summable, $\limsup_{k \to \infty} (b_k : \overline{\mathbb{R}}) \le 0$,
$\sum_{i=0}^{N-1} d_i \to S \in \mathbb{R}$, and
$a_{k+1} \le (1 - \alpha_k) a_k + \alpha_k b_k + d_k$, then $\lim_{k \to +\infty} a_k = 0$. -/
theorem xu_tendsto_zero_of_improper_sum {a α b d : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hα_mem : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1) (hα_div : ¬ Summable α)
    (hb : Filter.limsup (fun k ↦ (b k : EReal)) atTop ≤ 0)
    (hd : ∃ S : ℝ, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, d k) atTop (𝓝 S))
    (hrec : ∀ k, a (k + 1) ≤ (1 - α k) * a k + α k * b k + d k) :
    Tendsto a atTop (𝓝 0) := by
  obtain ⟨S, hS⟩ := hd
  let r : ℕ → ℝ := fun k ↦ S - ∑ i ∈ Finset.range k, d i
  have hr_zero : Tendsto r atTop (𝓝 0) := by simpa [r] using (tendsto_const_nhds (x := S)).sub hS
  have hr_step : ∀ k, d k + r (k + 1) = r k := fun k ↦ by
    dsimp only [r]; rw [Finset.sum_range_succ]; ring
  let A : ℕ → ℝ := fun k ↦ max (a k + r k) 0
  let ε : ℕ → ℝ := fun k ↦ max (b k + r k) 0
  have hA_rec : ∀ k, A (k + 1) ≤ (1 - α k) * A k + α k * ε k := fun k ↦ by
    obtain ⟨hα0, hα1⟩ := hα_mem k
    have h1α : 0 ≤ 1 - α k := sub_nonneg.mpr hα1
    have hshift : a (k + 1) + r (k + 1) ≤ (1 - α k) * (a k + r k) + α k * (b k + r k) := by
      linarith [hrec k, hr_step k]
    exact max_le (hshift.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1α)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hα0)))
      (add_nonneg (mul_nonneg h1α (le_max_right _ _)) (mul_nonneg hα0 (le_max_right _ _)))
  have hε_small : ∀ δ > 0, ∀ᶠ k in atTop, ε k ≤ δ := fun δ hδ ↦ by
    filter_upwards [eventually_lt_of_limsup_lt (hb.trans_lt (EReal.coe_pos.mpr (half_pos hδ))),
      hr_zero.eventually (Iio_mem_nhds (half_pos hδ))] with k hbk hrk
    exact max_le (by linarith [EReal.coe_lt_coe_iff.mp hbk]) hδ.le
  have hA_zero : Tendsto A atTop (𝓝 0) := xu_tendsto_zero_of_eventually_mul_of_not_summable
    (Eventually.of_forall fun _ ↦ le_max_right _ _) (Eventually.of_forall fun k ↦ (hα_mem k).1)
    (Eventually.of_forall fun k ↦ (hα_mem k).2) (Eventually.of_forall hA_rec) hα_div hε_small
  refine squeeze_zero ha (fun k ↦ ?_) (by simpa using hA_zero.sub hr_zero)
  linarith [le_max_left (a k + r k) 0]

/-- **Xu's contraction-perturbation lemma under `Summable d`**: if $a_k \ge 0$,
$\alpha_k \in [0, 1]$ is not summable, $\limsup_{k \to \infty} (b_k : \overline{\mathbb{R}}) \le 0$,
$d$ is summable, and $a_{k+1} \le (1 - \alpha_k) a_k + \alpha_k b_k + d_k$, then $a_k \to 0$. -/
theorem xu_tendsto_zero_of_summable {a α b d : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hα_mem : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1) (hα_div : ¬ Summable α)
    (hb : Filter.limsup (fun k ↦ (b k : EReal)) atTop ≤ 0) (hd : Summable d)
    (hrec : ∀ k, a (k + 1) ≤ (1 - α k) * a k + α k * b k + d k) : Tendsto a atTop (𝓝 0) :=
  xu_tendsto_zero_of_improper_sum ha hα_mem hα_div hb ⟨∑' k, d k, hd.hasSum.tendsto_sum_nat⟩ hrec

/-- **Xu's contraction-perturbation lemma under positive-part summability**: if $a_k \ge 0$,
$\alpha_k \in [0, 1]$ is not summable, $\limsup_{k \to \infty} (b_k : \overline{\mathbb{R}}) \le 0$,
$\sum_k \max(d_k, 0) < \infty$, and $a_{k+1} \le (1 - \alpha_k) a_k + \alpha_k b_k + d_k$, then
$a_k \to 0$. -/
theorem xu_tendsto_zero_of_summable_posPart {a α b d : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hα_mem : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1) (hα_div : ¬ Summable α)
    (hb : Filter.limsup (fun k ↦ (b k : EReal)) atTop ≤ 0) (hd : Summable (fun k ↦ max (d k) 0))
    (hrec : ∀ k, a (k + 1) ≤ (1 - α k) * a k + α k * b k + d k) : Tendsto a atTop (𝓝 0) :=
  xu_tendsto_zero_of_summable ha hα_mem hα_div hb hd fun k ↦ by
    linarith [hrec k, le_max_left (d k) 0]

/-- **Real-valued `limsup` specialization of Xu's contraction-perturbation lemma**: if $a_k \ge 0$,
$\alpha_k \in [0, 1]$ is not summable, $b$ is bounded above with $\limsup_{k \to +\infty} b_k \le 0$
in $\mathbb{R}$, $d$ is summable, and $a_{k+1} \le (1 - \alpha_k) a_k + \alpha_k b_k + d_k$, then
$a_k \to 0$. -/
theorem xu_tendsto_zero_of_isBoundedUnder_of_summable {a α b d : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hα_mem : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1) (hα_div : ¬ Summable α)
    (hb_bdd : Filter.IsBoundedUnder (· ≤ ·) atTop b) (hb : Filter.limsup b atTop ≤ 0)
    (hd : Summable d) (hrec : ∀ k, a (k + 1) ≤ (1 - α k) * a k + α k * b k + d k) :
    Tendsto a atTop (𝓝 0) := by
  have hb_ereal : Filter.limsup (fun k ↦ (b k : EReal)) atTop ≤ 0 := by
    rw [Filter.limsup_le_iff]; intro c hc
    rcases eq_or_ne c ⊤ with rfl | hc_top
    · exact Eventually.of_forall fun k ↦ EReal.coe_lt_top (b k)
    lift c to ℝ using ⟨hc_top, fun hbot ↦ not_lt_bot (hbot ▸ hc)⟩
    filter_upwards [eventually_lt_of_limsup_lt (hb.trans_lt (EReal.coe_pos.mp hc)) hb_bdd]
      with k hk using EReal.coe_lt_coe_iff.mpr hk
  exact xu_tendsto_zero_of_summable ha hα_mem hα_div hb_ereal hd hrec

end Papers.arxiv_2406_00852
