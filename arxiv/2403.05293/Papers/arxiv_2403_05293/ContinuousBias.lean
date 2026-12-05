module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristo Papazov, Scott Pesme, Nicolas
   Flammarion, "Leveraging Continuous Time to Understand Momentum When Training Diagonal Linear
   Networks", arXiv:2403.05293 (v1), https://arxiv.org/abs/2403.05293v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2403_05293.PoleCrossing

import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Implicit Bias of Continuous-Time Momentum Gradient Flow and Generalisation

This module formalizes the main continuous-time implicit-bias results of Papazov, Pesme, and
Flammarion (`arXiv:2403.05293v1`): Theorem 1, Corollary 2, the generalization consequences of
Appendix C.3, and the $d = 2 > n = 1$ sharpness/erratum counterexamples for strict balancedness
decrease under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). See
`SmallLambdaLaw` for Appendix C.5 and the $d = 2 > n = 1$ non-vacuity witness.

## Main declarations

- **Section 3.2 Theorem 1 & Footnote 1**:
  `balancedness_zero_pos_of_limit_pos`, `thm_main_mgf_general`, `thm_main_mgf_general_of_bounded`.
- **Section 3.3 Corollary 2 & Sharpness Counterexamples**:
  `cor_main_mgf`, `cor_main_mgf_of_small_lambda`, `not_main_mgf_strict_of_interpolator_init`,
  `not_main_mgd_strict_of_interpolator_init_dimTwo`.
- **Appendix C.3 Generalisation Consequences**:
  `consequences_bregman_div_equiv_hyperbolicEntropy`,
  `consequences_mgf_bregman_equiv_hyperbolicEntropy`,
  `not_consequences_bregman_div_equiv_without_lower_bound`,
  `not_consequences_mgf_bregman_equiv_small_init_without_scale_bounds`.

## Formalization Notes

- Corollary 2 (`\label{main_mgf}`, `Sections/Implicit_Bias.tex:153-159`) and Corollary 3
  (`\label{main_mgd}`, `Sections/Implicit_Bias.tex:269-271`) assert strict balancedness decrease
  $\Delta_\infty < \Delta_0$ solely from non-vanishing balancedness / constant signs. Without a
  non-stationarity condition ($\exists t \ge 0,\ (\nabla \mathcal{L}(\theta_t))_i \neq 0$ in
  continuous time, or nonzero batch gradient in discrete time), initialising at an interpolator
  gives $\Delta_\infty = \Delta_0$ (`not_main_mgf_strict_of_interpolator_init`,
  `not_main_mgd_strict_of_interpolator_init_dimTwo`), and even away from $\mathcal{S}$, any
  zero-feature coordinate satisfies $\Delta_{\infty, i} = \Delta_{0, i}$
  (`mgf_non_vacuity_and_zero_feature_witness` in `SmallLambdaLaw`). The non-strict inequality
  $\Delta_\infty \le \Delta_0$ holds unconditionally (`cor_main_mgf`).
- Appendix C.3 (`\label{consequences}`, `Appendix_Sections/Continuous-Time_Theorems.tex:460-470`)
  assumes only upper bounds $\Delta_\infty = O(\alpha^2)$ and $|\tilde{\theta}_0| = O(\alpha^2)$
  (and at `:469` asserts $|\tilde{\theta}_0| \ll |\theta^\star|$ suffices). Without a matching
  lower bound $\Delta_{\infty, i} \ge c_1 \alpha^2$ (or $|\tilde{\theta}_0| = O(\Delta_\infty)$),
  $D_{\psi_\Delta}(\theta^\star, \tilde{\theta}_0) / \psi_\Delta(\theta^\star)$ need not tend to
  $1$ (`not_consequences_bregman_div_equiv_without_lower_bound` yields $1/2$, and
  `not_consequences_mgf_bregman_equiv_small_init_without_scale_bounds` yields $99/199$).
-/

public section

namespace Papers.arxiv_2403_05293

open Asymptotics Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace Topology

/-! ### 0. Shared Continuity, Bounds, and Positivity Helpers -/

section Helpers

private lemma tendsto_euclidean_iff' {d : ℕ} {α : Type*} {l : Filter α}
    {f : α → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)} :
    Tendsto f l (𝓝 x) ↔ ∀ i, Tendsto (fun t ↦ (f t).ofLp i) l (𝓝 (x.ofLp i)) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  constructor
  · intro h i
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.tendsto.comp h
  · intro h
    have he : Tendsto (fun t ↦ e (f t)) l (𝓝 (e x)) :=
      tendsto_pi_nhds.mpr fun i ↦ by
        dsimp only [e]; simpa only [PiLp.coe_continuousLinearEquiv] using h i
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
      e.symm.continuous.continuousAt.tendsto.comp he

private lemma differentiable_of_contDiff_two' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 2 f) : Differentiable ℝ f ∧ Differentiable ℝ (deriv f) := by
  have h2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) f := hf
  have hsucc := (contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp h2
  exact ⟨hsucc.1, (contDiff_one_iff_deriv.mp hsucc.2.2).1⟩

private lemma deriv_ofLp_eq' {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Differentiable ℝ f) (i : Fin d) (t : ℝ) :
    deriv (fun s ↦ (f s).ofLp i) t = (deriv f t).ofLp i :=
  (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (hf t).hasDerivAt) :
    HasDerivAt (fun s ↦ (f s).ofLp i) ((deriv f t).ofLp i) t).deriv

private lemma deriv_deriv_ofLp_eq' {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : ContDiff ℝ 2 f) (i : Fin d) (t : ℝ) :
    deriv (deriv (fun s ↦ (f s).ofLp i)) t = (deriv (deriv f) t).ofLp i := by
  rcases differentiable_of_contDiff_two' hf with ⟨hf1, hf2⟩
  rw [show deriv (fun s ↦ (f s).ofLp i) = fun s ↦ (deriv f s).ofLp i from
    funext fun s ↦ deriv_ofLp_eq' hf1 i s]
  exact deriv_ofLp_eq' hf2 i t

private lemma continuous_grad_dln' {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun s ↦ gradLeastSquaresLoss X y (predictor (u s) (v s))) := by
  have hg : ContDiff ℝ 1 (gradLeastSquaresLoss X y) := by
    rw [show gradLeastSquaresLoss X y =
        fun θ ↦ (1 / (n : ℝ)) • ∑ i, (⟪X i, θ⟫_ℝ - y i) • X i from
      funext fun θ ↦ gradLeastSquaresLoss_def X y θ]
    exact ContDiff.const_smul _ (ContDiff.sum fun i _ ↦
      ((innerSL ℝ (X i)).contDiff.sub contDiff_const).smul contDiff_const)
  have hp : Continuous (fun s ↦ predictor (u s) (v s)) :=
    continuous_iff_continuousAt.mpr fun _ ↦ tendsto_euclidean_iff'.mpr fun i ↦ by
      simp only [predictor_ofLp]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hu).continuousAt.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hv).continuousAt
  exact hg.continuous.comp hp

private lemma norm_bounded_of_continuous_tendsto {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {x : E} (hf : Continuous f) (hlim : Tendsto f atTop (𝓝 x)) :
    ∃ R : ℝ, ∀ t ≥ 0, ‖f t‖ ≤ R := by
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hlim 1 one_pos
  let T₀ : ℝ := max T 0
  obtain ⟨s₀, _, hs₀⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, le_max_right T 0⟩ hf.norm.continuousOn
  refine ⟨max ‖f s₀‖ (‖x‖ + 1), fun t ht ↦ ?_⟩
  rcases le_or_gt t T₀ with hle | hgt
  · exact (hs₀ ⟨ht, hle⟩).trans (le_max_left _ _)
  · have hlt := hT t ((le_max_left T 0).trans hgt.le)
    rw [dist_eq_norm] at hlt
    have hnorm : ‖f t‖ ≤ ‖x‖ + 1 := by
      calc ‖f t‖ = ‖(f t - x) + x‖ := by abel_nf
        _ ≤ ‖f t - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ 1 + ‖x‖ := by linarith
        _ = ‖x‖ + 1 := by ring
    exact hnorm.trans (le_max_right _ _)

private lemma bounded_of_tendsto_pair {d : ℕ} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    {uInf vInf : EuclideanSpace ℝ (Fin d)} (hu_c : Continuous u) (hv_c : Continuous v)
    (hu : Tendsto u atTop (𝓝 uInf)) (hv : Tendsto v atTop (𝓝 vInf)) :
    ∃ R : ℝ, ∀ t ≥ 0, ‖u t‖ ≤ R ∧ ‖v t‖ ≤ R := by
  obtain ⟨R₁, hR₁⟩ := norm_bounded_of_continuous_tendsto hu_c hu
  obtain ⟨R₂, hR₂⟩ := norm_bounded_of_continuous_tendsto hv_c hv
  exact ⟨max R₁ R₂, fun t ht ↦ ⟨(hR₁ t ht).trans (le_max_left _ _),
    (hR₂ t ht).trans (le_max_right _ _)⟩⟩

private lemma wPlus_wMinus_ne_zero_of_balancedness_pos {d : ℕ} {a b : EuclideanSpace ℝ (Fin d)}
    {i : Fin d} (hΔ : 0 < (balancedness a b).ofLp i) :
    (wPlus a b).ofLp i ≠ 0 ∧ (wMinus a b).ofLp i ≠ 0 := by
  rw [balancedness_ofLp_eq_abs_wPlus_mul_wMinus] at hΔ
  exact mul_ne_zero_iff.mp (abs_pos.mp hΔ)

end Helpers

/-! ### 1. Theorem 1 and Footnote 1 -/

section ContinuousImplicitBias

/-- **Section 3 Footnote 1 (`Sections/Implicit_Bias.tex:39`)**: if a convergent MGF trajectory
satisfies Assumption 2 ($\Delta_{\infty, i} > 0$ for all $i$), then initial balancedness must
also be strictly positive ($\Delta_{0, i} > 0$ for all $i$). -/
theorem balancedness_zero_pos_of_limit_pos {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam) {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v) {uInf vInf : EuclideanSpace ℝ (Fin d)}
    (hu : Tendsto u atTop (𝓝 uInf)) (hv : Tendsto v atTop (𝓝 vInf))
    (hΔInf : ∀ i, 0 < (balancedness uInf vInf).ofLp i) :
    ∀ i, 0 < (balancedness (u 0) (v 0)).ofLp i := by
  intro i
  by_contra hle
  have h0 : (balancedness (u 0) (v 0)).ofLp i = 0 :=
    le_antisymm (not_lt.mp hle) (balancedness_nonneg _ _ _)
  rw [balancedness_ofLp_eq_abs_wPlus_mul_wMinus, abs_eq_zero, mul_eq_zero] at h0
  have hGc : ContinuousOn (fun s ↦ (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i)
      (Ici 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (continuous_grad_dln' h.contDiff_u.continuous h.contDiff_v.continuous)).continuousOn
  rcases h0 with hwP0 | hwM0
  · let wP : ℝ → ℝ := fun s ↦ (wPlus (u s) (v s)).ofLp i
    have hwP_c2 : ContDiff ℝ 2 wP := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp h.contDiff_wPlus
    have hdwP0 : deriv wP 0 = 0 := by
      rw [deriv_ofLp_eq' (h.contDiff_wPlus.differentiable two_ne_zero) i 0, h.deriv_wPlus_zero]
      rfl
    have hzero := scalar_secondOrder_linear_ode_zero_of_zero hlam hGc hwP_c2 le_rfl hwP0 hdwP0
      (fun t ht ↦ h.wPlus_coord_ode ht i)
    have hwP_lim : Tendsto wP atTop (𝓝 ((wPlus uInf vInf).ofLp i)) :=
      tendsto_euclidean_iff'.mp (by simpa only [wPlus_def] using hu.add hv) i
    have hwP_inf : (wPlus uInf vInf).ofLp i = 0 := tendsto_nhds_unique hwP_lim
      (tendsto_const_nhds.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (hzero t ht).symm))
    exact (wPlus_wMinus_ne_zero_of_balancedness_pos (hΔInf i)).1 hwP_inf
  · let wM : ℝ → ℝ := fun s ↦ (wMinus (u s) (v s)).ofLp i
    have hwM_c2 : ContDiff ℝ 2 wM :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp h.contDiff_wMinus
    have hdwM0 : deriv wM 0 = 0 := by
      rw [deriv_ofLp_eq' (h.contDiff_wMinus.differentiable two_ne_zero) i 0, h.deriv_wMinus_zero]
      rfl
    have hGc_neg : ContinuousOn
        (fun s ↦ -(gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i) (Ici 0) :=
      hGc.neg
    have hodeM : ∀ t ≥ 0, lam * deriv (deriv wM) t + deriv wM t +
        (-(gradLeastSquaresLoss X y (predictor (u t) (v t))).ofLp i) * wM t = 0 := fun t ht ↦ by
      have h1 := h.wMinus_coord_ode ht i
      linarith
    have hzero := scalar_secondOrder_linear_ode_zero_of_zero hlam hGc_neg hwM_c2 le_rfl hwM0 hdwM0
      hodeM
    have hwM_lim : Tendsto wM atTop (𝓝 ((wMinus uInf vInf).ofLp i)) :=
      tendsto_euclidean_iff'.mp (by simpa only [wMinus_def] using hu.sub hv) i
    have hwM_inf : (wMinus uInf vInf).ofLp i = 0 := tendsto_nhds_unique hwM_lim
      (tendsto_const_nhds.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (hzero t ht).symm))
    exact (wPlus_wMinus_ne_zero_of_balancedness_pos (hΔInf i)).2 hwM_inf

private lemma mgf_converges_deriv_zero_and_mem_interpolatorSet {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hS : (interpolatorSet X y).Nonempty) {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v) {uInf vInf : EuclideanSpace ℝ (Fin d)}
    (hu : Tendsto u atTop (𝓝 uInf)) (hv : Tendsto v atTop (𝓝 vInf))
    (hΔInf : ∀ i, 0 < (balancedness uInf vInf).ofLp i) :
    Tendsto (deriv u) atTop (𝓝 0) ∧ Tendsto (deriv v) atTop (𝓝 0) ∧
      predictor uInf vInf ∈ interpolatorSet X y := by
  have hbdd := bounded_of_tendsto_pair h.contDiff_u.continuous h.contDiff_v.continuous hu hv
  obtain ⟨uInf', vInf', hu', hv', hdu, hdv, hgrad⟩ := mgf_converges_of_bounded hlam h hbdd
  have hu_eq : uInf' = uInf := tendsto_nhds_unique hu' hu
  have hv_eq : vInf' = vInf := tendsto_nhds_unique hv' hv
  subst hu_eq; subst hv_eq
  refine ⟨hdu, hdv, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [mem_interpolatorSet_iff]; intro i; exact Fin.elim0 i
  · exact mgf_limit_mem_interpolatorSet hn hS hgrad hΔInf

/-- **Section 3.2 Theorem 1**: for $\lambda > 0$ on a realizable
dataset, any convergent MGF trajectory $(u_t, v_t) \to (u_\infty, v_\infty)$ satisfying Assumption 2
($\Delta_{\infty,i} > 0$) converges in predictor to an interpolator $\theta^{\mathrm{MGF}} =
u_\infty \odot v_\infty \in \mathcal{S}$, satisfies
$\Delta_\infty = \Delta_0 \odot \exp(-(I_+ + I_-))$, and is the unique minimizer of the
hyperbolic Bregman divergence $D_{\psi_{\Delta_\infty}}(\theta^\star, \tilde{\theta}_0)$ over
$\theta^\star \in \mathcal{S}$. -/
theorem thm_main_mgf_general {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hS : (interpolatorSet X y).Nonempty) {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v) {uInf vInf : EuclideanSpace ℝ (Fin d)}
    (hu : Tendsto u atTop (𝓝 uInf)) (hv : Tendsto v atTop (𝓝 vInf))
    (hΔInf : ∀ i, 0 < (balancedness uInf vInf).ofLp i) :
    predictor uInf vInf ∈ interpolatorSet X y ∧
      (∀ i, (balancedness uInf vInf).ofLp i =
        (balancedness (u 0) (v 0)).ofLp i *
          Real.exp (-((mgfIPlus X y lam u v).ofLp i + (mgfIMinus X y lam u v).ofLp i))) ∧
      IsMinOn (fun θStar ↦ Optimization.hyperbolicBregmanDiv (balancedness uInf vInf) θStar
        (mgfPerturbedInit X y lam u v)) (interpolatorSet X y) (predictor uInf vInf) ∧
      (∀ θStar ∈ interpolatorSet X y,
        IsMinOn (fun θ ↦ Optimization.hyperbolicBregmanDiv (balancedness uInf vInf) θ
          (mgfPerturbedInit X y lam u v)) (interpolatorSet X y) θStar →
          θStar = predictor uInf vInf) := by
  obtain ⟨hdu, hdv, hInterp⟩ :=
    mgf_converges_deriv_zero_and_mem_interpolatorSet hlam hS h hu hv hΔInf
  have hΔ₀ := balancedness_zero_pos_of_limit_pos hlam h hu hv hΔInf
  have hBal : ∀ i, (balancedness uInf vInf).ofLp i =
      (balancedness (u 0) (v 0)).ofLp i *
        Real.exp (-((mgfIPlus X y lam u v).ofLp i + (mgfIMinus X y lam u v).ofLp i)) :=
    fun i ↦ balancedness_limit_eq_mgf hlam h hΔ₀ hu hv hdu hdv hΔInf i
  obtain ⟨T₀, _, _, ⟨gInf, hgInf_mem, hgInf_lim, hxi_lim⟩, hpos_ge, hode⟩ :=
    prop_second_order_mirror_flow hlam h hu hv hdu hdv hΔInf
  have hGrad_lim :
      Tendsto (fun t ↦
        Optimization.gradHyperbolicEntropy (balancedness (u t) (v t)) (predictor (u t) (v t)))
        atTop (𝓝 (Optimization.gradHyperbolicEntropy (balancedness uInf vInf)
          (predictor uInf vInf))) := by
    rw [tendsto_euclidean_iff']
    intro i
    have hu_i := tendsto_euclidean_iff'.mp hu i
    have hv_i := tendsto_euclidean_iff'.mp hv i
    have hθ_i : Tendsto (fun t ↦ (predictor (u t) (v t)).ofLp i) atTop
        (𝓝 ((predictor uInf vInf).ofLp i)) := by
      simpa only [predictor_ofLp] using hu_i.mul hv_i
    have hΔ_i : Tendsto (fun t ↦ (balancedness (u t) (v t)).ofLp i) atTop
        (𝓝 ((balancedness uInf vInf).ofLp i)) := by
      simp only [balancedness_ofLp]
      exact ((hu_i.pow 2).sub (hv_i.pow 2)).abs
    simp_rw [Optimization.gradHyperbolicEntropy_ofLp, Optimization.gradHyperbolicEntropyCoord_def]
    exact tendsto_const_nhds.mul (Real.continuous_arsinh.continuousAt.tendsto.comp
      ((tendsto_const_nhds.mul hθ_i).div hΔ_i (hΔInf i).ne'))
  have hPhi_lim :
      Tendsto (fun t ↦ mgfPhi X y lam u v t) atTop
        (𝓝 (Optimization.gradHyperbolicEntropy (balancedness uInf vInf)
          (mgfPerturbedInit X y lam u v))) := by
    rw [tendsto_euclidean_iff']
    intro i
    have hP_lim := mgfAlphaPlus_abs_eq hlam h hΔ₀ hu hv hdu hdv hΔInf hgInf_lim i
    have hM_lim := mgfAlphaMinus_abs_eq hlam h hΔ₀ hu hv hdu hdv hΔInf hgInf_lim i
    have hwP_i : Tendsto (fun t ↦ (wPlus (u t) (v t)).ofLp i) atTop
        (𝓝 ((wPlus uInf vInf).ofLp i)) :=
      tendsto_euclidean_iff'.mp (by simpa only [wPlus_def] using hu.add hv) i
    have hwM_i : Tendsto (fun t ↦ (wMinus (u t) (v t)).ofLp i) atTop
        (𝓝 ((wMinus uInf vInf).ofLp i)) :=
      tendsto_euclidean_iff'.mp (by simpa only [wMinus_def] using hu.sub hv) i
    have hxi_i : Tendsto (fun t ↦ (mgfXi X y lam u v t).ofLp i) atTop (𝓝 (-gInf.ofLp i)) := by
      simpa using tendsto_euclidean_iff'.mp hxi_lim i
    have hαP_sq :
        Tendsto (fun t ↦ (mgfAlphaPlus X y lam u v t).ofLp i ^ 2) atTop
          (𝓝 ((wPlus (u 0) (v 0)).ofLp i ^ 2 *
            Real.exp (-2 * (mgfIPlus X y lam u v).ofLp i))) := by
      have h1 : Tendsto (fun t ↦ (mgfAlphaPlus X y lam u v t).ofLp i ^ 2) atTop
          (𝓝 (((wPlus uInf vInf).ofLp i * Real.exp (gInf.ofLp i)) ^ 2)) := by
        simp_rw [mgfAlphaPlus_ofLp]
        have he := Real.continuous_exp.continuousAt.tendsto.comp hxi_i.neg
        rw [neg_neg] at he
        exact (hwP_i.mul he).pow 2
      have hsq_eq : ((wPlus uInf vInf).ofLp i * Real.exp (gInf.ofLp i)) ^ 2 =
          (wPlus (u 0) (v 0)).ofLp i ^ 2 * Real.exp (-2 * (mgfIPlus X y lam u v).ofLp i) := by
        rw [← sq_abs, hP_lim, mul_pow, sq_abs, ← Real.exp_nat_mul]
        congr 2; push_cast; ring
      rwa [hsq_eq] at h1
    have hαM_sq :
        Tendsto (fun t ↦ (mgfAlphaMinus X y lam u v t).ofLp i ^ 2) atTop
          (𝓝 ((wMinus (u 0) (v 0)).ofLp i ^ 2 *
            Real.exp (-2 * (mgfIMinus X y lam u v).ofLp i))) := by
      have h1 : Tendsto (fun t ↦ (mgfAlphaMinus X y lam u v t).ofLp i ^ 2) atTop
          (𝓝 (((wMinus uInf vInf).ofLp i * Real.exp (-gInf.ofLp i)) ^ 2)) := by
        simp_rw [mgfAlphaMinus_ofLp]
        exact (hwM_i.mul (Real.continuous_exp.continuousAt.tendsto.comp hxi_i)).pow 2
      have hsq_eq : ((wMinus uInf vInf).ofLp i * Real.exp (-gInf.ofLp i)) ^ 2 =
          (wMinus (u 0) (v 0)).ofLp i ^ 2 * Real.exp (-2 * (mgfIMinus X y lam u v).ofLp i) := by
        rw [← sq_abs, hM_lim, mul_pow, sq_abs, ← Real.exp_nat_mul]
        congr 2; push_cast; ring
      rwa [hsq_eq] at h1
    have hu_i := tendsto_euclidean_iff'.mp hu i
    have hv_i := tendsto_euclidean_iff'.mp hv i
    have hΔ_i : Tendsto (fun t ↦ (balancedness (u t) (v t)).ofLp i) atTop
        (𝓝 ((balancedness uInf vInf).ofLp i)) := by
      simp only [balancedness_ofLp]
      exact ((hu_i.pow 2).sub (hv_i.pow 2)).abs
    have hphi_lim :
        Tendsto (fun t ↦ (mgfPhi X y lam u v t).ofLp i) atTop
          (𝓝 ((1 / 2 : ℝ) * Real.arsinh
            (((wPlus (u 0) (v 0)).ofLp i ^ 2 * Real.exp (-2 * (mgfIPlus X y lam u v).ofLp i) -
              (wMinus (u 0) (v 0)).ofLp i ^ 2 * Real.exp (-2 * (mgfIMinus X y lam u v).ofLp i)) /
              (2 * (balancedness uInf vInf).ofLp i)))) := by
      simp_rw [mgfPhi_ofLp]
      exact tendsto_const_nhds.mul (Real.continuous_arsinh.continuousAt.tendsto.comp
        ((hαP_sq.sub hαM_sq).div (tendsto_const_nhds.mul hΔ_i) (by linarith [hΔInf i])))
    have hlim_eq :
        (1 / 2 : ℝ) * Real.arsinh
            (((wPlus (u 0) (v 0)).ofLp i ^ 2 * Real.exp (-2 * (mgfIPlus X y lam u v).ofLp i) -
              (wMinus (u 0) (v 0)).ofLp i ^ 2 * Real.exp (-2 * (mgfIMinus X y lam u v).ofLp i)) /
              (2 * (balancedness uInf vInf).ofLp i)) =
          (Optimization.gradHyperbolicEntropy (balancedness uInf vInf)
            (mgfPerturbedInit X y lam u v)).ofLp i := by
      let aP : ℝ := |(wPlus (u 0) (v 0)).ofLp i| * Real.exp (-(mgfIPlus X y lam u v).ofLp i)
      let aM : ℝ := |(wMinus (u 0) (v 0)).ofLp i| * Real.exp (-(mgfIMinus X y lam u v).ofLp i)
      have haPsq : aP ^ 2 = (wPlus (u 0) (v 0)).ofLp i ^ 2 *
          Real.exp (-2 * (mgfIPlus X y lam u v).ofLp i) := by
        dsimp [aP]; rw [mul_pow, sq_abs, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      have haMsq : aM ^ 2 = (wMinus (u 0) (v 0)).ofLp i ^ 2 *
          Real.exp (-2 * (mgfIMinus X y lam u v).ofLp i) := by
        dsimp [aM]; rw [mul_pow, sq_abs, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      have hΔeq : |aP * aM| = (balancedness uInf vInf).ofLp i := by
        dsimp [aP, aM]
        rw [hBal i, balancedness_ofLp_eq_abs_wPlus_mul_wMinus]
        have hpos : 0 ≤ |(wPlus (u 0) (v 0)).ofLp i| * Real.exp (-(mgfIPlus X y lam u v).ofLp i) *
            (|(wMinus (u 0) (v 0)).ofLp i| * Real.exp (-(mgfIMinus X y lam u v).ofLp i)) := by
          positivity
        rw [abs_of_nonneg hpos, abs_mul,
          show -((mgfIPlus X y lam u v).ofLp i + (mgfIMinus X y lam u v).ofLp i) =
            -(mgfIPlus X y lam u v).ofLp i + -(mgfIMinus X y lam u v).ofLp i by ring,
          Real.exp_add]
        ring
      have hθeq : (mgfPerturbedInit X y lam u v).ofLp i = (aP ^ 2 - aM ^ 2) / 4 := by
        rw [mgfPerturbedInit_ofLp, haPsq, haMsq]; ring
      rw [Optimization.gradHyperbolicEntropy_ofLp, hθeq, ← hΔeq,
        Optimization.gradHyperbolicEntropyCoord_sq_sub_sq_div_four, hΔeq, haPsq, haMsq]
    exact hlim_eq ▸ hphi_lim
  have hDiff_lim :
      Tendsto (fun t ↦ gradMirrorPotential (balancedness (u t) (v t)) (mgfPhi X y lam u v t)
        (predictor (u t) (v t))) atTop
        (𝓝 (Optimization.gradHyperbolicEntropy (balancedness uInf vInf) (predictor uInf vInf) -
          Optimization.gradHyperbolicEntropy (balancedness uInf vInf)
            (mgfPerturbedInit X y lam u v))) := by
    simp_rw [gradMirrorPotential_def]
    exact hGrad_lim.sub hPhi_lim
  have hLim_eq_neg_gInf :
      Optimization.gradHyperbolicEntropy (balancedness uInf vInf) (predictor uInf vInf) -
        Optimization.gradHyperbolicEntropy (balancedness uInf vInf)
          (mgfPerturbedInit X y lam u v) = -gInf := by
    refine tendsto_nhds_unique hDiff_lim ?_
    exact hxi_lim.congr' (eventually_ge_atTop T₀ |>.mono fun t ht ↦ (hode t ht).1.symm)
  have hLim_mem :
      Optimization.gradHyperbolicEntropy (balancedness uInf vInf) (predictor uInf vInf) -
        Optimization.gradHyperbolicEntropy (balancedness uInf vInf)
          (mgfPerturbedInit X y lam u v) ∈ featureSpan X := by
    rw [hLim_eq_neg_gInf]; exact (featureSpan X).neg_mem hgInf_mem
  have horth : ∀ θStar ∈ interpolatorSet X y,
      ⟪θStar - predictor uInf vInf,
        Optimization.gradHyperbolicEntropy (balancedness uInf vInf) (predictor uInf vInf) -
          Optimization.gradHyperbolicEntropy (balancedness uInf vInf)
            (mgfPerturbedInit X y lam u v)⟫_ℝ = 0 := fun θStar hStar ↦ by
    exact (Submodule.mem_orthogonal' _ _).mp
      (sub_mem_orthogonal_featureSpan_of_mem_interpolatorSet hStar hInterp) _ hLim_mem
  have huniq := Optimization.hyperbolicBregmanDiv_unique_minimizer hΔInf hInterp horth
  exact ⟨hInterp, hBal, huniq.1, fun θStar hStar hmin ↦ (huniq.2.2 θStar hStar).mp hmin⟩

/-- **Section 3.2 Theorem 1 (`\label{main_mgf:general}`, Boundedness Form)**: under Assumption 1
(bounded trajectory) and Assumption 2 (nonzero asymptotic balancedness), `thm_main_mgf_general`
applies to the limiting trajectory weights $(u_\infty, v_\infty)$. -/
theorem thm_main_mgf_general_of_bounded {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hS : (interpolatorSet X y).Nonempty) {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v) (hbdd : ∃ R : ℝ, ∀ t ≥ 0, ‖u t‖ ≤ R ∧ ‖v t‖ ≤ R)
    (hΔInf : ∀ uInf vInf : EuclideanSpace ℝ (Fin d),
      Tendsto u atTop (𝓝 uInf) → Tendsto v atTop (𝓝 vInf) →
        ∀ i, 0 < (balancedness uInf vInf).ofLp i) :
    ∃ uInf vInf : EuclideanSpace ℝ (Fin d),
      Tendsto u atTop (𝓝 uInf) ∧
      Tendsto v atTop (𝓝 vInf) ∧
      Tendsto (deriv u) atTop (𝓝 0) ∧
      Tendsto (deriv v) atTop (𝓝 0) ∧
      predictor uInf vInf ∈ interpolatorSet X y ∧
      (∀ i, (balancedness uInf vInf).ofLp i =
        (balancedness (u 0) (v 0)).ofLp i *
          Real.exp (-((mgfIPlus X y lam u v).ofLp i + (mgfIMinus X y lam u v).ofLp i))) ∧
      IsMinOn (fun θStar ↦ Optimization.hyperbolicBregmanDiv (balancedness uInf vInf) θStar
        (mgfPerturbedInit X y lam u v)) (interpolatorSet X y) (predictor uInf vInf) ∧
      (∀ θStar ∈ interpolatorSet X y,
        IsMinOn (fun θ ↦ Optimization.hyperbolicBregmanDiv (balancedness uInf vInf) θ
          (mgfPerturbedInit X y lam u v)) (interpolatorSet X y) θStar →
          θStar = predictor uInf vInf) := by
  obtain ⟨uInf, vInf, hu, hv, hdu, hdv, _⟩ := mgf_converges_of_bounded hlam h hbdd
  have hmain := thm_main_mgf_general hlam hS h hu hv (hΔInf uInf vInf hu hv)
  exact ⟨uInf, vInf, hu, hv, hdu, hdv, hmain⟩

end ContinuousImplicitBias

/-! ### 2. Corollary 2 and $d = 2 > n = 1$ Sharpness Counterexamples -/

section ContinuousNonVanishingCorollary

private lemma integral_deriv_div_wPlus_sq_pos_of_grad_ne_zero {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {u v : ℝ → EuclideanSpace ℝ (Fin d)} (h : IsDLNMGFSolution X y lam u v)
    {uInf vInf : EuclideanSpace ℝ (Fin d)} (hu : Tendsto u atTop (𝓝 uInf))
    (hv : Tendsto v atTop (𝓝 vInf)) (hdu : Tendsto (deriv u) atTop (𝓝 0))
    (hdv : Tendsto (deriv v) atTop (𝓝 0))
    (hΔInf : ∀ j, 0 < (balancedness uInf vInf).ofLp j)
    {i : Fin d} (hne : ∀ t ≥ 0, (wPlus (u t) (v t)).ofLp i ≠ 0)
    (hgrad : ∃ t ≥ 0, (gradLeastSquaresLoss X y (predictor (u t) (v t))).ofLp i ≠ 0) :
    0 < ∫ t in Ici (0 : ℝ),
      (deriv (fun s ↦ (wPlus (u s) (v s)).ofLp i) t / (wPlus (u t) (v t)).ofLp i) ^ 2 := by
  obtain ⟨T₀, hT₀, _, hint_tail, _, _, _⟩ := lemma_gradient_integral hlam h hu hv hdu hdv hΔInf
  let wP : ℝ → ℝ := fun s ↦ (wPlus (u s) (v s)).ofLp i
  let q : ℝ → ℝ := fun s ↦ deriv wP s / wP s
  have hwP_c2 : ContDiff ℝ 2 wP := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp h.contDiff_wPlus
  rcases differentiable_of_contDiff_two' hwP_c2 with ⟨hwP1, hwP2⟩
  have hq_cont : ContinuousOn q (Ici 0) :=
    hwP2.continuous.continuousOn.div hwP1.continuous.continuousOn hne
  have hq2_cont : ContinuousOn (fun t ↦ q t ^ 2) (Ici 0) := hq_cont.pow 2
  have hq_int : IntegrableOn (fun t ↦ q t ^ 2) (Ici (0 : ℝ)) volume := by
    have hIcc : IntegrableOn (fun t ↦ q t ^ 2) (Icc 0 T₀) volume :=
      (hq2_cont.mono Icc_subset_Ici_self).integrableOn_Icc
    exact (hIcc.union (hint_tail i)).mono_set fun t ht ↦
      (le_total t T₀).imp (fun hle ↦ ⟨ht, hle⟩) id
  have hnn : 0 ≤ ∫ t in Ici (0 : ℝ), q t ^ 2 := setIntegral_nonneg measurableSet_Ici fun _ _ ↦
    sq_nonneg _
  refine lt_of_le_of_ne hnn (Ne.symm fun hint0 ↦ ?_)
  have hq_zero : ∀ t ≥ 0, q t = 0 := fun t ht ↦ by
    by_contra hne_q
    have hc : 0 < q t ^ 2 / 2 := by positivity
    have hev : ∀ᶠ s in 𝓝[Ici 0] t, q t ^ 2 / 2 < q s ^ 2 :=
      (hq2_cont t ht).eventually (Ioi_mem_nhds (by linarith [sq_pos_iff.mpr hne_q]))
    obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
    have hsub : Icc t (t + ε / 2) ⊆ Ici (0 : ℝ) := fun s hs ↦ ht.trans hs.1
    have hpos_int : 0 < ∫ s in Icc t (t + ε / 2), q s ^ 2 := by
      have hint_sub : IntegrableOn (fun s ↦ q s ^ 2) (Icc t (t + ε / 2)) volume :=
        hq_int.mono_set hsub
      have hge_const : ∫ _ in Icc t (t + ε / 2), q t ^ 2 / 2 ≤
          ∫ s in Icc t (t + ε / 2), q s ^ 2 := by
        refine setIntegral_mono_on continuousOn_const.integrableOn_Icc hint_sub measurableSet_Icc
          fun s hs ↦ ?_
        have hs_dist : s ∈ Metric.ball t ε := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
          linarith [hs.2]
        exact (hε hs_dist (ht.trans hs.1)).le
      have hconst_val : ∫ _ in Icc t (t + ε / 2), q t ^ 2 / 2 =
          (ε / 2) * (q t ^ 2 / 2) := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
        congr 1; ring
      have hconst_pos : 0 < (ε / 2) * (q t ^ 2 / 2) := mul_pos (by positivity) hc
      linarith
    have hle_tot : ∫ s in Icc t (t + ε / 2), q s ^ 2 ≤ ∫ s in Ici (0 : ℝ), q s ^ 2 :=
      setIntegral_mono_set hq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun s hs ↦ hsub hs)
    linarith
  have hdw_zero : ∀ t ≥ 0, deriv wP t = 0 := fun t ht ↦ by
    have hq0 := hq_zero t ht
    dsimp [q] at hq0
    exact (div_eq_zero_iff.mp hq0).resolve_right (hne t ht)
  have hddw_zero : ∀ t > 0, deriv (deriv wP) t = 0 := fun t ht ↦ by
    have hev : deriv wP =ᶠ[𝓝 t] 0 :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦ hdw_zero s hs.le
    simpa using hev.deriv_eq
  have hddw_zero_ge : ∀ t ≥ 0, deriv (deriv wP) t = 0 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hpos
    · have hcont : Continuous (deriv (deriv wP)) :=
        (contDiff_one_iff_deriv.mp ((contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp
          hwP_c2).2.2).2
      have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 = deriv (deriv wP) s :=
        eventually_nhdsWithin_of_forall fun s hs ↦ (hddw_zero s hs).symm
      exact tendsto_nhds_unique hcont.continuousWithinAt
        ((tendsto_const_nhds (x := (0 : ℝ))).congr' hev)
    · exact hddw_zero t hpos
  rcases hgrad with ⟨t₀, ht₀, hgt₀⟩
  have hode := h.wPlus_coord_ode ht₀ i
  change lam * deriv (deriv wP) t₀ + deriv wP t₀ +
      (gradLeastSquaresLoss X y (predictor (u t₀) (v t₀))).ofLp i * wP t₀ = 0 at hode
  rw [hddw_zero_ge t₀ ht₀, hdw_zero t₀ ht₀, mul_zero, add_zero, zero_add] at hode
  exact hgt₀ ((mul_eq_zero.mp hode).resolve_right (hne t₀ ht₀))

/-- **Section 3.3 Corollary 2**: for $\lambda > 0$, if a convergent MGF
trajectory satisfies $\Delta_{t, i} > 0$ for all $t \in [0, \infty]$ and all $i$, then:
1. $|\tilde{\theta}_{0, i}| < \alpha^2$ coordinatewise;
2. $\Delta_{\infty, i} = \Delta_{0, i} \exp\bigl(-\lambda \int_0^\infty
   ((\dot{w}_{+,t,i}/w_{+,t,i})^2 + (\dot{w}_{-,t,i}/w_{-,t,i})^2)\,dt\bigr)$;
3. $\Delta_{\infty, i} \le \Delta_{0, i}$ coordinatewise unconditionally, and strictly
   $\Delta_{\infty, i} < \Delta_{0, i}$ on every coordinate $i$ where
   $\nabla \mathcal{L}(\theta_t)_i$ does not vanish identically on $[0, \infty)$. -/
theorem cor_main_mgf {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {u v : ℝ → EuclideanSpace ℝ (Fin d)} (h : IsDLNMGFSolution X y lam u v)
    (hΔ : ∀ t ≥ 0, ∀ i, 0 < (balancedness (u t) (v t)).ofLp i)
    {uInf vInf : EuclideanSpace ℝ (Fin d)}
    (hu : Tendsto u atTop (𝓝 uInf)) (hv : Tendsto v atTop (𝓝 vInf))
    (hΔInf : ∀ i, 0 < (balancedness uInf vInf).ofLp i) :
    (∀ i, |(mgfPerturbedInit X y lam u v).ofLp i| < (initScale (u 0) (v 0)) ^ 2) ∧
      (∀ i, (balancedness uInf vInf).ofLp i =
        (balancedness (u 0) (v 0)).ofLp i * Real.exp (-lam *
          ((∫ t in Ici (0 : ℝ),
            (deriv (fun s ↦ (wPlus (u s) (v s)).ofLp i) t / (wPlus (u t) (v t)).ofLp i) ^ 2) +
          ∫ t in Ici (0 : ℝ),
            (deriv (fun s ↦ (wMinus (u s) (v s)).ofLp i) t /
              (wMinus (u t) (v t)).ofLp i) ^ 2))) ∧
      (∀ i, (balancedness uInf vInf).ofLp i ≤ (balancedness (u 0) (v 0)).ofLp i) ∧
      (∀ i, (∃ t ≥ 0, (gradLeastSquaresLoss X y (predictor (u t) (v t))).ofLp i ≠ 0) →
        (balancedness uInf vInf).ofLp i < (balancedness (u 0) (v 0)).ofLp i) := by
  have hbdd := bounded_of_tendsto_pair h.contDiff_u.continuous h.contDiff_v.continuous hu hv
  obtain ⟨_, _, _, _, hdu, hdv, _⟩ := mgf_converges_of_bounded hlam h hbdd
  have hne : ∀ t ≥ 0, ∀ i, (wPlus (u t) (v t)).ofLp i ≠ 0 ∧ (wMinus (u t) (v t)).ofLp i ≠ 0 :=
    fun t ht i ↦ wPlus_wMinus_ne_zero_of_balancedness_pos (hΔ t ht i)
  have hI_eq : ∀ i : Fin d,
      (mgfIPlus X y lam u v).ofLp i = lam * ∫ t in Ici (0 : ℝ),
        (deriv (fun s ↦ (wPlus (u s) (v s)).ofLp i) t / (wPlus (u t) (v t)).ofLp i) ^ 2 ∧
      (mgfIMinus X y lam u v).ofLp i = lam * ∫ t in Ici (0 : ℝ),
        (deriv (fun s ↦ (wMinus (u s) (v s)).ofLp i) t / (wMinus (u t) (v t)).ofLp i) ^ 2 :=
    fun i ↦ ⟨mgfIPlus_ofLp_eq_lam_integral_of_pos hlam h hu hv hdu hdv hΔInf
      (fun t ht ↦ (hne t ht i).1),
      mgfIMinus_ofLp_eq_lam_integral_of_pos hlam h hu hv hdu hdv hΔInf
      (fun t ht ↦ (hne t ht i).2)⟩
  have hI_nn : ∀ i : Fin d,
      0 ≤ (mgfIPlus X y lam u v).ofLp i ∧ 0 ≤ (mgfIMinus X y lam u v).ofLp i := fun i ↦ by
    rw [(hI_eq i).1, (hI_eq i).2]
    exact ⟨mul_nonneg hlam.le (setIntegral_nonneg measurableSet_Ici fun _ _ ↦ sq_nonneg _),
      mul_nonneg hlam.le (setIntegral_nonneg measurableSet_Ici fun _ _ ↦ sq_nonneg _)⟩
  have hBal : ∀ i : Fin d, (balancedness uInf vInf).ofLp i =
      (balancedness (u 0) (v 0)).ofLp i *
        Real.exp (-((mgfIPlus X y lam u v).ofLp i + (mgfIMinus X y lam u v).ofLp i)) :=
    fun i ↦ balancedness_limit_eq_mgf hlam h (hΔ 0 le_rfl) hu hv hdu hdv hΔInf i
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i hgrad ↦ ?_⟩
  · let A : ℝ := (wPlus (u 0) (v 0)).ofLp i ^ 2 * Real.exp (-2 * (mgfIPlus X y lam u v).ofLp i)
    let B : ℝ := (wMinus (u 0) (v 0)).ofLp i ^ 2 * Real.exp (-2 * (mgfIMinus X y lam u v).ofLp i)
    have hA_pos : 0 < A := mul_pos (sq_pos_iff.mpr (hne 0 le_rfl i).1) (Real.exp_pos _)
    have hB_pos : 0 < B := mul_pos (sq_pos_iff.mpr (hne 0 le_rfl i).2) (Real.exp_pos _)
    have hA_le : A ≤ (wPlus (u 0) (v 0)).ofLp i ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr (by linarith [(hI_nn i).1]))
    have hB_le : B ≤ (wMinus (u 0) (v 0)).ofLp i ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr (by linarith [(hI_nn i).2]))
    have hdiff_lt : |A - B| < max A B := by
      rcases le_total A B with hab | hba
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab), max_eq_right hab]; linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr hba), max_eq_left hba]; linarith
    have hwP_le : (wPlus (u 0) (v 0)).ofLp i ^ 2 ≤ 4 * initScale (u 0) (v 0) ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _)
        (abs_wPlus_ofLp_le_two_mul_initScale (u 0) (v 0) i) 2
      rw [sq_abs] at h1; linarith
    have hwM_le : (wMinus (u 0) (v 0)).ofLp i ^ 2 ≤ 4 * initScale (u 0) (v 0) ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _)
        (abs_wMinus_ofLp_le_two_mul_initScale (u 0) (v 0) i) 2
      rw [sq_abs] at h1; linarith
    have hmax_le : max A B ≤ 4 * initScale (u 0) (v 0) ^ 2 :=
      max_le (hA_le.trans hwP_le) (hB_le.trans hwM_le)
    rw [mgfPerturbedInit_ofLp, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    change (1 / 4 : ℝ) * |A - B| < initScale (u 0) (v 0) ^ 2
    linarith
  · rw [hBal i, (hI_eq i).1, (hI_eq i).2]
    congr 2; ring
  · rw [hBal i]
    have hexp_le :
        Real.exp (-((mgfIPlus X y lam u v).ofLp i + (mgfIMinus X y lam u v).ofLp i)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [(hI_nn i).1, (hI_nn i).2])
    exact mul_le_of_le_one_right (balancedness_nonneg _ _ _) hexp_le
  · have hintP_pos := integral_deriv_div_wPlus_sq_pos_of_grad_ne_zero hlam h hu hv hdu hdv hΔInf
      (fun t ht ↦ (hne t ht i).1) hgrad
    have hIP_pos : 0 < (mgfIPlus X y lam u v).ofLp i := by
      rw [(hI_eq i).1]; exact mul_pos hlam hintP_pos
    rw [hBal i]
    have hexp_lt :
        Real.exp (-((mgfIPlus X y lam u v).ofLp i + (mgfIMinus X y lam u v).ofLp i)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [hIP_pos, (hI_nn i).2])
    exact (mul_lt_mul_of_pos_left hexp_lt (hΔ 0 le_rfl i)).trans_eq (mul_one _)

/-- Combining Proposition 3 (`prop_small_lambda_of_zero_init`), boundedness, Theorem 1,
and Corollary 2 when $\theta_0 = 0$, $\Delta_{0, i} > 0$, and
$\lambda \le \frac{n}{\|y\|_2^2} \min_i \Delta_{0, i}$. -/
theorem cor_main_mgf_of_small_lambda {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hS : (interpolatorSet X y).Nonempty) {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v) (hθ₀ : predictor (u 0) (v 0) = 0)
    (hΔ₀ : ∀ i, 0 < (balancedness (u 0) (v 0)).ofLp i)
    (hbd : ∀ i, lam ≤ ((n : ℝ) / ∑ j, y j ^ 2) * (balancedness (u 0) (v 0)).ofLp i)
    (hbdd : ∃ R : ℝ, ∀ t ≥ 0, ‖u t‖ ≤ R ∧ ‖v t‖ ≤ R) :
    ∃ uInf vInf : EuclideanSpace ℝ (Fin d),
      Tendsto u atTop (𝓝 uInf) ∧
      Tendsto v atTop (𝓝 vInf) ∧
      predictor uInf vInf ∈ interpolatorSet X y ∧
      (∀ i, 0 < (balancedness uInf vInf).ofLp i) ∧
      (∀ i, |(mgfPerturbedInit X y lam u v).ofLp i| < (initScale (u 0) (v 0)) ^ 2) ∧
      (∀ i, (balancedness uInf vInf).ofLp i ≤ (balancedness (u 0) (v 0)).ofLp i) ∧
      (∀ i, (∃ t ≥ 0, (gradLeastSquaresLoss X y (predictor (u t) (v t))).ofLp i ≠ 0) →
        (balancedness uInf vInf).ofLp i < (balancedness (u 0) (v 0)).ofLp i) := by
  obtain ⟨c, hc, hΔ_lb⟩ := prop_small_lambda_of_zero_init hlam h hθ₀ hΔ₀ hbd
  have hΔ : ∀ t ≥ 0, ∀ i, 0 < (balancedness (u t) (v t)).ofLp i :=
    fun t ht i ↦ lt_of_lt_of_le hc (hΔ_lb t ht i)
  obtain ⟨uInf, vInf, hu, hv, hdu, hdv, _⟩ := mgf_converges_of_bounded hlam h hbdd
  have hΔInf : ∀ i, 0 < (balancedness uInf vInf).ofLp i := fun i ↦ by
    have hu_i := tendsto_euclidean_iff'.mp hu i
    have hv_i := tendsto_euclidean_iff'.mp hv i
    have hΔ_i : Tendsto (fun t ↦ (balancedness (u t) (v t)).ofLp i) atTop
        (𝓝 ((balancedness uInf vInf).ofLp i)) := by
      simp only [balancedness_ofLp]; exact ((hu_i.pow 2).sub (hv_i.pow 2)).abs
    have hc_le : c ≤ (balancedness uInf vInf).ofLp i :=
      ge_of_tendsto hΔ_i (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hΔ_lb t ht i)
    exact lt_of_lt_of_le hc hc_le
  have hmain := thm_main_mgf_general hlam hS h hu hv hΔInf
  have hcor := cor_main_mgf hlam h hΔ hu hv hΔInf
  exact ⟨uInf, vInf, hu, hv, hmain.1, hΔInf, hcor.1, hcor.2.2.1, hcor.2.2.2⟩

/-- **Verified Erratum Counterexample for Corollary 2 on $d = 2 > n = 1$**:
without a non-stationarity hypothesis, initialising MGF at an interpolator yields a constant
trajectory with $\Delta_t = \Delta_0 > 0$ for all $t \in [0, \infty]$ yet $\Delta_\infty =
\Delta_0$, violating strict $\Delta_\infty < \Delta_0$ in every coordinate. -/
theorem not_main_mgf_strict_of_interpolator_init :
    let X : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[(1 : ℝ), 1]
    let y : Fin 1 → ℝ := fun _ ↦ (2 : ℝ)
    let u₀ : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 1]
    let v₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
    let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ u₀
    let v : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ v₀
    IsDLNMGFSolution X y 1 u v ∧
      (∀ t ≥ 0, ∀ i, 0 < (balancedness (u t) (v t)).ofLp i) ∧
      Tendsto u atTop (𝓝 u₀) ∧
      Tendsto v atTop (𝓝 v₀) ∧
      (∀ i, 0 < (balancedness u₀ v₀).ofLp i) ∧
      ∀ i, ¬ (balancedness u₀ v₀).ofLp i < (balancedness (u 0) (v 0)).ofLp i := by
  intro X y u₀ v₀ u v
  have hgrad0 : gradLeastSquaresLoss X y (predictor u₀ v₀) = 0 := by
    ext i; fin_cases i <;>
      simp [X, y, u₀, v₀, gradLeastSquaresLoss_ofLp, PiLp.inner_apply, predictor_ofLp]
  have hz : ∀ t ≥ (0 : ℝ), gradLeastSquaresLoss X y (predictor (u t) (v t)) = 0 := fun _ _ ↦ by
    change gradLeastSquaresLoss X y (predictor u₀ v₀) = 0
    exact hgrad0
  have hsol : IsDLNMGFSolution X y 1 u v := by
    rw [isDLNMGFSolution_iff_coord]
    refine ⟨fun _ ↦ contDiff_const, fun _ ↦ contDiff_const, fun _ ↦ by simp [u],
      fun _ ↦ by simp [v], fun t ht _ ↦ ?_⟩
    rw [hz t ht]
    simp [u, v]
  have hpos : ∀ i : Fin 2, 0 < (balancedness u₀ v₀).ofLp i := fun i ↦ by
    fin_cases i
    · simp [u₀, v₀, balancedness_ofLp]; norm_num
    · simp [u₀, v₀, balancedness_ofLp]
  exact ⟨hsol, fun _ _ i ↦ hpos i, tendsto_const_nhds, tendsto_const_nhds, hpos, fun i ↦ by
    simp [u, v]⟩

/-- **Verified Erratum Counterexample for Corollary 3 on $d = 2 > n = 1$**:
without a non-stationarity condition, initialising SMGD at an interpolator yields a constant
positive-sign trajectory with $\Delta_\infty = \Delta_0 > 0$, violating strict $\Delta_\infty <
\Delta_0$ in every coordinate. -/
theorem not_main_mgd_strict_of_interpolator_init_dimTwo :
    let X : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[(1 : ℝ), 1]
    let y : Fin 1 → ℝ := fun _ ↦ (2 : ℝ)
    let B : ℕ → Finset (Fin 1) := fun _ ↦ Finset.univ
    let u₀ : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 1]
    let v₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
    let u : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ u₀
    let v : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ v₀
    IsSMGDTrajectory X y B (1 / 2) (1 / 2) u v ∧
      Tendsto u atTop (𝓝 u₀) ∧
      Tendsto v atTop (𝓝 v₀) ∧
      (∀ i, 0 < (balancedness u₀ v₀).ofLp i) ∧
      (∀ k i,
        0 < (wPlus (u k) (v k)).ofLp i * (wPlus (u 0) (v 0)).ofLp i ∧
        0 < (wMinus (u k) (v k)).ofLp i * (wMinus (u 0) (v 0)).ofLp i) ∧
      ∀ i, ¬ (balancedness u₀ v₀).ofLp i < (balancedness (u 0) (v 0)).ofLp i := by
  intro X y B u₀ v₀ u v
  have hgrad0 : gradBatchLoss X y Finset.univ (predictor u₀ v₀) = 0 := by
    ext i; fin_cases i <;>
      simp [X, y, u₀, v₀, gradBatchLoss_ofLp, PiLp.inner_apply, predictor_ofLp]
  have htraj : IsSMGDTrajectory X y B (1 / 2) (1 / 2) u v :=
    (isSMGDTrajectory_def X y B (1 / 2) (1 / 2) u v).mpr
      ⟨rfl, rfl, fun _ _ ↦ by
        dsimp [u, v, B]
        rw [hgrad0]
        simp⟩
  have hpos : ∀ i : Fin 2, 0 < (balancedness u₀ v₀).ofLp i := fun i ↦ by
    fin_cases i
    · simp [u₀, v₀, balancedness_ofLp]; norm_num
    · simp [u₀, v₀, balancedness_ofLp]
  have hsign : ∀ k (i : Fin 2),
      0 < (wPlus (u k) (v k)).ofLp i * (wPlus (u 0) (v 0)).ofLp i ∧
      0 < (wMinus (u k) (v k)).ofLp i * (wMinus (u 0) (v 0)).ofLp i := fun k i ↦ by
    fin_cases i
    · simp [u, v, u₀, v₀, wPlus_ofLp, wMinus_ofLp]; norm_num
    · simp [u, v, u₀, v₀, wPlus_ofLp, wMinus_ofLp]
  exact ⟨htraj, tendsto_const_nhds, tendsto_const_nhds, hpos, hsign, fun i ↦ by simp [u, v]⟩

end ContinuousNonVanishingCorollary

/-! ### 3. Appendix C.3 Generalisation Consequences -/

section GeneralisationConsequences

private lemma hyperbolicEntropy_ge_coord_of_nonneg {d : ℕ} {Δ : EuclideanSpace ℝ (Fin d)}
    (hΔ : ∀ i, 0 < Δ.ofLp i) (θ : EuclideanSpace ℝ (Fin d)) (i₀ : Fin d) :
    Optimization.hyperbolicEntropyCoord (Δ.ofLp i₀) (θ.ofLp i₀) ≤
      Optimization.hyperbolicEntropy Δ θ := by
  rw [Optimization.hyperbolicEntropy_def]
  exact Finset.single_le_sum
    (f := fun i ↦ Optimization.hyperbolicEntropyCoord (Δ.ofLp i) (θ.ofLp i))
    (fun i _ ↦ Optimization.hyperbolicEntropyCoord_nonneg (hΔ i) (θ.ofLp i))
    (Finset.mem_univ i₀)

private lemma tendsto_hyperbolicEntropyCoord_atTop_of_scale {θ : ℝ} (hθ : θ ≠ 0)
    {δ : ℝ → ℝ} (hpos : ∀ᶠ α in 𝓝[>] (0 : ℝ), 0 < δ α)
    (hub : ∃ C > 0, ∀ᶠ α in 𝓝[>] (0 : ℝ), δ α ≤ C * α ^ 2) :
    Tendsto (fun α : ℝ ↦ Optimization.hyperbolicEntropyCoord (δ α) θ) (𝓝[>] 0) atTop := by
  obtain ⟨C, _, hδ_le⟩ := hub
  have hlim_δ : Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, hpos⟩
    have hmul : Tendsto (fun α : ℝ ↦ C * α ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hsq : Tendsto (fun α : ℝ ↦ α ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using ((continuous_pow 2 : Continuous fun x : ℝ ↦ x ^ 2).tendsto 0).mono_left
          nhdsWithin_le_nhds
      simpa using hsq.const_mul C
    exact squeeze_zero' (hpos.mono fun _ h ↦ h.le) hδ_le hmul
  have hasymp := (Optimization.hyperbolicEntropyCoord_asymptotic hθ).comp hlim_δ
  have hlog_top : Tendsto (fun α : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 / δ α) * |θ|)
      (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun α : ℝ ↦ 1 / δ α) (𝓝[>] 0) atTop :=
      (tendsto_inv_nhdsGT_zero.comp hlim_δ).congr fun α ↦ (one_div (δ α)).symm
    have hlog := Real.tendsto_log_atTop.comp hinv
    exact (Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 1 / 2) hlog).atTop_mul_const
      (abs_pos.mpr hθ)
  have hprod := hasymp.pos_mul_atTop zero_lt_one hlog_top
  refine hprod.congr' ?_
  have hlt1 : ∀ᶠ α in 𝓝[>] (0 : ℝ), δ α < 1 :=
    hlim_δ.eventually (nhdsWithin_le_nhds (Iio_mem_nhds one_pos))
  filter_upwards [hpos, hlt1] with α hα_pos hα_lt1
  have hlog_pos : 0 < Real.log (1 / δ α) := Real.log_pos ((one_lt_div hα_pos).mpr hα_lt1)
  have hθ_pos : 0 < |θ| := abs_pos.mpr hθ
  have hden : (1 / 2 : ℝ) * Real.log (1 / δ α) * |θ| ≠ 0 := by positivity
  exact div_mul_cancel₀ _ hden

private lemma abs_hyperbolicBregmanDivCoord_sub_entropy_le {δ θStar θ₀ C : ℝ}
    (hδ : 0 < δ) (hδ_le : δ ≤ 1) (hC : 0 ≤ C) (hθ₀ : |θ₀| ≤ C * δ) :
    |Optimization.hyperbolicBregmanDivCoord δ θStar θ₀ -
        Optimization.hyperbolicEntropyCoord δ θStar| ≤
      (1 / 4 : ℝ) * (2 * C * Real.arsinh (2 * C) + 1) +
        (1 / 2 : ℝ) * Real.arsinh (2 * C) * (|θStar| + C) := by
  have hsub :
      Optimization.hyperbolicBregmanDivCoord δ θStar θ₀ -
          Optimization.hyperbolicEntropyCoord δ θStar =
        -(Optimization.hyperbolicEntropyCoord δ θ₀ +
          Optimization.gradHyperbolicEntropyCoord δ θ₀ * (θStar - θ₀)) := by
    rw [Optimization.hyperbolicBregmanDivCoord_def]; ring
  rw [hsub, abs_neg]
  have hθ₀_le_C : |θ₀| ≤ C := by nlinarith
  have hquot : |2 * θ₀ / δ| ≤ 2 * C := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hδ, div_le_iff₀ hδ]
    linarith
  have harsinh_nn : 0 ≤ Real.arsinh (2 * C) := Real.arsinh_nonneg_iff.mpr (by positivity)
  have harsinh_le : |Real.arsinh (2 * θ₀ / δ)| ≤ Real.arsinh (2 * C) :=
    abs_le.mpr ⟨by simpa using Real.arsinh_le_arsinh.mpr (abs_le.mp hquot).1,
      Real.arsinh_le_arsinh.mpr (abs_le.mp hquot).2⟩
  have hgrad_le : |Optimization.gradHyperbolicEntropyCoord δ θ₀| ≤
      (1 / 2 : ℝ) * Real.arsinh (2 * C) := by
    rw [Optimization.gradHyperbolicEntropyCoord_def, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hent_le : |Optimization.hyperbolicEntropyCoord δ θ₀| ≤
      (1 / 4 : ℝ) * (2 * C * Real.arsinh (2 * C) + 1) := by
    rw [abs_of_nonneg (Optimization.hyperbolicEntropyCoord_nonneg hδ θ₀),
      ← Optimization.hyperbolicEntropyCoord_abs δ θ₀, Optimization.hyperbolicEntropyCoord_def]
    have harsinh_abs : Real.arsinh (2 * |θ₀| / δ) ≤ Real.arsinh (2 * C) :=
      Real.arsinh_le_arsinh.mpr ((div_le_iff₀ hδ).mpr (by linarith))
    have harsinh_abs_nn : 0 ≤ Real.arsinh (2 * |θ₀| / δ) :=
      Real.arsinh_nonneg_iff.mpr (by positivity)
    have hterm1 : 2 * |θ₀| * Real.arsinh (2 * |θ₀| / δ) ≤ 2 * C * Real.arsinh (2 * C) := by
      nlinarith
    linarith [Real.sqrt_nonneg (4 * |θ₀| ^ 2 + δ ^ 2)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact add_le_add hent_le (mul_le_mul hgrad_le ((abs_sub _ _).trans (by linarith))
    (abs_nonneg _) (mul_nonneg (by norm_num) harsinh_nn))

/-- **Appendix C.3 Generalisation Consequences**: for fixed
$\theta^\star \neq 0$, if $\Delta(\alpha) > 0$ satisfies $c_1 \alpha^2 \le \Delta_i(\alpha) \le
c_2 \alpha^2$ and $|\theta_0(\alpha)_i| \le C \alpha^2$ as $\alpha \to 0^+$, then the
hyperbolic Bregman divergence $D_{\psi_{\Delta(\alpha)}}(\theta^\star, \theta_0(\alpha))$ is
asymptotically equivalent to $\psi_{\Delta(\alpha)}(\theta^\star)$. -/
theorem consequences_bregman_div_equiv_hyperbolicEntropy {d : ℕ}
    {θStar : EuclideanSpace ℝ (Fin d)} (hθ : ∃ i, θStar.ofLp i ≠ 0)
    {Δ θ₀ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hΔ_pos : ∀ᶠ α in 𝓝[>] (0 : ℝ), ∀ i, 0 < (Δ α).ofLp i)
    (hc₁ : ∃ c₁ > 0, ∀ᶠ α in 𝓝[>] (0 : ℝ), ∀ i, c₁ * α ^ 2 ≤ (Δ α).ofLp i)
    (hc₂ : ∃ c₂ > 0, ∀ᶠ α in 𝓝[>] (0 : ℝ), ∀ i, (Δ α).ofLp i ≤ c₂ * α ^ 2)
    (hθ₀ : ∃ C > 0, ∀ᶠ α in 𝓝[>] (0 : ℝ), ∀ i, |(θ₀ α).ofLp i| ≤ C * α ^ 2) :
    Asymptotics.IsEquivalent (𝓝[>] (0 : ℝ))
      (fun α ↦ Optimization.hyperbolicBregmanDiv (Δ α) θStar (θ₀ α))
      (fun α ↦ Optimization.hyperbolicEntropy (Δ α) θStar) := by
  obtain ⟨i₀, hi₀⟩ := hθ
  obtain ⟨c₁, hc₁_pos, hΔ_lb⟩ := hc₁
  obtain ⟨c₂, hc₂_pos, hΔ_ub⟩ := hc₂
  obtain ⟨C, hC_pos, hθ₀_ub⟩ := hθ₀
  let C' : ℝ := C / c₁
  have hC'_pos : 0 < C' := div_pos hC_pos hc₁_pos
  have hψ_top : Tendsto (fun α : ℝ ↦ Optimization.hyperbolicEntropy (Δ α) θStar)
      (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' (𝓝[>] 0) ?_
      (tendsto_hyperbolicEntropyCoord_atTop_of_scale hi₀
        (hΔ_pos.mono fun α hα ↦ hα i₀) ⟨c₂, hc₂_pos, hΔ_ub.mono fun α hα ↦ hα i₀⟩)
    filter_upwards [hΔ_pos] with α hα
    exact hyperbolicEntropy_ge_coord_of_nonneg hα θStar i₀
  have hΔ_tendsto_zero : ∀ i : Fin d, Tendsto (fun α : ℝ ↦ (Δ α).ofLp i) (𝓝[>] 0) (𝓝 0) := by
    intro i
    have hmul : Tendsto (fun α : ℝ ↦ c₂ * α ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hsq : Tendsto (fun α : ℝ ↦ α ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using ((continuous_pow 2 : Continuous fun x : ℝ ↦ x ^ 2).tendsto 0).mono_left
          nhdsWithin_le_nhds
      simpa using hsq.const_mul c₂
    exact squeeze_zero' (hΔ_pos.mono fun α hα ↦ (hα i).le) (hΔ_ub.mono fun α hα ↦ hα i) hmul
  have hΔ_le_one : ∀ᶠ α in 𝓝[>] (0 : ℝ), ∀ i, (Δ α).ofLp i ≤ 1 := by
    rw [eventually_all]
    intro i
    exact (hΔ_tendsto_zero i).eventually (Iic_mem_nhds one_pos)
  let M : ℝ := ∑ i : Fin d, ((1 / 4 : ℝ) * (2 * C' * Real.arsinh (2 * C') + 1) +
    (1 / 2 : ℝ) * Real.arsinh (2 * C') * (|θStar.ofLp i| + C'))
  have hM_nn : 0 ≤ M := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have harsinh_nn : 0 ≤ Real.arsinh (2 * C') := Real.arsinh_nonneg_iff.mpr (by positivity)
    positivity
  have hrem_bd : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      |Optimization.hyperbolicBregmanDiv (Δ α) θStar (θ₀ α) -
        Optimization.hyperbolicEntropy (Δ α) θStar| ≤ M := by
    filter_upwards [hΔ_pos, hΔ_le_one, hΔ_lb, hθ₀_ub] with α hpos hle1 hlb hθbd
    rw [Optimization.hyperbolicBregmanDiv_eq_sum, Optimization.hyperbolicEntropy_def,
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hθ_ratio : |(θ₀ α).ofLp i| ≤ C' * (Δ α).ofLp i := by
      have hα2 : α ^ 2 ≤ (Δ α).ofLp i / c₁ := (le_div_iff₀ hc₁_pos).mpr (by linarith [hlb i])
      calc |(θ₀ α).ofLp i| ≤ C * α ^ 2 := hθbd i
        _ ≤ C * ((Δ α).ofLp i / c₁) := mul_le_mul_of_nonneg_left hα2 hC_pos.le
        _ = C' * (Δ α).ofLp i := by dsimp [C']; ring
    exact abs_hyperbolicBregmanDivCoord_sub_entropy_le (hpos i) (hle1 i) hC'_pos.le hθ_ratio
  have hψ_pos : ∀ᶠ α in 𝓝[>] (0 : ℝ), 0 < Optimization.hyperbolicEntropy (Δ α) θStar :=
    hψ_top.eventually_gt_atTop 0
  have hψ_nz : ∀ᶠ α in 𝓝[>] (0 : ℝ), Optimization.hyperbolicEntropy (Δ α) θStar ≠ 0 :=
    hψ_pos.mono fun _ h ↦ h.ne'
  refine (Asymptotics.isEquivalent_iff_tendsto_one hψ_nz).mpr ?_
  have hdiv_zero : Tendsto
      (fun α : ℝ ↦ (Optimization.hyperbolicBregmanDiv (Δ α) θStar (θ₀ α) -
          Optimization.hyperbolicEntropy (Δ α) θStar) /
        Optimization.hyperbolicEntropy (Δ α) θStar)
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (tendsto_const_nhds.div_atTop hψ_top : Tendsto
          (fun α : ℝ ↦ M / Optimization.hyperbolicEntropy (Δ α) θStar) (𝓝[>] 0) (𝓝 0)))
    filter_upwards [hrem_bd, hψ_pos] with α hrem hψp
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hψp]
    exact div_le_div_of_nonneg_right hrem hψp.le
  have h1 : Tendsto
      (fun α : ℝ ↦ 1 + (Optimization.hyperbolicBregmanDiv (Δ α) θStar (θ₀ α) -
          Optimization.hyperbolicEntropy (Δ α) θStar) /
        Optimization.hyperbolicEntropy (Δ α) θStar)
      (𝓝[>] 0) (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hdiv_zero
  refine h1.congr' ?_
  filter_upwards [hψ_nz] with α hnz
  dsimp only [Pi.div_apply]
  field_simp [hnz]
  ring

/-- **Appendix C.3 MGF Generalisation Consequence**: along any family
of convergent MGF trajectories parameterised by initialisation scale $\alpha \to 0^+$ with
non-vanishing balancedness, if $\max(\|u_{\alpha, 0}\|_\infty, \|v_{\alpha, 0}\|_\infty) \le
C_0 \alpha$ and $\Delta_{\infty, i}(\alpha) \ge c_1 \alpha^2$, then for every nonzero vector
$\theta^\star$, the implicit-bias Bregman objective $D_{\psi_{\Delta_\infty}}(\theta^\star,
\tilde{\theta}_0)$ is asymptotically equivalent to $\psi_{\Delta_\infty}(\theta^\star)$. -/
theorem consequences_mgf_bregman_equiv_hyperbolicEntropy {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {u v : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} {uInf vInf : ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : ∀ᶠ α in 𝓝[>] (0 : ℝ), IsDLNMGFSolution X y lam (u α) (v α))
    (hΔ : ∀ᶠ α in 𝓝[>] (0 : ℝ), ∀ t ≥ 0, ∀ i, 0 < (balancedness (u α t) (v α t)).ofLp i)
    (hu : ∀ᶠ α in 𝓝[>] (0 : ℝ), Tendsto (u α) atTop (𝓝 (uInf α)))
    (hv : ∀ᶠ α in 𝓝[>] (0 : ℝ), Tendsto (v α) atTop (𝓝 (vInf α)))
    (hΔInf_pos : ∀ᶠ α in 𝓝[>] (0 : ℝ), ∀ i, 0 < (balancedness (uInf α) (vInf α)).ofLp i)
    (hinit : ∃ C₀ > 0, ∀ᶠ α in 𝓝[>] (0 : ℝ), initScale (u α 0) (v α 0) ≤ C₀ * α)
    (hΔInf_lb : ∃ c₁ > 0, ∀ᶠ α in 𝓝[>] (0 : ℝ),
      ∀ i, c₁ * α ^ 2 ≤ (balancedness (uInf α) (vInf α)).ofLp i)
    {θStar : EuclideanSpace ℝ (Fin d)} (hθ : ∃ i, θStar.ofLp i ≠ 0) :
    Asymptotics.IsEquivalent (𝓝[>] (0 : ℝ))
      (fun α ↦ Optimization.hyperbolicBregmanDiv (balancedness (uInf α) (vInf α)) θStar
        (mgfPerturbedInit X y lam (u α) (v α)))
      (fun α ↦ Optimization.hyperbolicEntropy (balancedness (uInf α) (vInf α)) θStar) := by
  obtain ⟨C₀, hC₀_pos, hinit_bd⟩ := hinit
  have hcor : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      (∀ i, |(mgfPerturbedInit X y lam (u α) (v α)).ofLp i| <
          (initScale (u α 0) (v α 0)) ^ 2) ∧
        (∀ i, (balancedness (uInf α) (vInf α)).ofLp i ≤
          (balancedness (u α 0) (v α 0)).ofLp i) := by
    filter_upwards [hsol, hΔ, hu, hv, hΔInf_pos] with α hs hΔα huα hvα hΔInfα
    have hmc := cor_main_mgf hlam hs hΔα huα hvα hΔInfα
    exact ⟨hmc.1, hmc.2.2.1⟩
  have hΔInf_ub : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      ∀ i, (balancedness (uInf α) (vInf α)).ofLp i ≤ 2 * C₀ ^ 2 * α ^ 2 := by
    filter_upwards [hcor, hinit_bd, self_mem_nhdsWithin] with α hc hi hα_pos i
    have hu_bd : |(u α 0).ofLp i| ≤ C₀ * α := (abs_u_le_initScale _ _ i).trans hi
    have hv_bd : |(v α 0).ofLp i| ≤ C₀ * α := (abs_v_le_initScale _ _ i).trans hi
    have hΔ0_bd : (balancedness (u α 0) (v α 0)).ofLp i ≤ 2 * C₀ ^ 2 * α ^ 2 := by
      rw [balancedness_ofLp]
      have hsq_u : (u α 0).ofLp i ^ 2 ≤ C₀ ^ 2 * α ^ 2 := by
        simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hu_bd 2
      have hsq_v : (v α 0).ofLp i ^ 2 ≤ C₀ ^ 2 * α ^ 2 := by
        simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hv_bd 2
      calc |(u α 0).ofLp i ^ 2 - (v α 0).ofLp i ^ 2|
          ≤ |(u α 0).ofLp i ^ 2| + |(v α 0).ofLp i ^ 2| := abs_sub _ _
        _ = (u α 0).ofLp i ^ 2 + (v α 0).ofLp i ^ 2 := by
            rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
        _ ≤ C₀ ^ 2 * α ^ 2 + C₀ ^ 2 * α ^ 2 := add_le_add hsq_u hsq_v
        _ = 2 * C₀ ^ 2 * α ^ 2 := by ring
    exact (hc.2 i).trans hΔ0_bd
  have hθ₀_ub : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      ∀ i, |(mgfPerturbedInit X y lam (u α) (v α)).ofLp i| ≤ C₀ ^ 2 * α ^ 2 := by
    filter_upwards [hcor, hinit_bd] with α hc hi i
    have hsc_sq : initScale (u α 0) (v α 0) ^ 2 ≤ C₀ ^ 2 * α ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (initScale_nonneg _ _) hi 2
    exact (hc.1 i).le.trans hsc_sq
  exact consequences_bregman_div_equiv_hyperbolicEntropy hθ hΔInf_pos hΔInf_lb
    ⟨2 * C₀ ^ 2, by positivity, hΔInf_ub⟩ ⟨C₀ ^ 2, by positivity, hθ₀_ub⟩

private lemma tendsto_log_one_div_nhdsGT_zero' :
    Tendsto (fun α : ℝ ↦ Real.log (1 / α)) (𝓝[>] 0) atTop :=
  (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).congr fun α ↦ by simp [one_div]

private lemma tendsto_arsinh_div_pow_div_log {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun α : ℝ ↦ Real.arsinh (c / α ^ k) / Real.log (1 / α)) (𝓝[>] 0) (𝓝 (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hinv_pow : Tendsto (fun α : ℝ ↦ c / α ^ k) (𝓝[>] 0) atTop := by
    have h1 := ((tendsto_pow_atTop hk).comp tendsto_inv_nhdsGT_zero).const_mul_atTop hc
    refine h1.congr fun α ↦ ?_
    simp [div_eq_mul_inv, inv_pow]
  have hars := Optimization.arsinh_asymptotic_atTop.comp hinv_pow
  have hlog_ratio :
      Tendsto (fun α : ℝ ↦ Real.log (c / α ^ k) / Real.log (1 / α)) (𝓝[>] 0) (𝓝 (k : ℝ)) := by
    have hsum : Tendsto (fun α : ℝ ↦ Real.log c / Real.log (1 / α) + (k : ℝ))
        (𝓝[>] 0) (𝓝 (0 + (k : ℝ))) :=
      (tendsto_const_nhds.div_atTop tendsto_log_one_div_nhdsGT_zero').add tendsto_const_nhds
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α ⟨hα0, hα1⟩
    have hlog1 : Real.log (1 / α) ≠ 0 := (Real.log_pos ((one_lt_div hα0).mpr hα1)).ne'
    have hlog_pow : Real.log (c / α ^ k) = Real.log c + (k : ℝ) * Real.log (1 / α) := by
      rw [show c / α ^ k = c * (1 / α) ^ k by simp [div_eq_mul_inv, inv_pow],
        Real.log_mul hc.ne' (pow_ne_zero k (one_div_pos.mpr hα0).ne'), Real.log_pow]
    rw [hlog_pow]; field_simp [hlog1]
  have hprod := hars.mul hlog_ratio
  rw [one_mul] at hprod
  have hgt1 : ∀ᶠ α : ℝ in 𝓝[>] 0, 1 < c / α ^ k := hinv_pow (Ioi_mem_atTop 1)
  refine hprod.congr' ?_
  filter_upwards [hgt1, Ioo_mem_nhdsGT zero_lt_one] with α hα_gt hα01
  have hlogc : Real.log (c / α ^ k) ≠ 0 := (Real.log_pos hα_gt).ne'
  dsimp only [Function.comp_def]
  field_simp [hlogc]

private lemma tendsto_hyperbolicEntropyCoord_pow_div_log {k : ℕ} (hk : k ≠ 0) (θ : ℝ) :
    Tendsto (fun α : ℝ ↦ Optimization.hyperbolicEntropyCoord (α ^ k) θ / Real.log (1 / α))
      (𝓝[>] 0) (𝓝 ((k : ℝ) / 2 * |θ|)) := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · rw [abs_zero, mul_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    rw [Optimization.hyperbolicEntropyCoord_zero (pow_pos hα k), zero_div]
  · have hpow_nhds : Tendsto (fun α : ℝ ↦ α ^ k) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa [zero_pow hk] using
          ((continuous_pow k : Continuous fun x : ℝ ↦ x ^ k).tendsto 0).mono_left
            nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
        exact pow_pos hα k
    have hasy := (Optimization.hyperbolicEntropyCoord_asymptotic hθ).comp hpow_nhds
    have hmul := hasy.const_mul ((k : ℝ) / 2 * |θ|)
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α ⟨hα0, hα1⟩
    have hlog1 : Real.log (1 / α) ≠ 0 := (Real.log_pos ((one_lt_div hα0).mpr hα1)).ne'
    have hlog_pow : Real.log (1 / α ^ k) = (k : ℝ) * Real.log (1 / α) := by
      rw [show (1 : ℝ) / α ^ k = (1 / α) ^ k by simp [one_div, inv_pow], Real.log_pow]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    have hθ_ne : |θ| ≠ 0 := abs_ne_zero.mpr hθ
    dsimp only [Function.comp_def]
    rw [hlog_pow]
    field_simp [hlog1, hk_ne, hθ_ne]

/-- **Verified Erratum Counterexample for Appendix C.3 without a Scale
Lower Bound**: for $d = 1$, $\theta^\star = 1$, $\Delta(\alpha) = \alpha^4$, and
$\theta_0(\alpha) = \alpha^2$, every stated upper-bound assumption of Appendix C.3 holds
($\Delta > 0$, $\Delta \le \alpha^2$, $|\theta_0| \le \alpha^2$, and $|\theta_0| / |\theta^\star|
\to 0$), yet $D_{\psi_\Delta}(\theta^\star, \theta_0) / \psi_\Delta(\theta^\star) \to 1 / 2$
and $D_{\psi_\Delta}(\theta^\star, \theta_0) \not\sim_{\alpha \to 0^+} \psi_\Delta(\theta^\star)$.
-/
theorem not_consequences_bregman_div_equiv_without_lower_bound :
    let θStar : EuclideanSpace ℝ (Fin 1) := !₂[(1 : ℝ)]
    let Δ : ℝ → EuclideanSpace ℝ (Fin 1) := fun α ↦ !₂[α ^ 4]
    let θ₀ : ℝ → EuclideanSpace ℝ (Fin 1) := fun α ↦ !₂[α ^ 2]
    (∃ i, θStar.ofLp i ≠ 0) ∧
      (∀ᶠ α in 𝓝[>] (0 : ℝ), ∀ i, 0 < (Δ α).ofLp i) ∧
      (∀ᶠ α in 𝓝[>] (0 : ℝ), ∀ i, (Δ α).ofLp i ≤ 1 * α ^ 2) ∧
      (∀ᶠ α in 𝓝[>] (0 : ℝ), ∀ i, |(θ₀ α).ofLp i| ≤ 1 * α ^ 2) ∧
      Tendsto (fun α ↦ |(θ₀ α).ofLp 0| / |θStar.ofLp 0|) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun α ↦ Optimization.hyperbolicBregmanDiv (Δ α) θStar (θ₀ α) /
        Optimization.hyperbolicEntropy (Δ α) θStar) (𝓝[>] 0) (𝓝 (1 / 2)) ∧
      ¬ Asymptotics.IsEquivalent (𝓝[>] (0 : ℝ))
        (fun α ↦ Optimization.hyperbolicBregmanDiv (Δ α) θStar (θ₀ α))
        (fun α ↦ Optimization.hyperbolicEntropy (Δ α) θStar) := by
  intro θStar Δ θ₀
  have hθ : ∃ i : Fin 1, θStar.ofLp i ≠ 0 := ⟨0, by simp [θStar]⟩
  have hΔ_pos : ∀ᶠ α in 𝓝[>] (0 : ℝ), ∀ i : Fin 1, 0 < (Δ α).ofLp i := by
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α) i
    fin_cases i; change 0 < α ^ 4; positivity
  have hΔ_ub : ∀ᶠ α in 𝓝[>] (0 : ℝ), ∀ i : Fin 1, (Δ α).ofLp i ≤ 1 * α ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α ⟨hα0, hα1⟩ i
    fin_cases i; change α ^ 4 ≤ 1 * α ^ 2
    have hα2_le : α ^ 2 ≤ 1 := by nlinarith
    calc α ^ 4 = α ^ 2 * α ^ 2 := by ring
      _ ≤ α ^ 2 * 1 := mul_le_mul_of_nonneg_left hα2_le (sq_nonneg α)
      _ = 1 * α ^ 2 := by ring
  have hθ₀_ub : ∀ᶠ α in 𝓝[>] (0 : ℝ), ∀ i : Fin 1, |(θ₀ α).ofLp i| ≤ 1 * α ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with α _ i
    fin_cases i; simp [θ₀, abs_of_nonneg (sq_nonneg α)]
  have hθ₀_ratio : Tendsto (fun α ↦ |(θ₀ α).ofLp 0| / |θStar.ofLp 0|) (𝓝[>] 0) (𝓝 0) := by
    have hsq : Tendsto (fun α : ℝ ↦ α ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_pow 2 : Continuous fun x : ℝ ↦ x ^ 2).tendsto 0).mono_left
        nhdsWithin_le_nhds
    refine hsq.congr fun α ↦ ?_
    simp [θ₀, θStar, abs_of_nonneg (sq_nonneg α)]
  have hent1 : Tendsto (fun α : ℝ ↦ Optimization.hyperbolicEntropyCoord (α ^ 4) 1 /
      Real.log (1 / α)) (𝓝[>] 0) (𝓝 2) := by
    convert tendsto_hyperbolicEntropyCoord_pow_div_log (k := 4) (by norm_num) 1 using 2
    norm_num
  have hars : Tendsto (fun α : ℝ ↦ Real.arsinh (2 / α ^ 2) / Real.log (1 / α))
      (𝓝[>] 0) (𝓝 2) := by
    simpa using tendsto_arsinh_div_pow_div_log (c := 2) (by norm_num) (k := 2) (by norm_num)
  have hent_α2 : Tendsto (fun α : ℝ ↦ Optimization.hyperbolicEntropyCoord (α ^ 4) (α ^ 2) /
      Real.log (1 / α)) (𝓝[>] 0) (𝓝 0) := by
    have hub : Tendsto (fun α : ℝ ↦
        (1 / 2 : ℝ) * α ^ 2 * (Real.arsinh (2 / α ^ 2) / Real.log (1 / α)) +
        (1 / 4 : ℝ) * α ^ 4 / Real.log (1 / α)) (𝓝[>] 0) (𝓝 0) := by
      have hα2 : Tendsto (fun α : ℝ ↦ α ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((continuous_pow 2 : Continuous fun x : ℝ ↦ x ^ 2).tendsto 0).mono_left
          nhdsWithin_le_nhds
      have hα4 : Tendsto (fun α : ℝ ↦ α ^ 4) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((continuous_pow 4 : Continuous fun x : ℝ ↦ x ^ 4).tendsto 0).mono_left
          nhdsWithin_le_nhds
      have h1 : Tendsto (fun α : ℝ ↦
          (1 / 2 : ℝ) * α ^ 2 * (Real.arsinh (2 / α ^ 2) / Real.log (1 / α)))
          (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * 0 * 2)) :=
        (tendsto_const_nhds.mul hα2).mul hars
      have h2 : Tendsto (fun α : ℝ ↦ (1 / 4 : ℝ) * α ^ 4 / Real.log (1 / α))
          (𝓝[>] 0) (𝓝 0) :=
        (tendsto_const_nhds.mul hα4).div_atTop tendsto_log_one_div_nhdsGT_zero'
      simpa using h1.add h2
    refine squeeze_zero' ?_ ?_ hub
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α ⟨hα0, hα1⟩
      have hlog : 0 < Real.log (1 / α) := Real.log_pos ((one_lt_div hα0).mpr hα1)
      exact div_nonneg (Optimization.hyperbolicEntropyCoord_nonneg (pow_pos hα0 4) (α ^ 2)) hlog.le
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α ⟨hα0, hα1⟩
      have hlog : 0 < Real.log (1 / α) := Real.log_pos ((one_lt_div hα0).mpr hα1)
      have hle : Optimization.hyperbolicEntropyCoord (α ^ 4) (α ^ 2) ≤
          (1 / 2 : ℝ) * α ^ 2 * Real.arsinh (2 / α ^ 2) + (1 / 4 : ℝ) * α ^ 4 := by
        rw [Optimization.hyperbolicEntropyCoord_def]
        have hquot : 2 * α ^ 2 / α ^ 4 = 2 / α ^ 2 := by
          have hαne : α ≠ 0 := hα0.ne'; field_simp
        rw [hquot]
        linarith [Real.sqrt_nonneg (4 * (α ^ 2) ^ 2 + (α ^ 4) ^ 2)]
      exact (div_le_div_of_nonneg_right hle hlog.le).trans_eq (by ring)
  have hlin_term : Tendsto (fun α : ℝ ↦
      (Optimization.gradHyperbolicEntropyCoord (α ^ 4) (α ^ 2) * (1 - α ^ 2)) / Real.log (1 / α))
      (𝓝[>] 0) (𝓝 1) := by
    have hα2 : Tendsto (fun α : ℝ ↦ (1 : ℝ) - α ^ 2) (𝓝[>] 0) (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (by
        simpa using ((continuous_pow 2 : Continuous fun x : ℝ ↦ x ^ 2).tendsto 0).mono_left
          nhdsWithin_le_nhds)
    have hprod := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (hars.mul hα2)
    rw [show (1 / 2 : ℝ) * (2 * (1 - 0)) = 1 by norm_num] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    rw [Optimization.gradHyperbolicEntropyCoord_def]
    have hquot : 2 * α ^ 2 / α ^ 4 = 2 / α ^ 2 := by
      have hαne : α ≠ 0 := hα.ne'; field_simp
    rw [hquot]; ring
  have hbreg : Tendsto (fun α : ℝ ↦
      Optimization.hyperbolicBregmanDiv (Δ α) θStar (θ₀ α) / Real.log (1 / α))
      (𝓝[>] 0) (𝓝 1) := by
    have hcomb := (hent1.sub hent_α2).sub hlin_term
    rw [show (2 : ℝ) - 0 - 1 = 1 by norm_num] at hcomb
    refine hcomb.congr fun α ↦ ?_
    simp only [Optimization.hyperbolicBregmanDiv_eq_sum, Optimization.hyperbolicBregmanDivCoord_def,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Δ, θStar, θ₀,
      Matrix.cons_val_zero]
    ring
  have hent_div : Tendsto (fun α : ℝ ↦
      Optimization.hyperbolicEntropy (Δ α) θStar / Real.log (1 / α)) (𝓝[>] 0) (𝓝 2) := by
    refine hent1.congr fun α ↦ ?_
    simp [Optimization.hyperbolicEntropy_def, Δ, θStar]
  have hdiv : Tendsto (fun α ↦ Optimization.hyperbolicBregmanDiv (Δ α) θStar (θ₀ α) /
      Optimization.hyperbolicEntropy (Δ α) θStar) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have hq := hbreg.div hent_div (by norm_num : (2 : ℝ) ≠ 0)
    refine hq.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α ⟨hα0, hα1⟩
    have hlog : Real.log (1 / α) ≠ 0 := (Real.log_pos ((one_lt_div hα0).mpr hα1)).ne'
    dsimp only [Pi.div_apply]
    field_simp [hlog]
  have hnot : ¬ Asymptotics.IsEquivalent (𝓝[>] (0 : ℝ))
      (fun α ↦ Optimization.hyperbolicBregmanDiv (Δ α) θStar (θ₀ α))
      (fun α ↦ Optimization.hyperbolicEntropy (Δ α) θStar) := by
    intro heq
    have hnz : ∀ᶠ α in 𝓝[>] (0 : ℝ), Optimization.hyperbolicEntropy (Δ α) θStar ≠ 0 := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α ⟨hα0, _⟩
      simp only [Optimization.hyperbolicEntropy_def, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Δ, θStar]
      exact (Optimization.hyperbolicEntropyCoord_pos_of_ne_zero (pow_pos hα0 4) one_ne_zero).ne'
    have h1 : (1 : ℝ) = 1 / 2 :=
      tendsto_nhds_unique ((Asymptotics.isEquivalent_iff_tendsto_one hnz).mp heq) hdiv
    norm_num at h1
  exact ⟨hθ, hΔ_pos, hΔ_ub, hθ₀_ub, hθ₀_ratio, hdiv, hnot⟩

/-- **Verified Erratum Counterexample for Appendix C.3 (`Continuous-Time_Theorems.tex:469`)**:
along an explicit constant interpolator MGF family with $d = 2 > n = 1$, $x_1 = (1, 1)$,
$y_1 = 1/100$, $\theta^\star = (1, -99/100) \in \mathcal{S}$, $|\tilde{\theta}_{0, i}| \le 1/100
< |\theta^\star_i|$, and $\Delta_\infty(\alpha) = (\alpha^2, \alpha^2) = O(\alpha^2)$, the
Bregman-to-entropy ratio converges to $99 / 199 \neq 1$, disproving the claim that
$|\tilde{\theta}_0| \ll |\theta^\star|$ suffices without $|\tilde{\theta}_0| = O(\Delta_\infty)$.
-/
theorem not_consequences_mgf_bregman_equiv_small_init_without_scale_bounds :
    let X : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[(1 : ℝ), 1]
    let y : Fin 1 → ℝ := fun _ ↦ (1 : ℝ) / 100
    let θStar : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), -99 / 100]
    let u₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun α ↦
      !₂[√((√((1 : ℝ) / 2500 + α ^ 4) + α ^ 2) / 2), α]
    let v₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun α ↦
      !₂[((1 : ℝ) / 100) / √((√((1 : ℝ) / 2500 + α ^ 4) + α ^ 2) / 2), 0]
    let u : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun α _ ↦ u₀ α
    let v : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun α _ ↦ v₀ α
    θStar ∈ interpolatorSet X y ∧
      (∀ α > (0 : ℝ),
        IsDLNMGFSolution X y 1 (u α) (v α) ∧
        (∀ t ≥ 0, ∀ i, 0 < (balancedness (u α t) (v α t)).ofLp i) ∧
        Tendsto (u α) atTop (𝓝 (u₀ α)) ∧
        Tendsto (v α) atTop (𝓝 (v₀ α)) ∧
        balancedness (u₀ α) (v₀ α) = !₂[α ^ 2, α ^ 2] ∧
        (∀ i, |(mgfPerturbedInit X y 1 (u α) (v α)).ofLp i| ≤ 1 / 100 ∧
          |(mgfPerturbedInit X y 1 (u α) (v α)).ofLp i| < |θStar.ofLp i|)) ∧
      Tendsto (fun α ↦ Optimization.hyperbolicBregmanDiv (balancedness (u₀ α) (v₀ α)) θStar
          (mgfPerturbedInit X y 1 (u α) (v α)) /
        Optimization.hyperbolicEntropy (balancedness (u₀ α) (v₀ α)) θStar)
        (𝓝[>] 0) (𝓝 (99 / 199)) ∧
      ¬ Asymptotics.IsEquivalent (𝓝[>] (0 : ℝ))
        (fun α ↦ Optimization.hyperbolicBregmanDiv (balancedness (u₀ α) (v₀ α)) θStar
          (mgfPerturbedInit X y 1 (u α) (v α)))
        (fun α ↦ Optimization.hyperbolicEntropy (balancedness (u₀ α) (v₀ α)) θStar) := by
  intro X y θStar u₀ v₀ u v
  have hStar : θStar ∈ interpolatorSet X y := by
    rw [mem_interpolatorSet_iff]
    intro i; fin_cases i
    simp [X, y, θStar, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  have hbal_eq : ∀ α > (0 : ℝ), balancedness (u₀ α) (v₀ α) = !₂[α ^ 2, α ^ 2] := fun α hα ↦ by
    let s : ℝ := √((1 : ℝ) / 2500 + α ^ 4)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hs_sq : s ^ 2 = (1 : ℝ) / 2500 + α ^ 4 := Real.sq_sqrt (by positivity)
    have ha_pos : 0 < (s + α ^ 2) / 2 := by positivity
    have hu0_sq : (u₀ α).ofLp 0 ^ 2 = (s + α ^ 2) / 2 := by
      change (√((s + α ^ 2) / 2)) ^ 2 = (s + α ^ 2) / 2
      exact Real.sq_sqrt ha_pos.le
    have hv0_sq : (v₀ α).ofLp 0 ^ 2 = (s - α ^ 2) / 2 := by
      change (((1 : ℝ) / 100) / √((s + α ^ 2) / 2)) ^ 2 = (s - α ^ 2) / 2
      rw [div_pow, Real.sq_sqrt ha_pos.le]
      have hne : s + α ^ 2 ≠ 0 := by linarith
      field_simp [hne]
      linarith
    ext i; fin_cases i
    · rw [balancedness_ofLp]
      change |(u₀ α).ofLp 0 ^ 2 - (v₀ α).ofLp 0 ^ 2| = α ^ 2
      rw [hu0_sq, hv0_sq, show (s + α ^ 2) / 2 - (s - α ^ 2) / 2 = α ^ 2 by ring,
        abs_of_nonneg (sq_nonneg α)]
    · simp [balancedness_ofLp, u₀, v₀, abs_of_nonneg (sq_nonneg α)]
  have hpred_eq : ∀ α > (0 : ℝ), predictor (u₀ α) (v₀ α) = !₂[(1 : ℝ) / 100, 0] := fun α hα ↦ by
    have ha_pos : 0 < (√((1 : ℝ) / 2500 + α ^ 4) + α ^ 2) / 2 := by
      have : 0 < √((1 : ℝ) / 2500 + α ^ 4) := Real.sqrt_pos.mpr (by positivity)
      positivity
    have hrt : √((√((1 : ℝ) / 2500 + α ^ 4) + α ^ 2) / 2) ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
    ext i; fin_cases i
    · simp only [predictor_ofLp, u₀, v₀]
      exact mul_div_cancel₀ _ hrt
    · simp [predictor_ofLp, u₀, v₀]
  have hsol_of_pos : ∀ α > (0 : ℝ), IsDLNMGFSolution X y 1 (u α) (v α) := fun α hα ↦ by
    have hgrad0 : gradLeastSquaresLoss X y (predictor (u₀ α) (v₀ α)) = 0 := by
      rw [hpred_eq α hα]
      ext i; fin_cases i <;>
        simp [gradLeastSquaresLoss_ofLp, X, y, PiLp.inner_apply, Fin.sum_univ_two]
    rw [isDLNMGFSolution_iff_coord]
    refine ⟨fun _ ↦ contDiff_const, fun _ ↦ contDiff_const, fun _ ↦ by simp [u],
      fun _ ↦ by simp [v], fun t _ _ ↦ ?_⟩
    change 1 * deriv (deriv fun _ ↦ (u₀ α).ofLp _) t + deriv (fun _ ↦ (u₀ α).ofLp _) t +
        (gradLeastSquaresLoss X y (predictor (u₀ α) (v₀ α))).ofLp _ * (v₀ α).ofLp _ = 0 ∧
      1 * deriv (deriv fun _ ↦ (v₀ α).ofLp _) t + deriv (fun _ ↦ (v₀ α).ofLp _) t +
        (gradLeastSquaresLoss X y (predictor (u₀ α) (v₀ α))).ofLp _ * (u₀ α).ofLp _ = 0
    rw [hgrad0]
    simp
  have hinit_eq : ∀ α > (0 : ℝ), mgfPerturbedInit X y 1 (u α) (v α) = !₂[(1 : ℝ) / 100, 0] :=
    fun α hα ↦ by
    have hsol := hsol_of_pos α hα
    have hpos : ∀ i : Fin 2, 0 < (balancedness (u₀ α) (v₀ α)).ofLp i := fun i ↦ by
      rw [hbal_eq α hα]; fin_cases i <;> simp [sq_pos_iff.mpr hα.ne']
    have hΔ : ∀ t ≥ 0, ∀ i, 0 < (balancedness (u α t) (v α t)).ofLp i := fun _ _ i ↦ hpos i
    have hdu0 : Tendsto (deriv (u α)) atTop (𝓝 0) := by simp [u]
    have hdv0 : Tendsto (deriv (v α)) atTop (𝓝 0) := by simp [v]
    have hI_zero : ∀ i : Fin 2,
        (mgfIPlus X y 1 (u α) (v α)).ofLp i = 0 ∧
        (mgfIMinus X y 1 (u α) (v α)).ofLp i = 0 := fun i ↦ by
      have hwP_ne : ∀ t ≥ 0, (wPlus (u α t) (v α t)).ofLp i ≠ 0 := fun t ht ↦
        (wPlus_wMinus_ne_zero_of_balancedness_pos (hΔ t ht i)).1
      have hwM_ne : ∀ t ≥ 0, (wMinus (u α t) (v α t)).ofLp i ≠ 0 := fun t ht ↦
        (wPlus_wMinus_ne_zero_of_balancedness_pos (hΔ t ht i)).2
      rw [mgfIPlus_ofLp_eq_lam_integral_of_pos one_pos hsol tendsto_const_nhds tendsto_const_nhds
          hdu0 hdv0 hpos hwP_ne,
        mgfIMinus_ofLp_eq_lam_integral_of_pos one_pos hsol tendsto_const_nhds tendsto_const_nhds
          hdu0 hdv0 hpos hwM_ne]
      have hzwP : (fun s ↦ (wPlus (u α s) (v α s)).ofLp i) =
          fun _ ↦ (wPlus (u₀ α) (v₀ α)).ofLp i := funext fun _ ↦ rfl
      have hzwM : (fun s ↦ (wMinus (u α s) (v α s)).ofLp i) =
          fun _ ↦ (wMinus (u₀ α) (v₀ α)).ofLp i := funext fun _ ↦ rfl
      rw [hzwP, hzwM]
      simp
    ext i
    rw [mgfPerturbedInit_ofLp, (hI_zero i).1, (hI_zero i).2]
    have h14 : (1 / 4 : ℝ) * ((wPlus (u α 0) (v α 0)).ofLp i ^ 2 * Real.exp (-2 * 0) -
        (wMinus (u α 0) (v α 0)).ofLp i ^ 2 * Real.exp (-2 * 0)) =
        (predictor (u₀ α) (v₀ α)).ofLp i := by
      simp [u, v, wPlus_ofLp, wMinus_ofLp, predictor_ofLp]; ring
    rw [h14, hpred_eq α hα]
  have htraj : ∀ α > (0 : ℝ),
      IsDLNMGFSolution X y 1 (u α) (v α) ∧
      (∀ t ≥ 0, ∀ i, 0 < (balancedness (u α t) (v α t)).ofLp i) ∧
      Tendsto (u α) atTop (𝓝 (u₀ α)) ∧
      Tendsto (v α) atTop (𝓝 (v₀ α)) ∧
      balancedness (u₀ α) (v₀ α) = !₂[α ^ 2, α ^ 2] ∧
      (∀ i, |(mgfPerturbedInit X y 1 (u α) (v α)).ofLp i| ≤ 1 / 100 ∧
        |(mgfPerturbedInit X y 1 (u α) (v α)).ofLp i| < |θStar.ofLp i|) := fun α hα ↦ by
    have hpos : ∀ i : Fin 2, 0 < (balancedness (u₀ α) (v₀ α)).ofLp i := fun i ↦ by
      rw [hbal_eq α hα]; fin_cases i <;> simp [sq_pos_iff.mpr hα.ne']
    refine ⟨hsol_of_pos α hα, fun _ _ i ↦ hpos i, tendsto_const_nhds, tendsto_const_nhds,
      hbal_eq α hα, fun i ↦ ?_⟩
    rw [hinit_eq α hα]
    fin_cases i
    · simp [θStar]; norm_num
    · simp [θStar]
  have hent_lim : Tendsto (fun α : ℝ ↦
      Optimization.hyperbolicEntropy (balancedness (u₀ α) (v₀ α)) θStar / Real.log (1 / α))
      (𝓝[>] 0) (𝓝 (199 / 100)) := by
    have h0 := tendsto_hyperbolicEntropyCoord_pow_div_log (k := 2) (by norm_num) (1 : ℝ)
    have h1 := tendsto_hyperbolicEntropyCoord_pow_div_log (k := 2) (by norm_num) (-99 / 100 : ℝ)
    have hsum : Tendsto (fun α ↦ Optimization.hyperbolicEntropyCoord (α ^ 2) 1 / Real.log (1 / α) +
        Optimization.hyperbolicEntropyCoord (α ^ 2) (-99 / 100) / Real.log (1 / α))
        (𝓝[>] 0) (𝓝 (199 / 100)) := by
      convert h0.add h1 using 2; norm_num
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    rw [hbal_eq α hα, Optimization.hyperbolicEntropy_def, Fin.sum_univ_two]
    simp only [θStar, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hars_lin : Tendsto (fun α : ℝ ↦
      (Optimization.gradHyperbolicEntropyCoord (α ^ 2) (1 / 100) * (1 - 1 / 100)) /
        Real.log (1 / α)) (𝓝[>] 0) (𝓝 (99 / 100)) := by
    have hars := tendsto_arsinh_div_pow_div_log (c := (1 : ℝ) / 50) (by norm_num)
      (k := 2) (by norm_num)
    have hmul : Tendsto (fun α : ℝ ↦
        ((1 / 2 : ℝ) * (1 - 1 / 100)) * (Real.arsinh ((1 / 50) / α ^ 2) / Real.log (1 / α)))
        (𝓝[>] 0) (𝓝 (99 / 100)) := by
      convert hars.const_mul ((1 / 2 : ℝ) * (1 - 1 / 100)) using 2; norm_num
    refine hmul.congr fun α ↦ ?_
    rw [Optimization.gradHyperbolicEntropyCoord_def]
    rw [show 2 * ((1 : ℝ) / 100) / α ^ 2 = ((1 : ℝ) / 50) / α ^ 2 by ring]
    ring
  have hbreg_lim : Tendsto (fun α : ℝ ↦
      Optimization.hyperbolicBregmanDiv (balancedness (u₀ α) (v₀ α)) θStar
        (mgfPerturbedInit X y 1 (u α) (v α)) / Real.log (1 / α))
      (𝓝[>] 0) (𝓝 (99 / 100)) := by
    have h0a := tendsto_hyperbolicEntropyCoord_pow_div_log (k := 2) (by norm_num) (1 : ℝ)
    have h0b := tendsto_hyperbolicEntropyCoord_pow_div_log (k := 2) (by norm_num) (1 / 100 : ℝ)
    have h1 := tendsto_hyperbolicEntropyCoord_pow_div_log (k := 2) (by norm_num) (-99 / 100 : ℝ)
    have hcomb : Tendsto (fun α ↦
        (Optimization.hyperbolicEntropyCoord (α ^ 2) 1 / Real.log (1 / α) -
          Optimization.hyperbolicEntropyCoord (α ^ 2) (1 / 100) / Real.log (1 / α) -
          Optimization.gradHyperbolicEntropyCoord (α ^ 2) (1 / 100) * (1 - 1 / 100) /
            Real.log (1 / α)) +
          Optimization.hyperbolicEntropyCoord (α ^ 2) (-99 / 100) / Real.log (1 / α))
        (𝓝[>] 0) (𝓝 (99 / 100)) := by
      convert ((h0a.sub h0b).sub hars_lin).add h1 using 2; norm_num
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    rw [hbal_eq α hα, hinit_eq α hα, Optimization.hyperbolicBregmanDiv_eq_sum, Fin.sum_univ_two]
    simp only [Optimization.hyperbolicBregmanDivCoord_def, θStar,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Optimization.hyperbolicEntropyCoord_zero (pow_pos hα 2),
      Optimization.gradHyperbolicEntropyCoord_zero]
    ring
  have hdiv : Tendsto (fun α ↦ Optimization.hyperbolicBregmanDiv (balancedness (u₀ α) (v₀ α)) θStar
      (mgfPerturbedInit X y 1 (u α) (v α)) /
      Optimization.hyperbolicEntropy (balancedness (u₀ α) (v₀ α)) θStar)
      (𝓝[>] 0) (𝓝 (99 / 199)) := by
    have hq := hbreg_lim.div hent_lim (by norm_num : (199 / 100 : ℝ) ≠ 0)
    rw [show (99 / 100 : ℝ) / (199 / 100) = 99 / 199 by norm_num] at hq
    refine hq.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α ⟨hα0, hα1⟩
    have hlog : Real.log (1 / α) ≠ 0 := (Real.log_pos ((one_lt_div hα0).mpr hα1)).ne'
    dsimp only [Pi.div_apply]
    field_simp [hlog]
  have hnot : ¬ Asymptotics.IsEquivalent (𝓝[>] (0 : ℝ))
      (fun α ↦ Optimization.hyperbolicBregmanDiv (balancedness (u₀ α) (v₀ α)) θStar
        (mgfPerturbedInit X y 1 (u α) (v α)))
      (fun α ↦ Optimization.hyperbolicEntropy (balancedness (u₀ α) (v₀ α)) θStar) := by
    intro heq
    have hθStar_ne : θStar ≠ 0 := fun h ↦ by
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h
      simp [θStar] at h0
    have hnz : ∀ᶠ α in 𝓝[>] (0 : ℝ),
        Optimization.hyperbolicEntropy (balancedness (u₀ α) (v₀ α)) θStar ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      rw [hbal_eq α hα]
      exact (Optimization.hyperbolicEntropy_pos_of_ne_zero
        (fun i ↦ by fin_cases i <;> simp [sq_pos_iff.mpr hα.ne']) hθStar_ne).ne'
    have h1 : (1 : ℝ) = 99 / 199 :=
      tendsto_nhds_unique ((Asymptotics.isEquivalent_iff_tendsto_one hnz).mp heq) hdiv
    norm_num at h1
  exact ⟨hStar, htraj, hdiv, hnot⟩

end GeneralisationConsequences

end Papers.arxiv_2403_05293
