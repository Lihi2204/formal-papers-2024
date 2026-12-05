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

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2406_00852.HalpernConvergence

import PaperLib.Optimization.MonotoneEquation.SuzukiPolyak
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Tikhonov Regularization of Monotone Operator Flows: Averaged Operators, BCM, and Kim's APPM

Extension of the Halpern discretization and convergence-rate theory to $\theta$-averaged operators
via $\lambda$-relaxation, unconditional strong convergence for strict relaxation
$0 < \lambda < 1 / \theta$ under `IsHalpernStepSeq` alone, transfer of convergence and explicit
rates to the Boț–Csetnek–Meier (BCM) minimum-norm fixed-point scheme (together with a
counterexample at the endpoint $\lambda = 1 / \theta$ when bounded variation of $\beta_k$ is
omitted), and infinite-dimensional Hilbert-space strong convergence and $O(1 / k)$ rates for Kim's
Accelerated Proximal Point Method (APPM) applied to maximally monotone operators for Radu Ioan Boț
and Dang-Khoa Nguyen, *Tikhonov regularization of monotone operator flows not only ensures strong
convergence of the trajectories but also speeds up the vanishing of the residuals*
(`arXiv:2406.00852`, `main.tex`, Section 4.3).

All Hilbert-space theorems are proved on arbitrary real Hilbert spaces
`{H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]` under standard
Lean axioms, accompanied by a concrete non-vacuity witness on $\ell^2(\mathbb{N})$.

## Main declarations

- **Relaxed Halpern iteration for $\theta$-averaged operators**:
  `averaged_halpern_tendsto_of_Icc_summable_diff`, `averaged_halpern_tendsto_of_bv_or_ratio`,
  `averaged_halpern_rpow_rates_and_tendsto`, `averaged_halpern_inv_linear_rates_and_tendsto`,
  `averaged_halpern_tendsto_of_lt_inv_theta_of_Ico`, `averaged_halpern_tendsto_of_lt_inv_theta`.
- **Boț–Csetnek–Meier iteration and endpoint counterexample**:
  `bcmIter_vel_le`, `bcmIter_residual_le`, `bcmIter_tendsto_of_summable_diff`,
  `bcmIter_tendsto_of_lt_inv_theta`, `bcmIter_inv_linear_rates_and_tendsto`,
  `bcmIter_endpoint_not_convergent_counterexample`, `bcmIter_beta_eq_one_witness`.
- **Kim's Accelerated Proximal Point Method and $\ell^2(\mathbb{N})$ witness**:
  `isThetaAveraged_one_half_resolvent`, `kimAPPM_lieder_vel_sq_le`, `kimAPPM_rates_and_tendsto`,
  `discrete_lp_nat_two_nonvacuity_witness`.

## Source correspondence

Anchored to `main.tex` (`\label{subsec43}`):

- `\label{algo:Tikhonov}`: `averaged_halpern_tendsto_of_Icc_summable_diff`,
  `averaged_halpern_tendsto_of_bv_or_ratio`, `averaged_halpern_rpow_rates_and_tendsto`,
  `averaged_halpern_inv_linear_rates_and_tendsto`.
- `\label{strongconvergenceaveraged}`, `\label{suff:bnd}`:
  `averaged_halpern_tendsto_of_lt_inv_theta_of_Ico`, `averaged_halpern_tendsto_of_lt_inv_theta`.
- `\label{rmk:bcm}`, `\label{algo:BCM}`, `\label{algo:BCM-H}`: `bcmIter_vel_le`,
  `bcmIter_residual_le`, `bcmIter_tendsto_of_summable_diff`, `bcmIter_tendsto_of_lt_inv_theta`,
  `bcmIter_inv_linear_rates_and_tendsto`, `bcmIter_endpoint_not_convergent_counterexample`,
  `bcmIter_beta_eq_one_witness`.
- `\label{rmk:Kim}`, `\label{algo:APPM}`: `isThetaAveraged_one_half_resolvent`,
  `kimAPPM_lieder_vel_sq_le`, `kimAPPM_rates_and_tendsto`,
  `discrete_lp_nat_two_nonvacuity_witness`.

See `README.md#formalization-notes` for notes on Remark 4.9 (`bcmIter_tendsto_of_lt_inv_theta`
and `bcmIter_endpoint_not_convergent_counterexample`).
-/

public section

namespace Papers.arxiv_2406_00852

open Asymptotics Bornology Filter Finset Function MonotoneEquation MonotoneOperator Set
open scoped Topology InnerProductSpace NNReal ENNReal

/-! ### Section 4.3: Relaxed Halpern Iteration for Averaged Operators -/

section AveragedHalpern

private lemma norm_sub_eq_inv_mul_norm_sub_relaxedOp
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {lam : ℝ} (hlam : 0 < lam)
    (T : E → E) (u : E) :
    ‖u - T u‖ = lam⁻¹ * ‖u - relaxedOp lam T u‖ := by
  rw [sub_relaxedOp_eq, norm_smul, Real.norm_of_nonneg hlam.le, inv_mul_cancel_left₀ hlam.ne']

private lemma relaxedOp_lip_and_fixedPoints
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {θ lam : ℝ} {T : E → E}
    (hT : IsThetaAveraged θ T) (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / θ) :
    LipschitzWith 1 (relaxedOp lam T) ∧
      Function.fixedPoints (relaxedOp lam T) = Function.fixedPoints T :=
  ⟨hT.lipschitzWith_one_relaxedOp hlam_pos.le hlam_le, fixedPoints_relaxedOp hlam_pos.ne' T⟩

private lemma residual_isBigO_of_relaxedOp
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {lam : ℝ} (hlam : 0 < lam)
    (T : E → E) {u : ℕ → E} {g : ℕ → ℝ}
    (h : (fun k ↦ ‖u k - relaxedOp lam T (u k)‖) =O[atTop] g) :
    (fun k ↦ ‖u k - T (u k)‖) =O[atTop] g :=
  (h.const_mul_left lam⁻¹).congr'
    (Eventually.of_forall fun k ↦ (norm_sub_eq_inv_mul_norm_sub_relaxedOp hlam T (u k)).symm)
    EventuallyEq.rfl

/-- **Strong convergence of the relaxed Halpern iteration under bounded variation** for
generalized step sequences $\alpha_k \in [0, 1]$ with $\alpha_k \to 0$, $\sum_k \alpha_k = +\infty$,
and $\sum_k |\alpha_{k+1} - \alpha_k| < +\infty$ ($0 < \lambda \le 1 / \theta$). -/
theorem averaged_halpern_tendsto_of_Icc_summable_diff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {θ lam : ℝ} {T : H → H} (hT : IsThetaAveraged θ T) (hne : (Function.fixedPoints T).Nonempty)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / θ) (v : H) {α : ℕ → ℝ}
    (hα_Icc : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1) (hα_zero : Tendsto α atTop (𝓝 0))
    (hα_div : ¬ Summable α) (x₀ : H) (hbv : Summable (fun k ↦ |α (k + 1) - α k|)) :
    let x := halpernIter (relaxedOp lam T) v α x₀
    Tendsto (fun k ↦ ‖x k - T (x k)‖) atTop (𝓝 0) ∧
      Tendsto x atTop (𝓝 (Metric.nearestPointProj (Function.fixedPoints T) v)) := by
  intro x
  obtain ⟨hS_lip, hfix⟩ := relaxedOp_lip_and_fixedPoints hT hlam_pos hlam_le
  obtain ⟨hres_S, hconv⟩ := halpern_tendsto_residual_zero_and_nearestPointProj_of_Icc_summable_diff
    hS_lip (hfix.symm ▸ hne) v hα_Icc hα_zero hα_div x₀ hbv
  have hscale := hres_S.const_mul lam⁻¹
  rw [mul_zero] at hscale
  exact ⟨hscale.congr fun k ↦ (norm_sub_eq_inv_mul_norm_sub_relaxedOp hlam_pos T (x k)).symm,
    hfix ▸ hconv⟩

/-- **Strong convergence of the relaxed Halpern iteration for $\theta$-averaged operators** under
bounded variation or vanishing relative step differences ($0 < \lambda \le 1 / \theta$):
$\|x_k - T(x_k)\| \to 0$ and $x_k \to \pi_{\mathrm{Fix}\,T}(v)$ strongly. -/
theorem averaged_halpern_tendsto_of_bv_or_ratio
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {θ lam : ℝ} {T : H → H} (hT : IsThetaAveraged θ T) (hne : (Function.fixedPoints T).Nonempty)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / θ) (v : H) {α : ℕ → ℝ} (hα : IsHalpernStepSeq α)
    (x₀ : H) (hcond : Summable (fun k ↦ |α (k + 1) - α k|) ∨
      Tendsto (fun k ↦ |α (k + 1) - α k| / α (k + 1)) atTop (𝓝 0)) :
    let x := halpernIter (relaxedOp lam T) v α x₀
    Tendsto (fun k ↦ ‖x k - T (x k)‖) atTop (𝓝 0) ∧
      Tendsto x atTop (𝓝 (Metric.nearestPointProj (Function.fixedPoints T) v)) := by
  intro x
  obtain ⟨hS_lip, hfix⟩ := relaxedOp_lip_and_fixedPoints hT hlam_pos hlam_le
  obtain ⟨hres_S, hconv⟩ := halpern_tendsto_residual_zero_and_nearestPointProj hS_lip
    (hfix.symm ▸ hne) v hα x₀ hcond
  have hscale := hres_S.const_mul lam⁻¹
  rw [mul_zero] at hscale
  exact ⟨hscale.congr fun k ↦ (norm_sub_eq_inv_mul_norm_sub_relaxedOp hlam_pos T (x k)).symm,
    hfix ▸ hconv⟩

/-- **Power-law convergence rates and strong convergence for the relaxed Halpern iteration** of a
$\theta$-averaged operator ($0 < q < 1$, $0 < \lambda \le 1 / \theta$). -/
theorem averaged_halpern_rpow_rates_and_tendsto
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {θ lam : ℝ} {T : H → H} (hT : IsThetaAveraged θ T) (hne : (Function.fixedPoints T).Nonempty)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / θ) (v x₀ : H)
    {q α b : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hα : 1 < α) (hb : 0 < b) (hαb : α - 1 < b ^ q) :
    let x := halpernIter (relaxedOp lam T) v (fun k : ℕ ↦ (α - 1) / ((k : ℝ) + b) ^ q) x₀
    ((fun k : ℕ ↦ ‖x (k + 1) - x k‖) =O[atTop] (fun k : ℕ ↦ 1 / ((k : ℝ) + b + 1))) ∧
      ((fun k : ℕ ↦ ‖x (k + 1) - T (x (k + 1))‖) =O[atTop]
        (fun k : ℕ ↦ 1 / ((k : ℝ) + b) ^ q)) ∧
      Tendsto x atTop (𝓝 (Metric.nearestPointProj (Function.fixedPoints T) v)) := by
  intro x
  obtain ⟨hS_lip, hfix⟩ := relaxedOp_lip_and_fixedPoints hT hlam_pos hlam_le
  obtain ⟨hvel, hres_S, hconv⟩ := halpern_rpow_rates_and_tendsto hS_lip (hfix.symm ▸ hne)
    v x₀ hq₀ hq₁ hα hb hαb
  exact ⟨hvel, residual_isBigO_of_relaxedOp hlam_pos T hres_S, hfix ▸ hconv⟩

/-- **Inverse-linear convergence rates and strong convergence for the relaxed Halpern iteration**
of a $\theta$-averaged operator ($\alpha > 1$, $0 < \lambda \le 1 / \theta$). -/
theorem averaged_halpern_inv_linear_rates_and_tendsto
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {θ lam : ℝ} {T : H → H} (hT : IsThetaAveraged θ T) (hne : (Function.fixedPoints T).Nonempty)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / θ) (v x₀ : H) {α : ℝ} (hα : 1 < α) :
    let x := halpernIter (relaxedOp lam T) v (fun k : ℕ ↦ (α - 1) / ((k : ℝ) + α)) x₀
    ((fun k : ℕ ↦ ‖x (k + 1) - x k‖) =O[atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ) ^ min (α - 1) 1)) ∧
      ((fun k : ℕ ↦ ‖x (k + 1) - T (x (k + 1))‖) =O[atTop]
        (fun k : ℕ ↦ 1 / (k : ℝ) ^ min (α - 1) 1)) ∧
      Tendsto x atTop (𝓝 (Metric.nearestPointProj (Function.fixedPoints T) v)) := by
  intro x
  obtain ⟨hS_lip, hfix⟩ := relaxedOp_lip_and_fixedPoints hT hlam_pos hlam_le
  obtain ⟨hvel, hres_S, hconv⟩ := halpern_inv_linear_rates_and_tendsto hS_lip (hfix.symm ▸ hne)
    v x₀ hα
  exact ⟨hvel, residual_isBigO_of_relaxedOp hlam_pos T hres_S, hfix ▸ hconv⟩

/-- **Strong convergence of the relaxed Halpern iteration under strict relaxation
$0 < \lambda < 1 / \theta$** for generalized step sequences $\alpha_k \in [0, 1)$ with
$\alpha_k \to 0$ and $\sum_{k=0}^\infty \alpha_k = +\infty$ (no bounded variation required). -/
theorem averaged_halpern_tendsto_of_lt_inv_theta_of_Ico
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {θ lam : ℝ} {T : H → H} (hT : IsThetaAveraged θ T) (hne : (Function.fixedPoints T).Nonempty)
    (hlam_pos : 0 < lam) (hlam_lt : lam < 1 / θ) (v : H) {α : ℕ → ℝ}
    (hα_Ico : ∀ k, α k ∈ Set.Ico (0 : ℝ) 1) (hα_zero : Tendsto α atTop (𝓝 0))
    (hα_div : ¬ Summable α) (x₀ : H) :
    let x := halpernIter (relaxedOp lam T) v α x₀
    Tendsto (fun k ↦ ‖x k - T (x k)‖) atTop (𝓝 0) ∧
      Tendsto x atTop (𝓝 (Metric.nearestPointProj (Function.fixedPoints T) v)) := by
  intro x
  obtain ⟨⟨hθ_pos, _⟩, N, hN, hTN⟩ := isThetaAveraged_iff.mp hT
  have hα_Icc : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ ⟨(hα_Ico k).1, (hα_Ico k).2.le⟩
  set μ : ℝ := lam * θ
  have hμ_pos : 0 < μ := mul_pos hlam_pos hθ_pos
  have hμ_lt : μ < 1 := by
    have hmul := mul_lt_mul_of_pos_right hlam_lt hθ_pos
    rwa [one_div_mul_cancel hθ_pos.ne'] at hmul
  have hrel_N : ∀ u : H, relaxedOp lam T u = (1 - μ) • u + μ • N u := fun u ↦ by
    rw [relaxedOp_apply, hTN u, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
    congr 2; dsimp [μ]; ring
  have hS_lip : LipschitzWith 1 (relaxedOp lam T) :=
    hT.lipschitzWith_one_relaxedOp hlam_pos.le hlam_lt.le
  have hfix_S : Function.fixedPoints (relaxedOp lam T) = Function.fixedPoints T :=
    fixedPoints_relaxedOp hlam_pos.ne' T
  have hfix_N : Function.fixedPoints N = Function.fixedPoints T := by
    have hmu_eq : relaxedOp μ N = relaxedOp lam T := funext fun u ↦ by
      rw [relaxedOp_apply, ← hrel_N u]
    rw [← fixedPoints_relaxedOp hμ_pos.ne' N, hmu_eq, hfix_S]
  set ξStar : H := Metric.nearestPointProj (Function.fixedPoints T) v
  have hξ_T : ξStar ∈ Function.fixedPoints T :=
    nearestPointProj_fixedPoints_mem hT.lipschitzWith_one hne v
  have hξ_S : ξStar ∈ Function.fixedPoints (relaxedOp lam T) := hfix_S.symm ▸ hξ_T
  have hξ_N : ξStar ∈ Function.fixedPoints N := hfix_N.symm ▸ hξ_T
  set D₀ : ℝ := initAnchorBound x₀ v ξStar
  have hx_sub_le : ∀ k, ‖x k - ξStar‖ ≤ D₀ :=
    halpern_norm_sub_le_initAnchorBound hS_lip v hα_Icc x₀ hξ_S
  have hx_norm_le : ∀ k, ‖x k‖ ≤ D₀ + ‖ξStar‖ := fun k ↦ by
    rw [show x k = (x k - ξStar) + ξStar by abel]
    exact (norm_add_le _ _).trans (add_le_add (hx_sub_le k) le_rfl)
  have hN_norm_le : ∀ k, ‖N (x k)‖ ≤ D₀ + ‖ξStar‖ := fun k ↦ by
    rw [show N (x k) = (N (x k) - ξStar) + ξStar by abel]
    exact (norm_add_le _ _).trans
      (add_le_add ((hN.isQuasiNonexpansive (x k) ξStar hξ_N).trans (hx_sub_le k)) le_rfl)
  have hx_bdd : Bornology.IsBounded (Set.range x) :=
    isBounded_iff_forall_norm_le.mpr ⟨D₀ + ‖ξStar‖, fun _ ⟨k, hk⟩ ↦ hk ▸ hx_norm_le k⟩
  let θSeq : ℕ → ℝ := fun k ↦ α k + (1 - α k) * μ
  have hθ_Ioo : ∀ k, θSeq k ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦ by
    have h0 := (hα_Ico k).1
    have h1 := (hα_Ico k).2
    dsimp [θSeq]; exact ⟨by nlinarith, by nlinarith⟩
  let w : ℕ → H := fun k ↦ (θSeq k)⁻¹ • (α k • v + ((1 - α k) * μ) • N (x k))
  have hw_norm_le : ∀ k, ‖w k‖ ≤ ‖v‖ + D₀ + ‖ξStar‖ := fun k ↦ by
    have hθk_pos : 0 < θSeq k := (hθ_Ioo k).1
    have hα0 : 0 ≤ α k := (hα_Icc k).1
    have h1α : 0 ≤ 1 - α k := sub_nonneg.mpr (hα_Icc k).2
    dsimp [w]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hθk_pos.le)]
    have htri : ‖α k • v + ((1 - α k) * μ) • N (x k)‖ ≤
        α k * ‖v‖ + (1 - α k) * μ * (D₀ + ‖ξStar‖) := by
      calc ‖α k • v + ((1 - α k) * μ) • N (x k)‖
          ≤ ‖α k • v‖ + ‖((1 - α k) * μ) • N (x k)‖ := norm_add_le _ _
        _ = α k * ‖v‖ + (1 - α k) * μ * ‖N (x k)‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hα0,
              Real.norm_of_nonneg (mul_nonneg h1α hμ_pos.le)]
        _ ≤ α k * ‖v‖ + (1 - α k) * μ * (D₀ + ‖ξStar‖) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (hN_norm_le k) (mul_nonneg h1α hμ_pos.le))
    have hle_sum : α k * ‖v‖ + (1 - α k) * μ * (D₀ + ‖ξStar‖) ≤
        θSeq k * (‖v‖ + D₀ + ‖ξStar‖) := by
      dsimp [θSeq]
      have hD_nn : 0 ≤ D₀ + ‖ξStar‖ :=
        add_nonneg (initAnchorBound_nonneg x₀ v ξStar) (norm_nonneg _)
      have hv_nn : 0 ≤ ‖v‖ := norm_nonneg v
      nlinarith [mul_nonneg hα0 hD_nn, mul_nonneg (mul_nonneg h1α hμ_pos.le) hv_nn]
    exact (mul_le_mul_of_nonneg_left (htri.trans hle_sum) (inv_nonneg.mpr hθk_pos.le)).trans_eq
      (inv_mul_cancel_left₀ hθk_pos.ne' _)
  have hw_bdd : Bornology.IsBounded (Set.range w) :=
    isBounded_iff_forall_norm_le.mpr ⟨‖v‖ + D₀ + ‖ξStar‖, fun _ ⟨k, hk⟩ ↦ hk ▸ hw_norm_le k⟩
  have hθ_lim : Tendsto θSeq atTop (𝓝 μ) := by
    have h := hα_zero.add (((tendsto_const_nhds (x := (1 : ℝ))).sub hα_zero).mul_const μ)
    simpa [θSeq] using h
  have hθ_ev : ∀ᶠ k in atTop, θSeq k ∈ Set.Icc (μ / 2) ((1 + μ) / 2) :=
    hθ_lim.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have hstep : ∀ k, x (k + 1) = (1 - θSeq k) • x k + θSeq k • w k := fun k ↦ by
    have hθk_ne : θSeq k ≠ 0 := (hθ_Ioo k).1.ne'
    change α k • v + (1 - α k) • relaxedOp lam T (x k) = _
    rw [hrel_N (x k)]
    dsimp [w]
    rw [smul_smul, mul_inv_cancel₀ hθk_ne, one_smul]
    dsimp [θSeq]; module
  let e : ℕ → ℝ := fun k ↦
    |α (k + 1) / θSeq (k + 1) - α k / θSeq k| * ‖v‖ +
      |(1 - α (k + 1)) / θSeq (k + 1) - (1 - α k) / θSeq k| * (μ * (D₀ + ‖ξStar‖))
  have hdiff_le : ∀ k, ‖w (k + 1) - w k‖ - ‖x (k + 1) - x k‖ ≤ e k := fun k ↦ by
    have hθ0_ne : θSeq k ≠ 0 := (hθ_Ioo k).1.ne'
    have hθ1_ne : θSeq (k + 1) ≠ 0 := (hθ_Ioo (k + 1)).1.ne'
    have hdecomp : w (k + 1) - w k =
        (α (k + 1) / θSeq (k + 1) - α k / θSeq k) • v +
          (((1 - α (k + 1)) * μ) / θSeq (k + 1)) • (N (x (k + 1)) - N (x k)) +
          (((1 - α (k + 1)) / θSeq (k + 1) - (1 - α k) / θSeq k) * μ) • N (x k) := by
      dsimp [w]
      simp only [div_eq_inv_mul, sub_mul, mul_assoc]
      module
    have hc_nn : 0 ≤ ((1 - α (k + 1)) * μ) / θSeq (k + 1) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr (hα_Icc (k + 1)).2) hμ_pos.le) (hθ_Ioo (k + 1)).1.le
    have hc_le : ((1 - α (k + 1)) * μ) / θSeq (k + 1) ≤ 1 :=
      (div_le_one (hθ_Ioo (k + 1)).1).mpr (by dsimp [θSeq]; linarith [(hα_Ico (k + 1)).1])
    have hN_lip : ‖N (x (k + 1)) - N (x k)‖ ≤ ‖x (k + 1) - x k‖ := by
      simpa [dist_eq_norm] using hN.dist_le_mul (x (k + 1)) (x k)
    have hmid : ‖(((1 - α (k + 1)) * μ) / θSeq (k + 1)) • (N (x (k + 1)) - N (x k))‖ ≤
        ‖x (k + 1) - x k‖ := by
      rw [norm_smul, Real.norm_of_nonneg hc_nn]
      exact (mul_le_mul_of_nonneg_left hN_lip hc_nn).trans
        (mul_le_of_le_one_left (norm_nonneg _) hc_le)
    have hlast : ‖(((1 - α (k + 1)) / θSeq (k + 1) - (1 - α k) / θSeq k) * μ) • N (x k)‖ ≤
        |(1 - α (k + 1)) / θSeq (k + 1) - (1 - α k) / θSeq k| * (μ * (D₀ + ‖ξStar‖)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hμ_pos, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hN_norm_le k) hμ_pos.le) (abs_nonneg _)
    have htri : ‖w (k + 1) - w k‖ ≤
        |α (k + 1) / θSeq (k + 1) - α k / θSeq k| * ‖v‖ + ‖x (k + 1) - x k‖ +
          |(1 - α (k + 1)) / θSeq (k + 1) - (1 - α k) / θSeq k| * (μ * (D₀ + ‖ξStar‖)) := by
      rw [hdecomp]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) hlast)
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add le_rfl hmid
    dsimp [e]; linarith
  have he_lim : Tendsto e atTop (𝓝 0) := by
    have hq1 : Tendsto (fun k ↦ α k / θSeq k) atTop (𝓝 0) := by
      have h := hα_zero.div hθ_lim hμ_pos.ne'
      rwa [zero_div] at h
    have hq2 : Tendsto (fun k ↦ (1 - α k) / θSeq k) atTop (𝓝 (1 / μ)) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hα_zero
      rw [sub_zero] at h1
      exact h1.div hθ_lim hμ_pos.ne'
    have hd1 : Tendsto (fun k ↦ |α (k + 1) / θSeq (k + 1) - α k / θSeq k|) atTop (𝓝 0) := by
      simpa using (((tendsto_add_atTop_iff_nat 1).mpr hq1).sub hq1).abs
    have hd2 : Tendsto (fun k ↦ |(1 - α (k + 1)) / θSeq (k + 1) - (1 - α k) / θSeq k|)
        atTop (𝓝 0) := by
      simpa using (((tendsto_add_atTop_iff_nat 1).mpr hq2).sub hq2).abs
    simpa [e] using (hd1.mul_const ‖v‖).add (hd2.mul_const (μ * (D₀ + ‖ξStar‖)))
  have hlimsup : Filter.limsup (fun k ↦ ‖w (k + 1) - w k‖ - ‖x (k + 1) - x k‖) atTop ≤ 0 := by
    have hcobdd : IsCoboundedUnder (· ≤ ·) atTop
        (fun k ↦ ‖w (k + 1) - w k‖ - ‖x (k + 1) - x k‖) :=
      isCoboundedUnder_le_of_eventually_le (x := -(2 * (D₀ + ‖ξStar‖))) atTop
        (Eventually.of_forall fun k ↦ by
          have hx_step : ‖x (k + 1) - x k‖ ≤ 2 * (D₀ + ‖ξStar‖) :=
            (norm_sub_le _ _).trans (by linarith [hx_norm_le (k + 1), hx_norm_le k])
          linarith [norm_nonneg (w (k + 1) - w k)])
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    refine limsup_le_of_le hcobdd ?_
    filter_upwards [he_lim.eventually (Iio_mem_nhds hε)] with k hk
    exact (hdiff_le k).trans hk.le
  have hwx_zero : Tendsto (fun k ↦ ‖w k - x k‖) atTop (𝓝 0) :=
    MonotoneEquation.suzuki_tendsto_norm_sub_zero_of_eventually_Icc hx_bdd hw_bdd
      (half_pos hμ_pos) (by linarith) hθ_ev hstep hlimsup
  have hvel_zero : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hwx_zero
    have hsub : x (k + 1) - x k = θSeq k • (w k - x k) := by rw [hstep k]; module
    rw [hsub, norm_smul, Real.norm_of_nonneg (hθ_Ioo k).1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) (hθ_Ioo k).2.le
  set D₁ : ℝ := infAnchorBound (Function.fixedPoints (relaxedOp lam T)) x₀ v
  have hres_S_succ : Tendsto (fun k ↦ ‖x (k + 1) - relaxedOp lam T (x (k + 1))‖) atTop (𝓝 0) := by
    have hlim : Tendsto (fun k ↦ ‖x (k + 1) - x k‖ + 2 * D₁ * α k) atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero] using hvel_zero.add (hα_zero.const_mul (2 * D₁))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim
    have h := halpern_residual_succ_le_infAnchorBound hS_lip (hfix_S.symm ▸ hne) v hα_Icc x₀ k
    have hle1 : (1 - α k) * ‖x (k + 1) - x k‖ ≤ ‖x (k + 1) - x k‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hα_Icc k).1])
    dsimp only [x, D₁] at h ⊢; linarith
  have hres_S : Tendsto (fun k ↦ ‖x k - relaxedOp lam T (x k)‖) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hres_S_succ
  have hconv := halpern_tendsto_nearestPointProj_of_Icc hS_lip
    (hfix_S.symm ▸ hne) v hα_Icc hα_zero hα_div x₀ hres_S
  rw [hfix_S] at hconv
  refine ⟨?_, hconv⟩
  have hscale := hres_S.const_mul lam⁻¹
  rw [mul_zero] at hscale
  exact hscale.congr fun k ↦ (norm_sub_eq_inv_mul_norm_sub_relaxedOp hlam_pos T (x k)).symm

/-- **Strong convergence of the relaxed Halpern iteration under strict relaxation
$0 < \lambda < 1 / \theta$**: for a $\theta$-averaged operator $T$ on a real Hilbert space,
`IsHalpernStepSeq α` alone (without bounded variation or relative-difference conditions on
$\alpha_k$) guarantees $\|x_k - T(x_k)\| \to 0$ and strong convergence
$x_k \to \pi_{\mathrm{Fix}\,T}(v)$. -/
theorem averaged_halpern_tendsto_of_lt_inv_theta
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {θ lam : ℝ} {T : H → H} (hT : IsThetaAveraged θ T) (hne : (Function.fixedPoints T).Nonempty)
    (hlam_pos : 0 < lam) (hlam_lt : lam < 1 / θ) (v : H) {α : ℕ → ℝ} (hα : IsHalpernStepSeq α)
    (x₀ : H) :
    let x := halpernIter (relaxedOp lam T) v α x₀
    Tendsto (fun k ↦ ‖x k - T (x k)‖) atTop (𝓝 0) ∧
      Tendsto x atTop (𝓝 (Metric.nearestPointProj (Function.fixedPoints T) v)) := by
  obtain ⟨hα_Ioo, hα_zero, _⟩ := isHalpernStepSeq_iff.mp hα
  exact averaged_halpern_tendsto_of_lt_inv_theta_of_Ico hT hne hlam_pos hlam_lt v
    (fun k ↦ ⟨(hα_Ioo k).1.le, (hα_Ioo k).2⟩) hα_zero hα.not_summable x₀

end AveragedHalpern

/-! ### Section 4.3: Boț–Csetnek–Meier Iteration and Endpoint Counterexample -/

section BotCsetnekMeier

/-- Discrete velocity bound for `bcmIter`:
$\|z_{k+1} - z_k\| \le (1 - \beta_k)\|z_k\| + \lambda \|\beta_k z_k - T(\beta_k z_k)\|$. -/
theorem bcmIter_vel_le
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E → E) {β : ℕ → ℝ} (hβ : ∀ k, β k ∈ Set.Icc (0 : ℝ) 1)
    {lam : ℝ} (hlam : 0 ≤ lam) (z₀ : E) (k : ℕ) :
    ‖bcmIter T β lam z₀ (k + 1) - bcmIter T β lam z₀ k‖ ≤
      (1 - β k) * ‖bcmIter T β lam z₀ k‖ +
        lam * ‖β k • bcmIter T β lam z₀ k - T (β k • bcmIter T β lam z₀ k)‖ := by
  set z : E := bcmIter T β lam z₀ k
  set x : E := β k • z
  have hdecomp : bcmIter T β lam z₀ (k + 1) - z = -((1 - β k) • z) + lam • (T x - x) := by
    rw [bcmIter_succ]; dsimp [z, x]; module
  calc ‖bcmIter T β lam z₀ (k + 1) - z‖
      ≤ ‖-((1 - β k) • z)‖ + ‖lam • (T x - x)‖ := by rw [hdecomp]; exact norm_add_le _ _
    _ = (1 - β k) * ‖z‖ + lam * ‖x - T x‖ := by
        rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hβ k).2),
          Real.norm_of_nonneg hlam, norm_sub_rev]

/-- Fixed-point residual bound for `bcmIter` of a $1$-Lipschitz operator $T$:
$\|z_k - T(z_k)\| \le 2(1 - \beta_k)\|z_k\| + \|\beta_k z_k - T(\beta_k z_k)\|$. -/
theorem bcmIter_residual_le
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {T : E → E}
    (hT : LipschitzWith 1 T) {β : ℕ → ℝ} (hβ : ∀ k, β k ∈ Set.Icc (0 : ℝ) 1)
    (lam : ℝ) (z₀ : E) (k : ℕ) :
    ‖bcmIter T β lam z₀ k - T (bcmIter T β lam z₀ k)‖ ≤
      2 * (1 - β k) * ‖bcmIter T β lam z₀ k‖ +
        ‖β k • bcmIter T β lam z₀ k - T (β k • bcmIter T β lam z₀ k)‖ := by
  set z : E := bcmIter T β lam z₀ k
  set x : E := β k • z
  have hzx : ‖z - x‖ = (1 - β k) * ‖z‖ := by
    rw [show z - x = (1 - β k) • z by dsimp [x]; module, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr (hβ k).2)]
  have hT_lip : ‖T x - T z‖ ≤ ‖z - x‖ := by
    rw [norm_sub_rev z x]; simpa [dist_eq_norm] using hT.dist_le_mul x z
  have hsplit : z - T z = (z - x) + (x - T x) + (T x - T z) := by abel
  have htri : ‖z - T z‖ ≤ ‖z - x‖ + ‖x - T x‖ + ‖T x - T z‖ := by
    rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

private lemma one_sub_succ_Ico_cond {β : ℕ → ℝ}
    (hβ : ∀ k, β k ∈ Set.Ioc (0 : ℝ) 1) (hβ_one : Tendsto β atTop (𝓝 1))
    (hβ_div : ¬ Summable (fun k ↦ 1 - β k)) :
    (∀ k, 1 - β (k + 1) ∈ Set.Ico (0 : ℝ) 1) ∧
      Tendsto (fun k ↦ 1 - β (k + 1)) atTop (𝓝 0) ∧
      ¬ Summable (fun k ↦ 1 - β (k + 1)) := by
  refine ⟨fun k ↦ ⟨sub_nonneg.mpr (hβ (k + 1)).2, sub_lt_self 1 (hβ (k + 1)).1⟩, ?_, ?_⟩
  · have hshift : Tendsto (fun k ↦ β (k + 1)) atTop (𝓝 1) :=
      (tendsto_add_atTop_iff_nat 1).mpr hβ_one
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hshift
  · exact (summable_nat_add_iff 1).not.mpr hβ_div

private lemma tendsto_of_tendsto_smul_of_tendsto_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : ℕ → ℝ} {z : ℕ → E} {p : E} (hβ_one : Tendsto β atTop (𝓝 1))
    (hsmul : Tendsto (fun k ↦ β k • z k) atTop (𝓝 p)) :
    Tendsto z atTop (𝓝 p) := by
  have hinv : Tendsto (fun k ↦ (β k)⁻¹) atTop (𝓝 1) := by
    simpa using hβ_one.inv₀ one_ne_zero
  have hprod : Tendsto (fun k ↦ (β k)⁻¹ • (β k • z k)) atTop (𝓝 p) := by
    simpa using hinv.smul hsmul
  refine hprod.congr' ?_
  filter_upwards [hβ_one.eventually (Ioi_mem_nhds zero_lt_one)] with k hk
  rw [inv_smul_smul₀ hk.ne']

/-- **Strong convergence of the Boț–Csetnek–Meier iteration under bounded variation**
($0 < \lambda \le 1 / \theta$, $\beta_k \in (0, 1]$): both $\beta_k z_k$ and $z_k$ converge
strongly to the minimum-norm fixed point $\pi_{\mathrm{Fix}\,T}(0)$. -/
theorem bcmIter_tendsto_of_summable_diff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {θ lam : ℝ} {T : H → H} (hT : IsThetaAveraged θ T) (hne : (Function.fixedPoints T).Nonempty)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / θ) {β : ℕ → ℝ}
    (hβ : ∀ k, β k ∈ Set.Ioc (0 : ℝ) 1) (hβ_one : Tendsto β atTop (𝓝 1))
    (hβ_div : ¬ Summable (fun k ↦ 1 - β k)) (hβ_bv : Summable (fun k ↦ |β (k + 1) - β k|))
    (z₀ : H) :
    Tendsto (fun k ↦ β k • bcmIter T β lam z₀ k) atTop
        (𝓝 (Metric.nearestPointProj (Function.fixedPoints T) 0)) ∧
      Tendsto (bcmIter T β lam z₀) atTop
        (𝓝 (Metric.nearestPointProj (Function.fixedPoints T) 0)) := by
  obtain ⟨hα_Ico, hα_zero, hα_div⟩ := one_sub_succ_Ico_cond hβ hβ_one hβ_div
  have hα_Icc : ∀ k, 1 - β (k + 1) ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
    ⟨(hα_Ico k).1, (hα_Ico k).2.le⟩
  have hbv_α : Summable (fun k ↦ |(1 - β (k + 2)) - (1 - β (k + 1))|) := by
    have hshift : Summable (fun k ↦ |β (k + 2) - β (k + 1)|) :=
      (summable_nat_add_iff 1).mpr hβ_bv
    exact hshift.congr fun k ↦ by rw [show (1 - β (k + 2)) - (1 - β (k + 1)) =
      -(β (k + 2) - β (k + 1)) by ring, abs_neg]
  have hconv_halp := (averaged_halpern_tendsto_of_Icc_summable_diff hT hne hlam_pos hlam_le 0
    hα_Icc hα_zero hα_div (β 0 • z₀) hbv_α).2
  have hsmul : Tendsto (fun k ↦ β k • bcmIter T β lam z₀ k) atTop
      (𝓝 (Metric.nearestPointProj (Function.fixedPoints T) 0)) :=
    hconv_halp.congr fun k ↦ (smul_bcmIter_eq_halpernIter T β lam z₀ k).symm
  exact ⟨hsmul, tendsto_of_tendsto_smul_of_tendsto_one hβ_one hsmul⟩

/-- **Strong convergence of the Boț–Csetnek–Meier iteration under strict relaxation
$0 < \lambda < 1 / \theta$** ($\beta_k \in (0, 1]$) without any bounded-variation assumption on
$\beta_k$. -/
theorem bcmIter_tendsto_of_lt_inv_theta
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {θ lam : ℝ} {T : H → H} (hT : IsThetaAveraged θ T) (hne : (Function.fixedPoints T).Nonempty)
    (hlam_pos : 0 < lam) (hlam_lt : lam < 1 / θ) {β : ℕ → ℝ}
    (hβ : ∀ k, β k ∈ Set.Ioc (0 : ℝ) 1) (hβ_one : Tendsto β atTop (𝓝 1))
    (hβ_div : ¬ Summable (fun k ↦ 1 - β k)) (z₀ : H) :
    Tendsto (fun k ↦ β k • bcmIter T β lam z₀ k) atTop
        (𝓝 (Metric.nearestPointProj (Function.fixedPoints T) 0)) ∧
      Tendsto (bcmIter T β lam z₀) atTop
        (𝓝 (Metric.nearestPointProj (Function.fixedPoints T) 0)) := by
  obtain ⟨hα_Ico, hα_zero, hα_div⟩ := one_sub_succ_Ico_cond hβ hβ_one hβ_div
  have hconv_halp := (averaged_halpern_tendsto_of_lt_inv_theta_of_Ico hT hne hlam_pos hlam_lt 0
    hα_Ico hα_zero hα_div (β 0 • z₀)).2
  have hsmul : Tendsto (fun k ↦ β k • bcmIter T β lam z₀ k) atTop
      (𝓝 (Metric.nearestPointProj (Function.fixedPoints T) 0)) :=
    hconv_halp.congr fun k ↦ (smul_bcmIter_eq_halpernIter T β lam z₀ k).symm
  exact ⟨hsmul, tendsto_of_tendsto_smul_of_tendsto_one hβ_one hsmul⟩

private lemma isBigO_of_succ_inv_rpow {g : ℕ → ℝ} {p : ℝ} (hp : 0 ≤ p) (hg_nn : ∀ k, 0 ≤ g k)
    (h : (fun k : ℕ ↦ g (k + 1)) =O[atTop] (fun k : ℕ ↦ 1 / (k : ℝ) ^ p)) :
    g =O[atTop] (fun k : ℕ ↦ 1 / (k : ℝ) ^ p) := by
  rw [Asymptotics.isBigO_iff] at h ⊢
  obtain ⟨C, hC⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC
  refine ⟨max C 0 * (2 : ℝ) ^ p, eventually_atTop.mpr ⟨N + 2, fun k hk ↦ ?_⟩⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hm_ge_one : 1 ≤ m := by omega
  have hm_ge_N : N ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_ge_one
  have hk_le_2m : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
    push_cast; have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_one
    linarith
  have hrpow : ((m + 1 : ℕ) : ℝ) ^ p ≤ (2 : ℝ) ^ p * (m : ℝ) ^ p :=
    (Real.rpow_le_rpow (by positivity) hk_le_2m hp).trans_eq (Real.mul_rpow zero_le_two hm_pos.le)
  have hinv : 1 / (m : ℝ) ^ p ≤ (2 : ℝ) ^ p * (1 / ((m + 1 : ℕ) : ℝ) ^ p) := by
    rw [mul_one_div, le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) p)]
    have hpos_m : 0 < (m : ℝ) ^ p := Real.rpow_pos_of_pos hm_pos p
    rwa [one_div_mul_eq_div, div_le_iff₀ hpos_m]
  have hNm := hN m hm_ge_N
  rw [Real.norm_of_nonneg (hg_nn (m + 1)),
    Real.norm_of_nonneg (div_nonneg zero_le_one (Real.rpow_nonneg hm_pos.le p))] at hNm
  rw [Real.norm_of_nonneg (hg_nn (m + 1)),
    Real.norm_of_nonneg (div_nonneg zero_le_one (Real.rpow_nonneg (by positivity) p))]
  calc g (m + 1)
      ≤ C * (1 / (m : ℝ) ^ p) := hNm
    _ ≤ max C 0 * ((2 : ℝ) ^ p * (1 / ((m + 1 : ℕ) : ℝ) ^ p)) :=
        mul_le_mul (le_max_left C 0) hinv (by positivity) (le_max_right C 0)
    _ = max C 0 * (2 : ℝ) ^ p * (1 / ((m + 1 : ℕ) : ℝ) ^ p) := by ring

private lemma halpern_zero_anchor_shifted_lieder_vel_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {S : H → H}
    (hS : LipschitzWith 1 S) (hne : (Function.fixedPoints S).Nonempty) (y₀ : H) :
    ∃ C ≥ 0, ∀ k ≥ 1,
      ‖halpernIter S 0 (fun n : ℕ ↦ 1 / ((n : ℝ) + 3)) y₀ (k + 1) -
          halpernIter S 0 (fun n : ℕ ↦ 1 / ((n : ℝ) + 3)) y₀ k‖ ≤ C * (1 / (k : ℝ)) := by
  set x := halpernIter S 0 (fun n : ℕ ↦ 1 / ((n : ℝ) + 3)) y₀
  obtain ⟨ξ, hξ⟩ := hne
  have hα_Icc : ∀ n : ℕ, (1 / ((n : ℝ) + 3)) ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hcoco := isCocoercive_one_half_id_sub_of_lipschitzWith_one hS
  rw [isCocoercive_iff] at hcoco
  have hstep_lin : ∀ n : ℕ, ((n : ℝ) + 3) • x (n + 1) = ((n : ℝ) + 2) • S (x n) := fun n ↦ by
    have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
    have hx_n : x (n + 1) =
        (1 / ((n : ℝ) + 3)) • (0 : H) + (1 - 1 / ((n : ℝ) + 3)) • S (x n) := rfl
    rw [smul_zero, zero_add] at hx_n
    have hmul := congrArg (((n : ℝ) + 3) • ·) hx_n
    rw [smul_smul] at hmul
    rwa [show ((n : ℝ) + 3) * (1 - 1 / ((n : ℝ) + 3)) = (n : ℝ) + 2 by field_simp [hn3]; ring]
      at hmul
  set D₀ : ℝ := initAnchorBound y₀ 0 ξ
  let E : ℕ → ℝ := fun m ↦ ((m : ℝ) + 3) ^ 2 * ‖x (m + 1) - x m‖ ^ 2 / 2 - ‖S (x m)‖ ^ 2 / 2
  have hE_diff : ∀ m : ℕ, E (m + 1) - E m ≤ 2 * D₀ ^ 2 * (1 / ((m + 2 : ℕ) : ℝ) ^ 2) := fun m ↦ by
    set j : ℝ := (m : ℝ) + 2
    have hj_pos : 0 < j := by dsimp [j]; positivity
    have hj_ne : j ≠ 0 := hj_pos.ne'
    set A : H := (j + 1) • (x (m + 1) - x m)
    set A_next : H := (j + 2) • (x (m + 2) - x (m + 1))
    set u : H := x (m + 1) - x m
    set d : H := (x (m + 1) - S (x (m + 1))) - (x m - S (x m))
    set w : H := (1 / j) • x (m + 1)
    have hlieder_m : S (x m) - x (m + 1) = w := by
      have h2 : j • (S (x m) - x (m + 1)) = x (m + 1) := by
        dsimp [j]
        calc ((m : ℝ) + 2) • (S (x m) - x (m + 1))
            = ((m : ℝ) + 2) • S (x m) - ((m : ℝ) + 3) • x (m + 1) + x (m + 1) := by module
          _ = x (m + 1) := by rw [← hstep_lin m, sub_self, zero_add]
      have h3 := congrArg ((1 / j) • ·) h2
      rwa [smul_smul, one_div_mul_cancel hj_ne, one_smul] at h3
    have hS_m : (j + 1) • w = S (x m) := by
      dsimp [w]
      have h2 : (j + 1) • x (m + 1) = j • S (x m) := by
        dsimp [j]; rw [show (m : ℝ) + 2 + 1 = (m : ℝ) + 3 by ring, hstep_lin m]
      rw [smul_comm, h2, smul_smul, one_div_mul_cancel hj_ne, one_smul]
    have hA_diff : A_next - A = -((j + 1) • d) + w := by
      have h1 := hstep_lin (m + 1); push_cast at h1
      have hlin : A_next - A = -((j + 1) • d) + (S (x m) - x (m + 1)) := by
        dsimp [A_next, A, d, j]
        have h1' : ((m : ℝ) + 2 + 2) • x (m + 2) = ((m : ℝ) + 2 + 1) • S (x (m + 1)) := by
          simpa [show (m : ℝ) + 1 + 3 = (m : ℝ) + 2 + 2 by ring,
            show (m : ℝ) + 1 + 2 = (m : ℝ) + 2 + 1 by ring] using h1
        rw [smul_sub, h1', smul_sub, show (m : ℝ) + 2 + 1 = (m : ℝ) + 3 by ring, hstep_lin m]
        module
      rw [hlin, hlieder_m]
    have hnorm_diff : ‖A_next‖ ^ 2 / 2 - ‖A‖ ^ 2 / 2 =
        ⟪A, A_next - A⟫_ℝ + ‖A_next - A‖ ^ 2 / 2 := by
      nth_rw 1 [show A_next = A + (A_next - A) by abel]; rw [norm_add_sq_real]; ring
    have hexp : ⟪A, A_next - A⟫_ℝ + ‖A_next - A‖ ^ 2 / 2 =
        (j + 1) ^ 2 * (‖d‖ ^ 2 / 2 - ⟪d, u⟫_ℝ) +
          ⟪S (x (m + 1)) - S (x m), S (x m)⟫_ℝ + ‖w‖ ^ 2 / 2 := by
      have hud : u - d = S (x (m + 1)) - S (x m) := by dsimp [u, d]; abel
      rw [hA_diff, show A = (j + 1) • u from rfl, ← hud]
      have hinner_m : ⟪u - d, S (x m)⟫_ℝ = (j + 1) * ⟪u - d, w⟫_ℝ := by
        rw [← hS_m, real_inner_smul_right]
      rw [hinner_m]
      generalize w = w', u = u', d = d'
      rw [norm_add_sq_real, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ j + 1),
        mul_pow]
      simp only [inner_add_right, inner_neg_right, inner_neg_left, inner_sub_left,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm d' u']
      ring
    have hcoco_le : (j + 1) ^ 2 * (‖d‖ ^ 2 / 2 - ⟪d, u⟫_ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        (by have := hcoco (x (m + 1)) (x m); dsimp [d, u]; linarith)
    have hpol : ⟪S (x (m + 1)) - S (x m), S (x m)⟫_ℝ ≤
        ‖S (x (m + 1))‖ ^ 2 / 2 - ‖S (x m)‖ ^ 2 / 2 := by
      have hsq := norm_add_sq_real (S (x (m + 1)) - S (x m)) (S (x m))
      rw [sub_add_cancel] at hsq; linarith [sq_nonneg ‖S (x (m + 1)) - S (x m)‖]
    have hw_le : ‖w‖ ^ 2 / 2 ≤ 2 * D₀ ^ 2 * (1 / j ^ 2) := by
      have hx_le := halpern_norm_sub_anchor_le hS 0 hα_Icc y₀ hξ (m + 1)
      rw [sub_zero] at hx_le
      have hxv_sq := pow_le_pow_left₀ (norm_nonneg _) hx_le 2
      dsimp [w]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, one_div_pow]
      have := mul_le_mul_of_nonneg_left hxv_sq (by positivity : 0 ≤ (1 / j ^ 2) / 2)
      dsimp only [x, D₀] at this ⊢; linarith
    have hA_norm : ‖A‖ ^ 2 = ((m : ℝ) + 3) ^ 2 * ‖x (m + 1) - x m‖ ^ 2 := by
      dsimp [A, u, j]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
        show (m : ℝ) + 2 + 1 = (m : ℝ) + 3 by ring]
    have hA_next_norm : ‖A_next‖ ^ 2 =
        (((m + 1 : ℕ) : ℝ) + 3) ^ 2 * ‖x (m + 2) - x (m + 1)‖ ^ 2 := by
      dsimp [A_next, j]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]; push_cast; ring_nf
    have hj_cast : ((m + 2 : ℕ) : ℝ) = j := by dsimp [j]; push_cast; ring
    dsimp [E]; rw [← hA_norm, ← hA_next_norm, hj_cast]; linarith
  set M : ℝ := max (2 * E 0 + 4 * D₀ ^ 2 + 4 * D₀ ^ 2 * (Real.pi ^ 2 / 6)) 0
  refine ⟨Real.sqrt M, Real.sqrt_nonneg _, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have htel : E k - E 0 ≤ 2 * D₀ ^ 2 * ∑ m ∈ Finset.range k, 1 / ((m + 2 : ℕ) : ℝ) ^ 2 := by
    rw [← Finset.sum_range_sub E k, Finset.mul_sum]
    exact Finset.sum_le_sum fun m _ ↦ hE_diff m
  have hzeta_le : ∑ m ∈ Finset.range k, 1 / ((m + 2 : ℕ) : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 := by
    rw [show ∑ m ∈ Finset.range k, 1 / ((m + 2 : ℕ) : ℝ) ^ 2 =
      ∑ n ∈ (Finset.range k).image (fun m : ℕ ↦ m + 2), 1 / (n : ℝ) ^ 2 by
        rw [Finset.sum_image (fun _ _ _ _ hab ↦ by omega)], ← hasSum_zeta_two.tsum_eq]
    exact hasSum_zeta_two.summable.sum_le_tsum _ fun _ _ ↦ by positivity
  have hSk_le : ‖S (x k)‖ ^ 2 ≤ 4 * D₀ ^ 2 := by
    have hle := halpern_norm_apply_sub_anchor_le hS 0 hα_Icc y₀ hξ k
    rw [sub_zero] at hle
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    dsimp only [x, D₀] at hsq ⊢; linarith
  have hmul_zeta := mul_le_mul_of_nonneg_left hzeta_le (by positivity : 0 ≤ 2 * D₀ ^ 2)
  have hEk : 2 * E k = ((k : ℝ) + 3) ^ 2 * ‖x (k + 1) - x k‖ ^ 2 - ‖S (x k)‖ ^ 2 := by
    dsimp [E]; ring
  have hsq_le : (((k : ℝ) + 3) * ‖x (k + 1) - x k‖) ^ 2 ≤ M := by
    rw [mul_pow]
    exact (by linarith : ((k : ℝ) + 3) ^ 2 * ‖x (k + 1) - x k‖ ^ 2 ≤
      2 * E 0 + 4 * D₀ ^ 2 + 4 * D₀ ^ 2 * (Real.pi ^ 2 / 6)).trans (le_max_left _ _)
  have hprod_le := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq (mul_nonneg (by positivity) (norm_nonneg _))] at hprod_le
  have hdiv : ‖x (k + 1) - x k‖ ≤ Real.sqrt M / ((k : ℝ) + 3) :=
    (le_div_iff₀' (by positivity)).mpr hprod_le
  calc ‖x (k + 1) - x k‖
      ≤ Real.sqrt M / ((k : ℝ) + 3) := hdiv
    _ ≤ Real.sqrt M / (k : ℝ) := div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hk_pos (by linarith)
    _ = Real.sqrt M * (1 / (k : ℝ)) := by ring

/-- **Explicit convergence rates and strong convergence for the Boț–Csetnek–Meier
iteration** with step sequence $\beta_k = \frac{k + 1}{k + \alpha}$ ($\alpha > 1$,
$0 < \lambda \le 1 / \theta$): $\|z_{k+1} - z_k\| = O(k^{-\min\{\alpha - 1, 1\}})$,
$\|z_k - T(z_k)\| = O(k^{-\min\{\alpha - 1, 1\}})$, and $z_k \to \pi_{\mathrm{Fix}\,T}(0)$ strongly.
-/
theorem bcmIter_inv_linear_rates_and_tendsto
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {θ lam : ℝ} {T : H → H} (hT : IsThetaAveraged θ T) (hne : (Function.fixedPoints T).Nonempty)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / θ) (z₀ : H) {α : ℝ} (hα : 1 < α) :
    let β : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) / ((k : ℝ) + α)
    let z := bcmIter T β lam z₀
    ((fun k : ℕ ↦ ‖z (k + 1) - z k‖) =O[atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ) ^ min (α - 1) 1)) ∧
      ((fun k : ℕ ↦ ‖z k - T (z k)‖) =O[atTop]
        (fun k : ℕ ↦ 1 / (k : ℝ) ^ min (α - 1) 1)) ∧
      Tendsto z atTop (𝓝 (Metric.nearestPointProj (Function.fixedPoints T) 0)) := by
  intro β z
  have hc : 0 < α - 1 := sub_pos.mpr hα
  have hp_pos : 0 < min (α - 1) 1 := lt_min hc zero_lt_one
  have hp_le_one : min (α - 1) 1 ≤ 1 := min_le_right _ _
  have h1_sub_β : ∀ k : ℕ, 1 - β k = (α - 1) / ((k : ℝ) + α) := fun k ↦ by
    dsimp [β]
    have hden : (k : ℝ) + α ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    field_simp [hden]; ring
  have hβ_Ioo : ∀ k : ℕ, β k ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦ by
    have hden : 0 < (k : ℝ) + α := by linarith [Nat.cast_nonneg (α := ℝ) k]
    dsimp [β]; exact ⟨by positivity, (div_lt_one hden).mpr (by linarith)⟩
  have hβ_Icc : ∀ k : ℕ, β k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ ⟨(hβ_Ioo k).1.le, (hβ_Ioo k).2.le⟩
  have h1_sub_halp : IsHalpernStepSeq (fun k ↦ 1 - β k) := by
    simpa only [h1_sub_β] using isHalpernStepSeq_inv_linear hα
  have hβ_one : Tendsto β atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (isHalpernStepSeq_iff.mp h1_sub_halp).2.1
    simpa using h
  have hβ_bv : Summable (fun k ↦ |β (k + 1) - β k|) := by
    have hmono : Monotone β := fun i j hij ↦ by
      have hi : 0 ≤ 1 - β i := sub_nonneg.mpr (hβ_Icc i).2
      have hj : 0 < (i : ℝ) + α := by linarith [Nat.cast_nonneg (α := ℝ) i]
      have hsub : 1 - β j ≤ 1 - β i := by
        rw [h1_sub_β, h1_sub_β]
        have hij' : (i : ℝ) + α ≤ (j : ℝ) + α := by
          linarith [show (i : ℝ) ≤ (j : ℝ) from Nat.cast_le.mpr hij]
        exact div_le_div_of_nonneg_left hc.le hj hij'
      linarith
    refine summable_of_sum_range_le (c := 1) (fun _ ↦ abs_nonneg _) fun N ↦ ?_
    have heq : ∀ k ∈ Finset.range N, |β (k + 1) - β k| = β (k + 1) - β k := fun k _ ↦
      abs_of_nonneg (sub_nonneg.mpr (hmono (Nat.le_succ k)))
    rw [Finset.sum_congr rfl heq, Finset.sum_range_sub β N]
    linarith [(hβ_Ioo N).2, (hβ_Ioo 0).1]
  have hconv_z : Tendsto z atTop (𝓝 (Metric.nearestPointProj (Function.fixedPoints T) 0)) :=
    (bcmIter_tendsto_of_summable_diff hT hne hlam_pos hlam_le
      (fun k ↦ ⟨(hβ_Ioo k).1, (hβ_Ioo k).2.le⟩) hβ_one h1_sub_halp.not_summable hβ_bv z₀).2
  set S : H → H := relaxedOp lam T
  have hS_lip : LipschitzWith 1 S := hT.lipschitzWith_one_relaxedOp hlam_pos.le hlam_le
  have hfix_S : Function.fixedPoints S = Function.fixedPoints T :=
    fixedPoints_relaxedOp hlam_pos.ne' T
  have hne_S : (Function.fixedPoints S).Nonempty := hfix_S.symm ▸ hne
  set s : ℕ → ℝ := fun k ↦ 1 - β (k + 1)
  have hs_eq : ∀ k : ℕ, s k = (α - 1) / ((k : ℝ) + (α + 1)) := fun k ↦ by
    dsimp [s]; rw [h1_sub_β (k + 1)]; push_cast; ring_nf
  have hs_Icc : ∀ k : ℕ, s k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
    ⟨sub_nonneg.mpr (hβ_Icc (k + 1)).2, sub_le_self 1 (hβ_Icc (k + 1)).1⟩
  set x : ℕ → H := halpernIter S 0 s (β 0 • z₀)
  have hx_eq : ∀ k : ℕ, β k • z k = x k := smul_bcmIter_eq_halpernIter T β lam z₀
  obtain ⟨ξ₀, hξ₀⟩ := hne
  have hz_bdd : ∃ Bz ≥ 0, ∀ k : ℕ, ‖z k‖ ≤ Bz := by
    set D₀ : ℝ := initAnchorBound (β 0 • z₀) 0 ξ₀
    have hD₀_nn : 0 ≤ D₀ := initAnchorBound_nonneg (β 0 • z₀) 0 ξ₀
    refine ⟨α * (D₀ + ‖ξ₀‖), mul_nonneg (by linarith) (add_nonneg hD₀_nn (norm_nonneg _)),
      fun k ↦ ?_⟩
    have hx_norm : ‖x k‖ ≤ D₀ + ‖ξ₀‖ := by
      have hle := halpern_norm_sub_le_initAnchorBound hS_lip 0 hs_Icc (β 0 • z₀)
        (hfix_S.symm ▸ hξ₀) k
      rw [show x k = (x k - ξ₀) + ξ₀ by abel]
      exact (norm_add_le _ _).trans (add_le_add hle le_rfl)
    have hβ_ge : 1 / α ≤ β k := by
      dsimp [β]
      rw [div_le_div_iff₀ (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k])]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hxk_eq : ‖x k‖ = β k * ‖z k‖ := by
      rw [← hx_eq k, norm_smul, Real.norm_of_nonneg (hβ_Icc k).1]
    have hmul : (1 / α) * ‖z k‖ ≤ D₀ + ‖ξ₀‖ :=
      (mul_le_mul_of_nonneg_right hβ_ge (norm_nonneg (z k))).trans (hxk_eq ▸ hx_norm)
    have hmul_α := mul_le_mul_of_nonneg_left hmul (by linarith : 0 ≤ α)
    rwa [← mul_assoc, mul_one_div_cancel (by linarith), one_mul] at hmul_α
  set D₁ : ℝ := infAnchorBound (Function.fixedPoints S) (β 0 • z₀) 0
  have hD₁_nn : 0 ≤ D₁ := infAnchorBound_nonneg _ _ _
  let ξSeq : ℕ → ℝ := fun k ↦ ‖x k - x (k - 1)‖
  have hrec : ∀ k ≥ 1, ξSeq (k + 1) ≤ (1 - (α - 1) / ((k : ℝ) + (α + 1))) * ξSeq k +
      (2 * (α - 1) * D₁) / (((k : ℝ) + (α + 1)) * ((k : ℝ) + (α + 1) - 1)) := by
    intro k hk
    have hvel := halpern_vel_le_infAnchorBound hS_lip hne_S 0 hs_Icc (β 0 • z₀) hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [Nat.add_sub_cancel] at hvel ⊢
    have hden1 : 0 < ((m + 1 : ℕ) : ℝ) + (α + 1) := by positivity
    have hden0 : 0 < (m : ℝ) + (α + 1) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have habs_s : |s (m + 1) - s m| =
        (α - 1) / ((((m + 1 : ℕ) : ℝ) + (α + 1)) * ((m : ℝ) + (α + 1))) := by
      rw [hs_eq (m + 1), hs_eq m]
      have hle_s : (α - 1) / (((m + 1 : ℕ) : ℝ) + (α + 1)) ≤ (α - 1) / ((m : ℝ) + (α + 1)) :=
        div_le_div_of_nonneg_left hc.le hden0 (by push_cast; linarith)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_s), div_sub_div _ _ hden0.ne' hden1.ne']
      congr 1 <;> [push_cast; skip] <;> ring
    dsimp only [ξSeq, x, D₁] at hvel ⊢
    simp only [Nat.add_sub_cancel] at hvel ⊢
    rw [habs_s, hs_eq (m + 1)] at hvel
    rw [show (((m + 1 : ℕ) : ℝ) + (α + 1) - 1) = (m : ℝ) + (α + 1) by push_cast; ring]
    exact hvel.trans_eq (by ring)
  have hx_vel_bound : ∃ C ≥ 0, ∀ k ≥ 1,
      ‖x (k + 1) - x k‖ ≤ C * (1 / (k : ℝ) ^ min (α - 1) 1) := by
    rcases lt_trichotomy (α - 1) 1 with h_lt | h_eq | h_gt
    · rw [min_eq_left h_lt.le]
      obtain ⟨C, hC_nn, hC⟩ := MonotoneEquation.polyak_exists_bound_of_lt_one
        (ξ := ξSeq) (b := α + 1) (c := α - 1) (d := 2 * (α - 1) * D₁)
        (fun _ _ ↦ norm_nonneg _) (by linarith) (by positivity) hc h_lt hrec
      refine ⟨C, hC_nn, fun k hk ↦ ?_⟩
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hk1 := hC (k + 1) (Nat.succ_pos k)
      dsimp only [ξSeq] at hk1
      simp only [Nat.add_sub_cancel] at hk1
      exact hk1.trans ((div_le_div_of_nonneg_left hC_nn (Real.rpow_pos_of_pos hk_pos _)
        (Real.rpow_le_rpow hk_pos.le (by push_cast; linarith) hc.le)).trans_eq (by ring))
    · have hα2 : α = 2 := by linarith
      rw [h_eq, min_self]
      obtain ⟨C, hC_nn, hC⟩ := halpern_zero_anchor_shifted_lieder_vel_bound hS_lip
        hne_S (β 0 • z₀)
      have hs_eq3 : s = fun n : ℕ ↦ 1 / ((n : ℝ) + 3) := by
        funext n; rw [hs_eq n, hα2]; norm_num
      refine ⟨C, hC_nn, fun k hk ↦ ?_⟩
      have h := hC k hk
      dsimp only [x]
      rwa [hs_eq3, Real.rpow_one]
    · rw [min_eq_right h_gt.le]
      obtain ⟨C, hC_nn, hC⟩ := MonotoneEquation.polyak_exists_bound_of_one_lt
        (ξ := ξSeq) (b := α + 1) (c := α - 1) (d := 2 * (α - 1) * D₁)
        (fun _ _ ↦ norm_nonneg _) (by linarith) (by positivity) h_gt (by linarith) hrec
      refine ⟨C, hC_nn, fun k hk ↦ ?_⟩
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hk1 := hC (k + 1) (Nat.succ_pos k)
      dsimp only [ξSeq] at hk1
      simp only [Nat.add_sub_cancel] at hk1
      exact hk1.trans ((div_le_div_of_nonneg_left hC_nn hk_pos
        (by push_cast; linarith)).trans_eq (by rw [Real.rpow_one]; ring))
  obtain ⟨Cx, hCx_nn, hCx⟩ := hx_vel_bound
  have hx_res_succ_O : (fun k : ℕ ↦ ‖x (k + 1) - T (x (k + 1))‖) =O[atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ) ^ min (α - 1) 1) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨lam⁻¹ * (Cx + 2 * D₁ * (α - 1)), eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩⟩
    have hk1_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hres_k := halpern_residual_succ_le_infAnchorBound hS_lip hne_S 0 hs_Icc (β 0 • z₀) k
    have h1s : (1 - s k) * ‖x (k + 1) - x k‖ ≤ ‖x (k + 1) - x k‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hs_Icc k).1])
    have hrpow_le : (k : ℝ) ^ min (α - 1) 1 ≤ (k : ℝ) + (α + 1) :=
      (Real.rpow_le_rpow_of_exponent_le hk1_real hp_le_one).trans
        ((Real.rpow_one _).le.trans (by linarith))
    have hs_le : s k ≤ (α - 1) * (1 / (k : ℝ) ^ min (α - 1) 1) := by
      rw [hs_eq k, mul_one_div]
      exact div_le_div_of_nonneg_left hc.le (Real.rpow_pos_of_pos (by linarith) _) hrpow_le
    have hmul_s := mul_le_mul_of_nonneg_left hs_le (by positivity : 0 ≤ 2 * D₁)
    have hv := hCx k hk
    dsimp only [x, D₁] at hres_k ⊢
    have hS_bound : ‖x (k + 1) - S (x (k + 1))‖ ≤
        (Cx + 2 * D₁ * (α - 1)) * (1 / (k : ℝ) ^ min (α - 1) 1) := by
      linarith [show Cx * (1 / (k : ℝ) ^ min (α - 1) 1) +
        2 * D₁ * ((α - 1) * (1 / (k : ℝ) ^ min (α - 1) 1)) =
        (Cx + 2 * D₁ * (α - 1)) * (1 / (k : ℝ) ^ min (α - 1) 1) by ring]
    rw [Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (div_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg k) _)),
      norm_sub_eq_inv_mul_norm_sub_relaxedOp hlam_pos T (x (k + 1))]
    exact (mul_le_mul_of_nonneg_left hS_bound (inv_nonneg.mpr hlam_pos.le)).trans_eq
      (mul_assoc _ _ _).symm
  have hx_res_O : (fun k : ℕ ↦ ‖x k - T (x k)‖) =O[atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ) ^ min (α - 1) 1) :=
    isBigO_of_succ_inv_rpow hp_pos.le (fun _ ↦ norm_nonneg _) hx_res_succ_O
  obtain ⟨Bz, hBz_nn, hBz⟩ := hz_bdd
  have h1_sub_O : (fun k : ℕ ↦ (1 - β k) * ‖z k‖) =O[atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ) ^ min (α - 1) 1) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨(α - 1) * Bz, eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩⟩
    have hk1_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hrpow_le : (k : ℝ) ^ min (α - 1) 1 ≤ (k : ℝ) + α :=
      (Real.rpow_le_rpow_of_exponent_le hk1_real hp_le_one).trans
        ((Real.rpow_one _).le.trans (by linarith))
    have hdiv_le : 1 - β k ≤ (α - 1) * (1 / (k : ℝ) ^ min (α - 1) 1) := by
      rw [h1_sub_β k, mul_one_div]
      exact div_le_div_of_nonneg_left hc.le (Real.rpow_pos_of_pos (by linarith) _) hrpow_le
    rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr (hβ_Icc k).2) (norm_nonneg _)),
      Real.norm_of_nonneg (div_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg k) _))]
    calc (1 - β k) * ‖z k‖
        ≤ ((α - 1) * (1 / (k : ℝ) ^ min (α - 1) 1)) * Bz :=
          mul_le_mul hdiv_le (hBz k) (norm_nonneg _) (by positivity)
      _ = (α - 1) * Bz * (1 / (k : ℝ) ^ min (α - 1) 1) := by ring
  have hz_vel_O : (fun k : ℕ ↦ ‖z (k + 1) - z k‖) =O[atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ) ^ min (α - 1) 1) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun k ↦ ?_) |>.trans
      (h1_sub_O.add (hx_res_O.const_mul_left lam))
    rw [one_mul, Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (add_nonneg
      (mul_nonneg (sub_nonneg.mpr (hβ_Icc k).2) (norm_nonneg _))
      (mul_nonneg hlam_pos.le (norm_nonneg _))), ← hx_eq k]
    exact bcmIter_vel_le T hβ_Icc hlam_pos.le z₀ k
  have hz_res_O : (fun k : ℕ ↦ ‖z k - T (z k)‖) =O[atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ) ^ min (α - 1) 1) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun k ↦ ?_) |>.trans
      ((h1_sub_O.const_mul_left 2).add hx_res_O)
    rw [one_mul, Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (add_nonneg
      (mul_nonneg zero_le_two (mul_nonneg (sub_nonneg.mpr (hβ_Icc k).2) (norm_nonneg _)))
      (norm_nonneg _)), ← mul_assoc, ← hx_eq k]
    exact bcmIter_residual_le hT.lipschitzWith_one hβ_Icc lam z₀ k
  exact ⟨hz_vel_O, hz_res_O, hconv_z⟩

/-- **Endpoint counterexample for the Boț–Csetnek–Meier iteration at $\lambda = 1 / \theta$**:
on $\mathbb{R}$, for the $1$-averaged reflection $T(x) = 2 - x$ ($\theta = 1$, $\mathrm{Fix}\,T =
\{1\}$) with $\lambda = 1 = 1 / \theta$ and $z_0 = 4$, there exists a sequence $\beta_k \in (0, 1)$
satisfying $\lim_{k \to +\infty} \beta_k = 1$ and $\sum_{k \ge 0} (1 - \beta_k) = +\infty$ (without
$\sum_{k \ge 0} |\beta_{k+1} - \beta_k| < +\infty$) for which `bcmIter T β 1 4` oscillates and
fails to converge to any real limit (in particular, fails to converge to
$\pi_{\mathrm{Fix}\,T}(0)$). -/
theorem bcmIter_endpoint_not_convergent_counterexample :
    let T : ℝ → ℝ := fun x ↦ 2 - x
    let β : ℕ → ℝ := fun k ↦ match k with
      | 0 => 1 / 2
      | m + 1 =>
        if m % 2 = 0 then 1 - 1 / (((m / 2 : ℕ) : ℝ) + 10)
        else 1 - 1 / (((m / 2 : ℕ) : ℝ) + 10) ^ 2
    IsThetaAveraged 1 T ∧ (Function.fixedPoints T).Nonempty ∧
      (∀ k, β k ∈ Set.Ioo (0 : ℝ) 1) ∧ Tendsto β atTop (𝓝 1) ∧
      ¬ Summable (fun k ↦ 1 - β k) ∧
      ¬ (∃ l : ℝ, Tendsto (bcmIter T β 1 4) atTop (𝓝 l)) ∧
      ¬ Tendsto (bcmIter T β 1 4) atTop
          (𝓝 (Metric.nearestPointProj (Function.fixedPoints T) 0)) := by
  intro T β
  have hβ_zero : β 0 = 1 / 2 := rfl
  have hβ_odd : ∀ n : ℕ, β (2 * n + 1) = 1 - 1 / ((n : ℝ) + 10) := fun n ↦ by
    dsimp [β]
    split_ifs with h
    · rw [Nat.mul_div_right n two_pos]
    · omega
  have hβ_even : ∀ n : ℕ, β (2 * n + 2) = 1 - 1 / ((n : ℝ) + 10) ^ 2 := fun n ↦ by
    dsimp [β]
    split_ifs with h
    · omega
    · rw [show (2 * n + 1) / 2 = n by omega]
  have hT_lip : LipschitzWith 1 T := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, T]
    rw [show (2 - x) - (2 - y) = -(x - y) by ring, abs_neg]
  have hT_avg : IsThetaAveraged 1 T := isThetaAveraged_one_iff.mpr hT_lip
  have h1_fix : (1 : ℝ) ∈ Function.fixedPoints T := by change (2 : ℝ) - 1 = 1; norm_num
  have hβ_Ioo : ∀ k : ℕ, β k ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦ by
    cases k with
    | zero => rw [hβ_zero]; constructor <;> norm_num
    | succ m =>
      dsimp [β]
      set u : ℝ := ((m / 2 : ℕ) : ℝ) + 10
      have hu : (10 : ℝ) ≤ u := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) (m / 2)]
      split_ifs
      · have hle : 1 / u ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hu
        have hpos : 0 < 1 / u := div_pos one_pos (by linarith)
        exact ⟨by linarith, by linarith⟩
      · have hle : 1 / u ^ 2 ≤ 1 / 100 :=
          one_div_le_one_div_of_le (by norm_num) (by nlinarith)
        have hpos : 0 < 1 / u ^ 2 := div_pos one_pos (by positivity)
        exact ⟨by linarith, by linarith⟩
  have h1_sub_lim : Tendsto (fun k : ℕ ↦ 1 - β (k + 1)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun m : ℕ ↦ 1 / (((m / 2 : ℕ) : ℝ) + 10)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop <| Filter.tendsto_atTop.mpr fun B ↦ by
        filter_upwards [eventually_ge_atTop (2 * ⌈max B 0⌉₊)] with m hm
        have hdiv : ⌈max B 0⌉₊ ≤ m / 2 := by omega
        have hcast : (⌈max B 0⌉₊ : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := by exact_mod_cast hdiv
        linarith [le_max_left B 0, Nat.le_ceil (max B 0)]
    refine squeeze_zero (fun m ↦ sub_nonneg.mpr (hβ_Ioo (m + 1)).2.le) (fun m ↦ ?_) hupper
    dsimp [β]
    set u : ℝ := ((m / 2 : ℕ) : ℝ) + 10
    have hu : (10 : ℝ) ≤ u := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) (m / 2)]
    split_ifs
    · linarith
    · rw [sub_sub_cancel]
      exact one_div_le_one_div_of_le (by linarith) (by nlinarith)
  have hβ_one : Tendsto β atTop (𝓝 1) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub h1_sub_lim
    simpa using h
  have hβ_div : ¬ Summable (fun k ↦ 1 - β k) := fun hsum ↦ by
    have hodd : Summable (fun n : ℕ ↦ 1 - β (2 * n + 1)) :=
      hsum.comp_injective (i := fun n : ℕ ↦ 2 * n + 1) fun _ _ h ↦ by dsimp at h; omega
    have hcongr : Summable (fun n : ℕ ↦ ((n + 10 : ℕ) : ℝ)⁻¹) :=
      hodd.congr fun n ↦ by
        rw [hβ_odd n, sub_sub_cancel, one_div, Nat.cast_add]
        norm_num
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 10).mp hcongr)
  set z := bcmIter T β 1 4
  let x : ℕ → ℝ := fun k ↦ β k * z k
  have hx_zero : x 0 = 2 := by dsimp [x, z]; rw [hβ_zero]; norm_num
  have hx_succ : ∀ k : ℕ, x (k + 1) = β (k + 1) * (2 - x k) := fun k ↦ by
    dsimp [x, z]
    rw [bcmIter_succ_eq_relaxedOp, relaxedOp_one]
    simp [T]
  have hosc : ∀ m : ℕ, (3 / 2 ≤ x (2 * m) ∧ x (2 * m) ≤ 2) ∧
      (0 ≤ x (2 * m + 1) ∧ x (2 * m + 1) ≤ 1 / 2) := by
    intro m
    induction m with
    | zero =>
      have h0 : x 0 = 2 := hx_zero
      have h1 : x 1 = 0 := by rw [hx_succ 0, h0, sub_self, mul_zero]
      rw [Nat.mul_zero, h0, zero_add, h1]
      exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    | succ n ih =>
      obtain ⟨⟨he_lo, he_hi⟩, _⟩ := ih
      set u : ℝ := (n : ℝ) + 10
      have hu : (10 : ℝ) ≤ u := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hu_ne : u ≠ 0 := by linarith
      have hx_odd : x (2 * n + 1) = (1 - 1 / u) * (2 - x (2 * n)) := by
        rw [hx_succ (2 * n), hβ_odd n]
      have hu_inv_le : 1 / u ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hu
      have hu_inv_pos : 0 < 1 / u := div_pos one_pos (by linarith)
      have hodd_lo : 0 ≤ x (2 * n + 1) := by rw [hx_odd]; nlinarith
      have hodd_hi : x (2 * n + 1) ≤ 1 / 2 := by rw [hx_odd]; nlinarith
      have hx_even : x (2 * (n + 1)) = (1 - 1 / u ^ 2) * (2 - x (2 * n + 1)) := by
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, hx_succ (2 * n + 1),
          show 2 * n + 1 + 1 = 2 * n + 2 by omega, hβ_even n]
      have heven_hi : x (2 * (n + 1)) ≤ 2 := by
        rw [hx_even]
        have : 0 < 1 / u ^ 2 := div_pos one_pos (by positivity)
        nlinarith
      have heven_lo : 3 / 2 ≤ x (2 * (n + 1)) := by
        rw [hx_even, hx_odd]
        have hstep1 : 3 / 2 + 1 / (2 * u) ≤ 2 - (1 - 1 / u) * (2 - x (2 * n)) := by
          have hle_half : (1 - 1 / u) * (2 - x (2 * n)) ≤ (1 - 1 / u) * (1 / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          linarith [show 2 - (1 - 1 / u) * (1 / 2) = 3 / 2 + 1 / (2 * u) by field_simp; ring]
        have hfac_nn : 0 ≤ 1 - 1 / u ^ 2 := by
          have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 100)
            (by nlinarith : (100 : ℝ) ≤ u ^ 2)
          linarith
        have hmul := mul_le_mul_of_nonneg_left hstep1 hfac_nn
        have hpoly : 3 / 2 ≤ (1 - 1 / u ^ 2) * (3 / 2 + 1 / (2 * u)) := by
          have hdiff : (1 - 1 / u ^ 2) * (3 / 2 + 1 / (2 * u)) - 3 / 2 =
              (u ^ 2 - 3 * u - 1) / (2 * u ^ 3) := by field_simp; ring
          have hpos_num : 0 ≤ (u ^ 2 - 3 * u - 1) / (2 * u ^ 3) :=
            div_nonneg (by nlinarith) (by positivity)
          linarith
        linarith
      have hnext_odd : 0 ≤ x (2 * (n + 1) + 1) ∧ x (2 * (n + 1) + 1) ≤ 1 / 2 := by
        set u1 : ℝ := ((n + 1 : ℕ) : ℝ) + 10
        have hu1 : (10 : ℝ) ≤ u1 := by dsimp [u1]; linarith [Nat.cast_nonneg (α := ℝ) (n + 1)]
        rw [hx_succ (2 * (n + 1)), hβ_odd (n + 1)]
        have hinv1 : 0 < 1 / u1 ∧ 1 / u1 ≤ 1 / 10 :=
          ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) hu1⟩
        exact ⟨by nlinarith, by nlinarith⟩
      exact ⟨⟨heven_lo, heven_hi⟩, hnext_odd⟩
  have hno_lim : ¬ ∃ l : ℝ, Tendsto z atTop (𝓝 l) := by
    rintro ⟨l, hl⟩
    have hx_lim : Tendsto x atTop (𝓝 l) := by simpa [x] using hβ_one.mul hl
    have heven_lim : Tendsto (fun m : ℕ ↦ x (2 * m)) atTop (𝓝 l) :=
      hx_lim.comp (StrictMono.tendsto_atTop (φ := fun m : ℕ ↦ 2 * m) fun _ _ h ↦ by dsimp; omega)
    have hodd_lim : Tendsto (fun m : ℕ ↦ x (2 * m + 1)) atTop (𝓝 l) :=
      hx_lim.comp
        (StrictMono.tendsto_atTop (φ := fun m : ℕ ↦ 2 * m + 1) fun _ _ h ↦ by dsimp; omega)
    have hl_ge : 3 / 2 ≤ l := ge_of_tendsto heven_lim (Eventually.of_forall fun m ↦ (hosc m).1.1)
    have hl_le : l ≤ 1 / 2 := le_of_tendsto hodd_lim (Eventually.of_forall fun m ↦ (hosc m).2.2)
    linarith
  exact ⟨hT_avg, ⟨1, h1_fix⟩, hβ_Ioo, hβ_one, hβ_div, hno_lim, fun h ↦ hno_lim ⟨_, h⟩⟩

/-- Non-vacuity witness showing that `bcmIter_tendsto_of_summable_diff` (including the endpoint
$\lambda = 1 / \theta = 2$) and `bcmIter_tendsto_of_lt_inv_theta` ($\lambda = 1 < 2$) inhabit the
upper endpoint $\beta_k = 1 \in (0, 1]$: for $T(x) = \frac{1}{2} x$ on $\mathbb{R}$
($\theta = \frac{1}{2}$) and $\beta_0 = \beta_1 = 1$, $\beta_{k+2} = 1 - \frac{1}{k + 2}$, both
theorems apply and yield convergence to $\pi_{\mathrm{Fix}\,T}(0)$. -/
theorem bcmIter_beta_eq_one_witness :
    let T : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x
    let β : ℕ → ℝ := fun k ↦ match k with
      | 0 => 1
      | 1 => 1
      | m + 2 => 1 - 1 / ((m : ℝ) + 2)
    IsThetaAveraged (1 / 2 : ℝ) T ∧ (Function.fixedPoints T).Nonempty ∧
      (∀ k, β k ∈ Set.Ioc (0 : ℝ) 1) ∧ β 0 = 1 ∧ β 1 = 1 ∧
      Tendsto β atTop (𝓝 1) ∧ ¬ Summable (fun k ↦ 1 - β k) ∧
      Summable (fun k ↦ |β (k + 1) - β k|) ∧
      Tendsto (bcmIter T β 2 3) atTop
        (𝓝 (Metric.nearestPointProj (Function.fixedPoints T) 0)) ∧
      Tendsto (bcmIter T β 1 3) atTop
        (𝓝 (Metric.nearestPointProj (Function.fixedPoints T) 0)) := by
  intro T β
  have hT : IsThetaAveraged (1 / 2 : ℝ) T := isThetaAveraged_iff.mpr
    ⟨⟨by norm_num, by norm_num⟩, fun _ ↦ 0, (LipschitzWith.const 0).weaken zero_le_one,
      fun x ↦ by dsimp [T]; ring⟩
  have hfix : (0 : ℝ) ∈ Function.fixedPoints T := by change (1 / 2 : ℝ) * 0 = 0; ring
  have hβ_Ioc : ∀ k : ℕ, β k ∈ Set.Ioc (0 : ℝ) 1 := fun k ↦ by
    rcases k with _ | _ | m
    · exact ⟨zero_lt_one, le_rfl⟩
    · exact ⟨zero_lt_one, le_rfl⟩
    · have hm : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have h1 : 1 / ((m : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hm
      have hpos : 0 < 1 / ((m : ℝ) + 2) := by positivity
      exact ⟨by dsimp [β]; linarith, by dsimp [β]; linarith⟩
  have hinv_lim : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hβ_one : Tendsto β atTop (𝓝 1) := by
    rw [← tendsto_add_atTop_iff_nat 2]
    simpa [β] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv_lim
  have hβ_div : ¬ Summable (fun k ↦ 1 - β k) := fun hsum ↦ by
    have h2 : Summable (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ)⁻¹) :=
      ((summable_nat_add_iff 2).mpr hsum).congr fun m ↦ by
        dsimp [β]; rw [sub_sub_cancel, one_div, Nat.cast_add]; norm_num
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 2).mp h2)
  have hβ_bv : Summable (fun k ↦ |β (k + 1) - β k|) := by
    rw [← summable_nat_add_iff 2]
    refine summable_of_sum_range_le (c := 1) (fun _ ↦ abs_nonneg _) fun N ↦ ?_
    have heq : ∀ m ∈ Finset.range N, |β (m + 3) - β (m + 2)| = β (m + 3) - β (m + 2) :=
      fun m _ ↦ abs_of_nonneg <| by
        dsimp [β]
        have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        have hle : 1 / (((m + 1 : ℕ) : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
          div_le_div_of_nonneg_left zero_le_one hm2 (by push_cast; linarith)
        linarith
    rw [Finset.sum_congr rfl heq, Finset.sum_range_sub (fun m ↦ β (m + 2)) N]
    linarith [(hβ_Ioc (N + 2)).2, (hβ_Ioc 2).1]
  have hconv_bv := (bcmIter_tendsto_of_summable_diff hT ⟨0, hfix⟩ two_pos (by norm_num)
    hβ_Ioc hβ_one hβ_div hβ_bv 3).2
  have hconv_lt := (bcmIter_tendsto_of_lt_inv_theta hT ⟨0, hfix⟩ one_pos (by norm_num)
    hβ_Ioc hβ_one hβ_div 3).2
  exact ⟨hT, ⟨0, hfix⟩, hβ_Ioc, rfl, rfl, hβ_one, hβ_div, hβ_bv, hconv_bv, hconv_lt⟩

end BotCsetnekMeier

/-! ### Section 4.3: Kim's Accelerated Proximal Point Method and $\ell^2(\mathbb{N})$ Witness -/

section KimAPPM

/-- The resolvent $J_{\eta A} = (\mathrm{Id} + \eta A)^{-1}$ of a maximally monotone operator on a
real Hilbert space is $(1 / 2)$-averaged for every $\eta > 0$. -/
theorem isThetaAveraged_one_half_resolvent
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A) {η : ℝ} (hη : 0 < η) :
    IsThetaAveraged (1 / 2 : ℝ) (MonotoneOperator.resolvent A η) :=
  isThetaAveraged_of_isAveraged
    (isFirmlyNonexpansive_iff_isAveraged_one_half.mp (hA.isFirmlyNonexpansive_resolvent hη))

/-- **Non-asymptotic Lieder squared-velocity bound for Kim's Accelerated Proximal Point Method**
on any real Hilbert space:
$(k + 2)^2 \|x_{k+1} - x_k\|^2 \le \frac{2(6 + \pi^2)}{3}\,\mathrm{dist}(x_0, \mathrm{zer}\,A)^2$.
-/
theorem kimAPPM_lieder_vel_sq_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (hne : (MonotoneOperator.zeroSet A).Nonempty) {η : ℝ} (hη : 0 < η) (x₀ : H) (k : ℕ) :
    let x := kimAPPMX (MonotoneOperator.resolvent A η) x₀
    ((k : ℝ) + 2) ^ 2 * ‖x (k + 1) - x k‖ ^ 2 ≤
      (2 * (6 + Real.pi ^ 2) / 3) * Metric.infDist x₀ (MonotoneOperator.zeroSet A) ^ 2 := by
  intro x
  have hJ : IsThetaAveraged (1 / 2 : ℝ) (MonotoneOperator.resolvent A η) :=
    isThetaAveraged_one_half_resolvent hA hη
  have hS_lip : LipschitzWith 1 (relaxedOp 2 (MonotoneOperator.resolvent A η)) :=
    hJ.lipschitzWith_one_relaxedOp zero_le_two (by norm_num)
  have hfix : Function.fixedPoints (relaxedOp 2 (MonotoneOperator.resolvent A η)) =
      MonotoneOperator.zeroSet A :=
    (fixedPoints_relaxedOp two_ne_zero _).trans (hA.fixedPoints_resolvent hη)
  have h := halpern_lieder_self_vel_sq_le hS_lip (hfix.symm ▸ hne) x₀ k
  dsimp only [x]
  rw [kimAPPMX_eq_halpernIter]
  rwa [hfix] at h

/-- **Strong convergence and $O(1 / k)$ rates for Kim's Accelerated Proximal Point Method** on
arbitrary (possibly infinite-dimensional) real Hilbert spaces:
$\|x_{k+1} - x_k\| = O(1 / k)$, $\|x_k - J_{\eta A}(x_k)\| = O(1 / k)$, and
$x_k \to \pi_{\mathrm{zer}\,A}(x_0)$ strongly. -/
theorem kimAPPM_rates_and_tendsto
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (hne : (MonotoneOperator.zeroSet A).Nonempty) {η : ℝ} (hη : 0 < η) (x₀ : H) :
    let x := kimAPPMX (MonotoneOperator.resolvent A η) x₀
    ((fun k : ℕ ↦ ‖x (k + 1) - x k‖) =O[atTop] (fun k : ℕ ↦ 1 / (k : ℝ))) ∧
      ((fun k : ℕ ↦ ‖x k - MonotoneOperator.resolvent A η (x k)‖) =O[atTop]
        (fun k : ℕ ↦ 1 / (k : ℝ))) ∧
      Tendsto x atTop (𝓝 (Metric.nearestPointProj (MonotoneOperator.zeroSet A) x₀)) := by
  intro x
  have hJ : IsThetaAveraged (1 / 2 : ℝ) (MonotoneOperator.resolvent A η) :=
    isThetaAveraged_one_half_resolvent hA hη
  have hfix_J : Function.fixedPoints (MonotoneOperator.resolvent A η) =
      MonotoneOperator.zeroSet A := hA.fixedPoints_resolvent hη
  obtain ⟨hvel, hres_succ, hconv⟩ := averaged_halpern_inv_linear_rates_and_tendsto hJ
    (hfix_J.symm ▸ hne) two_pos (by norm_num) x₀ x₀ one_lt_two
  have hα_eq : (fun k : ℕ ↦ ((2 : ℝ) - 1) / ((k : ℝ) + 2)) = fun k : ℕ ↦ 1 / ((k : ℝ) + 2) := by
    funext k; norm_num
  have hmin_eq : min ((2 : ℝ) - 1) 1 = 1 := by norm_num
  simp only [hα_eq, hmin_eq, Real.rpow_one] at hvel hres_succ hconv
  rw [← kimAPPMX_eq_halpernIter, hfix_J] at hconv
  rw [← kimAPPMX_eq_halpernIter] at hvel hres_succ
  have hres_rpow : (fun k : ℕ ↦ ‖x (k + 1) - MonotoneOperator.resolvent A η (x (k + 1))‖) =O[atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ) ^ (1 : ℝ)) := by simpa only [Real.rpow_one] using hres_succ
  have hres : (fun k : ℕ ↦ ‖x k - MonotoneOperator.resolvent A η (x k)‖) =O[atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ)) := by
    simpa only [Real.rpow_one] using
      isBigO_of_succ_inv_rpow zero_le_one (fun _ ↦ norm_nonneg _) hres_rpow
  exact ⟨hvel, hres, hconv⟩

/-- **Infinite-dimensional $\ell^2(\mathbb{N})$ non-vacuity witness** simultaneously instantiating
`averaged_halpern_tendsto_of_lt_inv_theta` (with distinct non-zero initial point and anchor under
strict relaxation $0 < \lambda < 1 / \theta$) and `kimAPPM_rates_and_tendsto` on
$\ell^2(\mathbb{N})$. -/
theorem discrete_lp_nat_two_nonvacuity_witness :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    ¬ FiniteDimensional ℝ E ∧
      ∃ (A : E → Set E) (x₀ v : E) (α : ℕ → ℝ),
        MonotoneOperator.IsMaximalMonotone A ∧ (MonotoneOperator.zeroSet A).Nonempty ∧
        x₀ ≠ 0 ∧ v ≠ 0 ∧ v ≠ x₀ ∧ IsHalpernStepSeq α ∧
        IsThetaAveraged (1 / 2 : ℝ) (MonotoneOperator.resolvent A 1) ∧
        Tendsto (halpernIter (relaxedOp 1 (MonotoneOperator.resolvent A 1)) v α x₀) atTop
          (𝓝 (Metric.nearestPointProj (Function.fixedPoints (MonotoneOperator.resolvent A 1)) v)) ∧
        ((fun k : ℕ ↦
          ‖kimAPPMX (MonotoneOperator.resolvent A 1) x₀ (k + 1) -
            kimAPPMX (MonotoneOperator.resolvent A 1) x₀ k‖) =O[atTop]
          (fun k : ℕ ↦ 1 / (k : ℝ))) ∧
        ((fun k : ℕ ↦
          ‖kimAPPMX (MonotoneOperator.resolvent A 1) x₀ k -
            MonotoneOperator.resolvent A 1 (kimAPPMX (MonotoneOperator.resolvent A 1) x₀ k)‖)
          =O[atTop] (fun k : ℕ ↦ 1 / (k : ℝ))) ∧
        Tendsto (kimAPPMX (MonotoneOperator.resolvent A 1) x₀) atTop
          (𝓝 (Metric.nearestPointProj (MonotoneOperator.zeroSet A) x₀)) := by
  intro E
  refine ⟨MonotoneEquation.not_finiteDimensional_lp_nat_two, ?_⟩
  let A : E → Set E := MonotoneOperator.ofFun (id : E → E)
  have hA_mono : IsMonotoneOperator (id : E → E) :=
    isMonotoneOperator_iff.mpr fun x y ↦ real_inner_self_nonneg
  have hA : MonotoneOperator.IsMaximalMonotone A :=
    MonotoneOperator.isMaximalMonotone_ofFun_of_continuous hA_mono continuous_id
  have hzer : (MonotoneOperator.zeroSet A).Nonempty :=
    ⟨0, by simp [A, MonotoneOperator.zeroSet_ofFun]⟩
  let x₀ : E := lp.single 2 0 (1 : ℝ)
  let v : E := lp.single 2 1 (1 : ℝ)
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun u : E ↦ (u : ℕ → ℝ) 0) h
    simp [x₀] at h0
  have hv_ne : v ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun u : E ↦ (u : ℕ → ℝ) 1) h
    simp [v] at h1
  have hv_ne_x₀ : v ≠ x₀ := fun h ↦ by
    have h0 := congrArg (fun u : E ↦ (u : ℕ → ℝ) 0) h
    simp [v, x₀] at h0
  let α : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  have hα : IsHalpernStepSeq α := by
    have h := isHalpernStepSeq_inv_linear one_lt_two
    have heq : (fun k : ℕ ↦ ((2 : ℝ) - 1) / ((k : ℝ) + 2)) = α := by funext k; dsimp [α]; norm_num
    rwa [heq] at h
  have hJ : IsThetaAveraged (1 / 2 : ℝ) (MonotoneOperator.resolvent A 1) :=
    isThetaAveraged_one_half_resolvent hA one_pos
  have hfix_ne : (Function.fixedPoints (MonotoneOperator.resolvent A 1)).Nonempty := by
    rwa [hA.fixedPoints_resolvent one_pos]
  have hhalp := (averaged_halpern_tendsto_of_lt_inv_theta hJ hfix_ne one_pos (by norm_num) v hα
    x₀).2
  obtain ⟨hk_vel, hk_res, hk_conv⟩ := kimAPPM_rates_and_tendsto hA hzer one_pos x₀
  exact ⟨A, x₀, v, α, hA, hzer, hx₀_ne, hv_ne, hv_ne_x₀, hα, hJ, hhalp, hk_vel, hk_res, hk_conv⟩

end KimAPPM

end Papers.arxiv_2406_00852
