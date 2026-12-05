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

public import Papers.arxiv_2403_05293.SmallLambdaEnergy

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Small-$\lambda$ Positivity, Gradient Integral, and Time-Varying Mirror Flow

This module formalizes Proposition 3 (`small_lambda`), Appendix Lemma 1 (`gradient_integral`), and
Proposition 4 (`prop:2nd_order_MF`) of Papazov, Pesme, and Flammarion (`arXiv:2403.05293v1`),
building on `GFAndODE` and `SmallLambdaEnergy` (which contains the $\theta_0 \neq 0$
counterexample `not_small_lambda_of_nonzero_init`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Proposition 3 (`small_lambda`)**: `prop_small_lambda_finite`, `prop_small_lambda`,
  `prop_small_lambda_of_zero_init`.
- **Appendices C.2 (`gradient_integral`, `prop:2nd_order_MF`)**: `lemma_gradient_integral`,
  `mgfXi`, `mgfAlphaPlus`, `mgfAlphaMinus`, `mgfPhi`, `gradMirrorPotential_mgfPhi_eq_mgfXi`,
  `prop_second_order_mirror_flow`, `prop_second_order_mirror_flow_of_pos`.
-/

public section

namespace Papers.arxiv_2403_05293

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### 0. Private Calculus and Coordinate Helpers -/

section Helpers

private lemma differentiable_of_contDiff_two' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 2 f) : Differentiable ℝ f ∧ Differentiable ℝ (deriv f) := by
  have h2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) f := hf
  have hsucc := (contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp h2
  exact ⟨hsucc.1, (contDiff_one_iff_deriv.mp hsucc.2.2).1⟩

private lemma deriv_ofLp_eq {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Differentiable ℝ f) (i : Fin d) (t : ℝ) :
    deriv (fun s ↦ (f s).ofLp i) t = (deriv f t).ofLp i :=
  (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (hf t).hasDerivAt) :
    HasDerivAt (fun s ↦ (f s).ofLp i) ((deriv f t).ofLp i) t).deriv

private lemma proj_intervalIntegral_eq {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f) (i : Fin d) (a b : ℝ) :
    (∫ s in a..b, f s).ofLp i = ∫ s in a..b, (f s).ofLp i :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm
    (hf.intervalIntegrable a b)).symm

private lemma intervalIntegral_mem_featureSpan {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f) (hmem : ∀ s, f s ∈ featureSpan X) (a b : ℝ) :
    (∫ s in a..b, f s) ∈ featureSpan X := by
  rw [← (featureSpan X).orthogonal_orthogonal, Submodule.mem_orthogonal]
  intro z hz
  have hint : ⟪z, ∫ s in a..b, f s⟫_ℝ = ∫ s in a..b, ⟪z, f s⟫_ℝ :=
    ((innerSL ℝ z).intervalIntegral_comp_comm (hf.intervalIntegrable a b)).symm
  rw [hint]
  have hzero : ∀ s, ⟪z, f s⟫_ℝ = 0 := fun s ↦ by
    rw [real_inner_comm]
    exact hz (f s) (hmem s)
  simp only [hzero, intervalIntegral.integral_zero]

private lemma tendsto_euclidean_iff {d : ℕ} {α : Type*} {l : Filter α}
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

private lemma continuous_grad_dln {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin d)} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun s ↦ gradLeastSquaresLoss X y (predictor (u s) (v s))) := by
  have hg : ContDiff ℝ 1 (gradLeastSquaresLoss X y) := by
    rw [show gradLeastSquaresLoss X y =
        fun θ ↦ (1 / (n : ℝ)) • ∑ i, (⟪X i, θ⟫_ℝ - y i) • X i from
      funext fun θ ↦ gradLeastSquaresLoss_def X y θ]
    exact ContDiff.const_smul _ (ContDiff.sum fun i _ ↦
      ((innerSL ℝ (X i)).contDiff.sub contDiff_const).smul contDiff_const)
  have hp : Continuous (fun s ↦ predictor (u s) (v s)) :=
    continuous_iff_continuousAt.mpr fun s ↦ tendsto_euclidean_iff.mpr fun i ↦ by
      simp only [predictor_ofLp]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hu).continuousAt.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hv).continuousAt
  exact hg.continuous.comp hp

private lemma ofLp_sq_le_norm_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    x.ofLp i ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.single_le_sum (f := fun j ↦ ‖x.ofLp j‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i) |>.trans_eq' ?_
  rw [Real.norm_eq_abs, sq_abs]

end Helpers

/-! ### 1. Small-$\lambda$ Positivity of Balancedness -/

section SmallLambda

private lemma abs_sq_sub_sq_integral_le {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam) {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v) (i : Fin d) {t : ℝ} (ht : 0 ≤ t) :
    |2 * lam * ∫ s in (0 : ℝ)..t,
        ((deriv u s).ofLp i ^ 2 - (deriv v s).ofLp i ^ 2) *
          (1 - Real.exp (-(t - s) / lam))| ≤
      2 * lam * (1 - Real.exp (-t / lam)) *
        leastSquaresLoss X y (predictor (u 0) (v 0)) := by
  let E₀ := leastSquaresLoss X y (predictor (u 0) (v 0))
  rcases differentiable_of_contDiff_two' h.contDiff_u with ⟨_, hu2⟩
  rcases differentiable_of_contDiff_two' h.contDiff_v with ⟨_, hv2⟩
  let g : ℝ → ℝ := fun s ↦
    ((deriv u s).ofLp i ^ 2 - (deriv v s).ofLp i ^ 2) * (1 - Real.exp (-(t - s) / lam))
  let G : ℝ → ℝ := fun s ↦
    (‖deriv u s‖ ^ 2 + ‖deriv v s‖ ^ 2) * (1 - Real.exp (-t / lam))
  have hg_cont : Continuous g := by
    have hdu := ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hu2.continuous).pow 2
    have hdv := ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hv2.continuous).pow 2
    exact (hdu.sub hdv).mul (continuous_const.sub (Real.continuous_exp.comp
      (((continuous_const.sub continuous_id).neg).div_const lam)))
  have hG_cont : Continuous G :=
    ((hu2.continuous.norm.pow 2).add (hv2.continuous.norm.pow 2)).mul continuous_const
  have hmono : ∫ s in (0 : ℝ)..t, |g s| ≤ ∫ s in (0 : ℝ)..t, G s := by
    refine intervalIntegral.integral_mono_on ht (hg_cont.abs.intervalIntegrable 0 t)
      (hG_cont.intervalIntegrable 0 t) fun s hs ↦ ?_
    have hexp_ge : Real.exp (-t / lam) ≤ Real.exp (-(t - s) / lam) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [hs.1]) hlam.le)
    have hexp_le1 : Real.exp (-(t - s) / lam) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) hlam.le)
    have hker_nn : 0 ≤ 1 - Real.exp (-(t - s) / lam) := by linarith
    have hker_le : 1 - Real.exp (-(t - s) / lam) ≤ 1 - Real.exp (-t / lam) := by linarith
    have hdiff_le : |(deriv u s).ofLp i ^ 2 - (deriv v s).ofLp i ^ 2| ≤
        ‖deriv u s‖ ^ 2 + ‖deriv v s‖ ^ 2 := by
      calc |(deriv u s).ofLp i ^ 2 - (deriv v s).ofLp i ^ 2|
          ≤ |(deriv u s).ofLp i ^ 2| + |(deriv v s).ofLp i ^ 2| := abs_sub _ _
        _ = (deriv u s).ofLp i ^ 2 + (deriv v s).ofLp i ^ 2 := by
            rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
        _ ≤ ‖deriv u s‖ ^ 2 + ‖deriv v s‖ ^ 2 :=
            add_le_add (ofLp_sq_le_norm_sq _ i) (ofLp_sq_le_norm_sq _ i)
    rw [abs_mul, abs_of_nonneg hker_nn]
    exact mul_le_mul hdiff_le hker_le hker_nn (by positivity)
  have hint_norm : ∫ s in (0 : ℝ)..t, (‖deriv u s‖ ^ 2 + ‖deriv v s‖ ^ 2) ≤ E₀ := by
    have hid := isDLNMGFSolution_energy_add_integral_eq h ht
    have hL := leastSquaresLoss_nonneg X y (predictor (u t) (v t))
    have hkin : 0 ≤ (lam / 2) * (‖deriv u t‖ ^ 2 + ‖deriv v t‖ ^ 2) := by positivity
    dsimp only [E₀]; linarith
  have hker0 : 0 ≤ 1 - Real.exp (-t / lam) := by
    have hexp := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht)
      hlam.le)
    linarith
  have hint_G : ∫ s in (0 : ℝ)..t, G s ≤ (1 - Real.exp (-t / lam)) * E₀ := by
    change ∫ s in (0 : ℝ)..t, (‖deriv u s‖ ^ 2 + ‖deriv v s‖ ^ 2) * (1 - Real.exp (-t / lam)) ≤ _
    rw [intervalIntegral.integral_mul_const, mul_comm]
    exact mul_le_mul_of_nonneg_left hint_norm hker0
  have hint_abs := (intervalIntegral.abs_integral_le_integral_abs ht).trans (hmono.trans hint_G)
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * lam)]
  calc 2 * lam * |∫ s in (0 : ℝ)..t, g s|
      ≤ 2 * lam * ((1 - Real.exp (-t / lam)) * E₀) :=
        mul_le_mul_of_nonneg_left hint_abs (by positivity)
    _ = 2 * lam * (1 - Real.exp (-t / lam)) * E₀ := by ring

/-- **Proposition 3 (`\label{small_lambda}`, General Loss, Coordinatewise)**: if $\lambda > 0$,
$\Delta_{0,i} > 0$, and $2\lambda \mathcal{L}(\theta_0) \le \Delta_{0,i}$, then coordinate $i$ of
balancedness admits a uniform positive lower bound $c > 0$ for all $t \ge 0$ (and hence at
$t = \infty$). -/
theorem prop_small_lambda_finite {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam) {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v) (i : Fin d)
    (hΔ : 0 < (balancedness (u 0) (v 0)).ofLp i)
    (hbd : 2 * lam * leastSquaresLoss X y (predictor (u 0) (v 0)) ≤
      (balancedness (u 0) (v 0)).ofLp i) :
    ∃ c > 0, ∀ t ≥ 0, c ≤ (balancedness (u t) (v t)).ofLp i := by
  let E₀ := leastSquaresLoss X y (predictor (u 0) (v 0))
  have hE₀ : 0 ≤ E₀ := leastSquaresLoss_nonneg X y _
  rcases eq_or_lt_of_le hE₀ with h0 | hpos
  · refine ⟨(balancedness (u 0) (v 0)).ofLp i, hΔ, fun t ht ↦ ?_⟩
    have hid := isDLNMGFSolution_sq_sub_sq_eq hlam h i ht
    have habs := abs_sq_sub_sq_integral_le hlam h i ht
    set I := 2 * lam * ∫ s in (0 : ℝ)..t,
      ((deriv u s).ofLp i ^ 2 - (deriv v s).ofLp i ^ 2) * (1 - Real.exp (-(t - s) / lam))
    have hrev : (balancedness (u 0) (v 0)).ofLp i - |I| ≤ (balancedness (u t) (v t)).ofLp i := by
      rw [balancedness_ofLp, balancedness_ofLp, hid]
      have htri := abs_add_le ((u 0).ofLp i ^ 2 - (v 0).ofLp i ^ 2 + I) (-I)
      simp only [add_neg_cancel_right, abs_neg] at htri
      linarith
    have h0' : leastSquaresLoss X y (predictor (u 0) (v 0)) = 0 := h0.symm
    have hI0 : |I| ≤ 0 := habs.trans_eq (by rw [h0', mul_zero])
    linarith [abs_nonneg I]
  · obtain ⟨hφ_int, hφ_lt⟩ := isDLNMGFSolution_integral_abs_deriv_sq_sub_lt hlam h hpos i
    let φ : ℝ → ℝ := fun s ↦ |(deriv u s).ofLp i ^ 2 - (deriv v s).ofLp i ^ 2|
    let J : ℝ := ∫ s in Ici (0 : ℝ), φ s
    have hc : 0 < (balancedness (u 0) (v 0)).ofLp i - 2 * lam * J := by
      have hlt : 2 * lam * J < 2 * lam * E₀ := mul_lt_mul_of_pos_left hφ_lt (by positivity)
      linarith
    refine ⟨(balancedness (u 0) (v 0)).ofLp i - 2 * lam * J, hc, fun t ht ↦ ?_⟩
    have hid := isDLNMGFSolution_sq_sub_sq_eq hlam h i ht
    set I := 2 * lam * ∫ s in (0 : ℝ)..t,
      ((deriv u s).ofLp i ^ 2 - (deriv v s).ofLp i ^ 2) * (1 - Real.exp (-(t - s) / lam))
    have hrev : (balancedness (u 0) (v 0)).ofLp i - |I| ≤ (balancedness (u t) (v t)).ofLp i := by
      rw [balancedness_ofLp, balancedness_ofLp, hid]
      have htri := abs_add_le ((u 0).ofLp i ^ 2 - (v 0).ofLp i ^ 2 + I) (-I)
      simp only [add_neg_cancel_right, abs_neg] at htri
      linarith
    rcases differentiable_of_contDiff_two' h.contDiff_u with ⟨_, hu2⟩
    rcases differentiable_of_contDiff_two' h.contDiff_v with ⟨_, hv2⟩
    let g : ℝ → ℝ := fun s ↦
      ((deriv u s).ofLp i ^ 2 - (deriv v s).ofLp i ^ 2) * (1 - Real.exp (-(t - s) / lam))
    have hg_cont : Continuous g := by
      have hdu := ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hu2.continuous).pow 2
      have hdv := ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hv2.continuous).pow 2
      exact (hdu.sub hdv).mul (continuous_const.sub (Real.continuous_exp.comp
        (((continuous_const.sub continuous_id).neg).div_const lam)))
    have hφ_cont : Continuous φ :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hu2.continuous).pow 2 |>.sub
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hv2.continuous).pow 2)).abs
    have hmono : ∫ s in (0 : ℝ)..t, |g s| ≤ ∫ s in (0 : ℝ)..t, φ s := by
      refine intervalIntegral.integral_mono_on ht (hg_cont.abs.intervalIntegrable 0 t)
        (hφ_cont.intervalIntegrable 0 t) fun s hs ↦ ?_
      have hexp_le : Real.exp (-(t - s) / lam) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) hlam.le)
      have hker_nn : 0 ≤ 1 - Real.exp (-(t - s) / lam) := by linarith
      have hker_le : 1 - Real.exp (-(t - s) / lam) ≤ 1 := by
        linarith [Real.exp_pos (-(t - s) / lam)]
      rw [abs_mul, abs_of_nonneg hker_nn]
      exact (mul_le_mul_of_nonneg_left hker_le (abs_nonneg _)).trans_eq (mul_one _)
    have hIoc_le : ∫ s in (0 : ℝ)..t, φ s ≤ J := by
      rw [intervalIntegral.integral_of_le ht]
      exact setIntegral_mono_set hφ_int (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall fun _ hs ↦ hs.1.le)
    have hI_le : |I| ≤ 2 * lam * J := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * lam)]
      exact mul_le_mul_of_nonneg_left
        ((intervalIntegral.abs_integral_le_integral_abs ht).trans (hmono.trans hIoc_le))
        (by positivity)
    linarith

/-- **Proposition 3 (`\label{small_lambda}`, General Loss, Uniform Lower Bound)**: if
$\lambda > 0$, $\Delta_{0,i} > 0$, and $2\lambda \mathcal{L}(\theta_0) \le \Delta_{0,i}$ for all
$i$, then $\Delta_t$ admits a uniform positive lower bound $c > 0$ for all $t \ge 0$ (and hence at
$t = \infty$). -/
theorem prop_small_lambda {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam) {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v)
    (hΔ : ∀ i, 0 < (balancedness (u 0) (v 0)).ofLp i)
    (hbd : ∀ i, 2 * lam * leastSquaresLoss X y (predictor (u 0) (v 0)) ≤
      (balancedness (u 0) (v 0)).ofLp i) :
    ∃ c > 0, ∀ t ≥ 0, ∀ i, c ≤ (balancedness (u t) (v t)).ofLp i := by
  by_cases hd : 0 < d
  · have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    choose cCoord hcPos hcLe using fun i ↦ prop_small_lambda_finite hlam h i (hΔ i) (hbd i)
    let c := Finset.univ.inf' hne cCoord
    have hc : 0 < c := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hcPos i
    exact ⟨c, hc, fun t ht i ↦ (Finset.inf'_le cCoord (Finset.mem_univ i)).trans (hcLe i t ht)⟩
  · refine ⟨1, one_pos, fun _ _ i ↦ False.elim (hd (lt_of_le_of_lt (Nat.zero_le _) i.isLt))⟩

private lemma leastSquaresLoss_zero_eq {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) :
    leastSquaresLoss X y 0 = (1 / (2 * (n : ℝ))) * ∑ j, y j ^ 2 := by
  simp [leastSquaresLoss_def]

/-- **Proposition 3 (`\label{small_lambda}`, Zero-Predictor Case)**: when $\theta_0 = 0$, if
$\lambda > 0$, $\Delta_{0,i} > 0$, and $\lambda \le \frac{n}{\|y\|_2^2} \Delta_{0,i}$ for all
$i$, then $\Delta_t$ admits a uniform positive lower bound $c > 0$ for all $t \ge 0$ (and hence at
$t = \infty$). -/
theorem prop_small_lambda_of_zero_init {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam) {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v) (hθ₀ : predictor (u 0) (v 0) = 0)
    (hΔ : ∀ i, 0 < (balancedness (u 0) (v 0)).ofLp i)
    (hbd : ∀ i, lam ≤ ((n : ℝ) / ∑ j, y j ^ 2) * (balancedness (u 0) (v 0)).ofLp i) :
    ∃ c > 0, ∀ t ≥ 0, ∀ i, c ≤ (balancedness (u t) (v t)).ofLp i := by
  refine prop_small_lambda hlam h hΔ fun i ↦ ?_
  have hysum : ∑ j, y j ^ 2 ≠ 0 := by
    intro hz; have h0 := hbd i; rw [hz, div_zero, zero_mul] at h0; linarith
  have hy_pos : 0 < ∑ j, y j ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hysum)
  have hn_ne : (n : ℝ) ≠ 0 := by
    intro hz; have h0 := hbd i; rw [hz, zero_div, zero_mul] at h0; linarith
  have hn_pos : (0 : ℝ) < n := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hn_ne)
  rw [hθ₀, leastSquaresLoss_zero_eq]
  have hmul := mul_le_mul_of_nonneg_left (hbd i) hy_pos.le
  have hl : (∑ j, y j ^ 2) * lam ≤ (n : ℝ) * (balancedness (u 0) (v 0)).ofLp i := by
    calc (∑ j, y j ^ 2) * lam
        ≤ (∑ j, y j ^ 2) * (((n : ℝ) / ∑ j, y j ^ 2) * (balancedness (u 0) (v 0)).ofLp i) :=
          hmul
      _ = (n : ℝ) * (balancedness (u 0) (v 0)).ofLp i := by field_simp [hysum]
  calc 2 * lam * ((1 / (2 * (n : ℝ))) * ∑ j, y j ^ 2)
      = ((∑ j, y j ^ 2) * lam) / (n : ℝ) := by field_simp [hn_ne]
    _ ≤ ((n : ℝ) * (balancedness (u 0) (v 0)).ofLp i) / (n : ℝ) :=
        div_le_div_of_nonneg_right hl hn_pos.le
    _ = (balancedness (u 0) (v 0)).ofLp i := by field_simp [hn_ne]

end SmallLambda

/-! ### 5. Gradient Integral Lemma and Second-Order Mirror Flow (Appendices C.2) -/

section GradientIntegralAndMirrorFlow

private lemma hasDerivAt_log_abs {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) (hft : f t ≠ 0) :
    HasDerivAt (fun s ↦ Real.log |f s|) (f' / f t) t := by
  rcases lt_trichotomy (f t) 0 with hlt | heq | hgt
  · have hev : (fun s ↦ Real.log |f s|) =ᶠ[𝓝 t] (fun s ↦ Real.log (-f s)) :=
      (hf.continuousAt.eventually (Iio_mem_nhds hlt)).mono fun s (hs : f s < 0) ↦ by
        dsimp only; rw [abs_of_neg hs]
    exact ((hf.fun_neg.log (neg_ne_zero.mpr hft)).congr_of_eventuallyEq hev).congr_deriv
      (neg_div_neg_eq f' (f t))
  · exact absurd heq hft
  · have hev : (fun s ↦ Real.log |f s|) =ᶠ[𝓝 t] (fun s ↦ Real.log (f s)) :=
      (hf.continuousAt.eventually (Ioi_mem_nhds hgt)).mono fun s (hs : 0 < f s) ↦ by
        dsimp only; rw [abs_of_pos hs]
    exact (hf.log hft).congr_of_eventuallyEq hev

private lemma integrableOn_deriv_div_sq {d : ℕ} {u v w : ℝ → EuclideanSpace ℝ (Fin d)}
    (hint : IntegrableOn (fun t ↦ ‖deriv u t‖ ^ 2 + ‖deriv v t‖ ^ 2) (Ici 0) volume)
    (hw : ContDiff ℝ 2 w) {T₀ c : ℝ} (hT₀ : 0 ≤ T₀) (hc : 0 < c)
    (hbd : ∀ t ≥ T₀, ∀ i, c ≤ |(w t).ofLp i|)
    (hdw_le : ∀ t i,
      deriv (fun s ↦ (w s).ofLp i) t ^ 2 ≤ 2 * (‖deriv u t‖ ^ 2 + ‖deriv v t‖ ^ 2)) :
    ∀ i, IntegrableOn (fun t ↦
      (deriv (fun s ↦ (w s).ofLp i) t / (w t).ofLp i) ^ 2) (Ici T₀) volume := fun i ↦ by
  have hdom : IntegrableOn (fun t ↦ (2 / c ^ 2) * (‖deriv u t‖ ^ 2 + ‖deriv v t‖ ^ 2))
      (Ici T₀) volume :=
    (hint.mono_set (Ici_subset_Ici.mpr hT₀)).const_mul (2 / c ^ 2)
  rcases differentiable_of_contDiff_two' hw with ⟨hw1, hw2⟩
  have hd_eq : deriv (fun s ↦ (w s).ofLp i) = fun s ↦ (deriv w s).ofLp i :=
    funext fun s ↦ deriv_ofLp_eq hw1 i s
  have hcont : ContinuousOn (fun t ↦
      (deriv (fun s ↦ (w s).ofLp i) t / (w t).ofLp i) ^ 2) (Ici T₀) := by
    rw [hd_eq]
    refine (((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hw2.continuous).continuousOn).div
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hw1.continuous).continuousOn)
      fun t ht ↦ abs_pos.mp (hc.trans_le (hbd t ht i))).pow 2)
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ici) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), div_pow]
  have hden : c ^ 2 ≤ (w t).ofLp i ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ hc.le (hbd t ht i) 2
  calc deriv (fun s ↦ (w s).ofLp i) t ^ 2 / (w t).ofLp i ^ 2
      ≤ (2 * (‖deriv u t‖ ^ 2 + ‖deriv v t‖ ^ 2)) / c ^ 2 :=
        div_le_div₀ (by positivity) (hdw_le t i) (by positivity) hden
    _ = (2 / c ^ 2) * (‖deriv u t‖ ^ 2 + ‖deriv v t‖ ^ 2) := by ring

private lemma exp_conv_tendsto_zero_of_integral_tendsto {lam : ℝ} (hlam : 0 < lam)
    {g : ℝ → ℝ} (hg : Continuous g) {gInf : ℝ}
    (hlim : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, g s) atTop (𝓝 gInf)) :
    Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, g s * Real.exp (-(t - s) / lam)) atTop (𝓝 0) := by
  let H : ℝ → ℝ := fun s ↦ (∫ r in (0 : ℝ)..s, g r) - gInf
  have hH_deriv : ∀ s, HasDerivAt H (g s) s := fun s ↦
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 s)
      (hg.stronglyMeasurableAtFilter volume (𝓝 s)) hg.continuousAt).sub_const gInf
  have hH_cont : Continuous H := continuous_iff_continuousAt.mpr fun s ↦ (hH_deriv s).continuousAt
  have hH_lim : Tendsto H atTop (𝓝 0) := by simpa using hlim.sub_const gInf
  have hibp : ∀ t : ℝ, ∫ s in (0 : ℝ)..t, g s * Real.exp (-(t - s) / lam) =
      H t + gInf * Real.exp (-t / lam) -
        (1 / lam) * ∫ s in (0 : ℝ)..t, H s * Real.exp (-(t - s) / lam) := fun t ↦ by
    have hv_d : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt (fun x ↦ Real.exp (-(t - x) / lam))
        ((1 / lam) * Real.exp (-(t - s) / lam)) s := fun s _ ↦ by
      have hlin : HasDerivAt (fun x ↦ -(t - x) / lam) (1 / lam) s :=
        (((hasDerivAt_const s t).sub (hasDerivAt_id' s)).neg.congr_deriv (by ring)).div_const lam
      exact (hlin.exp).congr_deriv (by ring)
    have hv'_int : IntervalIntegrable (fun s ↦ (1 / lam) * Real.exp (-(t - s) / lam))
        volume 0 t :=
      (continuous_const.mul (Real.continuous_exp.comp
        (((continuous_const.sub continuous_id).neg).div_const lam))).intervalIntegrable 0 t
    have hres := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun s _ ↦ hH_deriv s) hv_d
      (hg.intervalIntegrable 0 t) hv'_int
    have hH0 : H 0 = -gInf := by simp [H]
    have hlhs : ∫ s in (0 : ℝ)..t, H s * ((1 / lam) * Real.exp (-(t - s) / lam)) =
        (1 / lam) * ∫ s in (0 : ℝ)..t, H s * Real.exp (-(t - s) / lam) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    have hres' := hres
    rw [hlhs, hH0] at hres'
    simp only [sub_self, neg_zero, zero_div, Real.exp_zero, mul_one, sub_zero] at hres'
    linarith
  have hconv_H : Tendsto (fun t ↦
      (1 / lam) * ∫ s in (0 : ℝ)..t, H s * Real.exp (-(t - s) / lam)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hH_lim (ε / 2) (by positivity)
    let T₁ := max T₀ 0
    have hT₁ : 0 ≤ T₁ := le_max_right _ _
    obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT₁⟩ hH_cont.abs.continuousOn
    let M : ℝ := max |H s₀| 1
    have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hexp_lim : Tendsto (fun t ↦ M * Real.exp (T₁ / lam) * Real.exp (-t / lam))
        atTop (𝓝 0) := by
      have hl := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.atTop_div_const hlam)).const_mul (M * Real.exp (T₁ / lam))
      simpa [neg_div] using hl
    obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hexp_lim (ε / 2) (by positivity)
    refine ⟨max T₁ T₂, fun t ht ↦ ?_⟩
    have ht1 : T₁ ≤ t := (le_max_left _ _).trans ht
    have ht2 : T₂ ≤ t := (le_max_right _ _).trans ht
    have hHc : Continuous (fun s ↦ H s * Real.exp (-(t - s) / lam)) :=
      hH_cont.mul (Real.continuous_exp.comp
        (((continuous_const.sub continuous_id).neg).div_const lam))
    have hexp_int : ∀ a b, IntervalIntegrable (fun s ↦ Real.exp (-(t - s) / lam)) volume a b :=
      fun a b ↦ (Real.continuous_exp.comp
        (((continuous_const.sub continuous_id).neg).div_const lam)).intervalIntegrable a b
    have hint_exp : ∀ a b, ∫ s in a..b, Real.exp (-(t - s) / lam) =
        lam * (Real.exp (-(t - b) / lam) - Real.exp (-(t - a) / lam)) := fun a b ↦ by
      have hd : ∀ s, HasDerivAt (fun x ↦ lam * Real.exp (-(t - x) / lam))
          (Real.exp (-(t - s) / lam)) s := fun s ↦ by
        have hlin : HasDerivAt (fun x ↦ -(t - x) / lam) (1 / lam) s :=
          (((hasDerivAt_const s t).sub (hasDerivAt_id' s)).neg.congr_deriv
            (by ring)).div_const lam
        exact (hlin.exp.const_mul lam).congr_deriv (by field_simp [hlam.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) (hexp_int a b)]
      ring
    have hleft : |∫ s in (0 : ℝ)..T₁, H s * Real.exp (-(t - s) / lam)| ≤
        lam * (M * Real.exp (T₁ / lam) * Real.exp (-t / lam)) := by
      calc |∫ s in (0 : ℝ)..T₁, H s * Real.exp (-(t - s) / lam)|
          ≤ ∫ s in (0 : ℝ)..T₁, |H s * Real.exp (-(t - s) / lam)| :=
            intervalIntegral.abs_integral_le_integral_abs hT₁
        _ ≤ ∫ s in (0 : ℝ)..T₁, M * Real.exp (-(t - s) / lam) :=
            intervalIntegral.integral_mono_on hT₁ (hHc.abs.intervalIntegrable 0 T₁)
              ((hexp_int 0 T₁).const_mul M) fun s hs ↦ by
              rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              exact mul_le_mul_of_nonneg_right ((hs₀ hs).trans (le_max_left _ _))
                (Real.exp_pos _).le
        _ = M * (lam * (Real.exp (-(t - T₁) / lam) - Real.exp (-(t - 0) / lam))) := by
            rw [intervalIntegral.integral_const_mul, hint_exp]
        _ ≤ lam * (M * Real.exp (T₁ / lam) * Real.exp (-t / lam)) := by
            have h1 : Real.exp (-(t - T₁) / lam) = Real.exp (T₁ / lam) * Real.exp (-t / lam) := by
              rw [← Real.exp_add]; congr 1; ring
            have h2 : 0 ≤ Real.exp (-(t - 0) / lam) := (Real.exp_pos _).le
            rw [h1]
            calc M * (lam * (Real.exp (T₁ / lam) * Real.exp (-t / lam) -
                      Real.exp (-(t - 0) / lam)))
                ≤ M * (lam * (Real.exp (T₁ / lam) * Real.exp (-t / lam))) := by gcongr; linarith
              _ = lam * (M * Real.exp (T₁ / lam) * Real.exp (-t / lam)) := by ring
    have hright : |∫ s in T₁..t, H s * Real.exp (-(t - s) / lam)| ≤ lam * (ε / 2) := by
      calc |∫ s in T₁..t, H s * Real.exp (-(t - s) / lam)|
          ≤ ∫ s in T₁..t, |H s * Real.exp (-(t - s) / lam)| :=
            intervalIntegral.abs_integral_le_integral_abs ht1
        _ ≤ ∫ s in T₁..t, (ε / 2) * Real.exp (-(t - s) / lam) :=
            intervalIntegral.integral_mono_on ht1 (hHc.abs.intervalIntegrable T₁ t)
              ((hexp_int T₁ t).const_mul (ε / 2)) fun s hs ↦ by
              rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              have hHs : |H s| ≤ ε / 2 := by
                have hlt := hT₀ s ((le_max_left T₀ 0).trans hs.1)
                rw [Real.dist_eq, sub_zero] at hlt
                exact hlt.le
              exact mul_le_mul_of_nonneg_right hHs (Real.exp_pos _).le
        _ = (ε / 2) * (lam * (Real.exp (-(t - t) / lam) - Real.exp (-(t - T₁) / lam))) := by
            rw [intervalIntegral.integral_const_mul, hint_exp]
        _ ≤ lam * (ε / 2) := by
            have h0 : Real.exp (-(t - t) / lam) = 1 := by simp
            have hpos : 0 ≤ Real.exp (-(t - T₁) / lam) := (Real.exp_pos _).le
            rw [h0]
            calc (ε / 2) * (lam * (1 - Real.exp (-(t - T₁) / lam)))
                ≤ (ε / 2) * (lam * 1) := by gcongr; linarith
              _ = lam * (ε / 2) := by ring
    have hsplit : ∫ s in (0 : ℝ)..t, H s * Real.exp (-(t - s) / lam) =
        (∫ s in (0 : ℝ)..T₁, H s * Real.exp (-(t - s) / lam)) +
          ∫ s in T₁..t, H s * Real.exp (-(t - s) / lam) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hHc.intervalIntegrable 0 T₁) (hHc.intervalIntegrable T₁ t)).symm
    have hlt2 := hT₂ t ht2
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (mul_nonneg hM_pos.le (Real.exp_pos _).le)
        (Real.exp_pos _).le)] at hlt2
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (one_div_pos.mpr hlam), hsplit]
    have hbd : |(∫ s in (0 : ℝ)..T₁, H s * Real.exp (-(t - s) / lam)) +
          ∫ s in T₁..t, H s * Real.exp (-(t - s) / lam)| ≤
        lam * (M * Real.exp (T₁ / lam) * Real.exp (-t / lam) + ε / 2) :=
      (abs_add_le _ _).trans (by linarith)
    calc (1 / lam) * |(∫ s in (0 : ℝ)..T₁, H s * Real.exp (-(t - s) / lam)) +
            ∫ s in T₁..t, H s * Real.exp (-(t - s) / lam)|
        ≤ (1 / lam) * (lam * (M * Real.exp (T₁ / lam) * Real.exp (-t / lam) + ε / 2)) :=
          mul_le_mul_of_nonneg_left hbd (one_div_pos.mpr hlam).le
      _ = M * Real.exp (T₁ / lam) * Real.exp (-t / lam) + ε / 2 := by field_simp [hlam.ne']
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := by ring
  have hexp_zero : Tendsto (fun t ↦ gInf * Real.exp (-t / lam)) atTop (𝓝 0) := by
    have hl := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_div_const hlam)).const_mul gInf
    simpa [neg_div] using hl
  have hlim0 : Tendsto (fun t ↦ H t + gInf * Real.exp (-t / lam) -
      (1 / lam) * ∫ s in (0 : ℝ)..t, H s * Real.exp (-(t - s) / lam)) atTop (𝓝 0) := by
    simpa only [add_zero, sub_zero] using (hH_lim.add hexp_zero).sub hconv_H
  exact hlim0.congr fun t ↦ (hibp t).symm

/-- **Appendix Lemma 1**: assuming $u_t, v_t$ converge with
$\dot{u}_t, \dot{v}_t \to 0$ and $\Delta_{\infty,i} > 0$ for all $i$:
1. $w_{+,t}$ and $w_{-,t}$ stay uniformly bounded away from zero after some $T_0 \ge 0$;
2. $(\dot{w}_{\pm,i}/w_{\pm,i})^2 \in L^1([T_0, \infty))$ for every coordinate $i$;
3. $\int_0^t \nabla \mathcal{L}(\theta_s)\,ds$ converges to a limit $g_\infty \in
   \mathrm{span}(x_1, \dots, x_n)$;
4. $\int_0^t \nabla \mathcal{L}(\theta_s) e^{-(t - s)/\lambda}\,ds \to 0$ as $t \to \infty$. -/
theorem lemma_gradient_integral {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam) {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v) {uInf vInf : EuclideanSpace ℝ (Fin d)}
    (hu : Tendsto u atTop (𝓝 uInf)) (hv : Tendsto v atTop (𝓝 vInf))
    (hdu : Tendsto (deriv u) atTop (𝓝 0)) (hdv : Tendsto (deriv v) atTop (𝓝 0))
    (hΔInf : ∀ i, 0 < (balancedness uInf vInf).ofLp i) :
    ∃ T₀ ≥ (0 : ℝ),
      (∃ c > (0 : ℝ), ∀ t ≥ T₀, ∀ i,
        c ≤ |(wPlus (u t) (v t)).ofLp i| ∧ c ≤ |(wMinus (u t) (v t)).ofLp i|) ∧
      (∀ i, IntegrableOn (fun t ↦
        (deriv (fun s ↦ (wPlus (u s) (v s)).ofLp i) t /
          (wPlus (u t) (v t)).ofLp i) ^ 2) (Ici T₀) volume) ∧
      (∀ i, IntegrableOn (fun t ↦
        (deriv (fun s ↦ (wMinus (u s) (v s)).ofLp i) t /
          (wMinus (u t) (v t)).ofLp i) ^ 2) (Ici T₀) volume) ∧
      (∃ gInf ∈ featureSpan X,
        Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, gradLeastSquaresLoss X y (predictor (u s) (v s)))
          atTop (𝓝 gInf)) ∧
      (∀ i, Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t,
        (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i *
          Real.exp (-(t - s) / lam)) atTop (𝓝 0)) := by
  have hwP_lim : Tendsto (fun t ↦ wPlus (u t) (v t)) atTop (𝓝 (wPlus uInf vInf)) := by
    simpa only [wPlus_def] using hu.add hv
  have hwM_lim : Tendsto (fun t ↦ wMinus (u t) (v t)) atTop (𝓝 (wMinus uInf vInf)) := by
    simpa only [wMinus_def] using hu.sub hv
  have hw_nonvanish : ∃ T₀ ≥ (0 : ℝ), ∃ c > (0 : ℝ), ∀ t ≥ T₀, ∀ i,
      c ≤ |(wPlus (u t) (v t)).ofLp i| ∧ c ≤ |(wMinus (u t) (v t)).ofLp i| := by
    by_cases hd : 0 < d
    · have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      have hcoord_pos : ∀ i : Fin d,
          0 < min |(wPlus uInf vInf).ofLp i| |(wMinus uInf vInf).ofLp i| := fun i ↦ by
        have hprod : |(wPlus uInf vInf).ofLp i * (wMinus uInf vInf).ofLp i| > 0 := by
          rw [← balancedness_ofLp_eq_abs_wPlus_mul_wMinus]; exact hΔInf i
        have hnz := mul_ne_zero_iff.mp (abs_pos.mp hprod)
        exact lt_min (abs_pos.mpr hnz.1) (abs_pos.mpr hnz.2)
      let m := Finset.univ.inf' hne fun i ↦
        min |(wPlus uInf vInf).ofLp i| |(wMinus uInf vInf).ofLp i|
      have hm_pos : 0 < m := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hcoord_pos i
      let c : ℝ := m / 2
      have hc_pos : 0 < c := by positivity
      have hev : ∀ᶠ t in atTop, ∀ i : Fin d,
          c ≤ |(wPlus (u t) (v t)).ofLp i| ∧ c ≤ |(wMinus (u t) (v t)).ofLp i| := by
        rw [eventually_all]
        intro i
        have hP := (tendsto_euclidean_iff.mp hwP_lim i).abs
        have hM := (tendsto_euclidean_iff.mp hwM_lim i).abs
        have hm_le : m ≤ min |(wPlus uInf vInf).ofLp i| |(wMinus uInf vInf).ofLp i| :=
          Finset.inf'_le _ (Finset.mem_univ i)
        have h1 : c < |(wPlus uInf vInf).ofLp i| := by
          have := hm_le.trans (min_le_left _ _); dsimp [c]; linarith
        have h2 : c < |(wMinus uInf vInf).ofLp i| := by
          have := hm_le.trans (min_le_right _ _); dsimp [c]; linarith
        exact (hP.eventually (Ici_mem_nhds h1)).and (hM.eventually (Ici_mem_nhds h2))
      rcases eventually_atTop.mp hev with ⟨T₁, hT₁⟩
      exact ⟨max T₁ 0, le_max_right _ _, c, hc_pos,
        fun t ht i ↦ hT₁ t ((le_max_left _ _).trans ht) i⟩
    · exact ⟨0, le_rfl, 1, one_pos, fun _ _ i ↦
        False.elim (hd (lt_of_le_of_lt (Nat.zero_le _) i.isLt))⟩
  rcases hw_nonvanish with ⟨T₀, hT₀, c, hc_pos, hbd⟩
  have hint_vel := (isDLNMGFSolution_integrableOn_norm_deriv_sq hlam.le h).1
  rcases differentiable_of_contDiff_two' h.contDiff_u with ⟨hu1, _⟩
  rcases differentiable_of_contDiff_two' h.contDiff_v with ⟨hv1, _⟩
  have hint_wP := integrableOn_deriv_div_sq hint_vel h.contDiff_wPlus hT₀ hc_pos
    (fun t ht i ↦ (hbd t ht i).1) fun t i ↦ by
    have hw_fun : (fun s ↦ (wPlus (u s) (v s)).ofLp i) =
        fun s ↦ (u s).ofLp i + (v s).ofLp i := funext fun s ↦ wPlus_ofLp (u s) (v s) i
    have hu_d : HasDerivAt (fun s ↦ (u s).ofLp i) ((deriv u t).ofLp i) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (hu1 t).hasDerivAt
    have hv_d : HasDerivAt (fun s ↦ (v s).ofLp i) ((deriv v t).ofLp i) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (hv1 t).hasDerivAt
    have hdw : deriv (fun s ↦ (wPlus (u s) (v s)).ofLp i) t =
        (deriv u t).ofLp i + (deriv v t).ofLp i := by
      rw [hw_fun]; exact (hu_d.fun_add hv_d).deriv
    rw [hdw]
    have h1 := ofLp_sq_le_norm_sq (deriv u t) i
    have h2 := ofLp_sq_le_norm_sq (deriv v t) i
    nlinarith [sq_nonneg ((deriv u t).ofLp i - (deriv v t).ofLp i)]
  have hint_wM := integrableOn_deriv_div_sq hint_vel h.contDiff_wMinus hT₀ hc_pos
    (fun t ht i ↦ (hbd t ht i).2) fun t i ↦ by
    have hw_fun : (fun s ↦ (wMinus (u s) (v s)).ofLp i) =
        fun s ↦ (u s).ofLp i - (v s).ofLp i := funext fun s ↦ wMinus_ofLp (u s) (v s) i
    have hu_d : HasDerivAt (fun s ↦ (u s).ofLp i) ((deriv u t).ofLp i) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (hu1 t).hasDerivAt
    have hv_d : HasDerivAt (fun s ↦ (v s).ofLp i) ((deriv v t).ofLp i) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (hv1 t).hasDerivAt
    have hdw : deriv (fun s ↦ (wMinus (u s) (v s)).ofLp i) t =
        (deriv u t).ofLp i - (deriv v t).ofLp i := by
      rw [hw_fun]; exact (hu_d.fun_sub hv_d).deriv
    rw [hdw]
    have h1 := ofLp_sq_le_norm_sq (deriv u t) i
    have h2 := ofLp_sq_le_norm_sq (deriv v t) i
    nlinarith [sq_nonneg ((deriv u t).ofLp i + (deriv v t).ofLp i)]
  have hg_cont : Continuous (fun s ↦ gradLeastSquaresLoss X y (predictor (u s) (v s))) :=
    continuous_grad_dln hu1.continuous hv1.continuous
  have hcoord_lim : ∀ i : Fin d, ∃ gInf_i : ℝ,
      Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t,
        (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i) atTop (𝓝 gInf_i) := by
    intro i
    let wP_i : ℝ → ℝ := fun s ↦ (wPlus (u s) (v s)).ofLp i
    let q : ℝ → ℝ := fun s ↦ deriv wP_i s / wP_i s
    have hwP_c2 : ContDiff ℝ 2 wP_i := (contDiff_euclidean.mp h.contDiff_wPlus) i
    rcases differentiable_of_contDiff_two' hwP_c2 with ⟨hwP1, hwP2⟩
    have hq_deriv : ∀ s ≥ T₀, HasDerivAt q (deriv (deriv wP_i) s / wP_i s - q s ^ 2) s :=
      fun s hs ↦ by
      have hnz : wP_i s ≠ 0 := abs_pos.mp (hc_pos.trans_le (hbd s hs i).1)
      exact ((hwP2 s).hasDerivAt.div (hwP1 s).hasDerivAt hnz).congr_deriv (by
        dsimp [q]; field_simp [hnz])
    have hlog_deriv : ∀ s ≥ T₀, HasDerivAt (fun r ↦ Real.log |wP_i r|) (q s) s := fun s hs ↦
      hasDerivAt_log_abs (hwP1 s).hasDerivAt (abs_pos.mp (hc_pos.trans_le (hbd s hs i).1))
    have hq_cont : ContinuousOn q (Ici T₀) :=
      hwP2.continuous.continuousOn.div hwP1.continuous.continuousOn
        fun s hs ↦ abs_pos.mp (hc_pos.trans_le (hbd s hs i).1)
    have hq_sq_int : IntegrableOn (fun s ↦ q s ^ 2) (Ioi T₀) volume :=
      (hint_wP i).mono_set Ioi_subset_Ici_self
    have hg_i_cont : Continuous
        (fun s ↦ (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hg_cont
    have hg_eq_on : ∀ t ≥ T₀,
        ∫ s in T₀..t, (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i =
          -(lam * (q t - q T₀) + (Real.log |wP_i t| - Real.log |wP_i T₀|) +
            lam * ∫ s in T₀..t, q s ^ 2) := fun t ht ↦ by
      have hode_s : ∀ s ∈ Icc T₀ t,
          (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i =
            -(lam * (deriv (deriv wP_i) s / wP_i s - q s ^ 2) + q s + lam * q s ^ 2) :=
        fun s hs ↦ by
        have hnz : wP_i s ≠ 0 := abs_pos.mp (hc_pos.trans_le (hbd s hs.1 i).1)
        have hode := h.wPlus_coord_ode (hT₀.trans hs.1) i
        dsimp [q]; field_simp [hnz]
        change lam * deriv (deriv wP_i) s + deriv wP_i s +
            (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i * wP_i s = 0 at hode
        have hmul := congrArg (· * wP_i s) hode
        dsimp only at hmul
        linarith
      have hdq_int : IntervalIntegrable (fun s ↦ deriv (deriv wP_i) s / wP_i s - q s ^ 2)
          volume T₀ t := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le ht]
        have hddw_c : ContinuousOn (fun s ↦ deriv (deriv wP_i) s) (Icc T₀ t) :=
          ((contDiff_one_iff_deriv.mp ((contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp
            hwP_c2).2.2).2).continuousOn
        exact (hddw_c.div hwP1.continuous.continuousOn fun s hs ↦
          abs_pos.mp (hc_pos.trans_le (hbd s hs.1 i).1)).sub
          ((hq_cont.mono Icc_subset_Ici_self).pow 2)
      have hq_int : IntervalIntegrable q volume T₀ t :=
        ContinuousOn.intervalIntegrable
          (by rw [uIcc_of_le ht]; exact hq_cont.mono Icc_subset_Ici_self)
      have hq2_int : IntervalIntegrable (fun s ↦ q s ^ 2) volume T₀ t :=
        ContinuousOn.intervalIntegrable
          (by rw [uIcc_of_le ht]; exact (hq_cont.mono Icc_subset_Ici_self).pow 2)
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
        (fun s hs ↦ (hq_deriv s hs.1).continuousAt.continuousWithinAt)
        (fun s hs ↦ hq_deriv s hs.1.le) hdq_int
      have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
        (fun s hs ↦ (hlog_deriv s hs.1).continuousAt.continuousWithinAt)
        (fun s hs ↦ hlog_deriv s hs.1.le) hq_int
      have heq : EqOn (fun s ↦ (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i)
          (fun s ↦ -(lam * (deriv (deriv wP_i) s / wP_i s - q s ^ 2) + q s + lam * q s ^ 2))
          (uIcc T₀ t) := fun s hs ↦ by
        rw [uIcc_of_le ht] at hs
        exact hode_s s hs
      rw [intervalIntegral.integral_congr heq,
        intervalIntegral.integral_neg,
        intervalIntegral.integral_add ((hdq_int.const_mul lam).add hq_int)
          (hq2_int.const_mul lam),
        intervalIntegral.integral_add (hdq_int.const_mul lam) hq_int,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h1, h2]
    have hq_lim : Tendsto q atTop (𝓝 0) := by
      have hdwP_lim : Tendsto (deriv wP_i) atTop (𝓝 0) := by
        have hlim := (tendsto_euclidean_iff.mp hdu i).add (tendsto_euclidean_iff.mp hdv i)
        simp only [PiLp.zero_apply, add_zero] at hlim
        refine hlim.congr fun t ↦ ?_
        have hw_fun : wP_i = fun s ↦ (u s).ofLp i + (v s).ofLp i :=
          funext fun s ↦ wPlus_ofLp (u s) (v s) i
        have hu_d : HasDerivAt (fun s ↦ (u s).ofLp i) ((deriv u t).ofLp i) t :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (hu1 t).hasDerivAt
        have hv_d : HasDerivAt (fun s ↦ (v s).ofLp i) ((deriv v t).ofLp i) t :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (hv1 t).hasDerivAt
        rw [hw_fun]; exact (hu_d.fun_add hv_d).deriv.symm
      have hwPi_lim : Tendsto wP_i atTop (𝓝 ((wPlus uInf vInf).ofLp i)) :=
        tendsto_euclidean_iff.mp hwP_lim i
      have hnz_inf : (wPlus uInf vInf).ofLp i ≠ 0 := by
        have hprod : |(wPlus uInf vInf).ofLp i * (wMinus uInf vInf).ofLp i| > 0 := by
          rw [← balancedness_ofLp_eq_abs_wPlus_mul_wMinus]; exact hΔInf i
        exact (mul_ne_zero_iff.mp (abs_pos.mp hprod)).1
      have hdiv := hdwP_lim.div hwPi_lim hnz_inf
      rw [zero_div] at hdiv
      exact hdiv.congr fun _ ↦ rfl
    have hlog_lim : Tendsto (fun t ↦ Real.log |wP_i t|) atTop
        (𝓝 (Real.log |(wPlus uInf vInf).ofLp i|)) := by
      have hnz_inf : |(wPlus uInf vInf).ofLp i| ≠ 0 := by
        have hprod : |(wPlus uInf vInf).ofLp i * (wMinus uInf vInf).ofLp i| > 0 := by
          rw [← balancedness_ofLp_eq_abs_wPlus_mul_wMinus]; exact hΔInf i
        exact abs_ne_zero.mpr (mul_ne_zero_iff.mp (abs_pos.mp hprod)).1
      exact (Real.continuousAt_log hnz_inf).tendsto.comp
        ((tendsto_euclidean_iff.mp hwP_lim i).abs)
    have hq2_lim : Tendsto (fun t ↦ ∫ s in T₀..t, q s ^ 2) atTop
        (𝓝 (∫ s in Ioi T₀, q s ^ 2)) :=
      intervalIntegral_tendsto_integral_Ioi T₀ hq_sq_int tendsto_id
    let L_i := -(lam * (0 - q T₀) +
        (Real.log |(wPlus uInf vInf).ofLp i| - Real.log |wP_i T₀|) +
        lam * ∫ s in Ioi T₀, q s ^ 2)
    have htail : Tendsto (fun t ↦
        ∫ s in T₀..t, (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i) atTop
        (𝓝 L_i) := by
      have hcomb := (((hq_lim.sub_const (q T₀)).const_mul lam).add
        (hlog_lim.sub_const (Real.log |wP_i T₀|))).add (hq2_lim.const_mul lam) |>.neg
      refine hcomb.congr' (eventually_ge_atTop T₀ |>.mono fun t ht ↦ (hg_eq_on t ht).symm)
    refine ⟨(∫ s in (0 : ℝ)..T₀, (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i) + L_i,
      ?_⟩
    refine (htail.const_add _).congr' (eventually_ge_atTop T₀ |>.mono fun t _ ↦ ?_)
    exact intervalIntegral.integral_add_adjacent_intervals
      (hg_i_cont.intervalIntegrable 0 T₀) (hg_i_cont.intervalIntegrable T₀ t)
  choose gInf_c hgInf_c using hcoord_lim
  let gInf : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 gInf_c
  have hgInf_lim :
      Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, gradLeastSquaresLoss X y (predictor (u s) (v s)))
        atTop (𝓝 gInf) := by
    rw [tendsto_euclidean_iff]
    intro i
    exact (hgInf_c i).congr fun t ↦ (proj_intervalIntegral_eq hg_cont i 0 t).symm
  have hgInf_mem : gInf ∈ featureSpan X :=
    (featureSpan X).isClosed_of_finiteDimensional.mem_of_tendsto hgInf_lim
      (Eventually.of_forall fun t ↦ intervalIntegral_mem_featureSpan hg_cont
        (fun s ↦ gradLeastSquaresLoss_mem_featureSpan X y _) 0 t)
  have hconv_zero : ∀ i : Fin d, Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t,
      (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i *
        Real.exp (-(t - s) / lam)) atTop (𝓝 0) := fun i ↦
    exp_conv_tendsto_zero_of_integral_tendsto hlam
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hg_cont) (hgInf_c i)
  exact ⟨T₀, hT₀, ⟨c, hc_pos, hbd⟩, hint_wP, hint_wM, ⟨gInf, hgInf_mem, hgInf_lim⟩,
    hconv_zero⟩

/-- Accumulated mirror-flow impulse $\xi_t = -\int_0^t (1 - e^{-(t-s)/\lambda})
\nabla \mathcal{L}(\theta_s)\,ds$. -/
noncomputable def mgfXi {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  -∫ s in (0 : ℝ)..t, (1 - Real.exp (-(t - s) / lam)) •
    gradLeastSquaresLoss X y (predictor (u s) (v s))

theorem mgfXi_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    mgfXi X y lam u v t = -∫ s in (0 : ℝ)..t, (1 - Real.exp (-(t - s) / lam)) •
      gradLeastSquaresLoss X y (predictor (u s) (v s)) := by rfl

theorem mgfXi_ofLp {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {lam : ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin d)} (hu : Continuous u) (hv : Continuous v)
    (t : ℝ) (i : Fin d) :
    (mgfXi X y lam u v t).ofLp i =
      -∫ s in (0 : ℝ)..t, (1 - Real.exp (-(t - s) / lam)) *
        (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i := by
  have hg_cont := continuous_grad_dln (X := X) (y := y) hu hv
  have hf_cont : Continuous (fun s ↦
      (1 - Real.exp (-(t - s) / lam)) • gradLeastSquaresLoss X y (predictor (u s) (v s))) :=
    (continuous_const.sub (Real.continuous_exp.comp
      (((continuous_const.sub continuous_id).neg).div_const lam))).smul hg_cont
  rw [mgfXi_def, PiLp.neg_apply, proj_intervalIntegral_eq hf_cont i 0 t]
  rfl

@[simp]
theorem mgfXi_zero {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) :
    mgfXi X y lam u v 0 = 0 := by simp [mgfXi_def]

theorem mgfXi_mem_featureSpan {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    (lam : ℝ) {u v : ℝ → EuclideanSpace ℝ (Fin d)} (hu : Continuous u) (hv : Continuous v)
    (t : ℝ) :
    mgfXi X y lam u v t ∈ featureSpan X := by
  have hg_cont := continuous_grad_dln (X := X) (y := y) hu hv
  have hf_cont : Continuous (fun s ↦
      (1 - Real.exp (-(t - s) / lam)) • gradLeastSquaresLoss X y (predictor (u s) (v s))) :=
    (continuous_const.sub (Real.continuous_exp.comp
      (((continuous_const.sub continuous_id).neg).div_const lam))).smul hg_cont
  rw [mgfXi_def]
  exact Submodule.neg_mem _ (intervalIntegral_mem_featureSpan hf_cont
    (fun s ↦ Submodule.smul_mem _ _ (gradLeastSquaresLoss_mem_featureSpan X y _)) 0 t)

/-- Time-dependent perturbed positive weight $\alpha_{+,t} = w_{+,t} \odot \exp(-\xi_t)$. -/
noncomputable def mgfAlphaPlus {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (wPlus (u t) (v t)).ofLp i * Real.exp (-(mgfXi X y lam u v t).ofLp i)

theorem mgfAlphaPlus_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    mgfAlphaPlus X y lam u v t = WithLp.toLp 2 fun i ↦
      (wPlus (u t) (v t)).ofLp i * Real.exp (-(mgfXi X y lam u v t).ofLp i) := by rfl

@[simp, grind =]
theorem mgfAlphaPlus_ofLp {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) (i : Fin d) :
    (mgfAlphaPlus X y lam u v t).ofLp i =
      (wPlus (u t) (v t)).ofLp i * Real.exp (-(mgfXi X y lam u v t).ofLp i) := by rfl

/-- Time-dependent perturbed negative weight $\alpha_{-,t} = w_{-,t} \odot \exp(\xi_t)$. -/
noncomputable def mgfAlphaMinus {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (wMinus (u t) (v t)).ofLp i * Real.exp ((mgfXi X y lam u v t).ofLp i)

theorem mgfAlphaMinus_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    mgfAlphaMinus X y lam u v t = WithLp.toLp 2 fun i ↦
      (wMinus (u t) (v t)).ofLp i * Real.exp ((mgfXi X y lam u v t).ofLp i) := by rfl

@[simp, grind =]
theorem mgfAlphaMinus_ofLp {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) (i : Fin d) :
    (mgfAlphaMinus X y lam u v t).ofLp i =
      (wMinus (u t) (v t)).ofLp i * Real.exp ((mgfXi X y lam u v t).ofLp i) := by rfl

/-- Time-varying mirror-potential tilt vector
$\phi_t = \frac{1}{2} \mathrm{arsinh}\left(\frac{\alpha_{+,t}^2 - \alpha_{-,t}^2}
{2 \Delta_t}\right)$. -/
noncomputable def mgfPhi {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (1 / 2 : ℝ) * Real.arsinh
    (((mgfAlphaPlus X y lam u v t).ofLp i ^ 2 - (mgfAlphaMinus X y lam u v t).ofLp i ^ 2) /
      (2 * (balancedness (u t) (v t)).ofLp i))

theorem mgfPhi_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    mgfPhi X y lam u v t = WithLp.toLp 2 fun i ↦ (1 / 2 : ℝ) * Real.arsinh
      (((mgfAlphaPlus X y lam u v t).ofLp i ^ 2 - (mgfAlphaMinus X y lam u v t).ofLp i ^ 2) /
        (2 * (balancedness (u t) (v t)).ofLp i)) := by rfl

@[simp, grind =]
theorem mgfPhi_ofLp {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) (i : Fin d) :
    (mgfPhi X y lam u v t).ofLp i = (1 / 2 : ℝ) * Real.arsinh
      (((mgfAlphaPlus X y lam u v t).ofLp i ^ 2 - (mgfAlphaMinus X y lam u v t).ofLp i ^ 2) /
        (2 * (balancedness (u t) (v t)).ofLp i)) := by rfl

/-- Pointwise mirror-map identity $\nabla \Phi_t(\theta_t) = \xi_t$ whenever $\Delta_{t,i} > 0$
for all $i$. -/
theorem gradMirrorPotential_mgfPhi_eq_mgfXi {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) {t : ℝ}
    (hΔ : ∀ i, 0 < (balancedness (u t) (v t)).ofLp i) :
    gradMirrorPotential (balancedness (u t) (v t)) (mgfPhi X y lam u v t)
        (predictor (u t) (v t)) = mgfXi X y lam u v t := by
  ext i
  have hprod : (wPlus (u t) (v t)).ofLp i * (wMinus (u t) (v t)).ofLp i ≠ 0 :=
    abs_ne_zero.mp (by rw [← balancedness_ofLp_eq_abs_wPlus_mul_wMinus]; exact (hΔ i).ne')
  rcases mul_ne_zero_iff.mp hprod with ⟨hwP_nz, hwM_nz⟩
  let ξi := (mgfXi X y lam u v t).ofLp i
  let aP := (mgfAlphaPlus X y lam u v t).ofLp i
  let aM := (mgfAlphaMinus X y lam u v t).ofLp i
  have haP : aP ≠ 0 := mul_ne_zero hwP_nz (Real.exp_ne_zero _)
  have haM : aM ≠ 0 := mul_ne_zero hwM_nz (Real.exp_ne_zero _)
  have hΔ_eq : (balancedness (u t) (v t)).ofLp i = |aP * aM| := by
    rw [balancedness_ofLp_eq_abs_wPlus_mul_wMinus]
    dsimp [aP, aM, ξi]; congr 1
    calc (wPlus (u t) (v t)).ofLp i * (wMinus (u t) (v t)).ofLp i
        = (wPlus (u t) (v t)).ofLp i * (wMinus (u t) (v t)).ofLp i *
            (Real.exp (-ξi) * Real.exp ξi) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = ((wPlus (u t) (v t)).ofLp i * Real.exp (-ξi)) *
            ((wMinus (u t) (v t)).ofLp i * Real.exp ξi) := by ring
  have hθ_eq : (predictor (u t) (v t)).ofLp i =
      (1 / 4 : ℝ) * (aP ^ 2 * Real.exp (2 * ξi) - aM ^ 2 * Real.exp (-2 * ξi)) := by
    rw [predictor_ofLp_eq_wPlus_sq_sub_wMinus_sq]
    dsimp [aP, aM, ξi]
    have h1 : Real.exp (-((mgfXi X y lam u v t).ofLp i)) ^ 2 * Real.exp (2 * ξi) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      rw [show (↑(2 : ℕ) : ℝ) * -((mgfXi X y lam u v t).ofLp i) + 2 * ξi = 0 by simp [ξi],
        Real.exp_zero]
    have h2 : Real.exp ((mgfXi X y lam u v t).ofLp i) ^ 2 * Real.exp (-2 * ξi) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      rw [show (↑(2 : ℕ) : ℝ) * (mgfXi X y lam u v t).ofLp i + -2 * ξi = 0 by simp [ξi],
        Real.exp_zero]
    calc ((wPlus (u t) (v t)).ofLp i ^ 2 - (wMinus (u t) (v t)).ofLp i ^ 2) / 4
        = (1 / 4 : ℝ) *
            ((wPlus (u t) (v t)).ofLp i ^ 2 *
                (Real.exp (-((mgfXi X y lam u v t).ofLp i)) ^ 2 * Real.exp (2 * ξi)) -
              (wMinus (u t) (v t)).ofLp i ^ 2 *
                (Real.exp ((mgfXi X y lam u v t).ofLp i) ^ 2 * Real.exp (-2 * ξi))) := by
          rw [h1, h2]; ring
      _ = (1 / 4 : ℝ) *
            (((wPlus (u t) (v t)).ofLp i * Real.exp (-((mgfXi X y lam u v t).ofLp i))) ^ 2 *
                Real.exp (2 * ξi) -
              ((wMinus (u t) (v t)).ofLp i * Real.exp ((mgfXi X y lam u v t).ofLp i)) ^ 2 *
                Real.exp (-2 * ξi)) := by ring
  rw [gradMirrorPotential_ofLp, mgfPhi_ofLp]
  change Optimization.gradHyperbolicEntropyCoord ((balancedness (u t) (v t)).ofLp i)
      ((predictor (u t) (v t)).ofLp i) -
      (1 / 2 : ℝ) * Real.arsinh ((aP ^ 2 - aM ^ 2) / (2 * (balancedness (u t) (v t)).ofLp i)) =
    ξi
  rw [hΔ_eq, hθ_eq]
  exact Optimization.gradHyperbolicEntropyCoord_sub_phi_eq_xi haP haM ξi

private lemma mgfXi_contDiff_two_and_ode {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} (hlam : lam ≠ 0) {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : Continuous u) (hv : Continuous v) :
    ContDiff ℝ 2 (mgfXi X y lam u v) ∧
      ∀ t : ℝ, lam • deriv (deriv (mgfXi X y lam u v)) t + deriv (mgfXi X y lam u v) t +
        gradLeastSquaresLoss X y (predictor (u t) (v t)) = 0 := by
  let g : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ gradLeastSquaresLoss X y (predictor (u s) (v s))
  have hg_cont : Continuous g := continuous_grad_dln hu hv
  let h_exp : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ Real.exp (s / lam) • g s
  have hh_cont : Continuous h_exp :=
    (Real.continuous_exp.comp (continuous_id.div_const lam)).smul hg_cont
  let G₁ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  let G₂ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ ∫ s in (0 : ℝ)..t, h_exp s
  have hG₁_deriv : ∀ t, HasDerivAt G₁ (g t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt
  have hG₂_deriv : ∀ t, HasDerivAt G₂ (h_exp t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable 0 t)
      (hh_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hh_cont.continuousAt
  have hxi_eq : mgfXi X y lam u v = fun t ↦ -(G₁ t - Real.exp (-t / lam) • G₂ t) := by
    ext t i
    have hsplit : (∫ s in (0 : ℝ)..t, (1 - Real.exp (-(t - s) / lam)) • g s) =
        G₁ t - Real.exp (-t / lam) • G₂ t := by
      have hsc_int : IntervalIntegrable (fun s ↦ Real.exp (-t / lam) • h_exp s) volume 0 t :=
        ((continuous_const (y := Real.exp (-t / lam))).smul hh_cont).intervalIntegrable 0 t
      have hsub := intervalIntegral.integral_sub (hg_cont.intervalIntegrable 0 t) hsc_int
      rw [intervalIntegral.integral_smul] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [h_exp]
      rw [smul_smul, ← Real.exp_add,
        show -t / lam + s / lam = -(t - s) / lam by ring, sub_smul, one_smul]
    change (-∫ s in (0 : ℝ)..t, (1 - Real.exp (-(t - s) / lam)) • g s).ofLp i = _
    rw [hsplit]
  let p : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (-lam⁻¹) • (Real.exp (-t / lam) • G₂ t)
  have hexp_deriv : ∀ t, HasDerivAt (fun s ↦ Real.exp (-s / lam))
      ((-lam⁻¹) * Real.exp (-t / lam)) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -s / lam) (-lam⁻¹) t := by
      simpa [neg_div, div_eq_mul_inv] using (hasDerivAt_id' t).neg.div_const lam
    exact (hlin.exp).congr_deriv (by ring)
  have hsm_deriv : ∀ t, HasDerivAt (fun s ↦ Real.exp (-s / lam) • G₂ s)
      (((-lam⁻¹) * Real.exp (-t / lam)) • G₂ t + g t) t := fun t ↦ by
    have hexp_cancel : Real.exp (-t / lam) • h_exp t = g t := by
      dsimp only [h_exp]
      rw [smul_smul, ← Real.exp_add, show -t / lam + t / lam = 0 by ring, Real.exp_zero, one_smul]
    exact ((hexp_deriv t).smul (hG₂_deriv t)).congr_deriv (by rw [hexp_cancel, add_comm])
  have hxi_deriv : ∀ t, HasDerivAt (mgfXi X y lam u v) (p t) t := fun t ↦ by
    rw [hxi_eq]
    refine ((hG₁_deriv t).sub (hsm_deriv t)).neg.congr_deriv ?_
    dsimp only [p]; rw [smul_smul]; module
  have hp_deriv : ∀ t, HasDerivAt p ((-lam⁻¹) • (p t + g t)) t := fun t ↦ by
    refine ((hsm_deriv t).const_smul (-lam⁻¹)).congr_deriv ?_
    dsimp only [p]; module
  have hdxi : deriv (mgfXi X y lam u v) = p := funext fun t ↦ (hxi_deriv t).deriv
  have hdp : deriv p = fun t ↦ (-lam⁻¹) • (p t + g t) := funext fun t ↦ (hp_deriv t).deriv
  have hp_cont : Continuous p := continuous_iff_continuousAt.mpr fun t ↦ (hp_deriv t).continuousAt
  have hq_cont : Continuous (fun t ↦ (-lam⁻¹) • (p t + g t)) :=
    (continuous_const (y := (-lam⁻¹ : ℝ))).smul (hp_cont.add hg_cont)
  have hc2 : ContDiff ℝ 2 (mgfXi X y lam u v) := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hxi_deriv t).differentiableAt, by simp, ?_⟩
    rw [hdxi, show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hp_deriv t).differentiableAt, by simp, ?_⟩
    rw [hdp]
    exact contDiff_zero.mpr hq_cont
  refine ⟨hc2, fun t ↦ ?_⟩
  rw [hdxi, hdp, smul_smul, show lam * (-lam⁻¹) = -1 by field_simp [hlam], neg_one_smul]
  abel

private lemma mirror_ode_on_open_of_pos_Ici {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} (hlam : lam ≠ 0) {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : Continuous u) (hv : Continuous v) {T₀ : ℝ}
    (hpos : ∀ t ≥ T₀, ∀ i, 0 < (balancedness (u t) (v t)).ofLp i) :
    ∀ t ≥ T₀,
      gradMirrorPotential (balancedness (u t) (v t)) (mgfPhi X y lam u v t)
          (predictor (u t) (v t)) = mgfXi X y lam u v t ∧
        lam • deriv (deriv (fun s ↦ gradMirrorPotential (balancedness (u s) (v s))
            (mgfPhi X y lam u v s) (predictor (u s) (v s)))) t +
          deriv (fun s ↦ gradMirrorPotential (balancedness (u s) (v s))
            (mgfPhi X y lam u v s) (predictor (u s) (v s))) t +
          gradLeastSquaresLoss X y (predictor (u t) (v t)) = 0 := by
  have hbal_cont : ∀ i, Continuous (fun t ↦ (balancedness (u t) (v t)).ofLp i) := fun i ↦ by
    simp only [balancedness_ofLp]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hu).pow 2).sub
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hv).pow 2) |>.abs
  have hev_nhd : ∀ᶠ t in 𝓝 T₀, ∀ i : Fin d, 0 < (balancedness (u t) (v t)).ofLp i :=
    eventually_all.mpr fun i ↦
      (hbal_cont i).continuousAt.eventually (Ioi_mem_nhds (hpos T₀ le_rfl i))
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hev_nhd
  have hpos_open : ∀ t ∈ Ioi (T₀ - ε), ∀ i, 0 < (balancedness (u t) (v t)).ofLp i :=
    fun t (ht : T₀ - ε < t) i ↦ by
    by_cases hle : T₀ ≤ t
    · exact hpos t hle i
    · exact hε (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith) i
  let F : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦
    gradMirrorPotential (balancedness (u s) (v s)) (mgfPhi X y lam u v s) (predictor (u s) (v s))
  have heq : ∀ s ∈ Ioi (T₀ - ε), F s = mgfXi X y lam u v s :=
    fun s hs ↦ gradMirrorPotential_mgfPhi_eq_mgfXi X y lam u v (hpos_open s hs)
  have hd1 : ∀ s ∈ Ioi (T₀ - ε), deriv F s = deriv (mgfXi X y lam u v) s := fun s hs ↦
    Filter.EventuallyEq.deriv_eq ((isOpen_Ioi.eventually_mem hs).mono fun r hr ↦ heq r hr)
  have hd2 : ∀ s ∈ Ioi (T₀ - ε), deriv (deriv F) s = deriv (deriv (mgfXi X y lam u v)) s :=
    fun s hs ↦ Filter.EventuallyEq.deriv_eq
      ((isOpen_Ioi.eventually_mem hs).mono fun r hr ↦ hd1 r hr)
  have hode := (mgfXi_contDiff_two_and_ode (X := X) (y := y) hlam hu hv).2
  intro t ht
  have hmem : t ∈ Ioi (T₀ - ε) := mem_Ioi.mpr (by linarith [hε_pos, ht])
  refine ⟨heq t hmem, ?_⟩
  rw [hd1 t hmem, hd2 t hmem]
  exact hode t

/-- **Proposition 4 (`\label{prop:2nd_order_MF}`, General Convergent Case)**: under boundedness
($u_t \to u_\infty, v_t \to v_\infty, \dot{u}_t, \dot{v}_t \to 0$) and nonzero asymptotic
balancedness $\Delta_{\infty, i} > 0$, there exists $T_0 \ge 0$ after which
$\Phi_t(\theta) = \psi_{\Delta_t}(\theta) - \langle \phi_t, \theta \rangle$ satisfies the
second-order time-varying mirror flow ODE
$\lambda \frac{d^2}{dt^2} \nabla \Phi_t(\theta_t) + \frac{d}{dt} \nabla \Phi_t(\theta_t) +
\nabla \mathcal{L}(\theta_t) = 0$ for all $t \ge T_0$, with $\nabla \Phi_t(\theta_t) = \xi_t
\in \mathrm{span}(x_1, \dots, x_n)$ converging to $-g_\infty$. -/
theorem prop_second_order_mirror_flow {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam) {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v) {uInf vInf : EuclideanSpace ℝ (Fin d)}
    (hu : Tendsto u atTop (𝓝 uInf)) (hv : Tendsto v atTop (𝓝 vInf))
    (hdu : Tendsto (deriv u) atTop (𝓝 0)) (hdv : Tendsto (deriv v) atTop (𝓝 0))
    (hΔInf : ∀ i, 0 < (balancedness uInf vInf).ofLp i) :
    ∃ T₀ ≥ (0 : ℝ),
      (∀ t : ℝ, mgfXi X y lam u v t ∈ featureSpan X) ∧
      (∃ gInf ∈ featureSpan X,
        Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, gradLeastSquaresLoss X y (predictor (u s) (v s)))
          atTop (𝓝 gInf) ∧
        Tendsto (mgfXi X y lam u v) atTop (𝓝 (-gInf))) ∧
      (∀ t ≥ T₀, ∀ i, 0 < (balancedness (u t) (v t)).ofLp i) ∧
      ∀ t ≥ T₀,
        gradMirrorPotential (balancedness (u t) (v t)) (mgfPhi X y lam u v t)
            (predictor (u t) (v t)) = mgfXi X y lam u v t ∧
          lam • deriv (deriv (fun s ↦ gradMirrorPotential (balancedness (u s) (v s))
              (mgfPhi X y lam u v s) (predictor (u s) (v s)))) t +
            deriv (fun s ↦ gradMirrorPotential (balancedness (u s) (v s))
              (mgfPhi X y lam u v s) (predictor (u s) (v s))) t +
            gradLeastSquaresLoss X y (predictor (u t) (v t)) = 0 := by
  obtain ⟨T₀, hT₀, ⟨c, hc_pos, hbd⟩, _, _, ⟨gInf, hgInf_mem, hgInf_lim⟩, hconv_zero⟩ :=
    lemma_gradient_integral hlam h hu hv hdu hdv hΔInf
  have hu_c := h.contDiff_u.continuous
  have hv_c := h.contDiff_v.continuous
  have hg_cont := continuous_grad_dln (X := X) (y := y) hu_c hv_c
  have hpos_ge : ∀ t ≥ T₀, ∀ i, 0 < (balancedness (u t) (v t)).ofLp i := fun t ht i ↦ by
    rw [balancedness_ofLp_eq_abs_wPlus_mul_wMinus, abs_mul]
    exact mul_pos (lt_of_lt_of_le hc_pos (hbd t ht i).1)
      (lt_of_lt_of_le hc_pos (hbd t ht i).2)
  have hode := mirror_ode_on_open_of_pos_Ici (X := X) (y := y) hlam.ne' hu_c hv_c hpos_ge
  have hxi_lim : Tendsto (mgfXi X y lam u v) atTop (𝓝 (-gInf)) := by
    rw [tendsto_euclidean_iff]
    intro i
    have hdiff : Tendsto (fun t ↦ -((∫ s in (0 : ℝ)..t,
        (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i) -
          ∫ s in (0 : ℝ)..t, (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i *
            Real.exp (-(t - s) / lam))) atTop (𝓝 (-gInf.ofLp i)) := by
      have hlim1 := (tendsto_euclidean_iff.mp hgInf_lim i).congr
        (fun t ↦ proj_intervalIntegral_eq hg_cont i 0 t)
      simpa using (hlim1.sub (hconv_zero i)).neg
    refine hdiff.congr fun t ↦ ?_
    rw [mgfXi_ofLp hu_c hv_c t i]
    congr 1
    have hgi_cont : Continuous
        (fun s ↦ (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hg_cont
    have hge_cont : Continuous (fun s ↦
        (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i *
          Real.exp (-(t - s) / lam)) :=
      hgi_cont.mul (Real.continuous_exp.comp
        (((continuous_const.sub continuous_id).neg).div_const lam))
    rw [← intervalIntegral.integral_sub (hgi_cont.intervalIntegrable 0 t)
      (hge_cont.intervalIntegrable 0 t)]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  refine ⟨T₀, hT₀, fun t ↦ mgfXi_mem_featureSpan lam hu_c hv_c t,
    ⟨gInf, hgInf_mem, hgInf_lim, hxi_lim⟩, hpos_ge, hode⟩

/-- **Proposition 4 (`\label{prop:2nd_order_MF}`, Globally Positive Balancedness)**: when
$\Delta_{t,i} > 0$ for all $t \ge 0$ and all $i$, the time-varying second-order mirror flow
holds for every $t \ge 0$ (i.e., with $T_0 = 0$). -/
theorem prop_second_order_mirror_flow_of_pos {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {u v : ℝ → EuclideanSpace ℝ (Fin d)} (h : IsDLNMGFSolution X y lam u v)
    (hΔ : ∀ t ≥ 0, ∀ i, 0 < (balancedness (u t) (v t)).ofLp i) :
    (∀ t : ℝ, mgfXi X y lam u v t ∈ featureSpan X) ∧
      ∀ t ≥ 0,
        gradMirrorPotential (balancedness (u t) (v t)) (mgfPhi X y lam u v t)
            (predictor (u t) (v t)) = mgfXi X y lam u v t ∧
          lam • deriv (deriv (fun s ↦ gradMirrorPotential (balancedness (u s) (v s))
              (mgfPhi X y lam u v s) (predictor (u s) (v s)))) t +
            deriv (fun s ↦ gradMirrorPotential (balancedness (u s) (v s))
              (mgfPhi X y lam u v s) (predictor (u s) (v s))) t +
            gradLeastSquaresLoss X y (predictor (u t) (v t)) = 0 := by
  have hu_c := h.contDiff_u.continuous
  have hv_c := h.contDiff_v.continuous
  exact ⟨fun t ↦ mgfXi_mem_featureSpan lam hu_c hv_c t,
    mirror_ode_on_open_of_pos_Ici (X := X) (y := y) hlam.ne' hu_c hv_c hΔ⟩

end GradientIntegralAndMirrorFlow

end Papers.arxiv_2403_05293
