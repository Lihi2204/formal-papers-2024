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
public import Papers.arxiv_2403_05293.ContinuousBias

import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Small-$\lambda$ Law and Intended-Domain $d = 2 > n = 1$ MGF Non-Vacuity Witness

This module formalizes Appendix C.5, the general refutation of the
main-text squared display (`Sections/Implicit_Bias.tex:176`), and an intended-domain
$d = 2 > n = 1$ non-vacuity and zero-feature sharpness witness for continuous-time momentum
gradient flow in Papazov, Pesme, and Flammarion (`arXiv:2403.05293v1`), building on
`ContinuousBias` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). See
`SmallLambdaWitness` for the explicit $d = 2 > n = 1$ MGF family witnessing all 11 hypotheses
of `behavior_of_delta_asymptotics` and the failure of the squared display.

## Main declarations

- **Appendix C.5 Small-$\lambda$ Law**:
  `deriv_div_wPlus_sq_decomp`, `deriv_div_wMinus_sq_decomp`,
  `integral_sq_add_isEquivalent_of_tendsto_ratio_zero`, `behavior_of_delta_asymptotics`.
- **Erratum #4 Counterexample (`Sections/Implicit_Bias.tex:176`)**:
  `not_behavior_of_delta_squared_of_assumptions`.
- **Intended-domain $d = 2 > n = 1$ non-vacuity & zero-feature sharpness witness**:
  `mgf_non_vacuity_and_zero_feature_witness`.

## Formalization Notes

- Section 3.3 display (`Sections/Implicit_Bias.tex:176`) prints $\Delta_\infty^2 \approx
  \Delta_0^2 \odot \exp(-2\lambda \int_0^\infty \nabla \mathcal{L}(\theta_s)^2\,ds)$, whereas
  the derivation in Appendix C.5 (`Appendix_Sections/Continuous-Time_Theorems.tex:535`) and the
  sum of the $+$ and $-$ squares give $\Delta_\infty \approx \Delta_0 \odot \exp(-2\lambda
  \int_0^\infty \nabla \mathcal{L}(\theta_s)^2\,ds)$ (`behavior_of_delta_asymptotics`). The
  squared form fails with asymptotic ratio $2 \neq 1$
  (`not_behavior_of_delta_squared_of_assumptions`, and
  `behavior_of_delta_non_vacuity_and_squared_counterexample` in `SmallLambdaWitness`).
- On an overparametrised dataset ($d = 2 > n = 1$) away from $\mathcal{S}$,
  `mgf_non_vacuity_and_zero_feature_witness` exhibits a bounded non-vanishing MGF trajectory whose
  active coordinate satisfies $\Delta_{\infty, 0} < \Delta_{0, 0}$ while its zero-feature
  coordinate satisfies $\Delta_{\infty, 1} = \Delta_{0, 1}$, demonstrating that Corollary 2 requires
  non-stationarity even outside $\mathcal{S}$.
-/

public section

namespace Papers.arxiv_2403_05293

open Asymptotics Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace Topology

/-! ### 0. Private Coordinate Calculus Helpers -/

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

private lemma continuous_secondDeriv_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (deriv (deriv f)) :=
  (contDiff_one_iff_deriv.mp ((contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp hf).2.2).2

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

private lemma wPlus_wMinus_ne_zero_of_balancedness_pos {d : ℕ} {a b : EuclideanSpace ℝ (Fin d)}
    {i : Fin d} (hΔ : 0 < (balancedness a b).ofLp i) :
    (wPlus a b).ofLp i ≠ 0 ∧ (wMinus a b).ofLp i ≠ 0 := by
  rw [balancedness_ofLp_eq_abs_wPlus_mul_wMinus] at hΔ
  exact mul_ne_zero_iff.mp (abs_pos.mp hΔ)

end Helpers

/-! ### 1. Appendix C.5 Behaviour of $\Delta_\infty$ for Small Values of $\lambda$ -/

section SmallLambdaAsymptotics

/-- **Appendix C.5 $w_+$ identity**: whenever $w_{+,t,i} \neq 0$,
$\dot{w}_{+,t,i}/w_{+,t,i} = -(\nabla \mathcal{L}(\theta_t))_i - \lambda \ddot{w}_{+,t,i}/w_{+,t,i}$
and $(\dot{w}_{+,t,i}/w_{+,t,i})^2 = (\nabla \mathcal{L}(\theta_t))_i^2 +
(\lambda \ddot{w}_{+,t,i}/w_{+,t,i})^2 + 2\lambda (\nabla \mathcal{L}(\theta_t))_i
(\ddot{w}_{+,t,i}/w_{+,t,i})$. -/
theorem deriv_div_wPlus_sq_decomp {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v) (i : Fin d) {t : ℝ} (ht : 0 ≤ t)
    (hne : (wPlus (u t) (v t)).ofLp i ≠ 0) :
    deriv (fun s ↦ (wPlus (u s) (v s)).ofLp i) t / (wPlus (u t) (v t)).ofLp i =
        -(gradLeastSquaresLoss X y (predictor (u t) (v t))).ofLp i -
          lam * (deriv (deriv (fun s ↦ (wPlus (u s) (v s)).ofLp i)) t /
            (wPlus (u t) (v t)).ofLp i) ∧
      (deriv (fun s ↦ (wPlus (u s) (v s)).ofLp i) t / (wPlus (u t) (v t)).ofLp i) ^ 2 =
        (gradLeastSquaresLoss X y (predictor (u t) (v t))).ofLp i ^ 2 +
          (lam * (deriv (deriv (fun s ↦ (wPlus (u s) (v s)).ofLp i)) t /
            (wPlus (u t) (v t)).ofLp i)) ^ 2 +
          2 * lam * (gradLeastSquaresLoss X y (predictor (u t) (v t))).ofLp i *
            (deriv (deriv (fun s ↦ (wPlus (u s) (v s)).ofLp i)) t /
              (wPlus (u t) (v t)).ofLp i) := by
  have hode := h.wPlus_coord_ode ht i
  have hlin : deriv (fun s ↦ (wPlus (u s) (v s)).ofLp i) t / (wPlus (u t) (v t)).ofLp i =
      -(gradLeastSquaresLoss X y (predictor (u t) (v t))).ofLp i -
        lam * (deriv (deriv (fun s ↦ (wPlus (u s) (v s)).ofLp i)) t /
          (wPlus (u t) (v t)).ofLp i) := by
    field_simp; linarith
  refine ⟨hlin, ?_⟩
  rw [hlin]; ring

/-- **Appendix C.5 $w_-$ identity**: whenever $w_{-,t,i} \neq 0$,
$\dot{w}_{-,t,i}/w_{-,t,i} = (\nabla \mathcal{L}(\theta_t))_i - \lambda \ddot{w}_{-,t,i}/w_{-,t,i}$
and $(\dot{w}_{-,t,i}/w_{-,t,i})^2 = (\nabla \mathcal{L}(\theta_t))_i^2 +
(\lambda \ddot{w}_{-,t,i}/w_{-,t,i})^2 - 2\lambda (\nabla \mathcal{L}(\theta_t))_i
(\ddot{w}_{-,t,i}/w_{-,t,i})$. -/
theorem deriv_div_wMinus_sq_decomp {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v) (i : Fin d) {t : ℝ} (ht : 0 ≤ t)
    (hne : (wMinus (u t) (v t)).ofLp i ≠ 0) :
    deriv (fun s ↦ (wMinus (u s) (v s)).ofLp i) t / (wMinus (u t) (v t)).ofLp i =
        (gradLeastSquaresLoss X y (predictor (u t) (v t))).ofLp i -
          lam * (deriv (deriv (fun s ↦ (wMinus (u s) (v s)).ofLp i)) t /
            (wMinus (u t) (v t)).ofLp i) ∧
      (deriv (fun s ↦ (wMinus (u s) (v s)).ofLp i) t / (wMinus (u t) (v t)).ofLp i) ^ 2 =
        (gradLeastSquaresLoss X y (predictor (u t) (v t))).ofLp i ^ 2 +
          (lam * (deriv (deriv (fun s ↦ (wMinus (u s) (v s)).ofLp i)) t /
            (wMinus (u t) (v t)).ofLp i)) ^ 2 -
          2 * lam * (gradLeastSquaresLoss X y (predictor (u t) (v t))).ofLp i *
            (deriv (deriv (fun s ↦ (wMinus (u s) (v s)).ofLp i)) t /
              (wMinus (u t) (v t)).ofLp i) := by
  have hode := h.wMinus_coord_ode ht i
  have hlin : deriv (fun s ↦ (wMinus (u s) (v s)).ofLp i) t / (wMinus (u t) (v t)).ofLp i =
      (gradLeastSquaresLoss X y (predictor (u t) (v t))).ofLp i -
        lam * (deriv (deriv (fun s ↦ (wMinus (u s) (v s)).ofLp i)) t /
          (wMinus (u t) (v t)).ofLp i) := by
    field_simp; linarith
  refine ⟨hlin, ?_⟩
  rw [hlin]; ring

private lemma integral_mul_sq_le_of_integrableOn {s : Set ℝ} (hs : MeasurableSet s)
    {f g : ℝ → ℝ} (hf : IntegrableOn (fun t ↦ f t ^ 2) s volume)
    (hg : IntegrableOn (fun t ↦ g t ^ 2) s volume)
    (hfg : IntegrableOn (fun t ↦ f t * g t) s volume) :
    (∫ t in s, f t * g t) ^ 2 ≤ (∫ t in s, f t ^ 2) * (∫ t in s, g t ^ 2) := by
  let A : ℝ := ∫ t in s, f t ^ 2
  let B : ℝ := ∫ t in s, f t * g t
  let C : ℝ := ∫ t in s, g t ^ 2
  have hA_nn : 0 ≤ A := setIntegral_nonneg hs fun _ _ ↦ sq_nonneg _
  have hquad : ∀ r : ℝ, 0 ≤ r ^ 2 * A + 2 * r * B + C := fun r ↦ by
    have hpt : (fun t ↦ (r * f t + g t) ^ 2) =
        fun t ↦ r ^ 2 * f t ^ 2 + (2 * r * (f t * g t) + g t ^ 2) := by
      ext t; ring
    have hint1 : IntegrableOn (fun t ↦ r ^ 2 * f t ^ 2) s volume := hf.const_mul _
    have hint2 : IntegrableOn (fun t ↦ 2 * r * (f t * g t)) s volume := hfg.const_mul _
    have hint23 : IntegrableOn (fun t ↦ 2 * r * (f t * g t) + g t ^ 2) s volume := hint2.add hg
    have hnn : 0 ≤ ∫ t in s, (r * f t + g t) ^ 2 :=
      setIntegral_nonneg hs fun _ _ ↦ sq_nonneg _
    rw [hpt, integral_add hint1 hint23, integral_add hint2 hg,
      integral_const_mul, integral_const_mul] at hnn
    linarith
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hB0 : B = 0 := by
      by_contra hBne
      have hq := hquad (-(C + 1) / (2 * B))
      rw [← hA0, mul_zero, zero_add] at hq
      have hcalc : 2 * (-(C + 1) / (2 * B)) * B + C = -1 := by
        field_simp [hBne]; ring
      linarith
    change B ^ 2 ≤ A * C
    rw [← hA0, zero_mul, hB0]; norm_num
  · have hq := hquad (-B / A)
    have hcalc : ((-B / A) ^ 2 * A + 2 * (-B / A) * B + C) * A = A * C - B ^ 2 := by
      field_simp [hA_pos.ne']; ring
    have hmul : 0 ≤ ((-B / A) ^ 2 * A + 2 * (-B / A) * B + C) * A :=
      mul_nonneg hq hA_pos.le
    rw [hcalc] at hmul
    linarith

/-- If $\|g_a\|_{L^2(s)}^2 / \|f_a\|_{L^2(s)}^2 \to 0$ with $0 < \|f_a\|_{L^2(s)}^2$ along a
filter $l$, then $\|f_a + g_a\|_{L^2(s)}^2 \sim_l \|f_a\|_{L^2(s)}^2$. -/
theorem integral_sq_add_isEquivalent_of_tendsto_ratio_zero {s : Set ℝ} (hs : MeasurableSet s)
    {l : Filter ℝ} {f g : ℝ → ℝ → ℝ}
    (hf_pos : ∀ᶠ a in l, 0 < ∫ t in s, (f a t) ^ 2)
    (hf_int : ∀ᶠ a in l, IntegrableOn (fun t ↦ (f a t) ^ 2) s volume)
    (hg_int : ∀ᶠ a in l, IntegrableOn (fun t ↦ (g a t) ^ 2) s volume)
    (hfg_int : ∀ᶠ a in l, IntegrableOn (fun t ↦ f a t * g a t) s volume)
    (hratio : Tendsto (fun a ↦ (∫ t in s, (g a t) ^ 2) / (∫ t in s, (f a t) ^ 2)) l (𝓝 0)) :
    Asymptotics.IsEquivalent l
      (fun a ↦ ∫ t in s, (f a t + g a t) ^ 2)
      (fun a ↦ ∫ t in s, (f a t) ^ 2) := by
  have hnz : ∀ᶠ a in l, ∫ t in s, (f a t) ^ 2 ≠ 0 := hf_pos.mono fun _ h ↦ h.ne'
  refine (Asymptotics.isEquivalent_iff_tendsto_one hnz).mpr ?_
  have hcs : ∀ᶠ a in l,
      |(∫ t in s, f a t * g a t) / (∫ t in s, (f a t) ^ 2)| ≤
        √((∫ t in s, (g a t) ^ 2) / (∫ t in s, (f a t) ^ 2)) := by
    filter_upwards [hf_pos, hf_int, hg_int, hfg_int] with a hAp hfi hgi hfgi
    have hsq := integral_mul_sq_le_of_integrableOn hs hfi hgi hfgi
    have hdiv_le : ((∫ t in s, f a t * g a t) / (∫ t in s, (f a t) ^ 2)) ^ 2 ≤
        (∫ t in s, (g a t) ^ 2) / (∫ t in s, (f a t) ^ 2) := by
      rw [div_pow, div_le_div_iff₀ (sq_pos_iff.mpr hAp.ne') hAp]
      calc (∫ t in s, f a t * g a t) ^ 2 * (∫ t in s, (f a t) ^ 2)
          ≤ ((∫ t in s, (f a t) ^ 2) * (∫ t in s, (g a t) ^ 2)) * (∫ t in s, (f a t) ^ 2) :=
            mul_le_mul_of_nonneg_right hsq hAp.le
        _ = (∫ t in s, (g a t) ^ 2) * (∫ t in s, (f a t) ^ 2) ^ 2 := by ring
    exact Real.le_sqrt_of_sq_le (by simpa only [sq_abs] using hdiv_le)
  have hsqrt_zero :
      Tendsto (fun a ↦ √((∫ t in s, (g a t) ^ 2) / (∫ t in s, (f a t) ^ 2))) l (𝓝 0) :=
    (Real.continuous_sqrt.continuousAt.tendsto.comp hratio).congr'
      (Eventually.of_forall fun _ ↦ rfl) |>.trans_eq (by rw [Real.sqrt_zero])
  have hcross_zero :
      Tendsto (fun a ↦ (∫ t in s, f a t * g a t) / (∫ t in s, (f a t) ^ 2)) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hcs.mono fun _ h ↦ by rw [Real.norm_eq_abs]; exact h) hsqrt_zero)
  have hlim :
      Tendsto (fun a ↦ 1 + 2 * ((∫ t in s, f a t * g a t) / (∫ t in s, (f a t) ^ 2)) +
          (∫ t in s, (g a t) ^ 2) / (∫ t in s, (f a t) ^ 2)) l (𝓝 1) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds.add (hcross_zero.const_mul 2)).add hratio
  refine hlim.congr' ?_
  filter_upwards [hf_pos, hf_int, hg_int, hfg_int] with a hAp hfi hgi hfgi
  have hexp : (fun t ↦ (f a t + g a t) ^ 2) =
      fun t ↦ (f a t) ^ 2 + (2 * (f a t * g a t) + (g a t) ^ 2) := by
    ext t; ring
  have hint2 : IntegrableOn (fun t ↦ 2 * (f a t * g a t)) s volume := hfgi.const_mul 2
  have h1 : ∫ t in s, ((f a t) ^ 2 + (2 * (f a t * g a t) + (g a t) ^ 2)) =
      (∫ t in s, (f a t) ^ 2) + ∫ t in s, (2 * (f a t * g a t) + (g a t) ^ 2) :=
    integral_add hfi (hint2.add hgi)
  have h2 : ∫ t in s, (2 * (f a t * g a t) + (g a t) ^ 2) =
      (∫ t in s, 2 * (f a t * g a t)) + ∫ t in s, (g a t) ^ 2 :=
    integral_add hint2 hgi
  have hsplit : ∫ t in s, (f a t + g a t) ^ 2 =
      (∫ t in s, (f a t) ^ 2) + 2 * (∫ t in s, f a t * g a t) + (∫ t in s, (g a t) ^ 2) := by
    rw [hexp, h1, h2, integral_const_mul]; ring
  dsimp only [Pi.div_apply]
  rw [hsplit]
  field_simp [hAp.ne']

/-- **Appendix C.5 (`\label{behavior_of_delta}`, Small-$\lambda$ Law)**: for a family of
convergent non-vanishing MGF trajectories as $\lambda \to 0^+$, if $(\nabla \mathcal{L}_i) \in
L^2(0, \infty)$ is non-zero and the acceleration ratio
$\|\lambda \ddot{w}_{\pm, i} / w_{\pm, i}\|_{L^2}^2 / \|\nabla \mathcal{L}_i\|_{L^2}^2 \to 0$,
then both $\int_0^\infty (\dot{w}_{\pm, t, i}/w_{\pm, t, i})^2\,dt \sim_{\lambda \to 0^+}
\int_0^\infty (\nabla \mathcal{L}(\theta_t))_i^2\,dt$ and
$-\lambda^{-1}\log(\Delta_{\infty, i} / \Delta_{0, i}) \sim_{\lambda \to 0^+}
2 \int_0^\infty (\nabla \mathcal{L}(\theta_t))_i^2\,dt$. -/
theorem behavior_of_delta_asymptotics {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {u v : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} {uInf vInf : ℝ → EuclideanSpace ℝ (Fin d)}
    (i : Fin d)
    (hsol : ∀ᶠ lam in 𝓝[>] (0 : ℝ), IsDLNMGFSolution X y lam (u lam) (v lam))
    (hΔ : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      ∀ t ≥ 0, ∀ j, 0 < (balancedness (u lam t) (v lam t)).ofLp j)
    (hu : ∀ᶠ lam in 𝓝[>] (0 : ℝ), Tendsto (u lam) atTop (𝓝 (uInf lam)))
    (hv : ∀ᶠ lam in 𝓝[>] (0 : ℝ), Tendsto (v lam) atTop (𝓝 (vInf lam)))
    (hΔInf : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ j, 0 < (balancedness (uInf lam) (vInf lam)).ofLp j)
    (hgrad_int : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun t ↦ (gradLeastSquaresLoss X y (predictor (u lam t) (v lam t))).ofLp i ^ 2)
        (Ici 0) volume)
    (hgrad_pos : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      0 < ∫ t in Ici (0 : ℝ),
        (gradLeastSquaresLoss X y (predictor (u lam t) (v lam t))).ofLp i ^ 2)
    (haccP_int : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun t ↦
        (lam * (deriv (deriv (fun s ↦ (wPlus (u lam s) (v lam s)).ofLp i)) t /
          (wPlus (u lam t) (v lam t)).ofLp i)) ^ 2) (Ici 0) volume)
    (haccM_int : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun t ↦
        (lam * (deriv (deriv (fun s ↦ (wMinus (u lam s) (v lam s)).ofLp i)) t /
          (wMinus (u lam t) (v lam t)).ofLp i)) ^ 2) (Ici 0) volume)
    (haccP_ratio : Tendsto (fun lam : ℝ ↦
      (∫ t in Ici (0 : ℝ),
        (lam * (deriv (deriv (fun s ↦ (wPlus (u lam s) (v lam s)).ofLp i)) t /
          (wPlus (u lam t) (v lam t)).ofLp i)) ^ 2) /
      (∫ t in Ici (0 : ℝ),
        (gradLeastSquaresLoss X y (predictor (u lam t) (v lam t))).ofLp i ^ 2))
      (𝓝[>] 0) (𝓝 0))
    (haccM_ratio : Tendsto (fun lam : ℝ ↦
      (∫ t in Ici (0 : ℝ),
        (lam * (deriv (deriv (fun s ↦ (wMinus (u lam s) (v lam s)).ofLp i)) t /
          (wMinus (u lam t) (v lam t)).ofLp i)) ^ 2) /
      (∫ t in Ici (0 : ℝ),
        (gradLeastSquaresLoss X y (predictor (u lam t) (v lam t))).ofLp i ^ 2))
      (𝓝[>] 0) (𝓝 0)) :
    Asymptotics.IsEquivalent (𝓝[>] (0 : ℝ))
        (fun lam ↦ ∫ t in Ici (0 : ℝ),
          (deriv (fun s ↦ (wPlus (u lam s) (v lam s)).ofLp i) t /
            (wPlus (u lam t) (v lam t)).ofLp i) ^ 2)
        (fun lam ↦ ∫ t in Ici (0 : ℝ),
          (gradLeastSquaresLoss X y (predictor (u lam t) (v lam t))).ofLp i ^ 2) ∧
      Asymptotics.IsEquivalent (𝓝[>] (0 : ℝ))
        (fun lam ↦ ∫ t in Ici (0 : ℝ),
          (deriv (fun s ↦ (wMinus (u lam s) (v lam s)).ofLp i) t /
            (wMinus (u lam t) (v lam t)).ofLp i) ^ 2)
        (fun lam ↦ ∫ t in Ici (0 : ℝ),
          (gradLeastSquaresLoss X y (predictor (u lam t) (v lam t))).ofLp i ^ 2) ∧
      Asymptotics.IsEquivalent (𝓝[>] (0 : ℝ))
        (fun lam ↦ -Real.log ((balancedness (uInf lam) (vInf lam)).ofLp i /
            (balancedness (u lam 0) (v lam 0)).ofLp i) / lam)
        (fun lam ↦ 2 * ∫ t in Ici (0 : ℝ),
          (gradLeastSquaresLoss X y (predictor (u lam t) (v lam t))).ofLp i ^ 2) := by
  let gradF : ℝ → ℝ → ℝ := fun lam t ↦
    (gradLeastSquaresLoss X y (predictor (u lam t) (v lam t))).ofLp i
  let accP : ℝ → ℝ → ℝ := fun lam t ↦
    lam * (deriv (deriv (fun s ↦ (wPlus (u lam s) (v lam s)).ofLp i)) t /
      (wPlus (u lam t) (v lam t)).ofLp i)
  let accM : ℝ → ℝ → ℝ := fun lam t ↦
    lam * (deriv (deriv (fun s ↦ (wMinus (u lam s) (v lam s)).ofLp i)) t /
      (wMinus (u lam t) (v lam t)).ofLp i)
  have hcrossP_int : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun t ↦ gradF lam t * accP lam t) (Ici 0) volume := by
    filter_upwards [hsol, hΔ, hgrad_int, haccP_int] with lam hs hΔl hgi hai
    have hwP_c2 : ContDiff ℝ 2 (fun s ↦ (wPlus (u lam s) (v lam s)).ofLp i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hs.contDiff_wPlus
    have hwP1 := (differentiable_of_contDiff_two' hwP_c2).1
    have hwP2 := continuous_secondDeriv_of_contDiff_two hwP_c2
    have hgrad_c : ContinuousOn (gradF lam) (Ici 0) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (continuous_grad_dln' hs.contDiff_u.continuous hs.contDiff_v.continuous)).continuousOn
    have hdiv_c : ContinuousOn
        (fun t ↦ deriv (deriv (fun s ↦ (wPlus (u lam s) (v lam s)).ofLp i)) t /
          (wPlus (u lam t) (v lam t)).ofLp i) (Ici 0) :=
      ContinuousOn.div (s := Ici 0) hwP2.continuousOn hwP1.continuous.continuousOn
        fun t ht ↦ (wPlus_wMinus_ne_zero_of_balancedness_pos (hΔl t ht i)).1
    have hacc_c : ContinuousOn (accP lam) (Ici 0) := continuousOn_const.mul hdiv_c
    have hmeas : AEStronglyMeasurable (fun t ↦ gradF lam t * accP lam t)
        (volume.restrict (Ici (0 : ℝ))) :=
      (hgrad_c.mul hacc_c).aestronglyMeasurable measurableSet_Ici
    refine (hgi.add hai).mono' hmeas (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs]
    have hsq : 0 ≤ (|gradF lam t| - |accP lam t|) ^ 2 := sq_nonneg _
    have h1 : |gradF lam t| * |accP lam t| ≤ gradF lam t ^ 2 + accP lam t ^ 2 := by
      have : |gradF lam t| ^ 2 = gradF lam t ^ 2 := sq_abs _
      have : |accP lam t| ^ 2 = accP lam t ^ 2 := sq_abs _
      nlinarith
    rw [← abs_mul] at h1
    exact h1
  have hcrossM_int : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun t ↦ gradF lam t * (-accM lam t)) (Ici 0) volume := by
    filter_upwards [hsol, hΔ, hgrad_int, haccM_int] with lam hs hΔl hgi hai
    have hwM_c2 : ContDiff ℝ 2 (fun s ↦ (wMinus (u lam s) (v lam s)).ofLp i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hs.contDiff_wMinus
    have hwM1 := (differentiable_of_contDiff_two' hwM_c2).1
    have hwM2 := continuous_secondDeriv_of_contDiff_two hwM_c2
    have hgrad_c : ContinuousOn (gradF lam) (Ici 0) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (continuous_grad_dln' hs.contDiff_u.continuous hs.contDiff_v.continuous)).continuousOn
    have hdiv_c : ContinuousOn
        (fun t ↦ deriv (deriv (fun s ↦ (wMinus (u lam s) (v lam s)).ofLp i)) t /
          (wMinus (u lam t) (v lam t)).ofLp i) (Ici 0) :=
      ContinuousOn.div (s := Ici 0) hwM2.continuousOn hwM1.continuous.continuousOn
        fun t ht ↦ (wPlus_wMinus_ne_zero_of_balancedness_pos (hΔl t ht i)).2
    have hacc_c : ContinuousOn (fun t ↦ -accM lam t) (Ici 0) :=
      (continuousOn_const.mul hdiv_c).neg
    have hmeas : AEStronglyMeasurable (fun t ↦ gradF lam t * (-accM lam t))
        (volume.restrict (Ici (0 : ℝ))) :=
      (hgrad_c.mul hacc_c).aestronglyMeasurable measurableSet_Ici
    refine (hgi.add hai).mono' hmeas (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs]
    have hsq : 0 ≤ (|gradF lam t| - |accM lam t|) ^ 2 := sq_nonneg _
    have h1 : |gradF lam t| * |accM lam t| ≤ gradF lam t ^ 2 + accM lam t ^ 2 := by
      have : |gradF lam t| ^ 2 = gradF lam t ^ 2 := sq_abs _
      have : |accM lam t| ^ 2 = accM lam t ^ 2 := sq_abs _
      nlinarith
    rw [← abs_neg (accM lam t), ← abs_mul] at h1
    exact h1
  have heqP_sum := integral_sq_add_isEquivalent_of_tendsto_ratio_zero measurableSet_Ici
    hgrad_pos hgrad_int haccP_int hcrossP_int haccP_ratio
  have heqM_sum := integral_sq_add_isEquivalent_of_tendsto_ratio_zero measurableSet_Ici
    hgrad_pos hgrad_int (haccM_int.mono fun _ h ↦ by simpa only [neg_sq] using h)
    hcrossM_int (by simpa only [neg_sq] using haccM_ratio)
  have heqP : Asymptotics.IsEquivalent (𝓝[>] (0 : ℝ))
      (fun lam ↦ ∫ t in Ici (0 : ℝ),
        (deriv (fun s ↦ (wPlus (u lam s) (v lam s)).ofLp i) t /
          (wPlus (u lam t) (v lam t)).ofLp i) ^ 2)
      (fun lam ↦ ∫ t in Ici (0 : ℝ), gradF lam t ^ 2) := by
    refine heqP_sum.congr_left ?_
    filter_upwards [hsol, hΔ] with lam hs hΔl
    refine setIntegral_congr_fun measurableSet_Ici fun t ht ↦ ?_
    have hlin := (deriv_div_wPlus_sq_decomp hs i ht
      (wPlus_wMinus_ne_zero_of_balancedness_pos (hΔl t ht i)).1).1
    change (gradF lam t + accP lam t) ^ 2 =
      (deriv (fun s ↦ (wPlus (u lam s) (v lam s)).ofLp i) t /
        (wPlus (u lam t) (v lam t)).ofLp i) ^ 2
    dsimp only [gradF, accP]
    rw [hlin]
    ring
  have heqM : Asymptotics.IsEquivalent (𝓝[>] (0 : ℝ))
      (fun lam ↦ ∫ t in Ici (0 : ℝ),
        (deriv (fun s ↦ (wMinus (u lam s) (v lam s)).ofLp i) t /
          (wMinus (u lam t) (v lam t)).ofLp i) ^ 2)
      (fun lam ↦ ∫ t in Ici (0 : ℝ), gradF lam t ^ 2) := by
    refine heqM_sum.congr_left ?_
    filter_upwards [hsol, hΔ] with lam hs hΔl
    refine setIntegral_congr_fun measurableSet_Ici fun t ht ↦ ?_
    have hlin := (deriv_div_wMinus_sq_decomp hs i ht
      (wPlus_wMinus_ne_zero_of_balancedness_pos (hΔl t ht i)).2).1
    change (gradF lam t + -accM lam t) ^ 2 =
      (deriv (fun s ↦ (wMinus (u lam s) (v lam s)).ofLp i) t /
        (wMinus (u lam t) (v lam t)).ofLp i) ^ 2
    dsimp only [gradF, accM]
    rw [hlin]
    ring
  refine ⟨heqP, heqM, ?_⟩
  have h2nz : ∀ᶠ lam in 𝓝[>] (0 : ℝ), (2 * ∫ t in Ici (0 : ℝ), gradF lam t ^ 2) ≠ 0 :=
    hgrad_pos.mono fun _ h ↦ (by positivity : 0 < 2 * ∫ t in Ici (0 : ℝ), gradF _ t ^ 2).ne'
  have hnz1 : ∀ᶠ lam in 𝓝[>] (0 : ℝ), (∫ t in Ici (0 : ℝ), gradF lam t ^ 2) ≠ 0 :=
    hgrad_pos.mono fun _ h ↦ h.ne'
  have hP1 := (Asymptotics.isEquivalent_iff_tendsto_one hnz1).mp heqP
  have hM1 := (Asymptotics.isEquivalent_iff_tendsto_one hnz1).mp heqM
  have havg : Tendsto (fun lam : ℝ ↦
      ((∫ t in Ici (0 : ℝ),
          (deriv (fun s ↦ (wPlus (u lam s) (v lam s)).ofLp i) t /
            (wPlus (u lam t) (v lam t)).ofLp i) ^ 2) +
        ∫ t in Ici (0 : ℝ),
          (deriv (fun s ↦ (wMinus (u lam s) (v lam s)).ofLp i) t /
            (wMinus (u lam t) (v lam t)).ofLp i) ^ 2) /
      (2 * ∫ t in Ici (0 : ℝ), gradF lam t ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    have hsum := (hP1.add hM1).div_const (2 : ℝ)
    have h1 : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
    rw [h1] at hsum
    refine hsum.congr' (Eventually.of_forall fun lam ↦ ?_)
    dsimp only [Pi.add_apply, Pi.div_apply]
    ring
  refine (Asymptotics.isEquivalent_iff_tendsto_one h2nz).mpr ?_
  refine havg.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hsol, hΔ, hu, hv, hΔInf] with
    lam (hlam : 0 < lam) hs hΔl hul hvl hΔInfl
  have hcor := (cor_main_mgf hlam hs hΔl hul hvl hΔInfl).2.1 i
  have hΔ0_pos : 0 < (balancedness (u lam 0) (v lam 0)).ofLp i := hΔl 0 le_rfl i
  have hdiv_eq : (balancedness (uInf lam) (vInf lam)).ofLp i /
      (balancedness (u lam 0) (v lam 0)).ofLp i =
      Real.exp (-lam *
        ((∫ t in Ici (0 : ℝ),
            (deriv (fun s ↦ (wPlus (u lam s) (v lam s)).ofLp i) t /
              (wPlus (u lam t) (v lam t)).ofLp i) ^ 2) +
          ∫ t in Ici (0 : ℝ),
            (deriv (fun s ↦ (wMinus (u lam s) (v lam s)).ofLp i) t /
              (wMinus (u lam t) (v lam t)).ofLp i) ^ 2)) := by
    rw [hcor, mul_div_cancel_left₀ _ hΔ0_pos.ne']
  dsimp only [Pi.div_apply]
  rw [hdiv_eq, Real.log_exp]
  congr 1
  field_simp [hlam.ne']

end SmallLambdaAsymptotics

/-! ### 2. Intended-Domain $d = 2 > n = 1$ Non-Vacuity & Zero-Feature Sharpness Witness -/

section NonVacuityWitness

/-- **Intended-domain MGF non-vacuity and zero-feature sharpness witness ($d = 2 > n = 1$)**:
with $X_0 = (1, 0)$, $y_0 = 0$, $\lambda = 1/16$, $u_0 = (2, 2)$, and $v_0 = (1, 0)$, all
assumptions of `thm_main_mgf_general`, `thm_main_mgf_general_of_bounded`, and `cor_main_mgf` hold
jointly on the resulting bounded global trajectory: $(u_t, v_t) \to (u_\infty, v_\infty)$,
$\theta^{\mathrm{MGF}} = u_\infty \odot v_\infty \in \mathcal{S}$, the active coordinate
$i = 0$ strictly decreases balancedness ($\Delta_{\infty, 0} < \Delta_{0, 0}$), while the
zero-feature coordinate $i = 1$ stays constant ($\Delta_{\infty, 1} = \Delta_{0, 1}$), confirming
that the non-stationarity hypothesis in `cor_main_mgf` is sharp even outside $\mathcal{S}$. -/
theorem mgf_non_vacuity_and_zero_feature_witness :
    let X : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[(1 : ℝ), 0]
    let y : Fin 1 → ℝ := fun _ ↦ (0 : ℝ)
    let u₀ : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 2]
    let v₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
    ∃ u v : ℝ → EuclideanSpace ℝ (Fin 2), ∃ uInf vInf : EuclideanSpace ℝ (Fin 2),
      u 0 = u₀ ∧
      v 0 = v₀ ∧
      IsDLNMGFSolution X y (1 / 16) u v ∧
      (interpolatorSet X y).Nonempty ∧
      (∀ t ≥ 0, ∀ i, 0 < (balancedness (u t) (v t)).ofLp i) ∧
      Tendsto u atTop (𝓝 uInf) ∧
      Tendsto v atTop (𝓝 vInf) ∧
      (∀ i, 0 < (balancedness uInf vInf).ofLp i) ∧
      predictor uInf vInf ∈ interpolatorSet X y ∧
      (gradLeastSquaresLoss X y (predictor (u 0) (v 0))).ofLp 0 ≠ 0 ∧
      (balancedness uInf vInf).ofLp 0 < (balancedness (u 0) (v 0)).ofLp 0 ∧
      (balancedness uInf vInf).ofLp 1 = (balancedness (u 0) (v 0)).ofLp 1 := by
  intro X y u₀ v₀
  have hlam : (0 : ℝ) < 1 / 16 := by norm_num
  obtain ⟨u, v, hu0, hv0, hsol⟩ := exists_isDLNMGFSolution X y hlam u₀ v₀
  have hS : (interpolatorSet X y).Nonempty := ⟨0, by
    rw [mem_interpolatorSet_iff]; intro i; simp [y]⟩
  have hE₀ : leastSquaresLoss X y (predictor (u 0) (v 0)) = 2 := by
    rw [hu0, hv0, leastSquaresLoss_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one,
      PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_two, predictor_ofLp, X, y, u₀, v₀]
    norm_num
  have hΔ₀0 : (balancedness (u 0) (v 0)).ofLp 0 = 3 := by
    rw [hu0, hv0, balancedness_ofLp]; simp [u₀, v₀]; norm_num
  have hΔ₀1 : (balancedness (u 0) (v 0)).ofLp 1 = 4 := by
    rw [hu0, hv0, balancedness_ofLp]; simp [u₀, v₀]; norm_num
  have hbd : ∀ i : Fin 2, 2 * (1 / 16 : ℝ) * leastSquaresLoss X y (predictor (u 0) (v 0)) <
      (balancedness (u 0) (v 0)).ofLp i := fun i ↦ by
    fin_cases i
    · change 2 * (1 / 16 : ℝ) * leastSquaresLoss X y (predictor (u 0) (v 0)) <
        (balancedness (u 0) (v 0)).ofLp 0
      rw [hE₀, hΔ₀0]; norm_num
    · change 2 * (1 / 16 : ℝ) * leastSquaresLoss X y (predictor (u 0) (v 0)) <
        (balancedness (u 0) (v 0)).ofLp 1
      rw [hE₀, hΔ₀1]; norm_num
  have hΔ₀ : ∀ i : Fin 2, 0 < (balancedness (u 0) (v 0)).ofLp i := fun i ↦ by
    fin_cases i
    · change 0 < (balancedness (u 0) (v 0)).ofLp 0; linarith [hΔ₀0]
    · change 0 < (balancedness (u 0) (v 0)).ofLp 1; linarith [hΔ₀1]
  obtain ⟨c, hc_pos, hΔ_lb⟩ := prop_small_lambda hlam hsol hΔ₀ fun i ↦ (hbd i).le
  have hΔ_pos : ∀ t ≥ 0, ∀ i, 0 < (balancedness (u t) (v t)).ofLp i :=
    fun t ht i ↦ lt_of_lt_of_le hc_pos (hΔ_lb t ht i)
  have hgrad1_zero : ∀ θ : EuclideanSpace ℝ (Fin 2),
      (gradLeastSquaresLoss X y θ).ofLp 1 = 0 := fun θ ↦ by
    simp [gradLeastSquaresLoss_ofLp, X]
  have hcoord := (isDLNMGFSolution_iff_coord X y (1 / 16) u v).mp hsol
  have hu1_const : ∀ t ≥ (0 : ℝ), (u t).ofLp 1 = 2 := fun t ht ↦ by
    let f : ℝ → ℝ := fun s ↦ (u s).ofLp 1 - 2
    have hf_c2 : ContDiff ℝ 2 f := (hcoord.1 1).sub contDiff_const
    have hf0 : f 0 = 0 := by simp [f, hu0, u₀]
    have hdf0 : deriv f 0 = 0 := by
      have hderiv : deriv f = deriv (fun s ↦ (u s).ofLp 1) := by
        ext s; exact deriv_sub_const 2
      rw [hderiv, hcoord.2.2.1 1]
    have hode : ∀ s ≥ 0, (1 / 16 : ℝ) * deriv (deriv f) s + deriv f s + 0 * f s = 0 := by
      intro s hs
      have hderiv : deriv f = deriv (fun r ↦ (u r).ofLp 1) := by
        ext r; exact deriv_sub_const 2
      have hode_u := (hcoord.2.2.2.2 s hs 1).1
      rw [hgrad1_zero, zero_mul, add_zero] at hode_u
      rw [hderiv, zero_mul, add_zero]
      exact hode_u
    have hzero := scalar_secondOrder_linear_ode_zero_of_zero hlam continuousOn_const
      hf_c2 le_rfl hf0 hdf0 hode t ht
    linarith [hzero]
  have hv1_const : ∀ t ≥ (0 : ℝ), (v t).ofLp 1 = 0 := fun t ht ↦ by
    let f : ℝ → ℝ := fun s ↦ (v s).ofLp 1
    have hf_c2 : ContDiff ℝ 2 f := hcoord.2.1 1
    have hf0 : f 0 = 0 := by simp [f, hv0, v₀]
    have hdf0 : deriv f 0 = 0 := hcoord.2.2.2.1 1
    have hode : ∀ s ≥ 0, (1 / 16 : ℝ) * deriv (deriv f) s + deriv f s + 0 * f s = 0 := by
      intro s hs
      have hode_v := (hcoord.2.2.2.2 s hs 1).2
      rw [hgrad1_zero, zero_mul, add_zero] at hode_v
      rw [zero_mul, add_zero]
      exact hode_v
    exact scalar_secondOrder_linear_ode_zero_of_zero hlam continuousOn_const
      hf_c2 le_rfl hf0 hdf0 hode t ht
  have hbdd : ∃ R : ℝ, ∀ t ≥ 0, ‖u t‖ ≤ R ∧ ‖v t‖ ≤ R := by
    refine ⟨4, fun t ht ↦ ?_⟩
    have hen := isDLNMGFSolution_energy_add_integral_eq hsol ht
    have hL_le : leastSquaresLoss X y (predictor (u t) (v t)) ≤ 2 := by
      have hkin : 0 ≤ ((1 / 16 : ℝ) / 2) * (‖deriv u t‖ ^ 2 + ‖deriv v t‖ ^ 2) := by positivity
      have hint : 0 ≤ ∫ s in (0 : ℝ)..t, (‖deriv u s‖ ^ 2 + ‖deriv v s‖ ^ 2) :=
        intervalIntegral.integral_nonneg ht fun _ _ ↦ by positivity
      linarith
    have hint_le : ∫ s in (0 : ℝ)..t, (‖deriv u s‖ ^ 2 + ‖deriv v s‖ ^ 2) ≤ 2 := by
      have hL_nn : 0 ≤ leastSquaresLoss X y (predictor (u t) (v t)) := leastSquaresLoss_nonneg _ _ _
      have hkin : 0 ≤ ((1 / 16 : ℝ) / 2) * (‖deriv u t‖ ^ 2 + ‖deriv v t‖ ^ 2) := by positivity
      linarith
    have hprod_sq : ((u t).ofLp 0 * (v t).ofLp 0) ^ 2 ≤ 4 := by
      have hL_eq : leastSquaresLoss X y (predictor (u t) (v t)) =
          (1 / 2 : ℝ) * ((u t).ofLp 0 * (v t).ofLp 0) ^ 2 := by
        simp only [leastSquaresLoss_def, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, Nat.cast_one, PiLp.inner_apply, Real.inner_apply,
          Fin.sum_univ_two, predictor_ofLp, X, y]
        norm_num
      linarith
    have hdiff_abs : |(u t).ofLp 0 ^ 2 - (v t).ofLp 0 ^ 2| ≤ 13 / 4 := by
      have hid := isDLNMGFSolution_sq_sub_sq_eq hlam hsol 0 ht
      rw [hid]
      refine (abs_add_le _ _).trans ?_
      have hinit_abs : |(u 0).ofLp 0 ^ 2 - (v 0).ofLp 0 ^ 2| = 3 := by
        rw [← balancedness_ofLp]; exact hΔ₀0
      rw [hinit_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 * (1 / 16))]
      rcases differentiable_of_contDiff_two' hsol.contDiff_u with ⟨_, hu2⟩
      rcases differentiable_of_contDiff_two' hsol.contDiff_v with ⟨_, hv2⟩
      let g : ℝ → ℝ := fun s ↦
        ((deriv u s).ofLp 0 ^ 2 - (deriv v s).ofLp 0 ^ 2) *
          (1 - Real.exp (-(t - s) / (1 / 16 : ℝ)))
      let G : ℝ → ℝ := fun s ↦ ‖deriv u s‖ ^ 2 + ‖deriv v s‖ ^ 2
      have hg_cont : Continuous g := by
        have hdu := ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp hu2.continuous).pow 2
        have hdv := ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp hv2.continuous).pow 2
        exact (hdu.sub hdv).mul (continuous_const.sub (Real.continuous_exp.comp
          (((continuous_const.sub continuous_id).neg).div_const (1 / 16 : ℝ))))
      have hG_cont : Continuous G := (hu2.continuous.norm.pow 2).add (hv2.continuous.norm.pow 2)
      have hmono : ∫ s in (0 : ℝ)..t, |g s| ≤ ∫ s in (0 : ℝ)..t, G s := by
        refine intervalIntegral.integral_mono_on ht (hg_cont.abs.intervalIntegrable 0 t)
          (hG_cont.intervalIntegrable 0 t) fun s hs ↦ ?_
        have hexp_le : Real.exp (-(t - s) / (1 / 16 : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) hlam.le)
        have hker_nn : 0 ≤ 1 - Real.exp (-(t - s) / (1 / 16 : ℝ)) := by linarith
        have hker_le : 1 - Real.exp (-(t - s) / (1 / 16 : ℝ)) ≤ 1 := by
          linarith [Real.exp_pos (-(t - s) / (1 / 16 : ℝ))]
        have hdu_le : (deriv u s).ofLp 0 ^ 2 ≤ ‖deriv u s‖ ^ 2 := by
          have h1 : |(deriv u s).ofLp 0| ≤ ‖deriv u s‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (deriv u s) 0
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
        have hdv_le : (deriv v s).ofLp 0 ^ 2 ≤ ‖deriv v s‖ ^ 2 := by
          have h1 : |(deriv v s).ofLp 0| ≤ ‖deriv v s‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (deriv v s) 0
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
        have hdiff_le : |(deriv u s).ofLp 0 ^ 2 - (deriv v s).ofLp 0 ^ 2| ≤ G s :=
          (abs_sub _ _).trans (by
            rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
            exact add_le_add hdu_le hdv_le)
        rw [abs_mul, abs_of_nonneg hker_nn]
        exact (mul_le_mul hdiff_le hker_le hker_nn (by positivity)).trans_eq (mul_one _)
      have hint_abs : |∫ s in (0 : ℝ)..t, g s| ≤ 2 :=
        (intervalIntegral.abs_integral_le_integral_abs ht).trans (hmono.trans hint_le)
      dsimp only [g] at hint_abs
      linarith
    have hsum_sq : ((u t).ofLp 0 ^ 2 + (v t).ofLp 0 ^ 2) ^ 2 ≤ 6 ^ 2 := by
      have hdiff_sq : ((u t).ofLp 0 ^ 2 - (v t).ofLp 0 ^ 2) ^ 2 ≤ (13 / 4 : ℝ) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 2
      nlinarith
    have hsum_le : (u t).ofLp 0 ^ 2 + (v t).ofLp 0 ^ 2 ≤ 6 := by
      nlinarith [sq_nonneg ((u t).ofLp 0), sq_nonneg ((v t).ofLp 0)]
    have hu_sq : ‖u t‖ ^ 2 ≤ 16 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, hu1_const t ht]
      nlinarith [sq_nonneg ((v t).ofLp 0)]
    have hv_sq : ‖v t‖ ^ 2 ≤ 16 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, hv1_const t ht]
      nlinarith [sq_nonneg ((u t).ofLp 0)]
    exact ⟨by nlinarith [norm_nonneg (u t)], by nlinarith [norm_nonneg (v t)]⟩
  obtain ⟨uInf, vInf, hu, hv, hdu, hdv, _⟩ := mgf_converges_of_bounded hlam hsol hbdd
  have hΔInf_pos : ∀ i : Fin 2, 0 < (balancedness uInf vInf).ofLp i := fun i ↦ by
    have hu_i := tendsto_euclidean_iff'.mp hu i
    have hv_i := tendsto_euclidean_iff'.mp hv i
    have hΔ_i : Tendsto (fun t ↦ (balancedness (u t) (v t)).ofLp i) atTop
        (𝓝 ((balancedness uInf vInf).ofLp i)) := by
      simp only [balancedness_ofLp]; exact ((hu_i.pow 2).sub (hv_i.pow 2)).abs
    have hc_le : c ≤ (balancedness uInf vInf).ofLp i :=
      ge_of_tendsto hΔ_i (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hΔ_lb t ht i)
    exact lt_of_lt_of_le hc_pos hc_le
  have hmain := thm_main_mgf_general hlam hS hsol hu hv hΔInf_pos
  have hcor := cor_main_mgf hlam hsol hΔ_pos hu hv hΔInf_pos
  have hgrad0_ne : (gradLeastSquaresLoss X y (predictor (u 0) (v 0))).ofLp 0 ≠ 0 := by
    rw [hu0, hv0]
    simp only [gradLeastSquaresLoss_ofLp, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Nat.cast_one, div_one, PiLp.inner_apply, Real.inner_apply,
      Fin.sum_univ_two, predictor_ofLp, X, y, u₀, v₀]
    norm_num
  have hΔ₀_lt : (balancedness uInf vInf).ofLp 0 < (balancedness (u 0) (v 0)).ofLp 0 :=
    hcor.2.2.2 0 ⟨0, le_rfl, hgrad0_ne⟩
  have huInf1 : uInf.ofLp 1 = 2 := tendsto_nhds_unique (tendsto_euclidean_iff'.mp hu 1)
    (tendsto_const_nhds.congr'
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (hu1_const t ht).symm))
  have hvInf1 : vInf.ofLp 1 = 0 := tendsto_nhds_unique (tendsto_euclidean_iff'.mp hv 1)
    (tendsto_const_nhds.congr'
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (hv1_const t ht).symm))
  have hΔ₁_eq : (balancedness uInf vInf).ofLp 1 = (balancedness (u 0) (v 0)).ofLp 1 := by
    rw [hΔ₀1, balancedness_ofLp, huInf1, hvInf1]; norm_num
  exact ⟨u, v, uInf, vInf, hu0, hv0, hsol, hS, hΔ_pos, hu, hv, hΔInf_pos, hmain.1,
    hgrad0_ne, hΔ₀_lt, hΔ₁_eq⟩

end NonVacuityWitness

/-! ### 3. Erratum #4 Counterexample (`Sections/Implicit_Bias.tex:176`) -/

section SquaredErratum

/-- **Verified Erratum Counterexample for `Sections/Implicit_Bias.tex:176` (General Form)**:
under the exact hypotheses of `behavior_of_delta_asymptotics`, the main-text squared display
(`Sections/Implicit_Bias.tex:176`) has asymptotic ratio $2 \neq 1$:
$-\lambda^{-1}\ln((\Delta_{\infty, i} / \Delta_{0, i})^2) / \bigl(2 \int_0^\infty
(\nabla\mathcal{L}(\theta_t))_i^2\,dt\bigr) \to 2$ as $\lambda \to 0^+$, so the squared
asymptotic equivalence fails. See `behavior_of_delta_non_vacuity_and_squared_counterexample` in
`SmallLambdaWitness` for a concrete $d = 2 > n = 1$ MGF family satisfying all hypotheses. -/
theorem not_behavior_of_delta_squared_of_assumptions {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {u v : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} {uInf vInf : ℝ → EuclideanSpace ℝ (Fin d)}
    (i : Fin d)
    (hsol : ∀ᶠ lam in 𝓝[>] (0 : ℝ), IsDLNMGFSolution X y lam (u lam) (v lam))
    (hΔ : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      ∀ t ≥ 0, ∀ j, 0 < (balancedness (u lam t) (v lam t)).ofLp j)
    (hu : ∀ᶠ lam in 𝓝[>] (0 : ℝ), Tendsto (u lam) atTop (𝓝 (uInf lam)))
    (hv : ∀ᶠ lam in 𝓝[>] (0 : ℝ), Tendsto (v lam) atTop (𝓝 (vInf lam)))
    (hΔInf : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ j, 0 < (balancedness (uInf lam) (vInf lam)).ofLp j)
    (hgrad_int : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun t ↦ (gradLeastSquaresLoss X y (predictor (u lam t) (v lam t))).ofLp i ^ 2)
        (Ici 0) volume)
    (hgrad_pos : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      0 < ∫ t in Ici (0 : ℝ),
        (gradLeastSquaresLoss X y (predictor (u lam t) (v lam t))).ofLp i ^ 2)
    (haccP_int : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun t ↦
        (lam * (deriv (deriv (fun s ↦ (wPlus (u lam s) (v lam s)).ofLp i)) t /
          (wPlus (u lam t) (v lam t)).ofLp i)) ^ 2) (Ici 0) volume)
    (haccM_int : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun t ↦
        (lam * (deriv (deriv (fun s ↦ (wMinus (u lam s) (v lam s)).ofLp i)) t /
          (wMinus (u lam t) (v lam t)).ofLp i)) ^ 2) (Ici 0) volume)
    (haccP_ratio : Tendsto (fun lam : ℝ ↦
      (∫ t in Ici (0 : ℝ),
        (lam * (deriv (deriv (fun s ↦ (wPlus (u lam s) (v lam s)).ofLp i)) t /
          (wPlus (u lam t) (v lam t)).ofLp i)) ^ 2) /
      (∫ t in Ici (0 : ℝ),
        (gradLeastSquaresLoss X y (predictor (u lam t) (v lam t))).ofLp i ^ 2))
      (𝓝[>] 0) (𝓝 0))
    (haccM_ratio : Tendsto (fun lam : ℝ ↦
      (∫ t in Ici (0 : ℝ),
        (lam * (deriv (deriv (fun s ↦ (wMinus (u lam s) (v lam s)).ofLp i)) t /
          (wMinus (u lam t) (v lam t)).ofLp i)) ^ 2) /
      (∫ t in Ici (0 : ℝ),
        (gradLeastSquaresLoss X y (predictor (u lam t) (v lam t))).ofLp i ^ 2))
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun lam ↦
      (-Real.log (((balancedness (uInf lam) (vInf lam)).ofLp i /
          (balancedness (u lam 0) (v lam 0)).ofLp i) ^ 2) / lam) /
      (2 * ∫ t in Ici (0 : ℝ),
        (gradLeastSquaresLoss X y (predictor (u lam t) (v lam t))).ofLp i ^ 2))
      (𝓝[>] 0) (𝓝 2) ∧
    ¬ Asymptotics.IsEquivalent (𝓝[>] (0 : ℝ))
      (fun lam ↦ -Real.log (((balancedness (uInf lam) (vInf lam)).ofLp i /
          (balancedness (u lam 0) (v lam 0)).ofLp i) ^ 2) / lam)
      (fun lam ↦ 2 * ∫ t in Ici (0 : ℝ),
        (gradLeastSquaresLoss X y (predictor (u lam t) (v lam t))).ofLp i ^ 2) := by
  have heq := (behavior_of_delta_asymptotics i hsol hΔ hu hv hΔInf hgrad_int hgrad_pos
    haccP_int haccM_int haccP_ratio haccM_ratio).2.2
  have hnz : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      2 * ∫ t in Ici (0 : ℝ),
        (gradLeastSquaresLoss X y (predictor (u lam t) (v lam t))).ofLp i ^ 2 ≠ 0 :=
    hgrad_pos.mono fun lam h ↦
      (mul_pos (by norm_num : (0 : ℝ) < 2) h).ne'
  have h1 := (Asymptotics.isEquivalent_iff_tendsto_one hnz).mp heq
  have h2 : Tendsto (fun lam ↦
      (-Real.log (((balancedness (uInf lam) (vInf lam)).ofLp i /
          (balancedness (u lam 0) (v lam 0)).ofLp i) ^ 2) / lam) /
      (2 * ∫ t in Ici (0 : ℝ),
        (gradLeastSquaresLoss X y (predictor (u lam t) (v lam t))).ofLp i ^ 2))
      (𝓝[>] 0) (𝓝 2) := by
    have hmul := h1.const_mul (2 : ℝ)
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [hΔ, hΔInf] with lam hΔl hΔInfl
    have hr : 0 < (balancedness (uInf lam) (vInf lam)).ofLp i /
        (balancedness (u lam 0) (v lam 0)).ofLp i :=
      div_pos (hΔInfl i) (hΔl 0 le_rfl i)
    have hlog2 : Real.log (((balancedness (uInf lam) (vInf lam)).ofLp i /
        (balancedness (u lam 0) (v lam 0)).ofLp i) ^ 2) =
        2 * Real.log ((balancedness (uInf lam) (vInf lam)).ofLp i /
          (balancedness (u lam 0) (v lam 0)).ofLp i) := by
      rw [sq, Real.log_mul hr.ne' hr.ne']; ring
    dsimp only [Pi.div_apply]
    rw [hlog2]
    ring
  refine ⟨h2, fun hbad ↦ ?_⟩
  have h1' := (Asymptotics.isEquivalent_iff_tendsto_one hnz).mp hbad
  have heq12 : (1 : ℝ) = 2 := tendsto_nhds_unique h1' h2
  norm_num at heq12

end SquaredErratum

end Papers.arxiv_2403_05293
