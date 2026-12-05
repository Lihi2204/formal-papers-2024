/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Getachew K. Befekadu, "On improving
   generalization in a class of learning problems with the method of small parameters for
   weakly-controlled optimal gradient systems", arXiv:2412.08772,
   https://arxiv.org/abs/2412.08772. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08772.Perturbation
public import Papers.arxiv_2412_08772.Problem
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Papers.arxiv_2412_08772.RegularPerturbationSensitivity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Asymptotic-Series Derivations (`arXiv:2412.08772`, Section 2 and Appendix A)

Formalizes the asymptotic-series derivations of Propositions 1 and 2 from Section 2 and Appendix A
of Getachew K. Befekadu, *"On improving generalization in a class of learning problems with the
method of small parameters for weakly-controlled optimal gradient systems"* (`arXiv:2412.08772`):

* Given families $(u^\epsilon, \theta^\epsilon, p^\epsilon)$ satisfying the Pontryagin
  Euler–Lagrange conditions `(Eq1.3)–(Eq1.5)` and admitting the $\mathcal{O}(\epsilon^2)$
  asymptotic expansions `(Eq2.1)`, proves that $(\theta^0, p^0, u^0, \theta^1)$ satisfy
  `(Eq2.3)–(Eq2.7)` and the optimal value expansion `(Eq2.2)`.
* Derives the $\mathcal{O}(\epsilon^2)$ convergence rate $J^\epsilon[u^\epsilon] -
  J^\epsilon[u^0] = \mathcal{O}(\epsilon^2)$ (`Eq2.10`) from the asymptotic expansion hypotheses.

## Main declarations

* `Papers.arxiv_2412_08772.proposition1_of_asymptotic_expansion`: asymptotic-series derivation
  of Proposition 1 (`Eq2.2`–`Eq2.7`).
* `Papers.arxiv_2412_08772.proposition2_of_asymptotic_expansion`: asymptotic-series derivation
  of Proposition 2 (`Eq2.10`).

## Source correspondence

* Main compiled TeX source in `arXiv:2412.08772` (`\label{S2}`,
  `\label{Eq2.1}`–`\label{Eq2.7}`, Appendix A,
  `arXiv:2412.08772`): all declarations in `Papers.arxiv_2412_08772`.

## Formalization Notes

* `\label{Eq2.4}` and Appendix A omit the costate factor $p^0(t)$ on
  $\nabla^2 J_0(\theta^0(t), \mathcal{Z}^{(1)}) p^0(t)$; repaired via `IsZerothCostate` in
  `proposition1_of_asymptotic_expansion`.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology

namespace Papers.arxiv_2412_08772

section AsymptoticSeriesDerivations

/-- **Proposition 1 (asymptotic-series derivation):** If families of admissible controls
`u_eps ε`, states `θ_eps ε`, and costates `p_eps ε` satisfy the Pontryagin Euler–Lagrange
conditions `(Eq1.3)–(Eq1.5)` for small $\epsilon > 0$ and admit the $\mathcal{O}(\epsilon^2)$
expansions `(Eq2.1)` around continuous `θ0`, `θ1`, `p0`, `p1` and `u0`, `u1` on $[0, T]$, then
`θ0` solves the unperturbed equation (`Eq2.3`), `p0` solves the repaired backward costate
equation (`Eq2.4`), `u0` is admissible and maximizes the zeroth-order Hamiltonian a.e. (`Eq2.5`),
`θ1` solves the first-order variational equation (`Eq2.6`), the approximate parameter expansion
(`Eq2.7`) holds, and the optimal cost expansion (`Eq2.2`) holds to order
$\mathcal{O}(\epsilon^2)$. -/
theorem proposition1_of_asymptotic_expansion
    {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1 Z1Tilde : Fin m₁ → X × Y) (Φ : EuclideanSpace ℝ (Fin p) → ℝ)
    (U : Set ℝ) (T ε₀ : ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    (hT : 0 < T) (hε₀ : 0 < ε₀) (hU : IsCompact U)
    (hJ1 : ContDiff ℝ 3 (empiricalLoss h loss Z1))
    (hJ1t : ContDiff ℝ 2 (empiricalLoss h loss Z1Tilde))
    (hΦ : ContDiff ℝ 2 Φ)
    (u_eps : ℝ → ℝ → ℝ) (θ_eps p_eps : ℝ → ℝ → EuclideanSpace ℝ (Fin p))
    (h_adm : ∀ ε ∈ Ioo 0 ε₀, IsAdmissibleControl U T (u_eps ε))
    (h_state : ∀ ε ∈ Ioo 0 ε₀,
      IsControlledState h loss Z1 Z1Tilde ε θ₀ T (u_eps ε) (θ_eps ε))
    (h_costate_cont : ∀ ε ∈ Ioo 0 ε₀, ContinuousOn (p_eps ε) (Icc 0 T))
    (h_costate_T : ∀ ε ∈ Ioo 0 ε₀, p_eps ε T = -gradient Φ (θ_eps ε T))
    (h_costate_int : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 T,
      p_eps ε t = p_eps ε T - ∫ s in t..T,
        (hessianLin (empiricalLoss h loss Z1) (θ_eps ε s) (p_eps ε s) -
          (ε * u_eps ε s) •
            (fderiv ℝ (gradSqField h loss Z1Tilde) (θ_eps ε s)).adjoint (p_eps ε s)))
    (h_max : ∀ ε ∈ Ioo 0 ε₀, ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ v ∈ U,
      hamiltonian h loss Z1 Z1Tilde ε (θ_eps ε t) (p_eps ε t) v ≤
        hamiltonian h loss Z1 Z1Tilde ε (θ_eps ε t) (p_eps ε t) (u_eps ε t))
    (θ0 θ1 p0 p1 : ℝ → EuclideanSpace ℝ (Fin p)) (u0 u1 : ℝ → ℝ)
    (hθ0_cont : ContinuousOn θ0 (Icc 0 T)) (hθ1_cont : ContinuousOn θ1 (Icc 0 T))
    (hp0_cont : ContinuousOn p0 (Icc 0 T)) (hp1_cont : ContinuousOn p1 (Icc 0 T))
    {C : ℝ} (hC : 0 ≤ C)
    (h_exp_θ : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 T, ‖θ_eps ε t - (θ0 t + ε • θ1 t)‖ ≤ C * ε ^ 2)
    (h_exp_p : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 T, ‖p_eps ε t - (p0 t + ε • p1 t)‖ ≤ C * ε ^ 2)
    (h_exp_u : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 T, |u_eps ε t - (u0 t + ε * u1 t)| ≤ C * ε ^ 2) :
    IsUnperturbedState h loss Z1 θ₀ T θ0 ∧
      IsZerothCostate h loss Z1 Φ T θ0 p0 ∧
      IsZerothExtremalControl h loss Z1Tilde U T θ0 p0 u0 ∧
      IsFirstOrderState h loss Z1 Z1Tilde T u0 θ0 θ1 ∧
      (∃ K ≥ 0, ∀ ε ∈ Ioo 0 ε₀,
        |costFunctional Φ T (θ_eps ε) -
            (Φ (θ0 T) + ε * inner ℝ (gradient Φ (θ0 T)) (θ1 T))| ≤ K * ε ^ 2 ∧
          |costFunctional Φ T (θ_eps ε) -
            (Φ (θ0 T) - ε * inner ℝ (p0 T) (θ1 T))| ≤ K * ε ^ 2) ∧
      (∀ ε ∈ Ioo 0 ε₀, ‖θ_eps ε T - approxOptimalParam θ0 θ1 T ε‖ ≤ C * ε ^ 2) := by
  let E := EuclideanSpace ℝ (Fin p)
  have hJ1_2 : ContDiff ℝ 2 (empiricalLoss h loss Z1) := hJ1.of_le (by norm_num)
  let seq : ℕ → ℝ := fun n ↦ min (ε₀ / 2) (1 / ((n : ℝ) + 2))
  have hseq_pos : ∀ n : ℕ, 0 < seq n := fun n ↦ lt_min (by linarith) (by positivity)
  have hseq_lt : ∀ n : ℕ, seq n < ε₀ := fun n ↦ (min_le_left _ _).trans_lt (by linarith)
  have hseq_mem : ∀ n : ℕ, seq n ∈ Ioo 0 ε₀ := fun n ↦ ⟨hseq_pos n, hseq_lt n⟩
  have hseq_tendsto : Tendsto seq atTop (𝓝 (0 : ℝ)) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hmin := (tendsto_const_nhds (x := ε₀ / 2)).min hinv
    rwa [min_eq_right (by linarith)] at hmin
  obtain ⟨M_θ0, hM_θ0⟩ := isCompact_Icc.exists_bound_of_continuousOn hθ0_cont
  obtain ⟨M_θ1, hM_θ1⟩ := isCompact_Icc.exists_bound_of_continuousOn hθ1_cont
  obtain ⟨M_p0, hM_p0⟩ := isCompact_Icc.exists_bound_of_continuousOn hp0_cont
  obtain ⟨M_p1, hM_p1⟩ := isCompact_Icc.exists_bound_of_continuousOn hp1_cont
  let δ_top : ℝ := max ε₀ 1
  let Rθ : ℝ := max M_θ0 0 + δ_top * max M_θ1 0 + C * δ_top ^ 2 + 1
  have hRθ_pos : 0 < Rθ := by positivity
  have hθ0_ball : ∀ t ∈ Icc 0 T, θ0 t ∈ Metric.closedBall (0 : E) Rθ := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖θ0 t‖ ≤ max M_θ0 0 := (hM_θ0 t ht).trans (le_max_left _ _)
    linarith [show 0 ≤ δ_top * max M_θ1 0 + C * δ_top ^ 2 + 1 by positivity]
  have hθε_ball : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 T,
      θ_eps ε t ∈ Metric.closedBall (0 : E) Rθ := fun ε hε t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖θ_eps ε t - (θ0 t + ε • θ1 t)‖ ≤ C * ε ^ 2 := h_exp_θ ε hε t ht
    have h2 : ‖θ_eps ε t‖ ≤ ‖θ0 t‖ + |ε| * ‖θ1 t‖ + C * ε ^ 2 := by
      calc ‖θ_eps ε t‖ = ‖(θ_eps ε t - (θ0 t + ε • θ1 t)) + (θ0 t + ε • θ1 t)‖ := by
            congr 1; abel
        _ ≤ C * ε ^ 2 + (‖θ0 t‖ + |ε| * ‖θ1 t‖) :=
            (norm_add_le _ _).trans (add_le_add h1 ((norm_add_le _ _).trans_eq (by
              rw [norm_smul, Real.norm_eq_abs])))
        _ = ‖θ0 t‖ + |ε| * ‖θ1 t‖ + C * ε ^ 2 := by ring
    have hε_le : ε ≤ δ_top := hε.2.le.trans (le_max_left _ _)
    have h_abs : |ε| ≤ δ_top := by rw [abs_of_pos hε.1]; exact hε_le
    have h3 : |ε| * ‖θ1 t‖ ≤ δ_top * max M_θ1 0 :=
      mul_le_mul h_abs ((hM_θ1 t ht).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
    have h4 : ‖θ0 t‖ ≤ max M_θ0 0 := (hM_θ0 t ht).trans (le_max_left _ _)
    have h5 : C * ε ^ 2 ≤ C * δ_top ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.1.le hε_le 2) hC
    linarith
  let Mp_tot : ℝ := max M_p0 0 + δ_top * max M_p1 0 + C * δ_top ^ 2
  have hpε_bd : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 T, ‖p_eps ε t‖ ≤ Mp_tot := fun ε hε t ht ↦ by
    have h1 := h_exp_p ε hε t ht
    have h2 : ‖p_eps ε t‖ ≤ ‖p0 t‖ + |ε| * ‖p1 t‖ + C * ε ^ 2 := by
      calc ‖p_eps ε t‖ = ‖(p_eps ε t - (p0 t + ε • p1 t)) + (p0 t + ε • p1 t)‖ := by
            congr 1; abel
        _ ≤ C * ε ^ 2 + (‖p0 t‖ + |ε| * ‖p1 t‖) :=
            (norm_add_le _ _).trans (add_le_add h1 ((norm_add_le _ _).trans_eq (by
              rw [norm_smul, Real.norm_eq_abs])))
        _ = ‖p0 t‖ + |ε| * ‖p1 t‖ + C * ε ^ 2 := by ring
    have hε_le : ε ≤ δ_top := hε.2.le.trans (le_max_left _ _)
    have h_abs : |ε| ≤ δ_top := by rw [abs_of_pos hε.1]; exact hε_le
    have h3 : |ε| * ‖p1 t‖ ≤ δ_top * max M_p1 0 :=
      mul_le_mul h_abs ((hM_p1 t ht).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
    have h4 : ‖p0 t‖ ≤ max M_p0 0 := (hM_p0 t ht).trans (le_max_left _ _)
    have h5 : C * ε ^ 2 ≤ C * δ_top ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.1.le hε_le 2) hC
    linarith
  obtain ⟨M_U, hU_bd⟩ := hU.isBounded.subset_closedBall (0 : ℝ)
  have hU_abs : ∀ v ∈ U, |v| ≤ M_U := fun v hv ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hU_bd hv
  have hθ_lim : ∀ t ∈ Icc 0 T, Tendsto (fun n ↦ θ_eps (seq n) t) atTop (𝓝 (θ0 t)) := fun t ht ↦ by
    have h0 : Tendsto (fun n ↦ θ0 t + seq n • θ1 t) atTop (𝓝 (θ0 t)) := by
      simpa only [zero_smul, add_zero] using
        (tendsto_const_nhds (x := θ0 t)).add (hseq_tendsto.smul (tendsto_const_nhds (x := θ1 t)))
    have hdiff : Tendsto (fun n ↦ θ_eps (seq n) t - (θ0 t + seq n • θ1 t)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ h_exp_θ (seq n) (hseq_mem n) t ht) ?_)
      simpa only [mul_zero, zero_pow two_ne_zero] using
        (tendsto_const_nhds (x := C)).mul (hseq_tendsto.pow 2)
    simpa only [sub_add_cancel, zero_add] using hdiff.add h0
  have hp_lim : ∀ t ∈ Icc 0 T, Tendsto (fun n ↦ p_eps (seq n) t) atTop (𝓝 (p0 t)) := fun t ht ↦ by
    have h0 : Tendsto (fun n ↦ p0 t + seq n • p1 t) atTop (𝓝 (p0 t)) := by
      simpa only [zero_smul, add_zero] using
        (tendsto_const_nhds (x := p0 t)).add (hseq_tendsto.smul (tendsto_const_nhds (x := p1 t)))
    have hdiff : Tendsto (fun n ↦ p_eps (seq n) t - (p0 t + seq n • p1 t)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ h_exp_p (seq n) (hseq_mem n) t ht) ?_)
      simpa only [mul_zero, zero_pow two_ne_zero] using
        (tendsto_const_nhds (x := C)).mul (hseq_tendsto.pow 2)
    simpa only [sub_add_cancel, zero_add] using hdiff.add h0
  have hu_lim : ∀ t ∈ Icc 0 T, Tendsto (fun n ↦ u_eps (seq n) t) atTop (𝓝 (u0 t)) := fun t ht ↦ by
    have h0 : Tendsto (fun n ↦ u0 t + seq n * u1 t) atTop (𝓝 (u0 t)) := by
      simpa only [zero_mul, add_zero] using
        (tendsto_const_nhds (x := u0 t)).add (hseq_tendsto.mul (tendsto_const_nhds (x := u1 t)))
    have hdiff : Tendsto (fun n ↦ u_eps (seq n) t - (u0 t + seq n * u1 t)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ by simpa only [Real.norm_eq_abs] using h_exp_u (seq n) (hseq_mem n) t ht) ?_)
      simpa only [mul_zero, zero_pow two_ne_zero] using
        (tendsto_const_nhds (x := C)).mul (hseq_tendsto.pow 2)
    simpa only [sub_add_cancel, zero_add] using hdiff.add h0
  have hu0_adm : IsAdmissibleControl U T u0 := by
    refine ⟨?_, fun t ht ↦ hU.isClosed.mem_of_tendsto (hu_lim t ht)
        (Eventually.of_forall fun n ↦ (h_adm (seq n) (hseq_mem n)).2 t ht)⟩
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ (h_adm (seq n) (hseq_mem n)).1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hu_lim t ht
  have hf0_cont : Continuous (fun ϑ : E ↦ -gradient (empiricalLoss h loss Z1) ϑ) :=
    (contDiff_gradient (n := 1) hJ1_2).continuous.neg
  have hB_cont : Continuous (gradSqField h loss Z1Tilde) :=
    (contDiff_gradSqField h loss Z1Tilde (n := 1) hJ1t).continuous
  have hH_cont : Continuous (hessianLin (empiricalLoss h loss Z1)) :=
    (contDiff_gradient (n := 1) hJ1_2).continuous_fderiv one_ne_zero
  have hDB_cont : Continuous (fun ϑ : E ↦ (fderiv ℝ (gradSqField h loss Z1Tilde) ϑ).adjoint) :=
    ContinuousLinearMap.adjoint.continuous.comp
      ((contDiff_gradSqField h loss Z1Tilde (n := 1) hJ1t).continuous_fderiv one_ne_zero)
  obtain ⟨M_f0, hMf0⟩ := (isCompact_closedBall (0 : E) Rθ).exists_bound_of_continuousOn
    hf0_cont.continuousOn
  obtain ⟨M_B, hMB⟩ := (isCompact_closedBall (0 : E) Rθ).exists_bound_of_continuousOn
    hB_cont.continuousOn
  obtain ⟨M_H, hMH⟩ := (isCompact_closedBall (0 : E) Rθ).exists_bound_of_continuousOn
    hH_cont.continuousOn
  obtain ⟨M_DB, hMDB⟩ := (isCompact_closedBall (0 : E) Rθ).exists_bound_of_continuousOn
    hDB_cont.continuousOn
  have hgradPhi_cont : Continuous (gradient Φ) := (contDiff_gradient (n := 1) hΦ).continuous
  have h_eq23 : IsUnperturbedState h loss Z1 θ₀ T θ0 := by
    refine ⟨hθ0_cont, fun t ht ↦ ?_⟩
    let F_n : ℕ → ℝ → E := fun n s ↦
      controlledDrift h loss Z1 Z1Tilde (seq n) (θ_eps (seq n) s) (u_eps (seq n) s)
    let F_lim : ℝ → E := fun s ↦ -gradient (empiricalLoss h loss Z1) (θ0 s)
    have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F_n n) (volume.restrict (Ioc 0 t)) := fun n ↦ by
      have hm : AEStronglyMeasurable (F_n n) (volume.restrict (Icc 0 T)) :=
        ((hf0_cont.comp_continuousOn (h_state (seq n) (hseq_mem n)).1).aestronglyMeasurable
          measurableSet_Icc).add
          (((h_adm (seq n) (hseq_mem n)).1.const_mul (seq n)).smul
            ((hB_cont.comp_continuousOn (h_state (seq n) (hseq_mem n)).1).aestronglyMeasurable
              measurableSet_Icc))
      exact hm.mono_measure (Measure.restrict_mono
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) le_rfl)
    let C_bd : ℝ := max M_f0 0 + δ_top * max M_U 0 * max M_B 0
    have hF_bd : ∀ n : ℕ, ∀ᵐ s ∂volume.restrict (Ioc 0 t), ‖F_n n s‖ ≤ C_bd := fun n ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      dsimp only [F_n]; rw [controlledDrift_apply]
      refine (norm_add_le _ _).trans (add_le_add
        ((hMf0 _ (hθε_ball (seq n) (hseq_mem n) s hsT)).trans (le_max_left _ _)) ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (hseq_pos n)]
      exact mul_le_mul (mul_le_mul ((hseq_lt n).le.trans (le_max_left _ _))
        ((hU_abs _ ((h_adm (seq n) (hseq_mem n)).2 s hsT)).trans (le_max_left _ _))
        (abs_nonneg _) (by positivity))
        ((hMB _ (hθε_ball (seq n) (hseq_mem n) s hsT)).trans (le_max_left _ _))
        (norm_nonneg _) (by positivity)
    have hF_lim : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
        Tendsto (fun n ↦ F_n n s) atTop (𝓝 (F_lim s)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      dsimp only [F_n, F_lim]; simp only [controlledDrift_apply]
      have h1 : Tendsto (fun n ↦ -gradient (empiricalLoss h loss Z1) (θ_eps (seq n) s)) atTop
          (𝓝 (-gradient (empiricalLoss h loss Z1) (θ0 s))) :=
        (hf0_cont.tendsto (θ0 s)).comp (hθ_lim s hsT)
      have hB_lim : Tendsto (fun n ↦ gradSqField h loss Z1Tilde (θ_eps (seq n) s)) atTop
          (𝓝 (gradSqField h loss Z1Tilde (θ0 s))) :=
        (hB_cont.tendsto (θ0 s)).comp (hθ_lim s hsT)
      have h2 : Tendsto (fun n ↦ (seq n * u_eps (seq n) s) •
          gradSqField h loss Z1Tilde (θ_eps (seq n) s)) atTop (𝓝 (0 : E)) := by
        simpa only [zero_mul, zero_smul] using (hseq_tendsto.mul (hu_lim s hsT)).smul hB_lim
      simpa only [add_zero] using h1.add h2
    have hint_lim : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..t, F_n n s) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, F_lim s)) := by
      simp_rw [intervalIntegral.integral_of_le ht.1]
      exact tendsto_integral_of_dominated_convergence (fun _ ↦ C_bd) hF_meas
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hF_bd hF_lim
    exact tendsto_nhds_unique (hθ_lim t ht)
      ((tendsto_const_nhds.add hint_lim).congr (fun n ↦
        ((h_state (seq n) (hseq_mem n)).2 t ht).symm))
  have h_eq24 : IsZerothCostate h loss Z1 Φ T θ0 p0 := by
    refine ⟨hp0_cont, fun t ht ↦ ?_⟩
    let G_n : ℕ → ℝ → E := fun n s ↦
      hessianLin (empiricalLoss h loss Z1) (θ_eps (seq n) s) (p_eps (seq n) s) -
        (seq n * u_eps (seq n) s) •
          (fderiv ℝ (gradSqField h loss Z1Tilde) (θ_eps (seq n) s)).adjoint (p_eps (seq n) s)
    let G_lim : ℝ → E := fun s ↦ hessianLin (empiricalLoss h loss Z1) (θ0 s) (p0 s)
    have hG_meas : ∀ n : ℕ, AEStronglyMeasurable (G_n n) (volume.restrict (Ioc t T)) := fun n ↦ by
      have hm : AEStronglyMeasurable (G_n n) (volume.restrict (Icc 0 T)) :=
        (((hH_cont.comp_continuousOn (h_state (seq n) (hseq_mem n)).1).clm_apply
            (h_costate_cont (seq n) (hseq_mem n))).aestronglyMeasurable measurableSet_Icc).sub
          (((h_adm (seq n) (hseq_mem n)).1.const_mul (seq n)).smul
            (((hDB_cont.comp_continuousOn (h_state (seq n) (hseq_mem n)).1).clm_apply
              (h_costate_cont (seq n) (hseq_mem n))).aestronglyMeasurable measurableSet_Icc))
      exact hm.mono_measure (Measure.restrict_mono
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht.1)) le_rfl)
    let C_bd : ℝ := (max M_H 0 + δ_top * max M_U 0 * max M_DB 0) * Mp_tot
    have hMp_nn : 0 ≤ Mp_tot := by positivity
    have hG_bd : ∀ n : ℕ, ∀ᵐ s ∂volume.restrict (Ioc t T), ‖G_n n s‖ ≤ C_bd := fun n ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsT : s ∈ Icc 0 T := ⟨ht.1.trans hs.1.le, hs.2⟩
      dsimp only [G_n]
      have h1 : ‖hessianLin (empiricalLoss h loss Z1) (θ_eps (seq n) s) (p_eps (seq n) s)‖ ≤
          max M_H 0 * Mp_tot :=
        ((hessianLin (empiricalLoss h loss Z1) (θ_eps (seq n) s)).le_opNorm _).trans
          (mul_le_mul ((hMH _ (hθε_ball (seq n) (hseq_mem n) s hsT)).trans (le_max_left _ _))
            (hpε_bd (seq n) (hseq_mem n) s hsT) (norm_nonneg _) (le_max_right _ _))
      have hDB_p : ‖(fderiv ℝ (gradSqField h loss Z1Tilde) (θ_eps (seq n) s)).adjoint
          (p_eps (seq n) s)‖ ≤ max M_DB 0 * Mp_tot :=
        ((fderiv ℝ (gradSqField h loss Z1Tilde) (θ_eps (seq n) s)).adjoint.le_opNorm _).trans
          (mul_le_mul ((hMDB _ (hθε_ball (seq n) (hseq_mem n) s hsT)).trans (le_max_left _ _))
            (hpε_bd (seq n) (hseq_mem n) s hsT) (norm_nonneg _) (le_max_right _ _))
      have hu_prod : |seq n * u_eps (seq n) s| ≤ δ_top * max M_U 0 := by
        rw [abs_mul, abs_of_pos (hseq_pos n)]
        exact mul_le_mul ((hseq_lt n).le.trans (le_max_left _ _))
          ((hU_abs _ ((h_adm (seq n) (hseq_mem n)).2 s hsT)).trans (le_max_left _ _))
          (abs_nonneg _) (by positivity)
      have h2 : ‖(seq n * u_eps (seq n) s) •
          (fderiv ℝ (gradSqField h loss Z1Tilde) (θ_eps (seq n) s)).adjoint (p_eps (seq n) s)‖ ≤
          δ_top * max M_U 0 * max M_DB 0 * Mp_tot := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul hu_prod hDB_p (norm_nonneg _) (by positivity)).trans_eq (by ring)
      exact ((norm_sub_le _ _).trans (add_le_add h1 h2)).trans_eq (by dsimp only [C_bd]; ring)
    have hG_lim : ∀ᵐ s ∂volume.restrict (Ioc t T),
        Tendsto (fun n ↦ G_n n s) atTop (𝓝 (G_lim s)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsT : s ∈ Icc 0 T := ⟨ht.1.trans hs.1.le, hs.2⟩
      dsimp only [G_n, G_lim]
      have heval_cont : Continuous (fun q : (E →L[ℝ] E) × E ↦ q.1 q.2) :=
        continuous_fst.clm_apply continuous_snd
      have hH_n : Tendsto (fun n ↦ hessianLin (empiricalLoss h loss Z1) (θ_eps (seq n) s)) atTop
          (𝓝 (hessianLin (empiricalLoss h loss Z1) (θ0 s))) :=
        (hH_cont.tendsto (θ0 s)).comp (hθ_lim s hsT)
      have hDB_n : Tendsto
          (fun n ↦ (fderiv ℝ (gradSqField h loss Z1Tilde) (θ_eps (seq n) s)).adjoint) atTop
          (𝓝 (fderiv ℝ (gradSqField h loss Z1Tilde) (θ0 s)).adjoint) :=
        (hDB_cont.tendsto (θ0 s)).comp (hθ_lim s hsT)
      have h1 : Tendsto (fun n ↦ hessianLin (empiricalLoss h loss Z1) (θ_eps (seq n) s)
          (p_eps (seq n) s)) atTop (𝓝 (hessianLin (empiricalLoss h loss Z1) (θ0 s) (p0 s))) := by
        simpa only [Function.comp_def, E] using
          (heval_cont.tendsto (hessianLin (empiricalLoss h loss Z1) (θ0 s), p0 s)).comp
            (hH_n.prodMk_nhds (hp_lim s hsT))
      have hDB_apply : Tendsto (fun n ↦
          (fderiv ℝ (gradSqField h loss Z1Tilde) (θ_eps (seq n) s)).adjoint (p_eps (seq n) s))
          atTop (𝓝 ((fderiv ℝ (gradSqField h loss Z1Tilde) (θ0 s)).adjoint (p0 s))) := by
        simpa only [Function.comp_def, E] using
          (heval_cont.tendsto
            ((fderiv ℝ (gradSqField h loss Z1Tilde) (θ0 s)).adjoint, p0 s)).comp
            (hDB_n.prodMk_nhds (hp_lim s hsT))
      have h2 : Tendsto (fun n ↦ (seq n * u_eps (seq n) s) •
          (fderiv ℝ (gradSqField h loss Z1Tilde) (θ_eps (seq n) s)).adjoint (p_eps (seq n) s))
          atTop (𝓝 (0 : E)) := by
        simpa only [zero_mul, zero_smul] using (hseq_tendsto.mul (hu_lim s hsT)).smul hDB_apply
      simpa only [sub_zero] using h1.sub h2
    have hint_lim : Tendsto (fun n ↦ ∫ s in t..T, G_n n s) atTop
        (𝓝 (∫ s in t..T, G_lim s)) := by
      simp_rw [intervalIntegral.integral_of_le ht.2]
      exact tendsto_integral_of_dominated_convergence (fun _ ↦ C_bd) hG_meas
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hG_bd hG_lim
    have hpT_lim : Tendsto (fun n ↦ p_eps (seq n) T) atTop (𝓝 (-gradient Φ (θ0 T))) := by
      have hsub : (fun n ↦ p_eps (seq n) T) = fun n ↦ -gradient Φ (θ_eps (seq n) T) :=
        funext fun n ↦ h_costate_T (seq n) (hseq_mem n)
      rw [hsub]
      exact (hgradPhi_cont.neg.tendsto (θ0 T)).comp (hθ_lim T (right_mem_Icc.mpr hT.le))
    exact tendsto_nhds_unique (hp_lim t ht) ((hpT_lim.sub hint_lim).congr (fun n ↦
      (h_costate_int (seq n) (hseq_mem n) t ht).symm))
  have h_eq25 : IsZerothExtremalControl h loss Z1Tilde U T θ0 p0 u0 := by
    refine ⟨hu0_adm, ?_⟩
    have hae_all : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ n : ℕ, ∀ v ∈ U,
        hamiltonian h loss Z1 Z1Tilde (seq n) (θ_eps (seq n) t) (p_eps (seq n) t) v ≤
          hamiltonian h loss Z1 Z1Tilde (seq n) (θ_eps (seq n) t) (p_eps (seq n) t)
            (u_eps (seq n) t) :=
      ae_all_iff.mpr fun n ↦ h_max (seq n) (hseq_mem n)
    filter_upwards [hae_all, ae_restrict_mem measurableSet_Icc] with t ht_max ht v hv
    have hle_n : ∀ n : ℕ,
        inner ℝ (p_eps (seq n) t) (v • gradSqField h loss Z1Tilde (θ_eps (seq n) t)) ≤
          inner ℝ (p_eps (seq n) t)
            (u_eps (seq n) t • gradSqField h loss Z1Tilde (θ_eps (seq n) t)) := fun n ↦ by
      have h0 := ht_max n v hv
      simp only [hamiltonian_apply, controlledDrift_apply, inner_add_right, inner_smul_right,
        add_le_add_iff_left] at h0
      rw [inner_smul_right, inner_smul_right]
      have h0' : seq n * (v * inner ℝ (p_eps (seq n) t)
            (gradSqField h loss Z1Tilde (θ_eps (seq n) t))) ≤
          seq n * (u_eps (seq n) t * inner ℝ (p_eps (seq n) t)
            (gradSqField h loss Z1Tilde (θ_eps (seq n) t))) := by linarith
      exact le_of_mul_le_mul_left h0' (hseq_pos n)
    have hL : Tendsto (fun n ↦
        inner ℝ (p_eps (seq n) t) (v • gradSqField h loss Z1Tilde (θ_eps (seq n) t)))
        atTop (𝓝 (inner ℝ (p0 t) (v • gradSqField h loss Z1Tilde (θ0 t)))) :=
      (hp_lim t ht).inner ((tendsto_const_nhds (x := v)).smul
        ((hB_cont.tendsto (θ0 t)).comp (hθ_lim t ht)))
    have hR : Tendsto (fun n ↦
        inner ℝ (p_eps (seq n) t)
          (u_eps (seq n) t • gradSqField h loss Z1Tilde (θ_eps (seq n) t)))
        atTop (𝓝 (inner ℝ (p0 t) (u0 t • gradSqField h loss Z1Tilde (θ0 t)))) :=
      (hp_lim t ht).inner ((hu_lim t ht).smul ((hB_cont.tendsto (θ0 t)).comp (hθ_lim t ht)))
    exact le_of_tendsto_of_tendsto' hL hR hle_n
  have h_eq26 : IsFirstOrderState h loss Z1 Z1Tilde T u0 θ0 θ1 := by
    refine ⟨hθ1_cont, fun t ht ↦ ?_⟩
    have h_diff_quot : ∀ t ∈ Icc 0 T,
        Tendsto (fun n ↦ (seq n)⁻¹ • (θ_eps (seq n) t - θ0 t)) atTop (𝓝 (θ1 t)) := fun t ht ↦ by
      have hnorm : Tendsto (fun n ↦ ‖(seq n)⁻¹ • (θ_eps (seq n) t - θ0 t) - θ1 t‖)
          atTop (𝓝 0) := by
        refine squeeze_zero (g := fun n ↦ C * seq n) (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
        · have heq : (seq n)⁻¹ • (θ_eps (seq n) t - θ0 t) - θ1 t =
              (seq n)⁻¹ • (θ_eps (seq n) t - (θ0 t + seq n • θ1 t)) := by
            simp only [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ (hseq_pos n).ne', one_smul]
            abel
          rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hseq_pos n))]
          have hle := mul_le_mul_of_nonneg_left (h_exp_θ (seq n) (hseq_mem n) t ht)
            (inv_pos.mpr (hseq_pos n)).le
          exact hle.trans_eq (by field_simp [(hseq_pos n).ne'])
        · simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hseq_tendsto
      have hsub : Tendsto (fun n ↦ (seq n)⁻¹ • (θ_eps (seq n) t - θ0 t) - θ1 t)
          atTop (𝓝 (0 : E)) := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
      simpa only [sub_add_cancel, zero_add] using hsub.add (tendsto_const_nhds (x := θ1 t))
    let L_n : ℕ → ℝ → E := fun n s ↦
      (seq n)⁻¹ • (controlledDrift h loss Z1 Z1Tilde (seq n) (θ_eps (seq n) s) (u_eps (seq n) s) -
        (-gradient (empiricalLoss h loss Z1) (θ0 s)))
    let L_lim : ℝ → E := fun s ↦
      -hessianLin (empiricalLoss h loss Z1) (θ0 s) (θ1 s) + u0 s • gradSqField h loss Z1Tilde (θ0 s)
    have h_int_eq : ∀ n : ℕ,
        (seq n)⁻¹ • (θ_eps (seq n) t - θ0 t) = ∫ s in (0 : ℝ)..t, L_n n s := fun n ↦ by
      have hi1 : IntervalIntegrable (fun s ↦ controlledDrift h loss Z1 Z1Tilde (seq n)
          (θ_eps (seq n) s) (u_eps (seq n) s)) volume 0 t := by
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (IntegrableOn.mono_set ?_ (Icc_subset_Icc_right ht.2))
        exact ((hf0_cont.comp_continuousOn (h_state (seq n) (hseq_mem n)).1).integrableOn_Icc).add
          ((integrableOn_const (C := seq n * max M_U 0 * max M_B 0)
              (hs := measure_Icc_lt_top.ne)).mono'
            (((h_adm (seq n) (hseq_mem n)).1.const_mul (seq n)).smul
              ((hB_cont.comp_continuousOn (h_state (seq n) (hseq_mem n)).1).aestronglyMeasurable
                measurableSet_Icc))
            (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
                rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (hseq_pos n)]
                exact mul_le_mul (mul_le_mul_of_nonneg_left
                  ((hU_abs _ ((h_adm (seq n) (hseq_mem n)).2 s hs)).trans (le_max_left _ _))
                  (hseq_pos n).le)
                  ((hMB _ (hθε_ball (seq n) (hseq_mem n) s hs)).trans (le_max_left _ _))
                  (norm_nonneg _) (by positivity)))
      have hi0 : IntervalIntegrable (fun s ↦ -gradient (empiricalLoss h loss Z1) (θ0 s))
          volume 0 t :=
        ((hf0_cont.comp_continuousOn hθ0_cont).intervalIntegrable_of_Icc hT.le).mono_set
          (by rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2)
      rw [(h_state (seq n) (hseq_mem n)).2 t ht, h_eq23.2 t ht, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub hi1 hi0, ← intervalIntegral.integral_smul]
    have hL_meas : ∀ n : ℕ, AEStronglyMeasurable (L_n n) (volume.restrict (Ioc 0 t)) := fun n ↦ by
      have hm : AEStronglyMeasurable (L_n n) (volume.restrict (Icc 0 T)) :=
        ((((hf0_cont.comp_continuousOn (h_state (seq n) (hseq_mem n)).1).aestronglyMeasurable
            measurableSet_Icc).add
          (((h_adm (seq n) (hseq_mem n)).1.const_mul (seq n)).smul
            ((hB_cont.comp_continuousOn (h_state (seq n) (hseq_mem n)).1).aestronglyMeasurable
              measurableSet_Icc))).sub
          ((hf0_cont.comp_continuousOn hθ0_cont).aestronglyMeasurable measurableSet_Icc)).const_smul
            (seq n)⁻¹
      exact hm.mono_measure (Measure.restrict_mono
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) le_rfl)
    let f₀ : E → E := fun ϑ ↦ -gradient (empiricalLoss h loss Z1) ϑ
    have hf₀_c2 : ContDiff ℝ 2 f₀ := (contDiff_gradient (n := 2) hJ1).neg
    have hL_f0 : ∃ L₂ ≥ 0, ∀ x ∈ Metric.closedBall (0 : E) Rθ,
        ∀ y ∈ Metric.closedBall (0 : E) Rθ, ‖fderiv ℝ f₀ x - fderiv ℝ f₀ y‖ ≤ L₂ * ‖x - y‖ := by
      have hdf_c1 : ContDiff ℝ 1 (fderiv ℝ f₀) :=
        ((contDiff_succ_iff_fderiv (n := 1)).mp hf₀_c2).2.2
      obtain ⟨L₂, hL₂⟩ := (isCompact_closedBall (0 : E) Rθ).exists_bound_of_continuousOn
        (hdf_c1.continuous_fderiv one_ne_zero).continuousOn
      refine ⟨max L₂ 0, le_max_right _ _, fun x hx y hy ↦
        (convex_closedBall (0 : E) Rθ).norm_image_sub_le_of_norm_fderiv_le (C := max L₂ 0)
          (fun z _ ↦ hdf_c1.differentiable one_ne_zero z)
          (fun z hz ↦ (hL₂ z hz).trans (le_max_left L₂ 0)) hy hx⟩
    obtain ⟨L₂, hL₂_nn, hL₂⟩ := hL_f0
    let Cθ1 : ℝ := max M_θ1 0 + C * δ_top
    have hθ_eps_sub_bd : ∀ n : ℕ, ∀ s ∈ Icc 0 T, ‖θ_eps (seq n) s - θ0 s‖ ≤ seq n * Cθ1 :=
      fun n s hs ↦ by
        have htri : ‖θ_eps (seq n) s - θ0 s‖ ≤
            ‖θ_eps (seq n) s - (θ0 s + seq n • θ1 s)‖ + ‖seq n • θ1 s‖ := by
          rw [show θ_eps (seq n) s - θ0 s =
              (θ_eps (seq n) s - (θ0 s + seq n • θ1 s)) + seq n • θ1 s by abel]
          exact norm_add_le _ _
        have h1 := h_exp_θ (seq n) (hseq_mem n) s hs
        have h2 : ‖seq n • θ1 s‖ ≤ seq n * max M_θ1 0 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hseq_pos n)]
          exact mul_le_mul_of_nonneg_left ((hM_θ1 s hs).trans (le_max_left _ _)) (hseq_pos n).le
        have h3 : C * seq n ^ 2 ≤ seq n * (C * δ_top) := by
          have hsq : C * seq n ^ 2 = seq n * (C * seq n) := by ring
          rw [hsq]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ((hseq_lt n).le.trans (le_max_left ε₀ 1)) hC)
            (hseq_pos n).le
        calc ‖θ_eps (seq n) s - θ0 s‖ ≤ C * seq n ^ 2 + seq n * max M_θ1 0 :=
              htri.trans (add_le_add h1 h2)
          _ ≤ seq n * Cθ1 := by dsimp only [Cθ1]; linarith
    let C_L_bd : ℝ := L₂ * Cθ1 ^ 2 * δ_top + max M_H 0 * Cθ1 + max M_U 0 * max M_B 0
    have hL_bd : ∀ n : ℕ, ∀ᵐ s ∂volume.restrict (Ioc 0 t), ‖L_n n s‖ ≤ C_L_bd := fun n ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      have hid : L_n n s =
          (seq n)⁻¹ • (f₀ (θ_eps (seq n) s) - f₀ (θ0 s) -
            fderiv ℝ f₀ (θ0 s) (θ_eps (seq n) s - θ0 s)) +
          fderiv ℝ f₀ (θ0 s) ((seq n)⁻¹ • (θ_eps (seq n) s - θ0 s)) +
          u_eps (seq n) s • gradSqField h loss Z1Tilde (θ_eps (seq n) s) := by
        dsimp only [L_n, f₀]
        rw [controlledDrift_apply, smul_sub, smul_add, smul_smul, ← mul_assoc,
          inv_mul_cancel₀ (hseq_pos n).ne', one_mul, ContinuousLinearMap.map_smul]
        module
      rw [hid]
      have htaylor := Dynamics.norm_sub_fderiv_le_of_lipschitzOn_fderiv
        (convex_closedBall (0 : E) Rθ) hf₀_c2 hL₂ (θ0 s) (hθ0_ball s hsT) (θ_eps (seq n) s)
        (hθε_ball (seq n) (hseq_mem n) s hsT)
      have h1 : ‖(seq n)⁻¹ • (f₀ (θ_eps (seq n) s) - f₀ (θ0 s) -
          fderiv ℝ f₀ (θ0 s) (θ_eps (seq n) s - θ0 s))‖ ≤ L₂ * Cθ1 ^ 2 * δ_top := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hseq_pos n))]
        have hmul : (seq n)⁻¹ * ‖f₀ (θ_eps (seq n) s) - f₀ (θ0 s) -
            fderiv ℝ f₀ (θ0 s) (θ_eps (seq n) s - θ0 s)‖ ≤
            (seq n)⁻¹ * (L₂ * (seq n * Cθ1) ^ 2) :=
          mul_le_mul_of_nonneg_left (htaylor.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hθ_eps_sub_bd n s hsT) 2) hL₂_nn))
            (inv_pos.mpr (hseq_pos n)).le
        have heq : (seq n)⁻¹ * (L₂ * (seq n * Cθ1) ^ 2) = L₂ * Cθ1 ^ 2 * seq n := by
          field_simp [(hseq_pos n).ne']
        exact hmul.trans (heq.trans_le (mul_le_mul_of_nonneg_left
          ((hseq_lt n).le.trans (le_max_left _ _)) (by positivity)))
      have h2 : ‖fderiv ℝ f₀ (θ0 s) ((seq n)⁻¹ • (θ_eps (seq n) s - θ0 s))‖ ≤
          max M_H 0 * Cθ1 := by
        have hdf_eq : fderiv ℝ f₀ (θ0 s) = -hessianLin (empiricalLoss h loss Z1) (θ0 s) :=
          ((contDiff_gradient (n := 1) hJ1_2).differentiable one_ne_zero (θ0 s)
            |>.hasFDerivAt.neg).fderiv
        have hop : ‖fderiv ℝ f₀ (θ0 s)‖ ≤ max M_H 0 := by
          rw [hdf_eq, norm_neg]; exact (hMH _ (hθ0_ball s hsT)).trans (le_max_left _ _)
        have hvec : ‖(seq n)⁻¹ • (θ_eps (seq n) s - θ0 s)‖ ≤ Cθ1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hseq_pos n))]
          exact (mul_le_mul_of_nonneg_left (hθ_eps_sub_bd n s hsT)
            (inv_pos.mpr (hseq_pos n)).le).trans_eq (by
              rw [← mul_assoc, inv_mul_cancel₀ (hseq_pos n).ne', one_mul])
        exact ((fderiv ℝ f₀ (θ0 s)).le_opNorm _).trans
          (mul_le_mul hop hvec (norm_nonneg _) (le_max_right _ _))
      have h3 : ‖u_eps (seq n) s • gradSqField h loss Z1Tilde (θ_eps (seq n) s)‖ ≤
          max M_U 0 * max M_B 0 := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul
          ((hU_abs _ ((h_adm (seq n) (hseq_mem n)).2 s hsT)).trans (le_max_left _ _))
          ((hMB _ (hθε_ball (seq n) (hseq_mem n) s hsT)).trans (le_max_left _ _))
          (norm_nonneg _) (le_max_right _ _)
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
    have hL_lim : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
        Tendsto (fun n ↦ L_n n s) atTop (𝓝 (L_lim s)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      have hdf_eq : fderiv ℝ f₀ (θ0 s) = -hessianLin (empiricalLoss h loss Z1) (θ0 s) :=
        ((contDiff_gradient (n := 1) hJ1_2).differentiable one_ne_zero (θ0 s)
          |>.hasFDerivAt.neg).fderiv
      have hid : ∀ n : ℕ, L_n n s =
          (seq n)⁻¹ • (f₀ (θ_eps (seq n) s) - f₀ (θ0 s) -
            fderiv ℝ f₀ (θ0 s) (θ_eps (seq n) s - θ0 s)) +
          (-hessianLin (empiricalLoss h loss Z1) (θ0 s))
            ((seq n)⁻¹ • (θ_eps (seq n) s - θ0 s)) +
          u_eps (seq n) s • gradSqField h loss Z1Tilde (θ_eps (seq n) s) := fun n ↦ by
        dsimp only [L_n, f₀]
        rw [controlledDrift_apply, smul_sub, smul_add, smul_smul, ← mul_assoc,
          inv_mul_cancel₀ (hseq_pos n).ne', one_mul, ← hdf_eq, ContinuousLinearMap.map_smul]
        dsimp only [f₀]
        module
      simp_rw [hid]
      have ht1 : Tendsto (fun n ↦ (seq n)⁻¹ • (f₀ (θ_eps (seq n) s) - f₀ (θ0 s) -
          fderiv ℝ f₀ (θ0 s) (θ_eps (seq n) s - θ0 s))) atTop (𝓝 (0 : E)) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr
          (squeeze_zero (g := fun n ↦ L₂ * Cθ1 ^ 2 * seq n) (fun _ ↦ norm_nonneg _)
            (fun n ↦ ?_) ?_)
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hseq_pos n))]
          have htaylor := Dynamics.norm_sub_fderiv_le_of_lipschitzOn_fderiv
            (convex_closedBall (0 : E) Rθ) hf₀_c2 hL₂ (θ0 s) (hθ0_ball s hsT) (θ_eps (seq n) s)
            (hθε_ball (seq n) (hseq_mem n) s hsT)
          have hmul : (seq n)⁻¹ * ‖f₀ (θ_eps (seq n) s) - f₀ (θ0 s) -
              fderiv ℝ f₀ (θ0 s) (θ_eps (seq n) s - θ0 s)‖ ≤
              (seq n)⁻¹ * (L₂ * (seq n * Cθ1) ^ 2) :=
            mul_le_mul_of_nonneg_left (htaylor.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (hθ_eps_sub_bd n s hsT) 2) hL₂_nn))
              (inv_pos.mpr (hseq_pos n)).le
          exact hmul.trans_eq (by field_simp [(hseq_pos n).ne'])
        · simpa only [mul_zero] using (tendsto_const_nhds (x := L₂ * Cθ1 ^ 2)).mul hseq_tendsto
      have ht2_raw : Tendsto (fun n ↦ (-hessianLin (empiricalLoss h loss Z1) (θ0 s))
          ((seq n)⁻¹ • (θ_eps (seq n) s - θ0 s))) atTop
          (𝓝 ((-hessianLin (empiricalLoss h loss Z1) (θ0 s)) (θ1 s))) :=
        ((-hessianLin (empiricalLoss h loss Z1) (θ0 s)).continuous.tendsto (θ1 s)).comp
          (h_diff_quot s hsT)
      have ht2 : Tendsto (fun n ↦ (-hessianLin (empiricalLoss h loss Z1) (θ0 s))
          ((seq n)⁻¹ • (θ_eps (seq n) s - θ0 s))) atTop
          (𝓝 (-hessianLin (empiricalLoss h loss Z1) (θ0 s) (θ1 s))) := by
        simpa only [neg_apply] using ht2_raw
      have hB_lim : Tendsto (fun n ↦ gradSqField h loss Z1Tilde (θ_eps (seq n) s)) atTop
          (𝓝 (gradSqField h loss Z1Tilde (θ0 s))) :=
        (hB_cont.tendsto (θ0 s)).comp (hθ_lim s hsT)
      have ht3 : Tendsto (fun n ↦ u_eps (seq n) s • gradSqField h loss Z1Tilde (θ_eps (seq n) s))
          atTop (𝓝 (u0 s • gradSqField h loss Z1Tilde (θ0 s))) :=
        (hu_lim s hsT).smul hB_lim
      simpa only [L_lim, zero_add] using (ht1.add ht2).add ht3
    have hint_lim : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..t, L_n n s) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, L_lim s)) := by
      simp_rw [intervalIntegral.integral_of_le ht.1]
      exact tendsto_integral_of_dominated_convergence (fun _ ↦ C_L_bd) hL_meas
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hL_bd hL_lim
    have hint_lim' : Tendsto (fun n ↦ (seq n)⁻¹ • (θ_eps (seq n) t - θ0 t)) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, L_lim s)) :=
      hint_lim.congr (fun n ↦ (h_int_eq n).symm)
    exact tendsto_nhds_unique (h_diff_quot t ht) hint_lim'
  have hT_mem : T ∈ Icc 0 T := right_mem_Icc.mpr hT.le
  have hpT_eq : p0 T = -gradient Φ (θ0 T) := isZerothCostate_terminal hT.le h_eq24
  have hLΦ : ∃ LΦ ≥ 0, ∀ x ∈ Metric.closedBall (0 : E) Rθ,
      ∀ y ∈ Metric.closedBall (0 : E) Rθ, ‖gradient Φ x - gradient Φ y‖ ≤ LΦ * ‖x - y‖ := by
    have hdf_c1 : ContDiff ℝ 1 (gradient Φ) := contDiff_gradient (n := 1) hΦ
    obtain ⟨LΦ, hLΦ⟩ := (isCompact_closedBall (0 : E) Rθ).exists_bound_of_continuousOn
      (hdf_c1.continuous_fderiv one_ne_zero).continuousOn
    refine ⟨max LΦ 0, le_max_right _ _, fun x hx y hy ↦
      (convex_closedBall (0 : E) Rθ).norm_image_sub_le_of_norm_fderiv_le (C := max LΦ 0)
        (fun z _ ↦ hdf_c1.differentiable one_ne_zero z)
        (fun z hz ↦ (hLΦ z hz).trans (le_max_left LΦ 0)) hy hx⟩
  obtain ⟨LΦ, hLΦ_nn, hLΦ⟩ := hLΦ
  let C_1 : ℝ := max M_θ1 0 + C * δ_top
  let K : ℝ := LΦ * C_1 ^ 2 + ‖gradient Φ (θ0 T)‖ * C
  refine ⟨h_eq23, h_eq24, h_eq25, h_eq26, ⟨K, by positivity, fun ε hε ↦ ?_⟩,
    fun ε hε ↦ h_exp_θ ε hε T hT_mem⟩
  have h_diff_T : ‖θ_eps ε T - θ0 T‖ ≤ C_1 * ε := by
    have htri : ‖θ_eps ε T - θ0 T‖ ≤ ‖θ_eps ε T - (θ0 T + ε • θ1 T)‖ + ‖ε • θ1 T‖ := by
      rw [show θ_eps ε T - θ0 T = (θ_eps ε T - (θ0 T + ε • θ1 T)) + ε • θ1 T by abel]
      exact norm_add_le _ _
    have h2 : ‖ε • θ1 T‖ ≤ ε * max M_θ1 0 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε.1]
      exact mul_le_mul_of_nonneg_left ((hM_θ1 T hT_mem).trans (le_max_left _ _)) hε.1.le
    have h3 : C * ε ^ 2 ≤ ε * (C * δ_top) := by
      have hsq : C * ε ^ 2 = ε * (C * ε) := by ring
      rw [hsq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hε.2.le.trans (le_max_left ε₀ 1)) hC) hε.1.le
    calc ‖θ_eps ε T - θ0 T‖ ≤ C * ε ^ 2 + ε * max M_θ1 0 :=
          htri.trans (add_le_add (h_exp_θ ε hε T hT_mem) h2)
      _ ≤ C_1 * ε := by dsimp only [C_1]; linarith
  have htay : |Φ (θ_eps ε T) - Φ (θ0 T) - inner ℝ (gradient Φ (θ0 T)) (θ_eps ε T - θ0 T)| ≤
      LΦ * C_1 ^ 2 * ε ^ 2 := by
    have hb := Dynamics.abs_sub_inner_gradient_le_of_lipschitzOn_gradient
      (convex_closedBall (0 : E) Rθ) hΦ hLΦ (θ0 T) (hθ0_ball T hT_mem) (θ_eps ε T)
      (hθε_ball ε hε T hT_mem)
    exact hb.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h_diff_T 2)
      hLΦ_nn).trans_eq (by ring))
  have hlin : |inner ℝ (gradient Φ (θ0 T)) (θ_eps ε T - θ0 T - ε • θ1 T)| ≤
      ‖gradient Φ (θ0 T)‖ * C * ε ^ 2 := by
    have hcs := abs_real_inner_le_norm (gradient Φ (θ0 T)) (θ_eps ε T - (θ0 T + ε • θ1 T))
    rw [sub_sub]
    exact (hcs.trans (mul_le_mul_of_nonneg_left (h_exp_θ ε hε T hT_mem) (norm_nonneg _))).trans_eq
      (by ring)
  have hbound : |costFunctional Φ T (θ_eps ε) -
      (Φ (θ0 T) + ε * inner ℝ (gradient Φ (θ0 T)) (θ1 T))| ≤ K * ε ^ 2 := by
    rw [costFunctional_apply]
    have hid : Φ (θ_eps ε T) - (Φ (θ0 T) + ε * inner ℝ (gradient Φ (θ0 T)) (θ1 T)) =
        (Φ (θ_eps ε T) - Φ (θ0 T) - inner ℝ (gradient Φ (θ0 T)) (θ_eps ε T - θ0 T)) +
          inner ℝ (gradient Φ (θ0 T)) (θ_eps ε T - θ0 T - ε • θ1 T) := by
      simp only [inner_sub_right, inner_smul_right]; ring
    rw [hid]
    exact (abs_add_le _ _).trans (by dsimp only [K]; linarith)
  refine ⟨hbound, ?_⟩
  simpa only [hpT_eq, inner_neg_left, mul_neg, sub_neg_eq_add] using hbound

/-- **Proposition 2 (asymptotic-expansion version):** Under the hypotheses of
`proposition1_of_asymptotic_expansion`, if a controlled trajectory family `θ_u0_eps` under `u0`
admits the matching first-order cost expansion (`Eq2.2`) around `θ0` and the unique first-order
state `θ1` (`IsFirstOrderState` for `u0`), then $J^\epsilon[u^\epsilon] - J^\epsilon[u^0] =
\mathcal{O}(\epsilon^2)$ as $\epsilon \to 0^+$. -/
theorem proposition2_of_asymptotic_expansion
    {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1 Z1Tilde : Fin m₁ → X × Y) (Φ : EuclideanSpace ℝ (Fin p) → ℝ)
    (U : Set ℝ) (T ε₀ : ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    (hT : 0 < T) (hε₀ : 0 < ε₀) (hU : IsCompact U)
    (hJ1 : ContDiff ℝ 3 (empiricalLoss h loss Z1))
    (hJ1t : ContDiff ℝ 2 (empiricalLoss h loss Z1Tilde))
    (hΦ : ContDiff ℝ 2 Φ)
    (u_eps : ℝ → ℝ → ℝ) (θ_eps p_eps : ℝ → ℝ → EuclideanSpace ℝ (Fin p))
    (h_adm : ∀ ε ∈ Ioo 0 ε₀, IsAdmissibleControl U T (u_eps ε))
    (h_state : ∀ ε ∈ Ioo 0 ε₀,
      IsControlledState h loss Z1 Z1Tilde ε θ₀ T (u_eps ε) (θ_eps ε))
    (h_costate_cont : ∀ ε ∈ Ioo 0 ε₀, ContinuousOn (p_eps ε) (Icc 0 T))
    (h_costate_T : ∀ ε ∈ Ioo 0 ε₀, p_eps ε T = -gradient Φ (θ_eps ε T))
    (h_costate_int : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 T,
      p_eps ε t = p_eps ε T - ∫ s in t..T,
        (hessianLin (empiricalLoss h loss Z1) (θ_eps ε s) (p_eps ε s) -
          (ε * u_eps ε s) •
            (fderiv ℝ (gradSqField h loss Z1Tilde) (θ_eps ε s)).adjoint (p_eps ε s)))
    (h_max : ∀ ε ∈ Ioo 0 ε₀, ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ v ∈ U,
      hamiltonian h loss Z1 Z1Tilde ε (θ_eps ε t) (p_eps ε t) v ≤
        hamiltonian h loss Z1 Z1Tilde ε (θ_eps ε t) (p_eps ε t) (u_eps ε t))
    (θ0 θ1 p0 p1 : ℝ → EuclideanSpace ℝ (Fin p)) (u0 u1 : ℝ → ℝ)
    (hθ0_cont : ContinuousOn θ0 (Icc 0 T)) (hθ1_cont : ContinuousOn θ1 (Icc 0 T))
    (hp0_cont : ContinuousOn p0 (Icc 0 T)) (hp1_cont : ContinuousOn p1 (Icc 0 T))
    {C : ℝ} (hC : 0 ≤ C)
    (h_exp_θ : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 T, ‖θ_eps ε t - (θ0 t + ε • θ1 t)‖ ≤ C * ε ^ 2)
    (h_exp_p : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 T, ‖p_eps ε t - (p0 t + ε • p1 t)‖ ≤ C * ε ^ 2)
    (h_exp_u : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 T, |u_eps ε t - (u0 t + ε * u1 t)| ≤ C * ε ^ 2)
    (θ_u0_eps : ℝ → ℝ → EuclideanSpace ℝ (Fin p)) {C' : ℝ}
    (h_exp_u0 : ∀ ε ∈ Ioo 0 ε₀, ‖θ_u0_eps ε T - (θ0 T + ε • θ1 T)‖ ≤ C' * ε ^ 2) :
    (fun ε : ℝ ↦ costFunctional Φ T (θ_eps ε) - costFunctional Φ T (θ_u0_eps ε))
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  obtain ⟨_, _, _, _, ⟨K, _, hK⟩, _⟩ := proposition1_of_asymptotic_expansion h loss Z1 Z1Tilde Φ U
    T ε₀ θ₀ hT hε₀ hU hJ1 hJ1t hΦ u_eps θ_eps p_eps h_adm h_state h_costate_cont h_costate_T
    h_costate_int h_max θ0 θ1 p0 p1 u0 u1 hθ0_cont hθ1_cont hp0_cont hp1_cont hC h_exp_θ h_exp_p
    h_exp_u
  let RΦ : ℝ := ‖θ0 T‖ + ε₀ * ‖θ1 T‖ + max C' 0 * ε₀ ^ 2 + 1
  obtain ⟨LΦ, hLΦ⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin p)) RΦ).exists_bound_of_continuousOn
      ((contDiff_gradient (n := 1) hΦ).continuous_fderiv one_ne_zero).continuousOn
  have hgrad_lip : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) RΦ,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) RΦ,
      ‖gradient Φ x - gradient Φ y‖ ≤ max LΦ 0 * ‖x - y‖ := fun x hx y hy ↦
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin p)) RΦ).norm_image_sub_le_of_norm_fderiv_le
      (C := max LΦ 0) (fun z _ ↦ (contDiff_gradient (n := 1) hΦ).differentiable one_ne_zero z)
      (fun z hz ↦ (hLΦ z hz).trans (le_max_left LΦ 0)) hy hx
  let C₁' : ℝ := ‖θ1 T‖ + max C' 0 * ε₀
  let K' : ℝ := max LΦ 0 * C₁' ^ 2 + ‖gradient Φ (θ0 T)‖ * max C' 0
  refine Asymptotics.isBigO_iff.mpr ⟨K + K', ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
  have hmem0 : θ0 T ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) RΦ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [show 0 ≤ ε₀ * ‖θ1 T‖ + max C' 0 * ε₀ ^ 2 + 1 by positivity]
  have hmem1 : θ_u0_eps ε T ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) RΦ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri : ‖θ_u0_eps ε T‖ ≤ ‖θ_u0_eps ε T - (θ0 T + ε • θ1 T)‖ + ‖θ0 T + ε • θ1 T‖ := by
      simpa only [sub_add_cancel] using
        norm_add_le (θ_u0_eps ε T - (θ0 T + ε • θ1 T)) (θ0 T + ε • θ1 T)
    have h2 : ‖θ0 T + ε • θ1 T‖ ≤ ‖θ0 T‖ + ε * ‖θ1 T‖ :=
      (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε.1])
    have h1 : ‖θ_u0_eps ε T - (θ0 T + ε • θ1 T)‖ ≤ max C' 0 * ε ^ 2 :=
      (h_exp_u0 ε hε).trans (mul_le_mul_of_nonneg_right (le_max_left C' 0) (sq_nonneg ε))
    nlinarith [hε.1, hε.2, pow_le_pow_left₀ hε.1.le hε.2.le 2, le_max_right C' 0,
      norm_nonneg (θ1 T)]
  have hdiff_u0 : ‖θ_u0_eps ε T - θ0 T‖ ≤ C₁' * ε := by
    have htri : ‖θ_u0_eps ε T - θ0 T‖ ≤ ‖θ_u0_eps ε T - (θ0 T + ε • θ1 T)‖ + ‖ε • θ1 T‖ := by
      rw [show θ_u0_eps ε T - θ0 T = (θ_u0_eps ε T - (θ0 T + ε • θ1 T)) + ε • θ1 T by abel]
      exact norm_add_le _ _
    have h1 : ‖θ_u0_eps ε T - (θ0 T + ε • θ1 T)‖ ≤ max C' 0 * ε ^ 2 :=
      (h_exp_u0 ε hε).trans (mul_le_mul_of_nonneg_right (le_max_left C' 0) (sq_nonneg ε))
    have h2 : ‖ε • θ1 T‖ = ε * ‖θ1 T‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε.1]
    have h3 : max C' 0 * ε ^ 2 ≤ max C' 0 * ε₀ * ε := by
      calc max C' 0 * ε ^ 2 = max C' 0 * (ε * ε) := by ring
        _ ≤ max C' 0 * (ε₀ * ε) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hε.2.le hε.1.le) (le_max_right C' 0)
        _ = max C' 0 * ε₀ * ε := by ring
    calc ‖θ_u0_eps ε T - θ0 T‖ ≤ max C' 0 * ε ^ 2 + ε * ‖θ1 T‖ := htri.trans (add_le_add h1 h2.le)
      _ ≤ C₁' * ε := by dsimp only [C₁']; linarith
  have htay : |Φ (θ_u0_eps ε T) - Φ (θ0 T) -
      inner ℝ (gradient Φ (θ0 T)) (θ_u0_eps ε T - θ0 T)| ≤ max LΦ 0 * C₁' ^ 2 * ε ^ 2 :=
    (Dynamics.abs_sub_inner_gradient_le_of_lipschitzOn_gradient
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin p)) RΦ) hΦ hgrad_lip (θ0 T) hmem0
      (θ_u0_eps ε T) hmem1).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdiff_u0 2)
        (le_max_right LΦ 0)).trans_eq (by ring))
  have hlin : |inner ℝ (gradient Φ (θ0 T)) (θ_u0_eps ε T - θ0 T - ε • θ1 T)| ≤
      ‖gradient Φ (θ0 T)‖ * max C' 0 * ε ^ 2 := by
    have hcs := abs_real_inner_le_norm (gradient Φ (θ0 T)) (θ_u0_eps ε T - (θ0 T + ε • θ1 T))
    rw [sub_sub]
    calc |inner ℝ (gradient Φ (θ0 T)) (θ_u0_eps ε T - (θ0 T + ε • θ1 T))|
        ≤ ‖gradient Φ (θ0 T)‖ * ‖θ_u0_eps ε T - (θ0 T + ε • θ1 T)‖ := hcs
      _ ≤ ‖gradient Φ (θ0 T)‖ * (max C' 0 * ε ^ 2) :=
        mul_le_mul_of_nonneg_left
          ((h_exp_u0 ε hε).trans (mul_le_mul_of_nonneg_right (le_max_left C' 0) (sq_nonneg ε)))
          (norm_nonneg _)
      _ = ‖gradient Φ (θ0 T)‖ * max C' 0 * ε ^ 2 := by ring
  have hu0_bound : |costFunctional Φ T (θ_u0_eps ε) -
      (Φ (θ0 T) + ε * inner ℝ (gradient Φ (θ0 T)) (θ1 T))| ≤ K' * ε ^ 2 := by
    rw [costFunctional_apply]
    have hid : Φ (θ_u0_eps ε T) - (Φ (θ0 T) + ε * inner ℝ (gradient Φ (θ0 T)) (θ1 T)) =
        (Φ (θ_u0_eps ε T) - Φ (θ0 T) - inner ℝ (gradient Φ (θ0 T)) (θ_u0_eps ε T - θ0 T)) +
          inner ℝ (gradient Φ (θ0 T)) (θ_u0_eps ε T - θ0 T - ε • θ1 T) := by
      simp only [inner_sub_right, inner_smul_right]; ring
    rw [hid]
    exact (abs_add_le _ _).trans (by dsimp only [K']; linarith)
  have h1 := (hK ε hε).1
  have hid2 : costFunctional Φ T (θ_eps ε) - costFunctional Φ T (θ_u0_eps ε) =
      (costFunctional Φ T (θ_eps ε) - (Φ (θ0 T) + ε * inner ℝ (gradient Φ (θ0 T)) (θ1 T))) -
        (costFunctional Φ T (θ_u0_eps ε) -
          (Φ (θ0 T) + ε * inner ℝ (gradient Φ (θ0 T)) (θ1 T))) := by
    ring
  rw [hid2]
  exact (abs_sub _ _).trans (by linarith)

end AsymptoticSeriesDerivations

end Papers.arxiv_2412_08772
