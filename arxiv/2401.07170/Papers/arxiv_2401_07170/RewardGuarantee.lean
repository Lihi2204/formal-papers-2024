module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Neely, "Adaptive Optimization
   for Stochastic Renewal Systems", arXiv:2401.07170 (v1), https://arxiv.org/abs/2401.07170.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07170.ExpectedDrift
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Topology.Sequences

/-!
# Finite-Window Reward Guarantees and $\alpha$-Tuning (`arXiv:2401.07170v1`)

This module formalizes Section IV-B (Theorem 1) and Section IV-C of Michael J. Neely, *"Adaptive
Optimization for Stochastic Renewal
Systems"* (`arXiv:2401.07170v1`, compiled from `adaptive-renewals-v11.tex`), establishing
finite-window expected reward-per-unit-time lower bounds over any $m$ consecutive tasks, $q = 0$ /
$n = 0$ specializations, $\alpha$-tuning identities, and explicit $O(\varepsilon)$
convergence-time bounds, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_07170.alg_window_reward_ratio_ge_of_isDetFeasible`,
  `Papers.arxiv_2401_07170.alg_window_reward_ratio_ge`: finite-window expected reward-rate lower
  bound over any $m$ consecutive tasks starting at $k_0 \ge 1$.
* `Papers.arxiv_2401_07170.alg_window_reward_ratio_zero_q`,
  `Papers.arxiv_2401_07170.constC2_nonneg`, `Papers.arxiv_2401_07170.constC1_nonneg`,
  `Papers.arxiv_2401_07170.constC1_pos`,
  `Papers.arxiv_2401_07170.constC1_add_alpha_constC2_eq`,
  `Papers.arxiv_2401_07170.one_div_mul_c1_add_alpha_c2_sq`,
  `Papers.arxiv_2401_07170.c1_div_sqrt_add_c2_mul_sqrt_ge`,
  `Papers.arxiv_2401_07170.c1_div_sqrt_add_c2_mul_sqrt_eq_iff`,
  `Papers.arxiv_2401_07170.c1_div_sqrt_add_c2_mul_sqrt_eq`: $q = 0$ reward bound and
  $\alpha$-tuning minimization identities.
* `Papers.arxiv_2401_07170.constBeta2Upper`, `Papers.arxiv_2401_07170.constRewEps`,
  `Papers.arxiv_2401_07170.constBeta2_one_div_le`,
  `Papers.arxiv_2401_07170.alg_window_reward_ratio_eps`,
  `Papers.arxiv_2401_07170.alg_window_reward_ratio_eps_alpha_one`,
  `Papers.arxiv_2401_07170.alg_window_reward_ratio_eps_alpha_tuned`: explicit $O(\varepsilon)$
  convergence-time reward guarantees for $v = 1 / \varepsilon$ and $m \ge 1 / \varepsilon^2$.

## Source correspondence

* Section IV-B Theorem 1 (`\label{thm:reward}`, `\eqref{eq:reward}`–`\eqref{eq:foofinal}`), lines
  702–776 of `adaptive-renewals-v11.tex`.
* Section IV-C (`\label{section:n=0}`, `\eqref{eq:refined-bound}`, `\eqref{eq:c1}`–`\eqref{eq:c2}`),
  lines 779–817.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2401_07170

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace Topology

noncomputable section

section FiniteWindowReward

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
  {tMin tMax rMax c : ℝ} {yMin yMax : Fin n → ℝ} {A : ℕ → Ω → TaskMatrix n} {U : Ω → ℝ}

private theorem integral_alg_drift_plus_penalty_step_le
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {wStar : EuclideanSpace ℝ (Fin (n + 2))} (hFeas : IsDetFeasible (expectationSet P A) wStar)
    {v α : ℝ} {q : EuclideanSpace ℝ (Fin n)}
    (hv : 0 < v) (hα : 0 < α) (hq : ∀ i : Fin n, 0 ≤ q i) {k : ℕ} (hk : 2 ≤ k) :
    (∫ ω, (lyapunovDrift (algQ tMin tMax v α q (fun j ↦ A j ω))
        (algJ tMin tMax v α q (fun j ↦ A j ω)) k -
      v * vecRew (algDecision tMin tMax v α q (fun j ↦ A j ω) k)) ∂P) ≤
      constD1 tMin tMax rMax c v α q yMin * tMin -
      v * (vecRew wStar / vecDur wStar) *
        (∫ ω, vecDur (algDecision tMin tMax v α q (fun j ↦ A j ω) (k - 1)) ∂P) +
      v * (vecRew wStar / vecDur wStar) *
        (∫ ω, (algJ tMin tMax v α q (fun j ↦ A j ω) k -
          algJ tMin tMax v α q (fun j ↦ A j ω) (k - 1)) ∂P) +
      (α * v ^ 2 / 2) *
        (∫ ω, ((1 / vecDur wStar - algGamma tMin tMax v α q (fun j ↦ A j ω) (k - 1)) ^ 2 -
          (1 / vecDur wStar - algGamma tMin tMax v α q (fun j ↦ A j ω) k) ^ 2) ∂P) := by
  have hc := (isIIDRenewalSeq_iff.mp hIID).1
  have hA := (isIIDRenewalSeq_iff.mp hIID).2.1
  rcases isBoundConstants_iff.mp hc with ⟨htMin, _, _, _, _, _⟩
  rcases isDetFeasible_iff.mp hFeas with ⟨hw_cl, _⟩
  set θStar := vecRew wStar / vecDur wStar
  have hθ_nn : 0 ≤ θStar :=
    div_nonneg (vecRew_mem_Icc_of_mem_closure_expectationSet hIID hw_cl).1
      (lt_of_lt_of_le htMin (vecDur_mem_Icc_of_mem_closure_expectationSet hIID hw_cl).1).le
  have hk1 : 1 ≤ k := by omega
  have hk_prev : 1 ≤ k - 1 := by omega
  have hm_le : historyMeasurableSpace A k ≤ mΩ := historyMeasurableSpace_le hA k
  have hdpp := condExp_alg_drift_plus_penalty_le_of_isDetFeasible hIID hFeas hv hα hq hk1
  have hquad_int := integrable_algGamma_quad_diff hIID v α q (1 / vecDur wStar) k
  have hdur_int := integrable_algVecDur hIID v α q hk_prev
  have hJdiff_int := (integrable_algJ hIID hv hα hq k).sub (integrable_algJ hIID hv hα hq (k - 1))
  let fC : Ω → ℝ := fun _ ↦ constD1 tMin tMax rMax c v α q yMin * tMin
  let fT : Ω → ℝ := fun ω ↦
    v * θStar * vecDur (algDecision tMin tMax v α q (fun j ↦ A j ω) (k - 1))
  let fJ : Ω → ℝ := fun ω ↦
    v * θStar * (algJ tMin tMax v α q (fun j ↦ A j ω) k -
      algJ tMin tMax v α q (fun j ↦ A j ω) (k - 1))
  let fG : Ω → ℝ := fun ω ↦
    (α * v ^ 2 / 2) *
      P[fun ω' ↦
        (1 / vecDur wStar - algGamma tMin tMax v α q (fun j ↦ A j ω') (k - 1)) ^ 2 -
        (1 / vecDur wStar - algGamma tMin tMax v α q (fun j ↦ A j ω') k) ^ 2 |
        historyMeasurableSpace A k] ω
  let stepRhs : Ω → ℝ := ((fC - fT) + fJ) + fG
  have hC_int : Integrable fC P := integrable_const _
  have hT_int : Integrable fT P := hdur_int.const_mul (v * θStar)
  have hJ_int : Integrable fJ P := hJdiff_int.const_mul (v * θStar)
  have hG_int : Integrable fG P := integrable_condExp.const_mul (α * v ^ 2 / 2)
  have hstep_int : Integrable stepRhs P := ((hC_int.sub hT_int).add hJ_int).add hG_int
  have hae_le : P[fun ω ↦
      lyapunovDrift (algQ tMin tMax v α q (fun j ↦ A j ω))
        (algJ tMin tMax v α q (fun j ↦ A j ω)) k -
      v * vecRew (algDecision tMin tMax v α q (fun j ↦ A j ω) k) |
        historyMeasurableSpace A k] ≤ᵐ[P] stepRhs := by
    refine hdpp.mono fun ω hω ↦ ?_
    have htail := dpp_tail_le_constD1_mul_tMin hc hv hα hq
      (algJ_mem_Icc (hIID.isBoundedTaskSeq ω) hv hα hq k)
    have hJinc := sub_le_algJ_succ_sub tMin tMax v α q (fun j ↦ A j ω) hk_prev
    rw [show k - 1 + 1 = k by omega] at hJinc
    have hmul := mul_le_mul_of_nonneg_left hJinc (mul_nonneg hv.le hθ_nn)
    have hinv_eq : (-v * θStar) / algGamma tMin tMax v α q (fun j ↦ A j ω) (k - 1) =
        -v * θStar * vecDur (algDecision tMin tMax v α q (fun j ↦ A j ω) (k - 1)) +
          v * θStar * (vecDur (algDecision tMin tMax v α q (fun j ↦ A j ω) (k - 1)) -
            1 / algGamma tMin tMax v α q (fun j ↦ A j ω) (k - 1)) := by ring
    change _ ≤ fC ω - fT ω + fJ ω + fG ω
    dsimp only [fC, fT, fJ, fG]
    linarith
  have hint_le := integral_mono_ae integrable_condExp hstep_int hae_le
  rw [integral_condExp hm_le] at hint_le
  have hf1 : ∫ ω, ((fC - fT) + fJ + fG) ω ∂P =
      (∫ ω, ((fC - fT) + fJ) ω ∂P) + ∫ ω, fG ω ∂P :=
    integral_add ((hC_int.sub hT_int).add hJ_int) hG_int
  have hf2 : ∫ ω, ((fC - fT) + fJ) ω ∂P =
      (∫ ω, (fC - fT) ω ∂P) + ∫ ω, fJ ω ∂P :=
    integral_add (hC_int.sub hT_int) hJ_int
  have hf3 : ∫ ω, (fC - fT) ω ∂P = (∫ ω, fC ω ∂P) - ∫ ω, fT ω ∂P :=
    integral_sub hC_int hT_int
  have hf_all : ∫ ω, ((fC - fT) + fJ + fG) ω ∂P =
      (∫ ω, fC ω ∂P) - (∫ ω, fT ω ∂P) + (∫ ω, fJ ω ∂P) + (∫ ω, fG ω ∂P) := by
    rw [hf1, hf2, hf3]
  refine hint_le.trans_eq (hf_all.trans ?_)
  dsimp only [fC, fT, fJ, fG]
  rw [integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_condExp hm_le]

/-- Expected finite-window reward-per-unit-time lower bound over any $m \ge 1$ consecutive tasks
starting at task $k_0 \ge 1$, compared against any feasible point
$w^* = (t^*, r^*, y^*) \in \overline{\Gamma}$. -/
theorem alg_window_reward_ratio_ge_of_isDetFeasible
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {wStar : EuclideanSpace ℝ (Fin (n + 2))} (hFeas : IsDetFeasible (expectationSet P A) wStar)
    {v α : ℝ} {q : EuclideanSpace ℝ (Fin n)}
    (hv : 0 < v) (hα : 0 < α) (hq : ∀ i : Fin n, 0 ≤ q i)
    {k₀ m : ℕ} (hk₀ : 1 ≤ k₀) (hm : 1 ≤ m) :
    vecRew wStar / vecDur wStar -
        constD1 tMin tMax rMax c v α q yMin / v -
        v * constD2 tMin tMax rMax v α q yMin (vecRew wStar / vecDur wStar) / m -
        (rMax / tMin) / m ≤
      (∫ ω, windowAvg (fun k ↦ vecRew (algDecision tMin tMax v α q (fun j ↦ A j ω) k))
        k₀ m ∂P) /
      (∫ ω, windowAvg (fun k ↦ vecDur (algDecision tMin tMax v α q (fun j ↦ A j ω) k))
        k₀ m ∂P) := by
  have hc := (isIIDRenewalSeq_iff.mp hIID).1
  rcases isBoundConstants_iff.mp hc with ⟨htMin, ht, hrMax, hc0, _, _⟩
  rcases isDetFeasible_iff.mp hFeas with ⟨hw_cl, _⟩
  set θStar := vecRew wStar / vecDur wStar
  set β := constBeta1 tMin rMax q yMin + constBeta2 tMin tMax v α
  have hβ_nn : 0 ≤ β := add_nonneg (constBeta1_nonneg hc hq) (constBeta2_nonneg hc hv hα)
  have hθ_nn : 0 ≤ θStar :=
    div_nonneg (vecRew_mem_Icc_of_mem_closure_expectationSet hIID hw_cl).1
      (lt_of_lt_of_le htMin (vecDur_mem_Icc_of_mem_closure_expectationSet hIID hw_cl).1).le
  have hγStar_mem := inv_mem_gamma_Icc htMin
    (vecDur_mem_Icc_of_mem_closure_expectationSet hIID hw_cl)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let Rfn : ℕ → Ω → ℝ := fun k ω ↦ vecRew (algDecision tMin tMax v α q (fun j ↦ A j ω) k)
  let Tfn : ℕ → Ω → ℝ := fun k ω ↦ vecDur (algDecision tMin tMax v α q (fun j ↦ A j ω) k)
  let Lfn : ℕ → Ω → ℝ := fun k ω ↦
    lyapunovL (algQ tMin tMax v α q (fun j ↦ A j ω)) (algJ tMin tMax v α q (fun j ↦ A j ω)) k
  let Jfn : ℕ → Ω → ℝ := fun k ω ↦ algJ tMin tMax v α q (fun j ↦ A j ω) k
  let Gfn : ℕ → Ω → ℝ := fun k ω ↦
    (1 / vecDur wStar - algGamma tMin tMax v α q (fun j ↦ A j ω) k) ^ 2
  have hsum_step :
      (∑ k ∈ Finset.Ico (k₀ + 1) (k₀ + 1 + m),
        ∫ ω, (lyapunovDrift (algQ tMin tMax v α q (fun j ↦ A j ω))
          (algJ tMin tMax v α q (fun j ↦ A j ω)) k - v * Rfn k ω) ∂P) ≤
      ∑ k ∈ Finset.Ico (k₀ + 1) (k₀ + 1 + m),
        (constD1 tMin tMax rMax c v α q yMin * tMin -
          v * θStar * (∫ ω, Tfn (k - 1) ω ∂P) +
          v * θStar * (∫ ω, (Jfn k ω - Jfn (k - 1) ω) ∂P) +
          (α * v ^ 2 / 2) * (∫ ω, (Gfn (k - 1) ω - Gfn k ω) ∂P)) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_ge : k₀ + 1 ≤ k := (Finset.mem_Ico.mp hk).1
    exact integral_alg_drift_plus_penalty_step_le hIID hFeas hv hα hq (by omega)
  have hlhs_eq :
      (∑ k ∈ Finset.Ico (k₀ + 1) (k₀ + 1 + m),
        ∫ ω, (lyapunovDrift (algQ tMin tMax v α q (fun j ↦ A j ω))
          (algJ tMin tMax v α q (fun j ↦ A j ω)) k - v * Rfn k ω) ∂P) =
      (∫ ω, (Lfn (k₀ + m + 1) ω - Lfn (k₀ + 1) ω) ∂P) -
      v * ((m : ℝ) * ∫ ω, windowAvg (fun k ↦ Rfn k ω) k₀ m ∂P) -
      v * (∫ ω, (Rfn (k₀ + m) ω - Rfn k₀ ω) ∂P) := by
    have h1 : ∀ k ∈ Finset.Ico (k₀ + 1) (k₀ + 1 + m),
        (∫ ω, (lyapunovDrift (algQ tMin tMax v α q (fun j ↦ A j ω))
          (algJ tMin tMax v α q (fun j ↦ A j ω)) k - v * Rfn k ω) ∂P) =
        (∫ ω, Lfn (k + 1) ω ∂P - ∫ ω, Lfn k ω ∂P) - v * ∫ ω, Rfn k ω ∂P := fun k hk ↦ by
      have hk1 : 1 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
      rw [integral_sub (integrable_algLyapunovDrift hIID hv hα hq hk1)
          ((integrable_algVecRew hIID v α q hk1).const_mul v), integral_const_mul,
        show (fun ω ↦ lyapunovDrift (algQ tMin tMax v α q (fun j ↦ A j ω))
          (algJ tMin tMax v α q (fun j ↦ A j ω)) k) = fun ω ↦ Lfn (k + 1) ω - Lfn k ω from
          funext fun _ ↦ lyapunovDrift_def _ _ k,
        integral_sub (integrable_algLyapunovL hIID hv hα hq (by omega))
          (integrable_algLyapunovL hIID hv hα hq hk1)]
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib,
      sum_Ico_succ_sub_rg (fun k ↦ ∫ ω, Lfn k ω ∂P) (k₀ + 1) m]
    have hL_diff : (∫ ω, Lfn (k₀ + 1 + m) ω ∂P - ∫ ω, Lfn (k₀ + 1) ω ∂P) =
        ∫ ω, (Lfn (k₀ + m + 1) ω - Lfn (k₀ + 1) ω) ∂P := by
      rw [show k₀ + 1 + m = k₀ + m + 1 by omega,
        integral_sub (integrable_algLyapunovL hIID hv hα hq (by omega))
          (integrable_algLyapunovL hIID hv hα hq (by omega))]
    have hR_shift : (∑ k ∈ Finset.Ico (k₀ + 1) (k₀ + 1 + m), ∫ ω, Rfn k ω ∂P) =
        (∑ k ∈ Finset.Ico k₀ (k₀ + m), ∫ ω, Rfn k ω ∂P) +
        (∫ ω, Rfn (k₀ + m) ω ∂P - ∫ ω, Rfn k₀ ω ∂P) := by
      have htop := Finset.sum_Ico_succ_top (by omega : k₀ ≤ k₀ + m) (fun k ↦ ∫ ω, Rfn k ω ∂P)
      have hbot := Finset.sum_eq_sum_Ico_succ_bot (by omega : k₀ < k₀ + m + 1)
        (fun k ↦ ∫ ω, Rfn k ω ∂P)
      rw [show k₀ + 1 + m = k₀ + m + 1 by omega]; linarith
    have hR_win : (m : ℝ) * (∫ ω, windowAvg (fun k ↦ Rfn k ω) k₀ m ∂P) =
        ∑ k ∈ Finset.Ico k₀ (k₀ + m), ∫ ω, Rfn k ω ∂P := by
      have hfun : (fun ω ↦ windowAvg (fun k ↦ Rfn k ω) k₀ m) =
          fun ω ↦ (m : ℝ)⁻¹ * ∑ k ∈ Finset.Ico k₀ (k₀ + m), Rfn k ω :=
        funext fun _ ↦ by rw [windowAvg_def, smul_eq_mul]
      rw [hfun, integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul,
        integral_finsetSum _ fun k hk ↦
          integrable_algVecRew hIID v α q (le_trans hk₀ (Finset.mem_Ico.mp hk).1)]
    rw [hL_diff, ← Finset.mul_sum, hR_shift, ← hR_win,
      ← integral_sub (integrable_algVecRew hIID v α q (by omega))
        (integrable_algVecRew hIID v α q hk₀)]
    ring
  have hrhs_le :
      (∑ k ∈ Finset.Ico (k₀ + 1) (k₀ + 1 + m),
        (constD1 tMin tMax rMax c v α q yMin * tMin -
          v * θStar * (∫ ω, Tfn (k - 1) ω ∂P) +
          v * θStar * (∫ ω, (Jfn k ω - Jfn (k - 1) ω) ∂P) +
          (α * v ^ 2 / 2) * (∫ ω, (Gfn (k - 1) ω - Gfn k ω) ∂P))) ≤
      (m : ℝ) * (constD1 tMin tMax rMax c v α q yMin * tMin) -
      v * θStar * ((m : ℝ) * ∫ ω, windowAvg (fun k ↦ Tfn k ω) k₀ m ∂P) +
      v * θStar * (v * β) +
      (α * v ^ 2 / 2) * (gammaMax tMin - gammaMin tMax) ^ 2 := by
    rw [sum_Ico_shift_one]
    simp only [Nat.add_sub_cancel]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have hT_win : (m : ℝ) * (∫ ω, windowAvg (fun k ↦ Tfn k ω) k₀ m ∂P) =
        ∑ j ∈ Finset.Ico k₀ (k₀ + m), ∫ ω, Tfn j ω ∂P := by
      have hfun : (fun ω ↦ windowAvg (fun k ↦ Tfn k ω) k₀ m) =
          fun ω ↦ (m : ℝ)⁻¹ * ∑ k ∈ Finset.Ico k₀ (k₀ + m), Tfn k ω :=
        funext fun _ ↦ by rw [windowAvg_def, smul_eq_mul]
      rw [hfun, integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul,
        integral_finsetSum _ fun j hj ↦
          integrable_algVecDur hIID v α q (le_trans hk₀ (Finset.mem_Ico.mp hj).1)]
    have hJ_tel : (∑ j ∈ Finset.Ico k₀ (k₀ + m), ∫ ω, (Jfn (j + 1) ω - Jfn j ω) ∂P) ≤ v * β := by
      have hsub : ∀ j ∈ Finset.Ico k₀ (k₀ + m),
          (∫ ω, (Jfn (j + 1) ω - Jfn j ω) ∂P) = ∫ ω, Jfn (j + 1) ω ∂P - ∫ ω, Jfn j ω ∂P :=
        fun j _ ↦ integral_sub (integrable_algJ hIID hv hα hq (j + 1))
          (integrable_algJ hIID hv hα hq j)
      rw [Finset.sum_congr rfl hsub, sum_Ico_succ_sub_rg (fun j ↦ ∫ ω, Jfn j ω ∂P) k₀ m]
      have hJ_hi : (∫ ω, Jfn (k₀ + m) ω ∂P) ≤ v * β := by
        simpa using integral_mono (integrable_algJ hIID hv hα hq (k₀ + m))
          (integrable_const (v * β)) fun ω ↦
            (algJ_mem_Icc (hIID.isBoundedTaskSeq ω) hv hα hq (k₀ + m)).2
      have hJ_lo : 0 ≤ ∫ ω, Jfn k₀ ω ∂P :=
        integral_nonneg fun ω ↦ algJ_nonneg tMin tMax v α q (fun j ↦ A j ω) k₀
      linarith
    have hG_int : ∀ j : ℕ, Integrable (Gfn j) P := fun j ↦ by
      have hfun : Gfn j = fun ω ↦ (1 / vecDur wStar) ^ 2 -
          2 * (1 / vecDur wStar) * algGamma tMin tMax v α q (fun i ↦ A i ω) j +
          (algGamma tMin tMax v α q (fun i ↦ A i ω) j) ^ 2 := funext fun _ ↦ by ring
      rw [hfun]
      exact ((integrable_const _).sub
        ((integrable_algGamma hIID v α q j).const_mul _)).add
        (integrable_algGamma_sq hIID v α q j)
    have hG_tel : (∑ j ∈ Finset.Ico k₀ (k₀ + m), ∫ ω, (Gfn j ω - Gfn (j + 1) ω) ∂P) ≤
        (gammaMax tMin - gammaMin tMax) ^ 2 := by
      have hsub : ∀ j ∈ Finset.Ico k₀ (k₀ + m),
          (∫ ω, (Gfn j ω - Gfn (j + 1) ω) ∂P) = -(∫ ω, Gfn (j + 1) ω ∂P - ∫ ω, Gfn j ω ∂P) :=
        fun j _ ↦ by rw [integral_sub (hG_int j) (hG_int (j + 1))]; ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_neg_distrib,
        sum_Ico_succ_sub_rg (fun j ↦ ∫ ω, Gfn j ω ∂P) k₀ m]
      have hG_lo : 0 ≤ ∫ ω, Gfn (k₀ + m) ω ∂P := integral_nonneg fun _ ↦ sq_nonneg _
      have hG_hi : (∫ ω, Gfn k₀ ω ∂P) ≤ (gammaMax tMin - gammaMin tMax) ^ 2 := by
        simpa using integral_mono (hG_int k₀)
          (integrable_const ((gammaMax tMin - gammaMin tMax) ^ 2)) fun ω ↦
            sq_sub_le_gamma_span hγStar_mem (algGamma_mem_Icc htMin ht v α q _ k₀)
      linarith
    rw [← hT_win]
    have hmJ := mul_le_mul_of_nonneg_left hJ_tel (mul_nonneg hv.le hθ_nn)
    have hmG := mul_le_mul_of_nonneg_left hG_tel (by positivity : 0 ≤ α * v ^ 2 / 2)
    linarith
  have hL_bdd : -(∫ ω, (Lfn (k₀ + m + 1) ω - Lfn (k₀ + 1) ω) ∂P) ≤
      (1 / 2) * (v * ‖q‖) ^ 2 + (1 / 2) * (v * β) ^ 2 := by
    rw [integral_sub (integrable_algLyapunovL hIID hv hα hq (by omega))
      (integrable_algLyapunovL hIID hv hα hq (by omega))]
    have hL_lo : 0 ≤ ∫ ω, Lfn (k₀ + m + 1) ω ∂P :=
      integral_nonneg fun _ ↦ lyapunovL_nonneg _ _ _
    have hL_hi : (∫ ω, Lfn (k₀ + 1) ω ∂P) ≤
        (1 / 2) * (v * ‖q‖) ^ 2 + (1 / 2) * (v * β) ^ 2 := by
      simpa using integral_mono (integrable_algLyapunovL hIID hv hα hq (by omega))
        (integrable_const _) fun ω ↦ lyapunovL_alg_le (hIID.isBoundedTaskSeq ω) hv hα hq (k₀ + 1)
    linarith
  have hR_bdd : (∫ ω, (Rfn (k₀ + m) ω - Rfn k₀ ω) ∂P) ≤ rMax := by
    refine (integral_mono
      ((integrable_algVecRew hIID v α q (by omega)).sub (integrable_algVecRew hIID v α q hk₀))
      (integrable_const rMax) fun ω ↦ ?_).trans_eq (by simp)
    have hr1 := (isBoundedTaskRow_iff.mp
      (isBoundedTaskRow_algDecision v α q (hIID.isBoundedTaskSeq ω) (by omega : 1 ≤ k₀ + m))).2.2
    have hr0 := (isBoundedTaskRow_iff.mp
      (isBoundedTaskRow_algDecision v α q (hIID.isBoundedTaskSeq ω) hk₀)).2.2
    change Rfn (k₀ + m) ω - Rfn k₀ ω ≤ rMax
    linarith [hr1.2.1, hr0.1]
  set ER := ∫ ω, windowAvg (fun k ↦ Rfn k ω) k₀ m ∂P
  set ET := ∫ ω, windowAvg (fun k ↦ Tfn k ω) k₀ m ∂P
  have hET_ge : tMin ≤ ET := by
    have hwin_int : Integrable (fun ω ↦ windowAvg (fun k ↦ Tfn k ω) k₀ m) P := by
      have hfun : (fun ω ↦ windowAvg (fun k ↦ Tfn k ω) k₀ m) =
          fun ω ↦ (m : ℝ)⁻¹ * ∑ k ∈ Finset.Ico k₀ (k₀ + m), Tfn k ω :=
        funext fun _ ↦ by rw [windowAvg_def, smul_eq_mul]
      rw [hfun]
      exact (integrable_finsetSum _ fun k hk ↦
        integrable_algVecDur hIID v α q (le_trans hk₀ (Finset.mem_Ico.mp hk).1)).const_mul _
    simpa using integral_mono (integrable_const tMin) hwin_int fun ω ↦
      (windowAvg_mem_Icc hm fun k hk ↦ by
        have hrow := isBoundedTaskRow_iff.mp (isBoundedTaskRow_algDecision v α q
          (hIID.isBoundedTaskSeq ω) (le_trans hk₀ (Finset.mem_Ico.mp hk).1))
        exact ⟨hrow.1, hrow.2.1⟩).1
  have hET_pos : 0 < ET := lt_of_lt_of_le htMin hET_ge
  have hmv_comb : v * ((m : ℝ) * ER) ≥
      v * θStar * ((m : ℝ) * ET) -
      (m : ℝ) * (constD1 tMin tMax rMax c v α q yMin * tMin) -
      v ^ 2 * (constD2 tMin tMax rMax v α q yMin θStar * tMin) -
      v * rMax := by
    have hd2_eq : v ^ 2 * (constD2 tMin tMax rMax v α q yMin θStar * tMin) =
        (1 / 2) * (v * ‖q‖) ^ 2 + (1 / 2) * (v * β) ^ 2 +
        (α * v ^ 2 / 2) * (gammaMax tMin - gammaMin tMax) ^ 2 + v * θStar * (v * β) := by
      rw [constD2_def, div_mul_cancel₀ _ htMin.ne']
      dsimp only [β]; ring
    have hvR := mul_le_mul_of_nonneg_left hR_bdd hv.le
    rw [hlhs_eq] at hsum_step
    linarith [hsum_step.trans hrhs_le, hL_bdd, hvR, hd2_eq]
  have hER_ge : θStar * ET -
      (constD1 tMin tMax rMax c v α q yMin * tMin) / v -
      (v * (constD2 tMin tMax rMax v α q yMin θStar * tMin)) / m -
      rMax / m ≤ ER := by
    have hdiv := div_le_div_of_nonneg_right hmv_comb (mul_pos hv hm_pos).le
    refine (le_of_eq ?_).trans (hdiv.trans_eq ?_)
    · have hv_ne : v ≠ 0 := hv.ne'
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      field_simp [hv_ne, hm_ne]
    · have hv_ne : v ≠ 0 := hv.ne'
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      field_simp [hv_ne, hm_ne]
  have hd1_nn : 0 ≤ constD1 tMin tMax rMax c v α q yMin * tMin := by
    rw [constD1_def, div_mul_cancel₀ _ htMin.ne']
    exact add_nonneg (driftConstB_nonneg tMin tMax c) (by positivity)
  have hd2_nn : 0 ≤ constD2 tMin tMax rMax v α q yMin θStar * tMin := by
    rw [constD2_def, div_mul_cancel₀ _ htMin.ne']
    positivity
  have hdiv_ET := div_le_div_of_nonneg_right hER_ge hET_pos.le
  have hb1 : ((constD1 tMin tMax rMax c v α q yMin * tMin) / v) / ET ≤
      constD1 tMin tMax rMax c v α q yMin / v :=
    (div_le_div_of_nonneg_left (div_nonneg hd1_nn hv.le) htMin hET_ge).trans_eq
      (by have := htMin.ne'; have := hv.ne'; field_simp)
  have hb2 : ((v * (constD2 tMin tMax rMax v α q yMin θStar * tMin)) / m) / ET ≤
      v * constD2 tMin tMax rMax v α q yMin θStar / m :=
    (div_le_div_of_nonneg_left (div_nonneg (mul_nonneg hv.le hd2_nn) hm_pos.le) htMin
      hET_ge).trans_eq (by have := htMin.ne'; have := hm_pos.ne'; field_simp)
  have hb3 : (rMax / m) / ET ≤ (rMax / tMin) / m :=
    (div_le_div_of_nonneg_left (div_nonneg hrMax hm_pos.le) htMin hET_ge).trans_eq
      (by have := htMin.ne'; have := hm_pos.ne'; field_simp)
  have hsplit : (θStar * ET -
      (constD1 tMin tMax rMax c v α q yMin * tMin) / v -
      (v * (constD2 tMin tMax rMax v α q yMin θStar * tMin)) / m -
      rMax / m) / ET =
      θStar - ((constD1 tMin tMax rMax c v α q yMin * tMin) / v) / ET -
      ((v * (constD2 tMin tMax rMax v α q yMin θStar * tMin)) / m) / ET -
      (rMax / m) / ET := by
    have hET_ne : ET ≠ 0 := hET_pos.ne'
    field_simp [hET_ne]
  linarith [hdiv_ET, hsplit, hb1, hb2, hb3]

/-- Expected finite-window reward-per-unit-time lower bound over any $m \ge 1$ consecutive tasks
starting at task $k_0 \ge 1$ for an optimal deterministic solution
$w^* = (t^*, r^*, y^*) \in \overline{\Gamma}$. -/
theorem alg_window_reward_ratio_ge
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {wStar : EuclideanSpace ℝ (Fin (n + 2))} (hOpt : IsDetOptimal (expectationSet P A) wStar)
    {v α : ℝ} {q : EuclideanSpace ℝ (Fin n)}
    (hv : 0 < v) (hα : 0 < α) (hq : ∀ i : Fin n, 0 ≤ q i)
    {k₀ m : ℕ} (hk₀ : 1 ≤ k₀) (hm : 1 ≤ m) :
    vecRew wStar / vecDur wStar -
        constD1 tMin tMax rMax c v α q yMin / v -
        v * constD2 tMin tMax rMax v α q yMin (vecRew wStar / vecDur wStar) / m -
        (rMax / tMin) / m ≤
      (∫ ω, windowAvg (fun k ↦ vecRew (algDecision tMin tMax v α q (fun j ↦ A j ω) k))
        k₀ m ∂P) /
      (∫ ω, windowAvg (fun k ↦ vecDur (algDecision tMin tMax v α q (fun j ↦ A j ω) k))
        k₀ m ∂P) :=
  alg_window_reward_ratio_ge_of_isDetFeasible hIID (isDetOptimal_iff.mp hOpt).1 hv hα hq hk₀ hm

/-- Unconstrained $q = 0$ specialization of the finite-window reward-per-unit-time bound with
constant stepsize $\varepsilon = 1 / v > 0$. -/
theorem alg_window_reward_ratio_zero_q
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {wStar : EuclideanSpace ℝ (Fin (n + 2))} (hOpt : IsDetOptimal (expectationSet P A) wStar)
    {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) {k₀ m : ℕ} (hk₀ : 1 ≤ k₀) (hm : 1 ≤ m) :
    vecRew wStar / vecDur wStar -
        ε * constD1 tMin tMax rMax c (1 / ε) α 0 yMin -
        constD2 tMin tMax rMax (1 / ε) α 0 yMin (vecRew wStar / vecDur wStar) / (ε * m) -
        (rMax / tMin) / m ≤
      (∫ ω, windowAvg (fun k ↦ vecRew (algDecision tMin tMax (1 / ε) α 0 (fun j ↦ A j ω) k))
        k₀ m ∂P) /
      (∫ ω, windowAvg (fun k ↦ vecDur (algDecision tMin tMax (1 / ε) α 0 (fun j ↦ A j ω) k))
        k₀ m ∂P) := by
  have h := alg_window_reward_ratio_ge hIID hOpt (one_div_pos.mpr hε) hα
    (q := (0 : EuclideanSpace ℝ (Fin n))) (fun _ ↦ le_rfl) hk₀ hm
  have hε_ne : ε ≠ 0 := hε.ne'
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq1 : constD1 tMin tMax rMax c (1 / ε) α 0 yMin / (1 / ε) =
      ε * constD1 tMin tMax rMax c (1 / ε) α 0 yMin := by field_simp [hε_ne]
  have heq2 : (1 / ε) * constD2 tMin tMax rMax (1 / ε) α 0 yMin
      (vecRew wStar / vecDur wStar) / m =
      constD2 tMin tMax rMax (1 / ε) α 0 yMin (vecRew wStar / vecDur wStar) / (ε * m) := by
    field_simp [hε_ne, hm_ne]
  linarith

end FiniteWindowReward

/-! ### Unconstrained $\alpha$-tuning constants and explicit $O(\varepsilon)$ convergence bounds -/

/-- Nonnegativity of $c_2 = \frac{t_{\max} - t_{\min}}{t_{\min}}
\bigl(\frac{t_{\max}}{t_{\min}} + \frac{t_{\min}}{t_{\max}} - 2\bigr)$ for
$0 < t_{\min} \le t_{\max}$. -/
theorem constC2_nonneg {tMin tMax : ℝ} (htMin : 0 < tMin) (ht : tMin ≤ tMax) :
    0 ≤ constC2 tMin tMax := by
  have htMax : 0 < tMax := lt_of_lt_of_le htMin ht
  have hid : tMax / tMin + tMin / tMax - 2 = (tMax - tMin) ^ 2 / (tMin * tMax) := by
    have h1 : tMin ≠ 0 := htMin.ne'
    have h2 : tMax ≠ 0 := htMax.ne'
    field_simp [h1, h2]; ring
  rw [constC2_def, hid]
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr ht) htMin.le) (div_nonneg (sq_nonneg _)
    (by positivity))

/-- Nonnegativity of $c_1 = r_{\max} + \frac{(t_{\max} - t_{\min})(1 + r_{\max})}{t_{\min}}$
for $0 < t_{\min} \le t_{\max}$ and $r_{\max} \ge 0$. -/
theorem constC1_nonneg {tMin tMax rMax : ℝ}
    (htMin : 0 < tMin) (ht : tMin ≤ tMax) (hrMax : 0 ≤ rMax) :
    0 ≤ constC1 tMin tMax rMax := by
  rw [constC1_def]
  exact add_nonneg hrMax (div_nonneg (mul_nonneg (sub_nonneg.mpr ht) (by linarith)) htMin.le)

/-- Strict positivity of $c_1$ whenever $r_{\max} > 0$ or $t_{\min} < t_{\max}$. -/
theorem constC1_pos {tMin tMax rMax : ℝ}
    (htMin : 0 < tMin) (ht : tMin ≤ tMax) (hrMax : 0 ≤ rMax)
    (hpos : 0 < rMax ∨ tMin < tMax) :
    0 < constC1 tMin tMax rMax := by
  rw [constC1_def]
  rcases hpos with hr | htt
  · exact add_pos_of_pos_of_nonneg hr
      (div_nonneg (mul_nonneg (sub_nonneg.mpr ht) (by linarith)) htMin.le)
  · exact add_pos_of_nonneg_of_pos hrMax
      (div_pos (mul_pos (sub_pos.mpr htt) (by linarith)) htMin)

/-- Exact decomposition of the $q = 0$ asymptotic $d_1$ squared-term base into $c_1 + \alpha c_2$.
-/
theorem constC1_add_alpha_constC2_eq {tMin tMax : ℝ} (rMax α : ℝ)
    (htMin : 0 < tMin) (htMax : 0 < tMax) :
    rMax + (tMax - tMin) *
        ((1 + rMax + α * (1 / tMin - 1 / tMax) * (tMax - tMin)) / tMin) =
      constC1 tMin tMax rMax + α * constC2 tMin tMax := by
  rw [constC1_def, constC2_def]
  have h1 : tMin ≠ 0 := htMin.ne'
  have h2 : tMax ≠ 0 := htMax.ne'
  field_simp [h1, h2]; ring

/-- Algebraic identity $\frac{1}{\alpha}(c_1 + \alpha c_2)^2 =
\bigl(\frac{c_1}{\sqrt{\alpha}} + c_2 \sqrt{\alpha}\bigr)^2$ for $\alpha > 0$. -/
theorem one_div_mul_c1_add_alpha_c2_sq (c₁ c₂ : ℝ) {α : ℝ} (hα : 0 < α) :
    (1 / α) * (c₁ + α * c₂) ^ 2 = (c₁ / Real.sqrt α + c₂ * Real.sqrt α) ^ 2 := by
  have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
  have hs_ne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  have hα_ne : α ≠ 0 := hα.ne'
  field_simp [hs_ne, hα_ne]
  rw [hsq]; ring

/-- Sharp lower bound $2 \sqrt{c_1 c_2} \le \frac{c_1}{\sqrt{\alpha}} + c_2 \sqrt{\alpha}$ for
$c_1, c_2 \ge 0$ and $\alpha > 0$. -/
theorem c1_div_sqrt_add_c2_mul_sqrt_ge {c₁ c₂ α : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hα : 0 < α) :
    2 * Real.sqrt (c₁ * c₂) ≤ c₁ / Real.sqrt α + c₂ * Real.sqrt α := by
  have hrhs_nn : 0 ≤ c₁ / Real.sqrt α + c₂ * Real.sqrt α := by positivity
  have hsq_le : (2 * Real.sqrt (c₁ * c₂)) ^ 2 ≤
      (c₁ / Real.sqrt α + c₂ * Real.sqrt α) ^ 2 := by
    rw [← one_div_mul_c1_add_alpha_c2_sq c₁ c₂ hα, mul_pow, Real.sq_sqrt (mul_nonneg hc₁ hc₂)]
    have hdiff : (1 / α) * (c₁ + α * c₂) ^ 2 - 2 ^ 2 * (c₁ * c₂) =
        (c₁ - α * c₂) ^ 2 / α := by
      have hα_ne : α ≠ 0 := hα.ne'
      field_simp [hα_ne]; ring
    have hnn : 0 ≤ (c₁ - α * c₂) ^ 2 / α := div_nonneg (sq_nonneg _) hα.le
    linarith
  exact le_of_sq_le_sq hsq_le hrhs_nn

/-- Characterization of the unique positive minimizer $\alpha = c_1 / c_2$ of
$\frac{c_1}{\sqrt{\alpha}} + c_2 \sqrt{\alpha}$ for $c_1, c_2, \alpha > 0$. -/
theorem c1_div_sqrt_add_c2_mul_sqrt_eq_iff {c₁ c₂ α : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hα : 0 < α) :
    c₁ / Real.sqrt α + c₂ * Real.sqrt α = 2 * Real.sqrt (c₁ * c₂) ↔ α = c₁ / c₂ := by
  have hlhs_pos : 0 < c₁ / Real.sqrt α + c₂ * Real.sqrt α := by positivity
  have hrhs_pos : 0 < 2 * Real.sqrt (c₁ * c₂) := by positivity
  have hdiff : (c₁ / Real.sqrt α + c₂ * Real.sqrt α) ^ 2 - (2 * Real.sqrt (c₁ * c₂)) ^ 2 =
      (c₁ - α * c₂) ^ 2 / α := by
    rw [← one_div_mul_c1_add_alpha_c2_sq c₁ c₂ hα, mul_pow,
      Real.sq_sqrt (mul_nonneg hc₁.le hc₂.le)]
    have hα_ne : α ≠ 0 := hα.ne'
    field_simp [hα_ne]; ring
  constructor
  · intro heq
    have h0 : (c₁ - α * c₂) ^ 2 / α = 0 := by rw [← hdiff, heq, sub_self]
    have hsub0 : c₁ - α * c₂ = 0 :=
      sq_eq_zero_iff.mp ((div_eq_zero_iff.mp h0).resolve_right hα.ne')
    exact eq_div_of_mul_eq hc₂.ne' (by linarith)
  · intro hα_eq
    have h0 : (c₁ - α * c₂) ^ 2 / α = 0 := by
      rw [hα_eq, div_mul_cancel₀ _ hc₂.ne', sub_self, zero_pow two_ne_zero, zero_div]
    have hsq_eq : (c₁ / Real.sqrt α + c₂ * Real.sqrt α) ^ 2 =
        (2 * Real.sqrt (c₁ * c₂)) ^ 2 := by linarith
    nlinarith [sq_nonneg (c₁ / Real.sqrt α + c₂ * Real.sqrt α - 2 * Real.sqrt (c₁ * c₂))]

/-- Attainment of the minimum $2 \sqrt{c_1 c_2}$ of $\frac{c_1}{\sqrt{\alpha}} + c_2 \sqrt{\alpha}$
at $\alpha = c_1 / c_2$ for $c_1, c_2 > 0$. -/
theorem c1_div_sqrt_add_c2_mul_sqrt_eq {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    c₁ / Real.sqrt (c₁ / c₂) + c₂ * Real.sqrt (c₁ / c₂) = 2 * Real.sqrt (c₁ * c₂) :=
  (c1_div_sqrt_add_c2_mul_sqrt_eq_iff hc₁ hc₂ (div_pos hc₁ hc₂)).mpr rfl

/-- Stepsize-independent upper bound
$(\alpha \gamma_{\max}(\gamma_{\max} - \gamma_{\min}) + 1)(t_{\max} - t_{\min})$ on $\beta_2$ for
$v = 1 / \varepsilon$ with $\varepsilon \in (0, 1]$. -/
def constBeta2Upper (tMin tMax α : ℝ) : ℝ :=
  (α * gammaMax tMin * (gammaMax tMin - gammaMin tMax) + 1) * (tMax - tMin)

theorem constBeta2Upper_def (tMin tMax α : ℝ) :
    constBeta2Upper tMin tMax α =
      (α * gammaMax tMin * (gammaMax tMin - gammaMin tMax) + 1) * (tMax - tMin) := by rfl

/-- Explicit stepsize-independent $O(\varepsilon)$ error coefficient for the finite-window
reward-per-unit-time guarantee with $v = 1 / \varepsilon$, $\varepsilon \in (0, 1]$, and
$m \ge 1 / \varepsilon^2$. -/
def constRewEps {n : ℕ} (tMin tMax rMax c α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (yMin : Fin n → ℝ) (θStar : ℝ) : ℝ :=
  let βU := constBeta1 tMin rMax q yMin + constBeta2Upper tMin tMax α
  (driftConstB tMin tMax c +
      (1 / (2 * (gammaMin tMax) ^ 2 * α)) * (rMax + c * ‖q‖ + (tMax - tMin) * βU) ^ 2) / tMin +
    ((1 / 2) * ‖q‖ ^ 2 + (1 / 2) * βU ^ 2 +
      (α / 2) * (gammaMax tMin - gammaMin tMax) ^ 2 + θStar * βU) / tMin +
    rMax / tMin

theorem constRewEps_def {n : ℕ} (tMin tMax rMax c α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (yMin : Fin n → ℝ) (θStar : ℝ) :
    constRewEps tMin tMax rMax c α q yMin θStar =
      (driftConstB tMin tMax c +
        (1 / (2 * (gammaMin tMax) ^ 2 * α)) *
          (rMax + c * ‖q‖ +
            (tMax - tMin) * (constBeta1 tMin rMax q yMin + constBeta2Upper tMin tMax α)) ^ 2) /
          tMin +
      ((1 / 2) * ‖q‖ ^ 2 +
        (1 / 2) * (constBeta1 tMin rMax q yMin + constBeta2Upper tMin tMax α) ^ 2 +
        (α / 2) * (gammaMax tMin - gammaMin tMax) ^ 2 +
        θStar * (constBeta1 tMin rMax q yMin + constBeta2Upper tMin tMax α)) / tMin +
      rMax / tMin := by rfl

/-- Uniform upper bound on $\beta_2$ at $v = 1 / \varepsilon$ for $\varepsilon \in (0, 1]$. -/
theorem constBeta2_one_div_le {tMin tMax α ε : ℝ}
    (ht : tMin ≤ tMax) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    constBeta2 tMin tMax (1 / ε) α ≤ constBeta2Upper tMin tMax α := by
  rw [constBeta2_def, constBeta2Upper_def, one_div_one_div]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr ht)
  set x := α * gammaMax tMin * (gammaMax tMin - gammaMin tMax)
  have harg : α * (1 / ε) * gammaMax tMin * (gammaMax tMin - gammaMin tMax) = x / ε := by
    dsimp only [x]; ring
  rw [harg]
  have hceil : (⌈x / ε⌉ : ℝ) ≤ x / ε + 1 := (Int.ceil_lt_add_one (x / ε)).le
  have hmul := mul_le_mul_of_nonneg_left hceil hε0.le
  have hcancel : ε * (x / ε + 1) = x + ε := by
    have hε_ne : ε ≠ 0 := hε0.ne'
    field_simp [hε_ne]
  linarith

section EpsGuarantees

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
  {tMin tMax rMax c : ℝ} {yMin yMax : Fin n → ℝ} {A : ℕ → Ω → TaskMatrix n} {U : Ω → ℝ}

/-- Explicit $O(\varepsilon)$ finite-window reward-per-unit-time guarantee over any $m \ge 1 /
\varepsilon^2$ consecutive tasks starting at $k_0 \ge 1$, for any fixed $\alpha > 0$, $q_i \ge 0$,
and $\varepsilon \in (0, 1]$ with $v = 1 / \varepsilon$. -/
theorem alg_window_reward_ratio_eps
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {wStar : EuclideanSpace ℝ (Fin (n + 2))} (hOpt : IsDetOptimal (expectationSet P A) wStar)
    {α ε : ℝ} {q : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hq : ∀ i : Fin n, 0 ≤ q i) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {k₀ m : ℕ} (hk₀ : 1 ≤ k₀) (hm_eps : 1 / ε ^ 2 ≤ (m : ℝ)) :
    vecRew wStar / vecDur wStar -
        constRewEps tMin tMax rMax c α q yMin (vecRew wStar / vecDur wStar) * ε ≤
      (∫ ω, windowAvg (fun k ↦ vecRew (algDecision tMin tMax (1 / ε) α q (fun j ↦ A j ω) k))
        k₀ m ∂P) /
      (∫ ω, windowAvg (fun k ↦ vecDur (algDecision tMin tMax (1 / ε) α q (fun j ↦ A j ω) k))
        k₀ m ∂P) := by
  have hc := (isIIDRenewalSeq_iff.mp hIID).1
  rcases isBoundConstants_iff.mp hc with ⟨htMin, ht, hrMax, hc0, _, _⟩
  rcases isDetFeasible_iff.mp (isDetOptimal_iff.mp hOpt).1 with ⟨hw_cl, _⟩
  have hε_sq_le_one : ε ^ 2 ≤ 1 := by nlinarith
  have h1_le_inv_sq : (1 : ℝ) ≤ 1 / ε ^ 2 :=
    (one_le_div (sq_pos_of_pos hε0)).mpr hε_sq_le_one
  have hm : 1 ≤ m := by exact_mod_cast h1_le_inv_sq.trans hm_eps
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hbase := alg_window_reward_ratio_ge hIID hOpt (one_div_pos.mpr hε0) hα hq hk₀ hm
  set θStar := vecRew wStar / vecDur wStar
  have hθ_nn : 0 ≤ θStar :=
    div_nonneg (vecRew_mem_Icc_of_mem_closure_expectationSet hIID hw_cl).1
      (lt_of_lt_of_le htMin (vecDur_mem_Icc_of_mem_closure_expectationSet hIID hw_cl).1).le
  have hβ1_nn := constBeta1_nonneg hc hq
  have hβ2_nn := constBeta2_nonneg hc (one_div_pos.mpr hε0) hα
  have hβ2_le := constBeta2_one_div_le (α := α) ht hε0 hε1
  set β := constBeta1 tMin rMax q yMin + constBeta2 tMin tMax (1 / ε) α
  set βU := constBeta1 tMin rMax q yMin + constBeta2Upper tMin tMax α
  have hβ_le : β ≤ βU := add_le_add_right hβ2_le _
  have hβ_nn : 0 ≤ β := add_nonneg hβ1_nn hβ2_nn
  set D1U := (driftConstB tMin tMax c +
      (1 / (2 * (gammaMin tMax) ^ 2 * α)) * (rMax + c * ‖q‖ + (tMax - tMin) * βU) ^ 2) / tMin
  set D2U := ((1 / 2) * ‖q‖ ^ 2 + (1 / 2) * βU ^ 2 +
      (α / 2) * (gammaMax tMin - gammaMin tMax) ^ 2 + θStar * βU) / tMin
  have hd1_le : constD1 tMin tMax rMax c (1 / ε) α q yMin ≤ D1U := by
    rw [constD1_def]
    refine div_le_div_of_nonneg_right ?_ htMin.le
    have hbase_nn : 0 ≤ rMax + c * ‖q‖ + (tMax - tMin) * β := by
      have := sub_nonneg.mpr ht; positivity
    have hbase_le : rMax + c * ‖q‖ + (tMax - tMin) * β ≤
        rMax + c * ‖q‖ + (tMax - tMin) * βU :=
      add_le_add_right (mul_le_mul_of_nonneg_left hβ_le (sub_nonneg.mpr ht)) _
    have hsq := sq_le_sq' (by linarith) hbase_le
    have hmul := mul_le_mul_of_nonneg_left hsq
      (by positivity : 0 ≤ 1 / (2 * (gammaMin tMax) ^ 2 * α))
    exact add_le_add_right hmul _
  have hd2_le : constD2 tMin tMax rMax (1 / ε) α q yMin θStar ≤ D2U := by
    rw [constD2_def]
    refine div_le_div_of_nonneg_right ?_ htMin.le
    have hsq_β : β ^ 2 ≤ βU ^ 2 := sq_le_sq' (by linarith) hβ_le
    have hθ_β : θStar * β ≤ θStar * βU := mul_le_mul_of_nonneg_left hβ_le hθ_nn
    linarith
  have hd2_nn : 0 ≤ constD2 tMin tMax rMax (1 / ε) α q yMin θStar := by
    rw [constD2_def]; exact div_nonneg (by positivity) htMin.le
  have hinv_m : 1 / (m : ℝ) ≤ ε ^ 2 := by
    have h := one_div_le_one_div_of_le (div_pos zero_lt_one (sq_pos_of_pos hε0)) hm_eps
    rwa [one_div_one_div] at h
  have ht1 : constD1 tMin tMax rMax c (1 / ε) α q yMin / (1 / ε) ≤ D1U * ε := by
    rw [div_eq_mul_one_div, one_div_one_div]
    exact mul_le_mul_of_nonneg_right hd1_le hε0.le
  have ht2 : (1 / ε) * constD2 tMin tMax rMax (1 / ε) α q yMin θStar / m ≤ D2U * ε := by
    rw [div_eq_mul_one_div]
    calc (1 / ε) * constD2 tMin tMax rMax (1 / ε) α q yMin θStar * (1 / m)
        ≤ (1 / ε) * D2U * ε ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hd2_le (by positivity)) hinv_m
            (by positivity) (mul_nonneg (by positivity) (hd2_nn.trans hd2_le))
      _ = D2U * ε := by have := hε0.ne'; field_simp
  have ht3 : (rMax / tMin) / m ≤ (rMax / tMin) * ε := by
    rw [div_eq_mul_one_div]
    have hε_sq_le : ε ^ 2 ≤ ε := by nlinarith
    exact mul_le_mul_of_nonneg_left (hinv_m.trans hε_sq_le) (div_nonneg hrMax htMin.le)
  have hrew_def : constRewEps tMin tMax rMax c α q yMin θStar * ε =
      D1U * ε + D2U * ε + (rMax / tMin) * ε := by
    rw [constRewEps_def]; dsimp only [D1U, D2U, βU]; ring
  linarith

/-- Specialization of the $O(\varepsilon)$ convergence-time reward guarantee to $\alpha = 1$. -/
theorem alg_window_reward_ratio_eps_alpha_one
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {wStar : EuclideanSpace ℝ (Fin (n + 2))} (hOpt : IsDetOptimal (expectationSet P A) wStar)
    {ε : ℝ} {q : EuclideanSpace ℝ (Fin n)}
    (hq : ∀ i : Fin n, 0 ≤ q i) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {k₀ m : ℕ} (hk₀ : 1 ≤ k₀) (hm_eps : 1 / ε ^ 2 ≤ (m : ℝ)) :
    vecRew wStar / vecDur wStar -
        constRewEps tMin tMax rMax c 1 q yMin (vecRew wStar / vecDur wStar) * ε ≤
      (∫ ω, windowAvg (fun k ↦ vecRew (algDecision tMin tMax (1 / ε) 1 q (fun j ↦ A j ω) k))
        k₀ m ∂P) /
      (∫ ω, windowAvg (fun k ↦ vecDur (algDecision tMin tMax (1 / ε) 1 q (fun j ↦ A j ω) k))
        k₀ m ∂P) :=
  alg_window_reward_ratio_eps hIID hOpt zero_lt_one hq hε0 hε1 hk₀ hm_eps

/-- Specialization of the $O(\varepsilon)$ convergence-time reward guarantee to the tuned parameter
$\alpha = c_1 / \max(c_2, 1 / 2)$ when $r_{\max} > 0$ or $t_{\min} < t_{\max}$. -/
theorem alg_window_reward_ratio_eps_alpha_tuned
    (hIID : IsIIDRenewalSeq P tMin tMax rMax c yMin yMax A U)
    {wStar : EuclideanSpace ℝ (Fin (n + 2))} (hOpt : IsDetOptimal (expectationSet P A) wStar)
    (hpos : 0 < rMax ∨ tMin < tMax)
    {ε : ℝ} {q : EuclideanSpace ℝ (Fin n)}
    (hq : ∀ i : Fin n, 0 ≤ q i) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {k₀ m : ℕ} (hk₀ : 1 ≤ k₀) (hm_eps : 1 / ε ^ 2 ≤ (m : ℝ)) :
    let αTuned := constC1 tMin tMax rMax / max (constC2 tMin tMax) (1 / 2)
    vecRew wStar / vecDur wStar -
        constRewEps tMin tMax rMax c αTuned q yMin (vecRew wStar / vecDur wStar) * ε ≤
      (∫ ω, windowAvg
        (fun k ↦ vecRew (algDecision tMin tMax (1 / ε) αTuned q (fun j ↦ A j ω) k))
        k₀ m ∂P) /
      (∫ ω, windowAvg
        (fun k ↦ vecDur (algDecision tMin tMax (1 / ε) αTuned q (fun j ↦ A j ω) k))
        k₀ m ∂P) := by
  rcases isBoundConstants_iff.mp (isIIDRenewalSeq_iff.mp hIID).1 with ⟨htMin, ht, hrMax, _, _, _⟩
  have hα : 0 < constC1 tMin tMax rMax / max (constC2 tMin tMax) (1 / 2) :=
    div_pos (constC1_pos htMin ht hrMax hpos)
      (lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / 2) (le_max_right _ _))
  exact alg_window_reward_ratio_eps hIID hOpt hα hq hε0 hε1 hk₀ hm_eps

end EpsGuarantees

end

end Papers.arxiv_2401_07170
