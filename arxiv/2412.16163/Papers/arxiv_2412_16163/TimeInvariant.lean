/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renyongkang Zhang, Ge Guo, Zeng-di Zhou,
   "Corrigendum to "Balance of Communication and Convergence: Predefined-time Distributed
   Optimization Based on Zero-Gradient-Sum"", arXiv:2412.16163 (v2),
   https://arxiv.org/abs/2412.16163, DOI: https://doi.org/10.1109/TCYB.2024.3498323. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16163.CounterexampleThm1
public import Papers.arxiv_2412_16163.PrelimLemmas

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Predefined-Time Distributed Optimization for Time-Invariant Costs

Formalizes the convergence analysis of the time-invariant predefined-time distributed
zero-gradient-sum optimization dynamics (`\label{Predefined_Algorithm}`, Algorithm 1) from Section
IV-A of Zhang, Guo, and Zhou (`arXiv:2412.16163v2`), including the exact sliding-manifold reaching
phase, the Bregman Lyapunov analysis, the sharp `\kappa(E, p)`-repaired predefined-time
convergence theorem and its specializations, global `C^1` solution existence for quadratic local
costs, and a concrete four-agent non-consensus witness on the star graph `S_4`, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_16163.isAlg1Sol_iff_hessianEquiv`: equivalence between `IsAlg1Sol` and the
  explicit inverse-Hessian ODE form.
* `Papers.arxiv_2412_16163.continuousOn_alg1Coupling`, `alg1_hasDerivAt_sliding`,
  `alg1_sliding_lyapunov_deriv_le`, `alg1_sliding_eq_zero`, `alg1_sum_grad_eq_sum_sliding`,
  `alg1_zero_gradient_sum`: exact sliding-mode reaching and zero-gradient-sum manifold invariance
  within `\eta T_m`.
* `Papers.arxiv_2412_16163.alg1Lyapunov`, `alg1Lyapunov_ge_sum_norm_sq`,
  `alg1Lyapunov_le_centered_norm_sq`, `alg1_lyapunov_deriv_le_edge_sum`: Bregman Lyapunov function
  bounds and closed-loop time-derivative estimate.
* `Papers.arxiv_2412_16163.theorem_PT_Algorithm_repaired`: sharp repaired predefined-time
  convergence theorem with gain threshold `\kappa(E, p) \bar{\Psi} / (4 \lambda_2)`, together with
  `theorem_PT_Algorithm_two_agents`, `theorem_PT_Algorithm_of_log_gain`, and
  `theorem_PT_Algorithm_of_rpow_gain`.
* `Papers.arxiv_2412_16163.exists_isAlg1Sol_quadratic`, `alg1_star4_repaired_witness`: global
  `C^1` trajectory existence for quadratic costs and non-consensus witness on `star4Matrix`.

## Source correspondence

* Section IV-A (`bare_jrnl_Final_Revised_SGN.tex`, L713–724, L909–928):
  `isAlg1Sol_iff_hessianEquiv` and Algorithm 1.
* Step 1 of `\label{theorom_PT_Algorithm}` (`bare_jrnl_Final_Revised_SGN.tex`, L737–758):
  `alg1_hasDerivAt_sliding` (eq. 741), `alg1_sliding_lyapunov_deriv_le` (eqs. 746–747),
  `alg1_sliding_eq_zero` (L749), `alg1_sum_grad_eq_sum_sliding` (eq. 755), and
  `alg1_zero_gradient_sum` (L757, L766).
* Step 2 of `\label{theorom_PT_Algorithm}` (`bare_jrnl_Final_Revised_SGN.tex`, L759–853):
  `alg1Lyapunov` (eq. 770), `alg1Lyapunov_ge_sum_norm_sq` (L772),
  `alg1Lyapunov_le_centered_norm_sq` (eqs. 778–791), `alg1_lyapunov_deriv_le_edge_sum`
  (eqs. 796–819), and `theorem_PT_Algorithm_repaired` (repairing eqs. 820–852).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2412_16163

/-! ### 1. Inverse-Hessian Equivalence and Coupling Continuity (L716–723) -/

/-- Under strong convexity and smoothness of each local cost `f_i`, the solution predicate
`IsAlg1Sol` is equivalent to the explicit inverse-Hessian differential equation solved for
`\dot{x}_i(t)` via `(hessianEquiv (hf i) (x i t)).symm`. -/
theorem isAlg1Sol_iff_hessianEquiv {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ψ Ψ : Fin N → ℝ}
    (hf : ∀ i : Fin N, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i))
    {η p Tm c : ℝ} {x s : Fin N → ℝ → EuclideanSpace ℝ (Fin n)} :
    IsAlg1Sol A g η p Tm c x s ↔
      (∀ i : Fin N, ContinuousOn (x i) (Ici 0)) ∧
      (∀ i : Fin N, ContinuousOn (s i) (Set.Ici 0)) ∧
      (∀ i : Fin N, ∀ t ≥ (0 : ℝ), s i t = g i (x i t) +
        ∫ τ in (0 : ℝ)..t, (2 * c / (p * (1 - η) * Tm)) • alg1Coupling A p (fun j ↦ x j τ) i) ∧
      (∀ i : Fin N, ∀ t > (0 : ℝ), HasDerivAt (x i)
        (-((hessianEquiv (hf i) (x i t)).symm (algSlidingTerm η p Tm (s i t) +
          (2 * c / (p * (1 - η) * Tm)) • alg1Coupling A p (fun j ↦ x j t) i))) t) := by
  rw [isAlg1Sol_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall_congr' fun i ↦ forall_congr' fun t ↦ imp_congr_right fun _ ↦ ?_
  set e := hessianEquiv (hf i) (x i t)
  set u := algSlidingTerm η p Tm (s i t) +
    (2 * c / (p * (1 - η) * Tm)) • alg1Coupling A p (fun j ↦ x j t) i
  refine ⟨?_, fun hderiv ↦ ⟨-(e.symm u), hderiv, by
    rw [map_neg, ← hessianEquiv_apply (hf i) (x i t), e.apply_symm_apply]⟩⟩
  rintro ⟨dx, hdx, heq⟩
  have h1 : e dx = -u := (hessianEquiv_apply (hf i) (x i t) dx).trans heq
  have hdx_eq : dx = -(e.symm u) := by
    simpa only [e.symm_apply_apply, map_neg] using congrArg e.symm h1
  exact hdx_eq ▸ hdx

private lemma continuous_alg1Coupling_state {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (i : Fin N) :
    Continuous (fun x : Fin N → EuclideanSpace ℝ (Fin n) ↦ alg1Coupling A p x i) := by
  have h12p : 0 < 1 - 2 * p := by linarith
  simp_rw [alg1Coupling_def]
  have hj : ∀ j : Fin N, Continuous (fun x : Fin N → EuclideanSpace ℝ (Fin n) ↦
      (Real.exp ((A i j * ‖x i - x j‖ ^ 2) ^ p) * A i j ^ (1 - p)) •
        sigVec (1 - 2 * p) (x i - x j)) := fun j ↦ by
    have hsub : Continuous (fun x : Fin N → EuclideanSpace ℝ (Fin n) ↦ x i - x j) :=
      (continuous_apply i).sub (continuous_apply j)
    exact ((Real.continuous_exp.comp (((continuous_const.mul (hsub.norm.pow 2)).rpow_const
      fun _ ↦ Or.inr hp0.le))).mul continuous_const).smul ((continuous_sigVec h12p).comp hsub)
  fun_prop

/-- If `0 < p < 1 / 2` and every agent trajectory `x j` is continuous on `[0, ∞)`, then
`τ ↦ alg1Coupling A p (fun j ↦ x j τ) i` is continuous on `[0, ∞)`. -/
theorem continuousOn_alg1Coupling {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1 / 2) {x : Fin N → ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ j : Fin N, ContinuousOn (x j) (Ici 0)) (i : Fin N) :
    ContinuousOn (fun τ ↦ alg1Coupling A p (fun j ↦ x j τ) i) (Ici 0) :=
  (continuous_alg1Coupling_state A hp0 hp1 i).comp_continuousOn (continuousOn_pi.mpr hx)

/-! ### 2. Step 1: Sliding-Mode Reaching and Zero-Gradient-Sum Manifold (L737–758) -/

/-- Along any solution of `IsAlg1Sol` with `0 < p < 1 / 2` and strongly convex smooth costs, the
sliding variable `s_i` satisfies `\dot{s}_i(t) = -algSlidingTerm η p Tm (s_i(t))` for `t > 0`. -/
theorem alg1_hasDerivAt_sliding {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ψ Ψ : Fin N → ℝ}
    (hf : ∀ i : Fin N, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i))
    {η p Tm c : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) {x s : Fin N → ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsAlg1Sol A g η p Tm c x s) (i : Fin N) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (s i) (-algSlidingTerm η p Tm (s i t)) t := by
  obtain ⟨hx_cont, _, hs_eq, hx_ode⟩ := isAlg1Sol_def A g η p Tm c x s ▸ hsol
  obtain ⟨dx, hdx, hHdx⟩ := hx_ode i t ht
  set K : ℝ := 2 * c / (p * (1 - η) * Tm)
  let F : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦ K • alg1Coupling A p (fun j ↦ x j τ) i
  have hF_icc : ContinuousOn F (Icc 0 (t + 1)) :=
    ((continuousOn_alg1Coupling A hp0 hp1 hx_cont i).const_smul K).mono Icc_subset_Ici_self
  have hnhds : Icc 0 (t + 1) ∈ 𝓝 t := Icc_mem_nhds ht (by linarith)
  have hd_int : HasDerivAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, F u) (F t) t :=
    intervalIntegral.integral_hasDerivAt_right
      ((hF_icc.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc ht.le)
      ⟨Icc 0 (t + 1), hnhds, hF_icc.aestronglyMeasurable measurableSet_Icc⟩
      (hF_icc.continuousAt hnhds)
  have hd_grad : HasDerivAt (fun τ ↦ g i (x i τ)) (fderiv ℝ (g i) (x i t) dx) t :=
    ((differentiable_grad_of_isStronglyConvexSmoothCost (hf i) (x i t)).hasFDerivAt)
      |>.comp_hasDerivAt t hdx
  exact ((hd_grad.add hd_int).congr_deriv (by rw [hHdx]; dsimp only [F, K]; abel))
    |>.congr_of_eventuallyEq (Filter.mem_of_superset (Ici_mem_nhds ht) fun τ hτ ↦ hs_eq i τ hτ)

private lemma hasDerivAt_half_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : ℝ → E} {du : E} {t : ℝ} (hu : HasDerivAt u du t) :
    HasDerivAt (fun τ ↦ ‖u τ‖ ^ 2 / 2) ⟪u t, du⟫ t :=
  ((TauCeti.hasLipschitzGrad_half_norm_sq (E := E)).hasFDerivAt (u t)).comp_hasDerivAt t hu

private lemma rpow_norm_sq_le_inner_sigVec {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (z : EuclideanSpace ℝ (Fin n)) :
    (‖z‖ ^ 2) ^ (1 - p) ≤ ⟪z, sigVec (1 - 2 * p) z⟫ := by
  have h12p : 0 < 1 - 2 * p := by linarith
  rw [inner_sigVec h12p z, EuclideanSpace.norm_sq_eq,
    show ∑ k : Fin n, ‖z k‖ ^ 2 = ∑ k : Fin n, |z k| ^ (2 : ℝ) from
      Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, Real.rpow_two],
    show ∑ k : Fin n, |z k| ^ (1 - 2 * p + 1) = ∑ k : Fin n, (|z k| ^ (2 : ℝ)) ^ (1 - p) from
      Finset.sum_congr rfl fun k _ ↦ by rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; ring]
  exact sum_rpow_ge_rpow_sum Finset.univ (fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (by linarith) (by linarith)

private lemma sliding_inner_le_expPow {n : ℕ} {η p Tm : ℝ} (hη0 : 0 < η) (hp0 : 0 < p)
    (hp1 : p < 1 / 2) (hTm : 0 < Tm) (z : EuclideanSpace ℝ (Fin n)) :
    ⟪z, -algSlidingTerm η p Tm z⟫ ≤ -(1 / ((2 : ℝ) ^ p * p * (η * Tm))) *
      Real.exp ((2 : ℝ) ^ p * (‖z‖ ^ 2 / 2) ^ p) * (‖z‖ ^ 2 / 2) ^ (1 - p) := by
  set V : ℝ := ‖z‖ ^ 2 / 2
  have hV_nn : 0 ≤ V := by dsimp only [V]; positivity
  have h2V : ‖z‖ ^ 2 = 2 * V := by dsimp only [V]; ring
  have hexp_eq : ‖z‖ ^ (2 * p) = (2 : ℝ) ^ p * V ^ p := by
    rw [show 2 * p = (2 : ℝ) * p by rfl, Real.rpow_mul (norm_nonneg z), Real.rpow_two, h2V,
      Real.mul_rpow two_pos.le hV_nn]
  have hrpow_eq : (‖z‖ ^ 2) ^ (1 - p) = (2 : ℝ) ^ (1 - p) * V ^ (1 - p) := by
    rw [h2V, Real.mul_rpow two_pos.le hV_nn]
  have h2pow : (2 : ℝ) ^ p * (2 : ℝ) ^ (1 - p) = 2 := by
    rw [← Real.rpow_add two_pos, add_sub_cancel, Real.rpow_one]
  have hcoeff_pos : 0 < 1 / (2 * p * η * Tm) * Real.exp (‖z‖ ^ (2 * p)) := by positivity
  rw [inner_neg_right, algSlidingTerm_def, real_inner_smul_right]
  have hmul := mul_le_mul_of_nonneg_left (rpow_norm_sq_le_inner_sigVec hp0 hp1 z) hcoeff_pos.le
  have hrew : 1 / (2 * p * η * Tm) * Real.exp (‖z‖ ^ (2 * p)) * (‖z‖ ^ 2) ^ (1 - p) =
      (1 / ((2 : ℝ) ^ p * p * (η * Tm))) * Real.exp ((2 : ℝ) ^ p * V ^ p) * V ^ (1 - p) := by
    rw [hexp_eq, hrpow_eq,
      show 2 * p * η * Tm = ((2 : ℝ) ^ p * (2 : ℝ) ^ (1 - p)) * p * η * Tm by rw [h2pow]]
    field_simp [(Real.rpow_pos_of_pos two_pos p).ne', hp0.ne', hη0.ne', hTm.ne',
      (Real.rpow_pos_of_pos two_pos (1 - p)).ne']
  linarith

/-- Time derivative of the sliding-mode Lyapunov function `V_{s,i}(t) = ‖s_i(t)‖^2 / 2` and its
unilateral exponential-power upper bound on `(0, ∞)`. -/
theorem alg1_sliding_lyapunov_deriv_le {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ψ Ψ : Fin N → ℝ}
    (hf : ∀ i : Fin N, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i))
    {η p Tm c : ℝ} (hη0 : 0 < η) (hp0 : 0 < p) (hp1 : p < 1 / 2) (hTm : 0 < Tm)
    {x s : Fin N → ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsAlg1Sol A g η p Tm c x s) (i : Fin N) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ ‖s i τ‖ ^ 2 / 2) ⟪s i t, -algSlidingTerm η p Tm (s i t)⟫ t ∧
      ⟪s i t, -algSlidingTerm η p Tm (s i t)⟫ ≤
        -(1 / ((2 : ℝ) ^ p * p * (η * Tm))) *
          Real.exp ((2 : ℝ) ^ p * (‖s i t‖ ^ 2 / 2) ^ p) * (‖s i t‖ ^ 2 / 2) ^ (1 - p) :=
  ⟨hasDerivAt_half_norm_sq (alg1_hasDerivAt_sliding hf hp0 hp1 hsol i ht),
    sliding_inner_le_expPow hη0 hp0 hp1 hTm (s i t)⟩

/-- Every sliding variable `s_i(t)` reaches `0` by the predefined time `η * Tm` and remains `0`
for all `t ≥ η * Tm`, unconditional on the consensus gain `c`. -/
theorem alg1_sliding_eq_zero {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ψ Ψ : Fin N → ℝ}
    (hf : ∀ i : Fin N, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i))
    {η p Tm c : ℝ} (hη0 : 0 < η) (hp0 : 0 < p) (hp1 : p < 1 / 2) (hTm : 0 < Tm)
    {x s : Fin N → ℝ → EuclideanSpace ℝ (Fin n)} (hsol : IsAlg1Sol A g η p Tm c x s) :
    (∀ i : Fin N, ∀ t ≥ η * Tm, s i t = 0) ∧
      (∀ i : Fin N, Tendsto (s i) (𝓝 (η * Tm)) (𝓝 0)) := by
  obtain ⟨_, hs_cont, _, _⟩ := isAlg1Sol_def A g η p Tm c x s ▸ hsol
  have hzero : ∀ i : Fin N, ∀ t ≥ η * Tm, s i t = 0 := fun i t ht ↦ by
    have hv_cont : ContinuousOn (fun τ ↦ ‖s i τ‖ ^ 2 / 2) (Ici 0) :=
      ((continuous_norm.pow 2).div_const 2).comp_continuousOn (hs_cont i)
    have hdec := eq_zero_of_expPow_deriv_le (α := (2 : ℝ) ^ p) (p := p) (Tm := η * Tm) (t₀ := 0)
      (mul_pos hη0 hTm) (Real.rpow_pos_of_pos two_pos p) hp0 hv_cont (fun _ _ ↦ by positivity)
      (fun τ hτ _ ↦ ⟨_, (alg1_sliding_lyapunov_deriv_le hf hη0 hp0 hp1 hTm hsol i hτ).1,
        (alg1_sliding_lyapunov_deriv_le hf hη0 hp0 hp1 hTm hsol i hτ).2⟩)
    have hv0 : ‖s i t‖ ^ 2 / 2 = 0 := hdec.2 t (by linarith)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  refine ⟨hzero, fun i ↦ ?_⟩
  simpa only [hzero i (η * Tm) le_rfl] using
    ((hs_cont i).continuousAt (Ici_mem_nhds (mul_pos hη0 hTm))).tendsto

private lemma alg1Coupling_term_skew {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hsymm : A.IsSymm)
    (p : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin n)) (i j : Fin N) :
    (Real.exp ((A j i * ‖x j - x i‖ ^ 2) ^ p) * A j i ^ (1 - p)) •
        sigVec (1 - 2 * p) (x j - x i) =
      -((Real.exp ((A i j * ‖x i - x j‖ ^ 2) ^ p) * A i j ^ (1 - p)) •
        sigVec (1 - 2 * p) (x i - x j)) := by
  rw [hsymm.apply i j, norm_sub_rev (x j) (x i), show x j - x i = -(x i - x j) by abel,
    sigVec_neg, smul_neg]

private lemma sum_intervalIntegral_eq {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Finset ι) {f : ι → ℝ → E} {a b : ℝ} (hf : ∀ i ∈ u, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun τ ↦ ∑ i ∈ u, f i τ) volume a b ∧
      ∑ i ∈ u, (∫ τ in a..b, f i τ) = ∫ τ in a..b, ∑ i ∈ u, f i τ := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    obtain ⟨hint_s, heq_s⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hj_int := hf j (Finset.mem_insert_self j s)
    simp_rw [Finset.sum_insert hj]
    exact ⟨hj_int.add hint_s, by rw [heq_s, intervalIntegral.integral_add hj_int hint_s]⟩

/-- Conservation of gradient sum relative to sliding variables: on an undirected weighted graph,
`\sum_i g_i(x_i(t)) = \sum_i s_i(t)` for all `t ≥ 0`. -/
theorem alg1_sum_grad_eq_sum_sliding {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsUndirectedConnectedWeight A)
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {η p Tm c : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1 / 2) {x s : Fin N → ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsAlg1Sol A g η p Tm c x s) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i : Fin N, g i (x i t) = ∑ i : Fin N, s i t := by
  obtain ⟨hx_cont, _, hs_eq, _⟩ := isAlg1Sol_def A g η p Tm c x s ▸ hsol
  have hsymm := (isUndirectedConnectedWeight_iff.mp hA).2.2.1
  set K : ℝ := 2 * c / (p * (1 - η) * Tm)
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      IntervalIntegrable (fun τ ↦ K • alg1Coupling A p (fun j ↦ x j τ) i) volume 0 t :=
    fun i _ ↦ (((continuousOn_alg1Coupling A hp0 hp1 hx_cont i).const_smul K).mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have hsum_s : ∑ i : Fin N, s i t = (∑ i : Fin N, g i (x i t)) +
      ∑ i : Fin N, ∫ τ in (0 : ℝ)..t, K • alg1Coupling A p (fun j ↦ x j τ) i := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ hs_eq i t ht
  have hsum_zero : ∀ τ : ℝ, ∑ i : Fin N, K • alg1Coupling A p (fun j ↦ x j τ) i = 0 := fun τ ↦ by
    rw [← Finset.smul_sum]
    have h0 : ∑ i : Fin N, alg1Coupling A p (fun j ↦ x j τ) i = 0 := by
      simp_rw [alg1Coupling_def]
      exact sum_odd_coupling_eq_zero (alg1Coupling_term_skew hsymm p (fun j ↦ x j τ))
    rw [h0, smul_zero]
  rw [hsum_s, (sum_intervalIntegral_eq Finset.univ hint).2]; simp [hsum_zero]

/-- Zero-gradient-sum manifold invariance: on an undirected connected weighted graph with strongly
convex smooth local costs, `\sum_i g_i(x_i(t)) = 0` for all `t ≥ η * Tm`. -/
theorem alg1_zero_gradient_sum {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsUndirectedConnectedWeight A) {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ψ Ψ : Fin N → ℝ}
    (hf : ∀ i : Fin N, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i))
    {η p Tm c : ℝ} (hη0 : 0 < η) (hp0 : 0 < p) (hp1 : p < 1 / 2) (hTm : 0 < Tm)
    {x s : Fin N → ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsAlg1Sol A g η p Tm c x s) {t : ℝ} (ht : η * Tm ≤ t) :
    ∑ i : Fin N, g i (x i t) = 0 := by
  rw [alg1_sum_grad_eq_sum_sliding hA hp0 hp1 hsol ((mul_pos hη0 hTm).le.trans ht)]
  exact Finset.sum_eq_zero fun i _ ↦ (alg1_sliding_eq_zero hf hη0 hp0 hp1 hTm hsol).1 i t ht

/-! ### 3. Step 2: Bregman Lyapunov Function and Repaired Convergence Theorem (L759–853) -/

/-- Aggregate Bregman divergence Lyapunov function
`V(x) = \sum_{i=1}^N (f_i(x^*) - f_i(x_i) - \langle g_i(x_i), x^* - x_i \rangle)`. -/
def alg1Lyapunov {N n : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) (x : Fin N → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin N, (f i xStar - f i (x i) - ⟪g i (x i), xStar - x i⟫)

/-- Defining formula for `alg1Lyapunov`. -/
theorem alg1Lyapunov_def {N n : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) (x : Fin N → EuclideanSpace ℝ (Fin n)) :
    alg1Lyapunov f g xStar x =
      ∑ i : Fin N, (f i xStar - f i (x i) - ⟪g i (x i), xStar - x i⟫) := by rfl

/-- Strong-convexity quadratic lower bound on `alg1Lyapunov`:
`\sum_i (\psi_i / 2) ‖x_i - x^*‖^2 \le V(x)`. -/
theorem alg1Lyapunov_ge_sum_norm_sq {N n : ℕ} {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ψ Ψ : Fin N → ℝ}
    (hf : ∀ i : Fin N, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i))
    (xStar : EuclideanSpace ℝ (Fin n)) (x : Fin N → EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin N, ψ i / 2 * ‖x i - xStar‖ ^ 2 ≤ alg1Lyapunov f g xStar x := by
  rw [alg1Lyapunov_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  obtain ⟨_, _, _, hconv, hsmooth⟩ := isStronglyConvexSmoothCost_iff.mp (hf i)
  have h := hconv.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt (x i)) xStar
  rw [norm_sub_rev xStar (x i)] at h; linarith

/-- On the zero-gradient-sum manifold `\sum_i g_i(x_i) = 0`, `alg1Lyapunov` is bounded above by
the centered consensus error `(\bar{\Psi} / 2) \sum_i ‖x_i - \bar{x}‖^2`. -/
theorem alg1Lyapunov_le_centered_norm_sq {N n : ℕ} {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ψ Ψ : Fin N → ℝ}
    (hf : ∀ i : Fin N, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i))
    {xStar : EuclideanSpace ℝ (Fin n)} (hopt : IsGlobalOptTimeInvariant f xStar)
    {x : Fin N → EuclideanSpace ℝ (Fin n)} (hzero : ∑ i : Fin N, g i (x i) = 0) :
    alg1Lyapunov f g xStar x ≤
      maxParam Ψ / 2 * ∑ i : Fin N, ‖x i - (N : ℝ)⁻¹ • ∑ k : Fin N, x k‖ ^ 2 := by
  let xBar : EuclideanSpace ℝ (Fin n) := (N : ℝ)⁻¹ • ∑ k : Fin N, x k
  have hcmp : alg1Lyapunov f g xStar x ≤ alg1Lyapunov f g xBar x := by
    have hsub : alg1Lyapunov f g xBar x - alg1Lyapunov f g xStar x =
        (∑ i : Fin N, f i xBar) - (∑ i : Fin N, f i xStar) -
          ⟪∑ i : Fin N, g i (x i), xBar - xStar⟫ := by
      rw [alg1Lyapunov_def, alg1Lyapunov_def, ← Finset.sum_sub_distrib, sum_inner]
      have hterm : ∀ i : Fin N,
          (f i xBar - f i (x i) - ⟪g i (x i), xBar - x i⟫) -
            (f i xStar - f i (x i) - ⟪g i (x i), xStar - x i⟫) =
          (f i xBar - f i xStar) - ⟪g i (x i), xBar - xStar⟫ := fun i ↦ by
        rw [show (f i xBar - f i (x i) - ⟪g i (x i), xBar - x i⟫) -
            (f i xStar - f i (x i) - ⟪g i (x i), xStar - x i⟫) =
          (f i xBar - f i xStar) - (⟪g i (x i), xBar - x i⟫ - ⟪g i (x i), xStar - x i⟫) by ring,
          ← inner_sub_right, show xBar - x i - (xStar - x i) = xBar - xStar by abel]
      simp_rw [hterm, Finset.sum_sub_distrib]
    rw [hzero, inner_zero_left, sub_zero] at hsub
    linarith [isGlobalOptTimeInvariant_iff.mp hopt xBar]
  refine hcmp.trans ?_
  rw [alg1Lyapunov_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  obtain ⟨_, _, _, _, hsmooth⟩ := isStronglyConvexSmoothCost_iff.mp (hf i)
  have hup := hsmooth.apply_le_add_inner_add_div_norm_sq (x i) xBar
  rw [norm_sub_rev xBar (x i)] at hup
  linarith [mul_le_mul_of_nonneg_right
    (show Ψ i / 2 ≤ maxParam Ψ / 2 by linarith [le_maxParam Ψ i]) (sq_nonneg ‖x i - xBar‖)]

/-- Closed-loop time derivative of `alg1Lyapunov` for `t > η * Tm` and its upper bound by the
weighted edge sum of `\exp((a_{ij} ‖x_i - x_j‖^2)^p) (a_{ij} ‖x_i - x_j‖^2)^{1-p}`. -/
theorem alg1_lyapunov_deriv_le_edge_sum {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsUndirectedConnectedWeight A) {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ψ Ψ : Fin N → ℝ}
    (hf : ∀ i : Fin N, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i))
    (xStar : EuclideanSpace ℝ (Fin n)) {η p Tm c : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hp0 : 0 < p)
    (hp1 : p < 1 / 2) (hTm : 0 < Tm) (hc : 0 ≤ c) {x s : Fin N → ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsAlg1Sol A g η p Tm c x s) {t : ℝ} (ht : η * Tm < t) :
    ∃ v' : ℝ, HasDerivAt (fun τ ↦ alg1Lyapunov f g xStar (fun i ↦ x i τ)) v' t ∧
      v' ≤ -(c / (p * (1 - η) * Tm)) * ∑ i : Fin N, ∑ j : Fin N,
        Real.exp ((A i j * ‖x i t - x j t‖ ^ 2) ^ p) *
          (A i j * ‖x i t - x j t‖ ^ 2) ^ (1 - p) := by
  obtain ⟨_, hnn, hsymm, _⟩ := isUndirectedConnectedWeight_iff.mp hA
  obtain ⟨_, _, _, hx_ode⟩ := isAlg1Sol_def A g η p Tm c x s ▸ hsol
  have ht_pos : 0 < t := (mul_pos hη0 hTm).trans ht
  have hs0 : ∀ i : Fin N, s i t = 0 :=
    fun i ↦ (alg1_sliding_eq_zero hf hη0 hp0 hp1 hTm hsol).1 i t ht.le
  set K : ℝ := 2 * c / (p * (1 - η) * Tm)
  let F : Fin N → Fin N → EuclideanSpace ℝ (Fin n) := fun i j ↦
    (Real.exp ((A i j * ‖x i t - x j t‖ ^ 2) ^ p) * A i j ^ (1 - p)) •
      sigVec (1 - 2 * p) (x i t - x j t)
  have hterm_deriv : ∀ i : Fin N,
      HasDerivAt (fun τ ↦ f i xStar - f i (x i τ) - ⟪g i (x i τ), xStar - x i τ⟫)
        (-K * ∑ j : Fin N, ⟪x i t - xStar, F i j⟫) t := fun i ↦ by
    obtain ⟨dx, hdx, hHdx⟩ := hx_ode i t ht_pos
    rw [hs0 i, algSlidingTerm_zero, zero_add] at hHdx
    obtain ⟨_, _, _, _, hsmooth⟩ := isStronglyConvexSmoothCost_iff.mp (hf i)
    have hdf : HasDerivAt (fun τ ↦ f i (x i τ)) ⟪g i (x i t), dx⟫ t :=
      (hsmooth.hasFDerivAt (x i t)).comp_hasDerivAt t hdx
    have hdg : HasDerivAt (fun τ ↦ g i (x i τ)) (fderiv ℝ (g i) (x i t) dx) t :=
      ((differentiable_grad_of_isStronglyConvexSmoothCost (hf i) (x i t)).hasFDerivAt)
        |>.comp_hasDerivAt t hdx
    refine (((hasDerivAt_const t (f i xStar)).sub hdf).sub
      (hdg.inner ℝ (hdx.const_sub xStar))).congr_deriv ?_
    have h1 : ⟪g i (x i t), -dx⟫ = -⟪g i (x i t), dx⟫ := inner_neg_right _ _
    have h2 : ⟪alg1Coupling A p (fun j ↦ x j t) i, xStar - x i t⟫ =
        -∑ j : Fin N, ⟪x i t - xStar, F i j⟫ := by
      rw [show xStar - x i t = -(x i t - xStar) by abel, inner_neg_right,
        real_inner_comm (x i t - xStar) _, alg1Coupling_def, inner_sum]
    rw [hHdx, inner_neg_left, real_inner_smul_left, h1, h2]; ring
  refine ⟨_, by simp_rw [alg1Lyapunov_def]; exact HasDerivAt.fun_sum fun i _ ↦ hterm_deriv i, ?_⟩
  have hskew : ∀ i j : Fin N, F j i = -F i j := alg1Coupling_term_skew hsymm p (fun k ↦ x k t)
  have hstar_zero : ∑ i : Fin N, ∑ j : Fin N, ⟪xStar, F i j⟫ = 0 := by
    simp_rw [← inner_sum]; rw [sum_odd_coupling_eq_zero hskew, inner_zero_right]
  have hsym_id : ∑ i : Fin N, ∑ j : Fin N, ⟪x i t - xStar, F i j⟫ =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, ⟪x i t - x j t, F i j⟫ := by
    have hlhs : ∑ i : Fin N, ∑ j : Fin N, ⟪x i t - xStar, F i j⟫ =
        (∑ i : Fin N, ∑ j : Fin N, ⟪x i t, F i j⟫) -
          ∑ i : Fin N, ∑ j : Fin N, ⟪xStar, F i j⟫ := by
      simp only [inner_sub_left, Finset.sum_sub_distrib]
    rw [hlhs, hstar_zero, sub_zero, sum_inner_odd_coupling_eq_half (fun i ↦ x i t) hskew]
  rw [← Finset.mul_sum, hsym_id,
    show -K * (1 / 2 * ∑ i : Fin N, ∑ j : Fin N, ⟪x i t - x j t, F i j⟫) =
      -(c / (p * (1 - η) * Tm)) * ∑ i : Fin N, ∑ j : Fin N, ⟪x i t - x j t, F i j⟫ by
      dsimp only [K]; ring]
  have hpref_nn : 0 ≤ c / (p * (1 - η) * Tm) :=
    div_nonneg hc (mul_nonneg (mul_nonneg hp0.le (by linarith)) hTm.le)
  have hsum_ge : ∑ i : Fin N, ∑ j : Fin N, Real.exp ((A i j * ‖x i t - x j t‖ ^ 2) ^ p) *
        (A i j * ‖x i t - x j t‖ ^ 2) ^ (1 - p) ≤
      ∑ i : Fin N, ∑ j : Fin N, ⟪x i t - x j t, F i j⟫ :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
      dsimp only [F]
      rw [real_inner_smul_right, Real.mul_rpow (hnn i j) (sq_nonneg _) (z := 1 - p), mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (rpow_norm_sq_le_inner_sigVec hp0 hp1 (x i t - x j t)) (Real.rpow_nonneg (hnn i j) _))
        (Real.exp_pos _).le
  linarith [mul_le_mul_of_nonneg_left hsum_ge hpref_nn]

private lemma double_sum_eq_two_mul_posEdges {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsUndirectedConnectedWeight A) (x : Fin N → EuclideanSpace ℝ (Fin n))
    (G : ℝ → ℝ) (hG0 : G 0 = 0) :
    ∑ i : Fin N, ∑ j : Fin N, G (A i j * ‖x i - x j‖ ^ 2) =
      (by classical
        exact 2 * ∑ e ∈ Finset.univ.filter (fun e : Fin N × Fin N ↦ e.1 < e.2 ∧ 0 < A e.1 e.2),
          G (A e.1 e.2 * ‖x e.1 - x e.2‖ ^ 2)) := by
  classical
  obtain ⟨hdiag, hnn, hsymm, _⟩ := isUndirectedConnectedWeight_iff.mp hA
  let u : Fin N × Fin N → ℝ := fun e ↦ A e.1 e.2 * ‖x e.1 - x e.2‖ ^ 2
  let Spos := Finset.univ.filter fun e : Fin N × Fin N ↦ e.1 < e.2 ∧ 0 < A e.1 e.2
  let Sneg := Finset.univ.filter fun e : Fin N × Fin N ↦ e.2 < e.1 ∧ 0 < A e.1 e.2
  have hdisj : Disjoint Spos Sneg := Finset.disjoint_filter.mpr fun e _ h1 h2 ↦ lt_asymm h1.1 h2.1
  have htot : ∑ i : Fin N, ∑ j : Fin N, G (u (i, j)) = ∑ e ∈ Spos ∪ Sneg, G (u e) := by
    rw [← Fintype.sum_prod_type (f := fun e : Fin N × Fin N ↦ G (u e))]
    refine (Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_).symm
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Spos, Sneg,
      not_or, not_and] at he
    have hu0 : u e = 0 := by
      rcases lt_trichotomy e.1 e.2 with hlt | heq | hgt
      · simp [u, le_antisymm (not_lt.mp (he.1 hlt)) (hnn e.1 e.2)]
      · simp [u, heq, hdiag]
      · simp [u, le_antisymm (not_lt.mp (he.2 hgt)) (hnn e.1 e.2)]
    rw [hu0, hG0]
  have hswap : ∑ e ∈ Sneg, G (u e) = ∑ e ∈ Spos, G (u e) :=
    Finset.sum_bij (fun e _ ↦ e.swap)
      (fun e he ↦ by
        obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp he
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, h1, by simpa [hsymm.apply e.2 e.1] using h2⟩)
      (fun a _ b _ hab ↦ Prod.swap_injective hab)
      (fun e he ↦ ⟨e.swap, by
        obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp he
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, h1, by simpa [hsymm.apply e.2 e.1] using h2⟩,
        Prod.swap_swap e⟩)
      (fun e _ ↦ by
        dsimp only [u, Prod.fst_swap, Prod.snd_swap]; rw [hsymm.apply e.2 e.1, norm_sub_rev])
  rw [htot, Finset.sum_union hdisj, hswap, two_mul]

/-- Sharp repaired predefined-time convergence theorem for the predefined-time zero-gradient-sum
dynamics: on an undirected connected weighted graph with `N ≥ 2` agents and strongly convex smooth
costs, if `0 < η < 1`, `0 < p < 1 / 2`, `Tm > 0`, and
`c ≥ kappaFactor (undirectedEdgeCount A) p * (maxParam Ψ / (4 * A.algebraicConnectivity))`, then
every solution `IsAlg1Sol A g η p Tm c x s` reaches the global minimizer `x^*` by time `Tm` and
satisfies `AchievesPredefinedTimeOpt x (fun _ ↦ xStar) Tm`. -/
theorem theorem_PT_Algorithm_repaired {N n : ℕ} (hN : 2 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsUndirectedConnectedWeight A)
    {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ψ Ψ : Fin N → ℝ}
    (hf : ∀ i : Fin N, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i))
    {xStar : EuclideanSpace ℝ (Fin n)} (hopt : IsGlobalOptTimeInvariant f xStar)
    {η p Tm c : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hp0 : 0 < p) (hp1 : p < 1 / 2) (hTm : 0 < Tm)
    (hc : kappaFactor (undirectedEdgeCount A) p *
      (maxParam Ψ / (4 * A.algebraicConnectivity)) ≤ c)
    {x s : Fin N → ℝ → EuclideanSpace ℝ (Fin n)} (hsol : IsAlg1Sol A g η p Tm c x s) :
    (∀ i : Fin N, ∀ t ≥ Tm, x i t = xStar) ∧ AchievesPredefinedTimeOpt x (fun _ ↦ xStar) Tm := by
  classical
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  obtain ⟨_, hnn, hsymm, hconn⟩ := isUndirectedConnectedWeight_iff.mp hA
  obtain ⟨hx_cont, _, _, _⟩ := isAlg1Sol_def A g η p Tm c x s ▸ hsol
  have hlam2 : 0 < A.algebraicConnectivity :=
    hsymm.algebraicConnectivity_pos_of_connected hnn hconn
  have hΨmax : 0 < maxParam Ψ :=
    (isStronglyConvexSmoothCost_iff.mp (hf ⟨0, by omega⟩)).2.1.trans_le
      (le_maxParam Ψ ⟨0, by omega⟩)
  set E : ℕ := undirectedEdgeCount A
  have hE1 : 1 ≤ E := undirectedEdgeCount_pos hN hA
  have hE_pos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE1
  have hκ_pos : 0 < kappaFactor E p := kappaFactor_pos E hp0
  have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) hc
  set γ : ℝ := 4 * A.algebraicConnectivity / maxParam Ψ
  have hγ : 0 < γ := by positivity
  set t₀ : ℝ := η * Tm
  set T_c : ℝ := (1 - η) * Tm
  have hTc : 0 < T_c := mul_pos (by linarith) hTm
  let v : ℝ → ℝ := fun τ ↦ alg1Lyapunov f g xStar (fun i ↦ x i τ)
  have hv_cont : ContinuousOn v (Ici t₀) := by
    have hstate : Continuous (alg1Lyapunov f g xStar) := by
      rw [funext (alg1Lyapunov_def f g xStar)]
      have hi : ∀ i : Fin N, Continuous (fun y : Fin N → EuclideanSpace ℝ (Fin n) ↦
          f i xStar - f i (y i) - ⟪g i (y i), xStar - y i⟫) := fun i ↦ by
        obtain ⟨_, _, _, _, hsmooth⟩ := isStronglyConvexSmoothCost_iff.mp (hf i)
        exact (continuous_const.sub (hsmooth.continuous.comp (continuous_apply i))).sub
          ((hsmooth.continuous_grad.comp (continuous_apply i)).inner
            (continuous_const.sub (continuous_apply i)))
      fun_prop
    exact (hstate.comp_continuousOn (continuousOn_pi.mpr hx_cont)).mono
      (Ici_subset_Ici.mpr (mul_pos hη0 hTm).le)
  have hv_nn : ∀ τ ≥ t₀, 0 ≤ v τ := fun τ _ ↦ (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (half_pos (isStronglyConvexSmoothCost_iff.mp (hf i)).1).le (sq_nonneg _)).trans
      (alg1Lyapunov_ge_sum_norm_sq hf xStar (fun i ↦ x i τ))
  have hv_deriv : ∀ t > t₀, 0 < v t → ∃ v', HasDerivAt v v' t ∧
      v' ≤ -(1 / T_c) * ODE.timeScalePsi (repairedExpPowTimeScale E γ p) (v t) := by
    intro t ht hvt
    obtain ⟨v', hvd, hvle⟩ :=
      alg1_lyapunov_deriv_le_edge_sum hA hf xStar hη0 hη1 hp0 hp1 hTm hc_pos.le hsol ht
    refine ⟨v', hvd, hvle.trans ?_⟩
    let Spos := Finset.univ.filter fun e : Fin N × Fin N ↦ e.1 < e.2 ∧ 0 < A e.1 e.2
    have hcard : Spos.card = E := (undirectedEdgeCount_def A).symm
    have hSne : Spos.Nonempty := Finset.card_pos.mp (hcard ▸ hE1)
    let u : Fin N × Fin N → ℝ := fun e ↦ A e.1 e.2 * ‖x e.1 t - x e.2 t‖ ^ 2
    have hd1 := double_sum_eq_two_mul_posEdges hA (fun i ↦ x i t)
      (fun r ↦ Real.exp (r ^ p) * r ^ (1 - p))
      (by simp [Real.zero_rpow (by linarith : (1 - p : ℝ) ≠ 0)])
    have hd2 := double_sum_eq_two_mul_posEdges hA (fun i ↦ x i t) (fun r ↦ r) rfl
    set S_edge : ℝ := ∑ e ∈ Spos, u e
    have hV_le := alg1Lyapunov_le_centered_norm_sq hf hopt
      (alg1_zero_gradient_sum hA hf hη0 hp0 hp1 hTm hsol ht.le)
    have hray := sum_weight_norm_sub_sq_ge_two_mul_algConn hnn (fun i ↦ x i t)
    rw [hd2] at hray
    have hγv_le : γ / 2 * v t ≤ S_edge := by
      have h2 := mul_le_mul_of_nonneg_left hV_le
        (div_nonneg (mul_nonneg two_pos.le hlam2.le) hΨmax.le)
      have h3 : (2 * A.algebraicConnectivity / maxParam Ψ) *
          (maxParam Ψ / 2 * ∑ i : Fin N, ‖x i t - (N : ℝ)⁻¹ • ∑ k : Fin N, x k t‖ ^ 2) =
          A.algebraicConnectivity *
            ∑ i : Fin N, ‖x i t - (N : ℝ)⁻¹ • ∑ k : Fin N, x k t‖ ^ 2 := by
        field_simp [hΨmax.ne']
      rw [show γ / 2 = 2 * A.algebraicConnectivity / maxParam Ψ by dsimp only [γ]; ring]
      change v t ≤ _ at hV_le; linarith
    have hγv_pos : 0 < γ / 2 * v t := mul_pos (half_pos hγ) hvt
    have hps := sum_exp_rpow_mul_rpow_ge Spos hSne (u := u)
      (fun e _ ↦ mul_nonneg (hnn e.1 e.2) (sq_nonneg _)) hp0 (by linarith)
    rw [hcard] at hps
    have hmono : (γ / 2 * v t) ^ (1 - p) *
          (1 + (E : ℝ) ^ p * (Real.exp ((γ * v t / (2 * (E : ℝ))) ^ p) - 1)) ≤
        S_edge ^ (1 - p) * (1 + (E : ℝ) ^ p * (Real.exp ((S_edge / (E : ℝ)) ^ p) - 1)) := by
      refine mul_le_mul (Real.rpow_le_rpow hγv_pos.le hγv_le (by linarith)) ?_
        (by
          have hexp1 : 0 ≤ Real.exp ((γ * v t / (2 * (E : ℝ))) ^ p) - 1 :=
            sub_nonneg.mpr (Real.one_le_exp (Real.rpow_nonneg (by positivity) _))
          positivity)
        (Real.rpow_nonneg (hγv_pos.le.trans hγv_le) _)
      have hdiv : γ * v t / (2 * (E : ℝ)) ≤ S_edge / (E : ℝ) := by
        rw [show γ * v t / (2 * (E : ℝ)) = (γ / 2 * v t) / (E : ℝ) by ring]
        exact div_le_div_of_nonneg_right hγv_le hE_pos.le
      have hexp_le : Real.exp ((γ * v t / (2 * (E : ℝ))) ^ p) ≤
          Real.exp ((S_edge / (E : ℝ)) ^ p) :=
        Real.exp_le_exp.mpr (Real.rpow_le_rpow (by positivity) hdiv hp0.le)
      linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hexp_le 1)
        (Real.rpow_nonneg hE_pos.le p)]
    have hc_γ : kappaFactor E p ≤ c * γ := by
      have hmul := mul_le_mul_of_nonneg_right hc hγ.le
      rwa [show kappaFactor E p * (maxParam Ψ / (4 * A.algebraicConnectivity)) * γ =
        kappaFactor E p by dsimp only [γ]; field_simp [hΨmax.ne', hlam2.ne']] at hmul
    have hγ_pow : 2 * (γ / 2) ^ (1 - p) * (γ / 2) ^ p = γ := by
      rw [mul_assoc, ← Real.rpow_add (half_pos hγ), sub_add_cancel, Real.rpow_one]; ring
    have hpsi : -(1 / T_c) * ODE.timeScalePsi (repairedExpPowTimeScale E γ p) (v t) =
        -(kappaFactor E p / (p * (γ / 2) ^ p * T_c)) * ((v t) ^ (1 - p) *
          (1 + (E : ℝ) ^ p * (Real.exp ((γ * v t / (2 * (E : ℝ))) ^ p) - 1))) := by
      rw [ODE.timeScalePsi_of_pos hvt, repairedExpPowTimeScale_def, inv_div]
      field_simp [hTc.ne', hκ_pos.ne', hp0.ne', (Real.rpow_pos_of_pos (half_pos hγ) p).ne']
    rw [hd1, hpsi]
    set B : ℝ := (v t) ^ (1 - p) *
      (1 + (E : ℝ) ^ p * (Real.exp ((γ * v t / (2 * (E : ℝ))) ^ p) - 1))
    have hB_pos : 0 < B := by
      have hexp1 : 0 ≤ Real.exp ((γ * v t / (2 * (E : ℝ))) ^ p) - 1 :=
        sub_nonneg.mpr (Real.one_le_exp (Real.rpow_nonneg (by positivity) _))
      exact mul_pos (Real.rpow_pos_of_pos hvt _) (by positivity)
    have hstep1 : 2 * (γ / 2) ^ (1 - p) * B ≤
        2 * ∑ e ∈ Spos, Real.exp (u e ^ p) * u e ^ (1 - p) := by
      have hm := hmono.trans hps; rw [Real.mul_rpow (half_pos hγ).le hvt.le, mul_assoc] at hm
      linarith
    have hcoeff_le : kappaFactor E p / (p * (γ / 2) ^ p * T_c) ≤
        (c / (p * T_c)) * (2 * (γ / 2) ^ (1 - p)) := by
      rw [div_le_iff₀ (mul_pos (mul_pos hp0 (Real.rpow_pos_of_pos (half_pos hγ) p)) hTc)]
      calc kappaFactor E p ≤ c * γ := hc_γ
        _ = c * (2 * (γ / 2) ^ (1 - p) * (γ / 2) ^ p) := by rw [hγ_pow]
        _ = (c / (p * T_c)) * (2 * (γ / 2) ^ (1 - p)) * (p * (γ / 2) ^ p * T_c) := by
            field_simp [hp0.ne', hTc.ne']
    have hprod_le : (kappaFactor E p / (p * (γ / 2) ^ p * T_c)) * B ≤
        (c / (p * T_c)) * (2 * ∑ e ∈ Spos, Real.exp (u e ^ p) * u e ^ (1 - p)) :=
      (mul_le_mul_of_nonneg_right hcoeff_le hB_pos.le).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hstep1 (by positivity))
    dsimp only [T_c, Spos, u] at hprod_le ⊢
    rw [← mul_assoc p (1 - η) Tm] at hprod_le; linarith
  have hv_zero := (ODE.predefinedTime_scalar_decay
    (isTimeScaleFunc_repairedExpPow hE1 hγ hp0) hTc hv_cont hv_nn hv_deriv).2.2.2
  have hx_eq : ∀ i : Fin N, ∀ t ≥ Tm, x i t = xStar := fun i t ht ↦ by
    have hv0 : v t = 0 := hv_zero t (by dsimp only [t₀, T_c]; linarith)
    have hlow := alg1Lyapunov_ge_sum_norm_sq hf xStar (fun j ↦ x j t)
    change ∑ j : Fin N, ψ j / 2 * ‖x j t - xStar‖ ^ 2 ≤ v t at hlow; rw [hv0] at hlow
    have hsum0 : ∑ j : Fin N, ψ j / 2 * ‖x j t - xStar‖ ^ 2 = 0 :=
      le_antisymm hlow (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (half_pos (isStronglyConvexSmoothCost_iff.mp (hf j)).1).le (sq_nonneg _))
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (half_pos (isStronglyConvexSmoothCost_iff.mp (hf j)).1).le (sq_nonneg _)).mp
      hsum0 i (Finset.mem_univ i)
    have hψi : 0 < ψ i / 2 := half_pos (isStronglyConvexSmoothCost_iff.mp (hf i)).1
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith)))
  refine ⟨hx_eq, achievesPredefinedTimeOpt_iff.mpr fun i ↦ ⟨?_, fun t ht ↦ by
    rw [hx_eq i t ht.le, sub_self, norm_zero]⟩⟩
  have hcont_at : ContinuousAt (fun t ↦ ‖x i t - xStar‖) Tm :=
    ((hx_cont i).continuousAt (Ici_mem_nhds hTm)).sub continuousAt_const |>.norm
  simpa only [hx_eq i Tm le_rfl, sub_self, norm_zero] using hcont_at.tendsto

/-- For two agents (`N = 2`), every connected graph has `E = 1` edge and `\kappa(1, p) = 1`, so
the unmodified gain condition `c ≥ \bar{\Psi} / (4 \lambda_2)` yields predefined-time
convergence. -/
theorem theorem_PT_Algorithm_two_agents {n : ℕ} {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsUndirectedConnectedWeight A) {f : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin 2 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ψ Ψ : Fin 2 → ℝ}
    (hf : ∀ i : Fin 2, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i))
    {xStar : EuclideanSpace ℝ (Fin n)} (hopt : IsGlobalOptTimeInvariant f xStar)
    {η p Tm c : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hTm : 0 < Tm) (hc : maxParam Ψ / (4 * A.algebraicConnectivity) ≤ c)
    {x s : Fin 2 → ℝ → EuclideanSpace ℝ (Fin n)} (hsol : IsAlg1Sol A g η p Tm c x s) :
    (∀ i : Fin 2, ∀ t ≥ Tm, x i t = xStar) ∧ AchievesPredefinedTimeOpt x (fun _ ↦ xStar) Tm := by
  classical
  have hE_le : undirectedEdgeCount A ≤ 1 := by
    rw [undirectedEdgeCount_def]
    refine (Finset.card_le_card (s := _) (t := {(0, 1)}) fun ⟨i, j⟩ h ↦ ?_).trans (by simp)
    obtain ⟨_, hij, _⟩ := Finset.mem_filter.mp h; fin_cases i <;> fin_cases j <;> simp_all
  have hE1 : undirectedEdgeCount A = 1 := le_antisymm hE_le (undirectedEdgeCount_pos le_rfl hA)
  refine theorem_PT_Algorithm_repaired le_rfl hA hf hopt hη0 hη1 hp0 hp1 hTm ?_ hsol
  rwa [hE1, kappaFactor_one, one_mul]

private lemma maxParam_div_four_algConn_pos {N n : ℕ} (hN : 2 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsUndirectedConnectedWeight A)
    {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ψ Ψ : Fin N → ℝ}
    (hf : ∀ i : Fin N, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i)) :
    0 < maxParam Ψ / (4 * A.algebraicConnectivity) := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  obtain ⟨_, hnn, hsymm, hconn⟩ := isUndirectedConnectedWeight_iff.mp hA
  have hlam2 : 0 < A.algebraicConnectivity :=
    hsymm.algebraicConnectivity_pos_of_connected hnn hconn
  have hΨmax : 0 < maxParam Ψ :=
    (isStronglyConvexSmoothCost_iff.mp (hf ⟨0, by omega⟩)).2.1.trans_le
      (le_maxParam Ψ ⟨0, by omega⟩)
  positivity

/-- Logarithmic gain corollary: `c ≥ (1 + p \log E) \bar{\Psi} / (4 \lambda_2)` suffices for
predefined-time convergence of the predefined-time zero-gradient-sum dynamics. -/
theorem theorem_PT_Algorithm_of_log_gain {N n : ℕ} (hN : 2 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsUndirectedConnectedWeight A)
    {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ψ Ψ : Fin N → ℝ}
    (hf : ∀ i : Fin N, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i))
    {xStar : EuclideanSpace ℝ (Fin n)} (hopt : IsGlobalOptTimeInvariant f xStar)
    {η p Tm c : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hp0 : 0 < p) (hp1 : p < 1 / 2) (hTm : 0 < Tm)
    (hc : (1 + p * Real.log (undirectedEdgeCount A : ℝ)) *
      (maxParam Ψ / (4 * A.algebraicConnectivity)) ≤ c)
    {x s : Fin N → ℝ → EuclideanSpace ℝ (Fin n)} (hsol : IsAlg1Sol A g η p Tm c x s) :
    (∀ i : Fin N, ∀ t ≥ Tm, x i t = xStar) ∧ AchievesPredefinedTimeOpt x (fun _ ↦ xStar) Tm :=
  theorem_PT_Algorithm_repaired hN hA hf hopt hη0 hη1 hp0 hp1 hTm
    ((mul_le_mul_of_nonneg_right (kappaFactor_le_one_add_mul_log (undirectedEdgeCount_pos hN hA)
      hp0) (maxParam_div_four_algConn_pos hN hA hf).le).trans hc) hsol

/-- Power-gain corollary: `c ≥ E^p \bar{\Psi} / (4 \lambda_2)` suffices for predefined-time
convergence of the predefined-time zero-gradient-sum dynamics. -/
theorem theorem_PT_Algorithm_of_rpow_gain {N n : ℕ} (hN : 2 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsUndirectedConnectedWeight A)
    {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ψ Ψ : Fin N → ℝ}
    (hf : ∀ i : Fin N, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i))
    {xStar : EuclideanSpace ℝ (Fin n)} (hopt : IsGlobalOptTimeInvariant f xStar)
    {η p Tm c : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hp0 : 0 < p) (hp1 : p < 1 / 2) (hTm : 0 < Tm)
    (hc : (undirectedEdgeCount A : ℝ) ^ p * (maxParam Ψ / (4 * A.algebraicConnectivity)) ≤ c)
    {x s : Fin N → ℝ → EuclideanSpace ℝ (Fin n)} (hsol : IsAlg1Sol A g η p Tm c x s) :
    (∀ i : Fin N, ∀ t ≥ Tm, x i t = xStar) ∧ AchievesPredefinedTimeOpt x (fun _ ↦ xStar) Tm :=
  theorem_PT_Algorithm_repaired hN hA hf hopt hη0 hη1 hp0 hp1 hTm
    ((mul_le_mul_of_nonneg_right (kappaFactor_le_rpow (undirectedEdgeCount_pos hN hA) hp0)
      (maxParam_div_four_algConn_pos hN hA hf).le).trans hc) hsol

/-! ### 4. Global `C^1` Existence for Quadratic Costs and Star-Graph Witness -/

private def clampBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ) (u : E) : E :=
  if ‖u‖ ≤ r then u else (r / max ‖u‖ 1) • u

private lemma continuous_clampBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ → ℝ} (hr : Continuous r) (hr1 : ∀ t : ℝ, 1 ≤ r t) :
    Continuous (fun p : ℝ × E ↦ clampBall (r p.1) p.2) :=
  Continuous.if_le continuous_snd
    (((hr.comp continuous_fst).div ((continuous_norm.comp continuous_snd).max continuous_const)
      fun p ↦ (lt_of_lt_of_le zero_lt_one (le_max_right ‖p.2‖ 1)).ne').smul continuous_snd)
    (continuous_norm.comp continuous_snd) (hr.comp continuous_fst) fun p hp ↦ by
      rw [hp, max_eq_left (hr1 p.1), div_self (lt_of_lt_of_le zero_lt_one (hr1 p.1)).ne',
        one_smul]

private lemma clampBall_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ}
    {u : E} (hu : ‖u‖ ≤ r) : clampBall r u = u := by
  rw [clampBall, ite_eq_left_iff.mpr fun h ↦ absurd hu h]

private lemma norm_clampBall_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ}
    (hr1 : 1 ≤ r) (u : E) : ‖clampBall r u‖ ≤ r := by
  rw [clampBall]; split_ifs with h
  · exact h
  · have hu1 : 1 < ‖u‖ := hr1.trans_lt (not_le.mp h)
    rw [max_eq_left hu1.le, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (by positivity)]

private lemma exists_pos_smul_clampBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr1 : 1 ≤ r) (u : E) : ∃ μ > (0 : ℝ), u = μ • clampBall r u := by
  rw [clampBall]; split_ifs with h
  · exact ⟨1, zero_lt_one, (one_smul ℝ u).symm⟩
  · have hu1 : 1 < ‖u‖ := hr1.trans_lt (not_le.mp h)
    refine ⟨‖u‖ / r, div_pos (by linarith) (by linarith), ?_⟩
    rw [max_eq_left hu1.le, smul_smul, div_mul_div_cancel₀ (by linarith), div_self (by linarith),
      one_smul]

private lemma exists_c1_sol_of_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : ℝ → E → E}
    (hF_cont : Continuous (fun p : ℝ × E ↦ F p.1 p.2))
    (hF_bdd : ∀ T > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ u : E, ‖F t u‖ ≤ M) (u₀ : E) :
    ∃ u : ℝ → E, u 0 = u₀ ∧ ContinuousOn u (Ici 0) ∧
      ∀ t > (0 : ℝ), HasDerivAt u (F t (u t)) t := by
  obtain ⟨u, hu0, hu_cont, hu_sol⟩ := ODE.exists_isNonautDiffInclusionSolFrom_of_linear_growth
    (F := fun t w ↦ {F t w}) (t₀ := 0) (fun _ _ _ ↦ singleton_nonempty _)
    (fun _ _ _ ↦ convex_singleton _)
    (fun T _ ↦ by
      rw [show {p : (ℝ × E) × E | p.1.1 ∈ Icc 0 T ∧ p.2 ∈ ({F p.1.1 p.1.2} : Set E)} =
          ((fun p : (ℝ × E) × E ↦ p.1.1) ⁻¹' Icc 0 T) ∩
            {p : (ℝ × E) × E | p.2 = F p.1.1 p.1.2} by ext p; simp]
      exact (isClosed_Icc.preimage (continuous_fst.comp continuous_fst)).inter
        (isClosed_eq continuous_snd (hF_cont.comp continuous_fst)))
    (fun T hT ↦ by
      obtain ⟨M, hM0, hM⟩ := hF_bdd T hT
      exact ⟨M, hM0, 0, le_rfl, fun t ht w v hv ↦ by
        rw [mem_singleton_iff] at hv; subst hv; simpa using hM t ht w⟩) u₀
  refine ⟨u, hu0, hu_cont, fun t ht ↦ ?_⟩
  obtain ⟨v, _, hrep, hae⟩ := hu_sol (t + 1) (by linarith)
  have hfg : ContinuousOn (fun s ↦ F s (u s)) (Icc 0 (t + 1)) :=
    hF_cont.comp_continuousOn (continuousOn_id.prodMk (hu_cont.mono Icc_subset_Ici_self))
  have hnhds : Icc 0 (t + 1) ∈ 𝓝 t := Icc_mem_nhds ht (by linarith)
  refine (show HasDerivAt (fun τ ↦ u 0 + ∫ s in (0 : ℝ)..τ, F s (u s)) (F t (u t)) t by
    simpa using (intervalIntegral.integral_hasDerivAt_right
      ((hfg.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc ht.le)
      ⟨Icc 0 (t + 1), hnhds, hfg.aestronglyMeasurable measurableSet_Icc⟩
      (hfg.continuousAt hnhds)).const_add (u 0)).congr_of_eventuallyEq
    (Filter.mem_of_superset hnhds fun τ hτ ↦ ?_)
  change u τ = _; rw [hrep τ hτ]; congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with s hs hsm
  rw [uIoc_of_le hτ.1] at hsm; exact mem_singleton_iff.mp (hs ⟨hsm.1.le, hsm.2.trans hτ.2⟩)

private lemma antitoneOn_of_hasDerivAt_nonpos_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ioo a b, ∃ d, HasDerivAt f d t ∧ d ≤ 0) :
    AntitoneOn f (Icc a b) :=
  antitoneOn_of_deriv_nonpos (convex_Icc a b) hc
    (fun t ht ↦ ((hd t (by rwa [interior_Icc] at ht)).choose_spec.1.differentiableAt)
      |>.differentiableWithinAt)
    (fun t ht ↦ by obtain ⟨d, hdt, hle⟩ := hd t (by rwa [interior_Icc] at ht); rwa [hdt.deriv])

private lemma continuous_algSlidingTerm {n : ℕ} (η : ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (Tm : ℝ) : Continuous (algSlidingTerm (n := n) η p Tm) := by
  rw [funext (algSlidingTerm_def η p Tm)]
  exact (continuous_const.mul (Real.continuous_exp.comp
    (continuous_norm.rpow_const fun _ ↦ Or.inr (mul_nonneg two_pos.le hp0.le)))).smul
    (continuous_sigVec (by linarith))

private lemma norm_sigVec_le {n : ℕ} {α : ℝ} (hα : 0 < α) {R : ℝ} (hR : 0 ≤ R)
    {z : EuclideanSpace ℝ (Fin n)} (hz : ‖z‖ ≤ R) : ‖sigVec α z‖ ≤ Real.sqrt n * R ^ α := by
  have hcoord : ∀ k : Fin n, |z k| ≤ R := fun k ↦
    (Real.norm_eq_abs (z k)).symm.trans_le ((PiLp.norm_apply_le z k).trans hz)
  rw [EuclideanSpace.norm_eq]
  calc Real.sqrt (∑ k : Fin n, ‖sigVec α z k‖ ^ 2)
      ≤ Real.sqrt (∑ _k : Fin n, (R ^ α) ^ 2) :=
        Real.sqrt_le_sqrt <| Finset.sum_le_sum fun k _ ↦ by
          rw [sigVec_apply, Real.norm_eq_abs, ODE.abs_signedRpow hα]
          exact sq_le_sq'
            (by linarith [Real.rpow_nonneg (abs_nonneg (z k)) α, Real.rpow_nonneg hR α])
            (Real.rpow_le_rpow (abs_nonneg _) (hcoord k) hα.le)
    _ = Real.sqrt n * R ^ α := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (Real.rpow_nonneg hR α)]

private lemma exists_sliding_sol {n : ℕ} {η p Tm : ℝ} (hη0 : 0 < η) (hp0 : 0 < p)
    (hp1 : p < 1 / 2) (hTm : 0 < Tm) (s₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ si : ℝ → EuclideanSpace ℝ (Fin n), si 0 = s₀ ∧ ContinuousOn si (Ici 0) ∧
      (∀ t ≥ (0 : ℝ), ‖si t‖ ≤ ‖s₀‖) ∧
      ∀ t > (0 : ℝ), HasDerivAt si (-algSlidingTerm η p Tm (si t)) t := by
  have h12p : 0 < 1 - 2 * p := by linarith
  set R : ℝ := ‖s₀‖ + 1
  have hR1 : 1 ≤ R := by dsimp only [R]; linarith [norm_nonneg s₀]
  let Fs : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun w ↦ -algSlidingTerm η p Tm (clampBall R w)
  have hFs_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ Fs q.2) :=
    ((continuous_algSlidingTerm η hp0 hp1 Tm).comp
      (continuous_clampBall continuous_const (fun _ ↦ hR1))).neg
  set Ms : ℝ := (1 / (2 * p * η * Tm) * Real.exp (R ^ (2 * p))) * (Real.sqrt n * R ^ (1 - 2 * p))
  have hFs_bdd : ∀ w : EuclideanSpace ℝ (Fin n), ‖Fs w‖ ≤ Ms := fun w ↦ by
    have hwR : ‖clampBall R w‖ ≤ R := norm_clampBall_le hR1 w
    dsimp only [Fs]
    rw [norm_neg, algSlidingTerm_def, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (Real.rpow_le_rpow (norm_nonneg _) hwR (by positivity))) (by positivity))
      (norm_sigVec_le h12p (by linarith) hwR) (norm_nonneg _) (by positivity)
  obtain ⟨si, hsi0, hsi_cont, hsi_der⟩ := exists_c1_sol_of_continuous hFs_cont
    (fun _ _ ↦ ⟨Ms, by dsimp only [Ms]; positivity, fun _ _ w ↦ hFs_bdd w⟩) s₀
  have hnorm_le : ∀ t ≥ (0 : ℝ), ‖si t‖ ≤ ‖s₀‖ := fun t ht ↦ by
    have hanti := antitoneOn_of_hasDerivAt_nonpos_Icc (a := 0) (b := t)
      (((continuous_norm.pow 2).div_const 2).comp_continuousOn
        (hsi_cont.mono Icc_subset_Ici_self))
      fun τ hτ ↦ by
        refine ⟨_, hasDerivAt_half_norm_sq (hsi_der τ hτ.1), ?_⟩
        obtain ⟨μ, hμ, hμ_eq⟩ := exists_pos_smul_clampBall hR1 (si τ)
        set w' := clampBall R (si τ); change ⟪si τ, -algSlidingTerm η p Tm w'⟫ ≤ 0
        rw [hμ_eq, inner_neg_right, real_inner_smul_left, algSlidingTerm_def,
          real_inner_smul_right, inner_sigVec h12p]
        exact neg_nonpos.mpr (mul_nonneg hμ.le (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _)))
    have hle : ‖si t‖ ^ 2 / 2 ≤ ‖si 0‖ ^ 2 / 2 := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    rw [hsi0] at hle
    simpa only [Real.sqrt_sq (norm_nonneg _)] using
      Real.sqrt_le_sqrt (by linarith : ‖si t‖ ^ 2 ≤ ‖s₀‖ ^ 2)
  refine ⟨si, hsi0, hsi_cont, hnorm_le, fun t ht ↦ ?_⟩
  have hd := hsi_der t ht; dsimp only [Fs] at hd
  rwa [clampBall_of_le ((hnorm_le t ht.le).trans (by dsimp only [R]; linarith))] at hd

/-- Global `C^1` solution existence for `IsAlg1Sol` on quadratic local costs
`f_i(z) = ‖z - b_i‖^2 / 2` (`g_i(z) = z - b_i`) from every initial state `x₀`. -/
theorem exists_isAlg1Sol_quadratic {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsUndirectedConnectedWeight A) (b x₀ : Fin N → EuclideanSpace ℝ (Fin n))
    {η p Tm c : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hTm : 0 < Tm) (hc : 0 ≤ c) :
    ∃ x s : Fin N → ℝ → EuclideanSpace ℝ (Fin n),
      (∀ i : Fin N, x i 0 = x₀ i) ∧ (∀ i : Fin N, s i 0 = x₀ i - b i) ∧
      IsAlg1Sol A (fun i z ↦ z - b i) η p Tm c x s := by
  have h12p : 0 < 1 - 2 * p := by linarith
  obtain ⟨_, hnn, hsymm, _⟩ := isUndirectedConnectedWeight_iff.mp hA
  choose s hs0 hs_cont hs_le hs_der using
    fun i : Fin N ↦ exists_sliding_sol hη0 hp0 hp1 hTm (x₀ i - b i)
  let State := PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))
  let x₀L : State := WithLp.toLp 2 x₀
  let sTerm : ℝ → State := fun t ↦ WithLp.toLp 2 fun i ↦ algSlidingTerm η p Tm (s i t)
  have hsTerm_cont : ContinuousOn sTerm (Ici 0) :=
    (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun i ↦
      (continuous_algSlidingTerm η hp0 hp1 Tm).comp_continuousOn (hs_cont i))
  set Rs_max : ℝ := ∑ i : Fin N, ‖x₀ i - b i‖ + 1
  set ms : ℝ := (1 / (2 * p * η * Tm) * Real.exp (Rs_max ^ (2 * p))) *
    (Real.sqrt n * Rs_max ^ (1 - 2 * p))
  have hms_nn : 0 ≤ ms := by dsimp only [ms, Rs_max]; positivity
  set Ms : ℝ := Real.sqrt N * ms
  have hMs_nn : 0 ≤ Ms := by positivity
  have hsTerm_bdd : ∀ t ≥ (0 : ℝ), ‖sTerm t‖ ≤ Ms := fun t ht ↦ by
    have hsq : ‖sTerm t‖ ^ 2 ≤ ∑ _i : Fin N, ms ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_le_sum fun i _ ↦ ?_
      have hiR : ‖s i t‖ ≤ Rs_max := (hs_le i t ht).trans
        ((Finset.single_le_sum (fun j _ ↦ norm_nonneg (x₀ j - b j)) (Finset.mem_univ i)).trans
          (by dsimp only [Rs_max]; linarith))
      have hterm_le : ‖(sTerm t).ofLp i‖ ≤ ms := by
        dsimp only [sTerm]
        rw [algSlidingTerm_def, norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (Real.rpow_le_rpow (norm_nonneg _) hiR (by positivity))) (by positivity))
          (norm_sigVec_le h12p ((norm_nonneg _).trans hiR) hiR) (norm_nonneg _) (by positivity)
      exact sq_le_sq' (by linarith [norm_nonneg ((sTerm t).ofLp i)]) hterm_le
    have hsq2 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq hms_nn] at hsq2
  set K : ℝ := 2 * c / (p * (1 - η) * Tm)
  have hK_nn : 0 ≤ K :=
    div_nonneg (by linarith) (mul_nonneg (mul_nonneg hp0.le (by linarith)) hTm.le)
  let R : ℝ → ℝ := fun t ↦ Real.sqrt (‖x₀L‖ ^ 2 + 1) + Ms * max t 0
  have hR_cont : Continuous R :=
    continuous_const.add (continuous_const.mul (continuous_id.max continuous_const))
  have hR1 : ∀ t : ℝ, 1 ≤ R t := fun t ↦ by
    have hsq1 : 1 ≤ Real.sqrt (‖x₀L‖ ^ 2 + 1) :=
      Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖x₀L‖])
    dsimp only [R]; linarith [mul_nonneg hMs_nn (le_max_right t 0)]
  let coupL : State → State := fun w ↦ WithLp.toLp 2 fun i ↦ alg1Coupling A p (WithLp.ofLp w) i
  have hcoup_cont : Continuous coupL :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (continuous_alg1Coupling_state A hp0 hp1 i).comp (PiLp.continuous_ofLp 2 _))
  let Fx : ℝ → State → State := fun t w ↦ -sTerm (max t 0) - K • coupL (clampBall (R t) w)
  have hFx_cont : Continuous (fun q : ℝ × State ↦ Fx q.1 q.2) :=
    ((hsTerm_cont.comp_continuous (continuous_fst.max continuous_const)
      fun _ ↦ le_max_right _ _).neg).sub
      ((hcoup_cont.comp (continuous_clampBall hR_cont hR1)).const_smul K)
  have hFx_bdd : ∀ T > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ w : State, ‖Fx t w‖ ≤ M := by
    intro T hT
    obtain ⟨Mc, hMc⟩ := (isCompact_closedBall (0 : State) (R T)).exists_bound_of_continuousOn
      hcoup_cont.continuousOn
    refine ⟨Ms + K * max Mc 0, by positivity, fun t ht w ↦ ?_⟩
    have hRt : R t ≤ R T := by
      dsimp only [R]; rw [max_eq_left ht.1, max_eq_left hT.le]
      linarith [mul_le_mul_of_nonneg_left ht.2 hMs_nn]
    have hmem : clampBall (R t) w ∈ Metric.closedBall (0 : State) (R T) := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (norm_clampBall_le (hR1 t) w).trans hRt
    dsimp only [Fx]; rw [max_eq_left ht.1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hK_nn]
    exact add_le_add (hsTerm_bdd t ht.1)
      (mul_le_mul_of_nonneg_left ((hMc _ hmem).trans (le_max_left Mc 0)) hK_nn)
  obtain ⟨xL, hxL0, hxL_cont, hxL_der⟩ := exists_c1_sol_of_continuous hFx_cont hFx_bdd x₀L
  have hxL_le_R : ∀ t ≥ (0 : ℝ), ‖xL t‖ ≤ R t := fun t ht ↦ by
    let φ : ℝ → ℝ := fun τ ↦ Real.sqrt (‖xL τ‖ ^ 2 + 1) - Ms * τ
    have hφ_cont : ContinuousOn φ (Icc 0 t) :=
      (Real.continuous_sqrt.comp_continuousOn
        (((continuous_norm.pow 2).comp_continuousOn (hxL_cont.mono Icc_subset_Ici_self)).add
          continuousOn_const)).sub (continuousOn_const.mul continuousOn_id)
    have hanti := antitoneOn_of_hasDerivAt_nonpos_Icc hφ_cont fun τ hτ ↦ by
      have hsq_der : HasDerivAt (fun q ↦ ‖xL q‖ ^ 2 + 1) (2 * ⟪xL τ, Fx τ (xL τ)⟫) τ :=
        (((hasDerivAt_half_norm_sq (hxL_der τ hτ.1)).const_mul 2).add
          (hasDerivAt_const τ 1)).congr_deriv (by ring)
          |>.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by dsimp; ring)
      have hlin_der : HasDerivAt (fun q ↦ Ms * q) Ms τ := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id τ).const_mul Ms
      refine ⟨_, (hsq_der.sqrt (by positivity)).sub hlin_der, ?_⟩
      obtain ⟨μ, hμ, hμ_eq⟩ := exists_pos_smul_clampBall (hR1 τ) (xL τ)
      set w' := clampBall (R τ) (xL τ)
      have hcoup_nn : 0 ≤ ⟪xL τ, coupL w'⟫ := by
        rw [hμ_eq, real_inner_smul_left, PiLp.inner_apply,
          show ∑ i : Fin N, ⟪WithLp.ofLp w' i, coupL w' i⟫ =
            ∑ i : Fin N, ∑ j : Fin N, ⟪WithLp.ofLp w' i,
              (Real.exp ((A i j * ‖WithLp.ofLp w' i - WithLp.ofLp w' j‖ ^ 2) ^ p) *
                A i j ^ (1 - p)) • sigVec (1 - 2 * p) (WithLp.ofLp w' i - WithLp.ofLp w' j)⟫ from
            Finset.sum_congr rfl fun i _ ↦ by
              dsimp only [coupL]; rw [PiLp.toLp_apply, alg1Coupling_def, inner_sum],
          sum_inner_odd_coupling_eq_half (fun i ↦ WithLp.ofLp w' i)
            (alg1Coupling_term_skew hsymm p (WithLp.ofLp w'))]
        refine mul_nonneg hμ.le (mul_nonneg (by norm_num)
          (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_))
        rw [real_inner_smul_right, inner_sigVec h12p]
        exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hnn i j) _))
          (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      have hinner_le : ⟪xL τ, Fx τ (xL τ)⟫ ≤ ‖xL τ‖ * Ms := by
        dsimp only [Fx]
        rw [max_eq_left hτ.1.le, inner_sub_right, inner_neg_right, real_inner_smul_right]
        have hcs : -⟪xL τ, sTerm τ⟫ ≤ ‖xL τ‖ * Ms :=
          (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (hsTerm_bdd τ hτ.1.le) (norm_nonneg _)))
        linarith [mul_nonneg hK_nn hcoup_nn]
      have hquot_le : (2 * ⟪xL τ, Fx τ (xL τ)⟫) / (2 * Real.sqrt (‖xL τ‖ ^ 2 + 1)) ≤ Ms := by
        rw [div_le_iff₀ (by positivity)]
        have hle_sqrt : ‖xL τ‖ ≤ Real.sqrt (‖xL τ‖ ^ 2 + 1) :=
          (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
        nlinarith
      linarith
    have hle : Real.sqrt (‖xL t‖ ^ 2 + 1) - Ms * t ≤ Real.sqrt (‖xL 0‖ ^ 2 + 1) - Ms * 0 :=
      hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    rw [hxL0] at hle; dsimp only [R]; rw [max_eq_left ht]
    have hle_sqrt : ‖xL t‖ ≤ Real.sqrt (‖xL t‖ ^ 2 + 1) :=
      (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
    linarith
  let x : Fin N → ℝ → EuclideanSpace ℝ (Fin n) := fun i t ↦ WithLp.ofLp (xL t) i
  have hx0 : ∀ i : Fin N, x i 0 = x₀ i := fun i ↦ by dsimp only [x]; rw [hxL0]
  have hx_cont : ∀ i : Fin N, ContinuousOn (x i) (Ici 0) := fun i ↦
    (PiLp.continuous_apply 2 _ i).comp_continuousOn hxL_cont
  have hx_der : ∀ i : Fin N, ∀ t > (0 : ℝ), HasDerivAt (x i)
      (-(algSlidingTerm η p Tm (s i t) +
        K • alg1Coupling A p (fun j ↦ x j t) i)) t := fun i t ht ↦ by
    refine ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) i)
      |>.hasFDerivAt.comp_hasDerivAt t (hxL_der t ht)).congr_deriv ?_
    change (Fx t (xL t)).ofLp i = _; dsimp only [Fx]
    rw [max_eq_left ht.le, clampBall_of_le (hxL_le_R t ht.le)]
    dsimp only [sTerm, coupL, x]
    rw [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.toLp_apply, PiLp.toLp_apply]; abel
  refine ⟨x, s, hx0, hs0, (isAlg1Sol_def A (fun i z ↦ z - b i) η p Tm c x s).mpr
    ⟨hx_cont, hs_cont, fun i t ht ↦ ?_, fun i t ht ↦ ?_⟩⟩
  · rcases ht.eq_or_lt with rfl | ht_pos
    · simp [hx0 i, hs0 i]
    · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_pos.le
        ((hs_cont i).sub ((hx_cont i).sub continuousOn_const) |>.mono Icc_subset_Ici_self)
        (fun τ hτ ↦ (((hs_der i τ hτ.1).sub ((hx_der i τ hτ.1).sub_const (b i))).congr_deriv
          (by abel)))
        ((((continuousOn_alg1Coupling A hp0 hp1 hx_cont i).const_smul K).mono
          Icc_subset_Ici_self).intervalIntegrable_of_Icc ht_pos.le)
      simp only [Pi.sub_apply, Pi.smul_apply, hs0 i, hx0 i, sub_self, sub_zero] at hftc
      exact sub_eq_iff_eq_add'.mp hftc.symm
  · refine ⟨_, hx_der i t ht, ?_⟩
    have hfder : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ z - b i) (x i t) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) :=
      ((hasFDerivAt_id (x i t)).sub_const (b i)).fderiv
    rw [hfder, ContinuousLinearMap.id_apply]

private lemma isStronglyConvexSmoothCost_quadratic {n : ℕ} (b : EuclideanSpace ℝ (Fin n)) :
    IsStronglyConvexSmoothCost (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - b‖ ^ 2 / 2)
      (fun z ↦ z - b) 1 1 := by
  rw [isStronglyConvexSmoothCost_iff]
  refine ⟨zero_lt_one, zero_lt_one, ?_, ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩, ?_⟩
  · rw [show (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - b‖ ^ 2 / 2) =
        fun z ↦ ⟪z - b, z - b⟫ / 2 by ext z; rw [real_inner_self_eq_norm_sq]]
    exact ((contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)).div_const 2
  · simp only [smul_eq_mul]
    rw [show a • x + c • y - b = a • (x - b) + c • (y - b) by
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hac, one_smul],
      norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc,
      real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow,
      show ‖x - y‖ ^ 2 = ‖x - b‖ ^ 2 - 2 * ⟪x - b, y - b⟫ + ‖y - b‖ ^ 2 by
        simpa only [sub_sub_sub_cancel_right] using norm_sub_sq_real (x - b) (y - b),
      show a ^ 2 = a - a * c by nlinarith, show c ^ 2 = c - a * c by nlinarith]
    linarith
  · rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨zero_le_one, fun z ↦ ?_, fun x y ↦ by simp⟩
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id, id_eq] using
      ((TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin n))).hasFDerivAt
        (z - b)).comp z ((hasFDerivAt_id z).sub_const b)

/-- The unweighted 4-node star `star4Matrix` has exactly `3` undirected positive-weight edges. -/
theorem undirectedEdgeCount_star4Matrix : undirectedEdgeCount star4Matrix = 3 := by
  classical
  rw [undirectedEdgeCount_def]
  have heq : (Finset.univ.filter fun e : Fin 4 × Fin 4 ↦ e.1 < e.2 ∧ 0 < star4Matrix e.1 e.2) =
      {(0, 1), (0, 2), (0, 3)} := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [star4Matrix_def]
  rw [heq]; decide

/-- Concrete four-agent non-consensus witness on `star4Matrix` (`N = 4`, `E = 3`,
`\lambda_2 = 1`): all hypotheses of `theorem_PT_Algorithm_repaired` hold jointly for quadratic
local costs with non-consensus initial states `x_i(0) \neq x^*`, nonzero initial sliding variables
`s_i(0) \neq 0`, and nonzero initial gradient sum `\sum_i g_i(x_i(0)) \neq 0`, and a global
`IsAlg1Sol` trajectory exists and converges to `x^*` within `T_m = 1`. -/
theorem alg1_star4_repaired_witness :
    ∃ (f : Fin 4 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : Fin 4 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (xStar : EuclideanSpace ℝ (Fin 1)) (x s : Fin 4 → ℝ → EuclideanSpace ℝ (Fin 1)),
      IsUndirectedConnectedWeight star4Matrix ∧
      (∀ i : Fin 4, IsStronglyConvexSmoothCost (f i) (g i) 1 1) ∧
      IsGlobalOptTimeInvariant f xStar ∧
      kappaFactor (undirectedEdgeCount star4Matrix) (1 / 4) *
        (maxParam (fun _ : Fin 4 ↦ (1 : ℝ)) / (4 * star4Matrix.algebraicConnectivity)) ≤ 1 ∧
      IsAlg1Sol star4Matrix g (1 / 2) (1 / 4) 1 1 x s ∧
      (∀ i : Fin 4, x i 0 ≠ xStar) ∧ (∀ i : Fin 4, s i 0 ≠ 0) ∧
      (∑ i : Fin 4, g i (x i 0)) ≠ 0 ∧
      (∀ i : Fin 4, ∀ t ≥ (1 : ℝ), x i t = xStar) ∧
      AchievesPredefinedTimeOpt x (fun _ ↦ xStar) 1 := by
  let sc : ℝ → EuclideanSpace ℝ (Fin 1) := fun r ↦ WithLp.toLp 2 (fun _ ↦ r)
  let b : Fin 4 → EuclideanSpace ℝ (Fin 1) := ![sc 1, sc (-1), sc 2, sc (-2)]
  let x₀ : Fin 4 → EuclideanSpace ℝ (Fin 1) := ![sc 2, sc 1, sc (-1), sc (-3)]
  let f : Fin 4 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i z ↦ ‖z - b i‖ ^ 2 / 2
  let g : Fin 4 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun i z ↦ z - b i
  have hf : ∀ i : Fin 4, IsStronglyConvexSmoothCost (f i) (g i) 1 1 :=
    fun i ↦ isStronglyConvexSmoothCost_quadratic (b i)
  have hopt : IsGlobalOptTimeInvariant f 0 :=
    (isGlobalOptTimeInvariant_iff_sum_grad_eq_zero (by decide) hf 0).mpr
      (by ext k; fin_cases k; simp [g, b, sc, Fin.sum_univ_four])
  have hmaxΨ : maxParam (fun _ : Fin 4 ↦ (1 : ℝ)) = 1 :=
    le_antisymm (maxParam_le fun _ ↦ le_rfl) (le_maxParam (fun _ : Fin 4 ↦ (1 : ℝ)) 0)
  have hc : kappaFactor (undirectedEdgeCount star4Matrix) (1 / 4) *
      (maxParam (fun _ : Fin 4 ↦ (1 : ℝ)) / (4 * star4Matrix.algebraicConnectivity)) ≤ 1 := by
    rw [undirectedEdgeCount_star4Matrix, hmaxΨ, algebraicConnectivity_star4Matrix]
    have hpow : (3 : ℝ) ^ (1 / 4 : ℝ) ≤ (3 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_one] at hpow
    linarith [(kappaFactor_le_rpow (by decide : 1 ≤ 3) (by norm_num)).trans hpow]
  obtain ⟨x, s, hx0, hs0, hsol⟩ := exists_isAlg1Sol_quadratic (η := 1 / 2) (p := 1 / 4)
    isUndirectedConnectedWeight_star4Matrix b x₀ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) zero_lt_one zero_le_one
  obtain ⟨hconv_eq, hconv_opt⟩ := theorem_PT_Algorithm_repaired (by decide : 2 ≤ 4)
    isUndirectedConnectedWeight_star4Matrix hf hopt (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) zero_lt_one hc hsol
  refine ⟨f, g, 0, x, s, isUndirectedConnectedWeight_star4Matrix, hf, hopt, hc, hsol,
    fun i ↦ ?_, fun i ↦ ?_, ?_, hconv_eq, hconv_opt⟩
  · rw [hx0 i]
    fin_cases i <;> intro h <;> have hk := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h <;>
      simp [x₀, sc] at hk
  · rw [hs0 i]
    fin_cases i <;> intro h <;> have hk := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h <;>
      simp [x₀, b, sc] at hk <;> norm_num at hk
  · intro h
    have hk := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp only [Fin.sum_univ_four, hx0, g, x₀, b, sc, PiLp.add_apply, PiLp.sub_apply,
      PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hk
    norm_num at hk

end Papers.arxiv_2412_16163
