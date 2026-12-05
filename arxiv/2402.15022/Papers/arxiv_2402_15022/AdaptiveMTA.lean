module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Nabou, Ion Necoara, "Moving
   higher-order Taylor approximations method for smooth constrained minimization problems",
   arXiv:2402.15022, https://arxiv.org/abs/2402.15022. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15022.NonconvexConvergence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Adaptive Moving Higher-Order Taylor Approximations (Adaptive-MTA)

Formalizes the backtracking inner-loop finite termination, regularization parameter upper bounds,
iterate boundedness and step-variation summability, multiplier boundedness under `HasMFCQ`,
subsequential KKT convergence, and global `O(k^{-min(q/(q+1), p/(p+1))})` sublinear convergence
rate for the Adaptive Moving Taylor Approximation method in Yassine Nabou and Ion Necoara,
*Moving higher-order Taylor approximations method for smooth constrained minimization problems*
(`arXiv:2402.15022`, `ex_article_rev2.tex`).

## Main declarations

- `Papers.arxiv_2402_15022.adaptiveMTAConstC`,
  `Papers.arxiv_2402_15022.adaptiveMTAConstC_sub_eq_mtaConstC`
- `Papers.arxiv_2402_15022.IsAdaptiveMTATrial`, `Papers.arxiv_2402_15022.IsAdaptiveMTAStep`,
  `Papers.arxiv_2402_15022.IsAdaptiveMTASeq`,
  `Papers.arxiv_2402_15022.adaptiveMTAMpCap`, `Papers.arxiv_2402_15022.adaptiveMTAMqCap`
- `Papers.arxiv_2402_15022.adaptive_mta_inner_loop_terminates`,
  `Papers.arxiv_2402_15022.exists_minimal_adaptive_mta_trial`,
  `Papers.arxiv_2402_15022.adaptive_mta_param_upper_bound`,
  `Papers.arxiv_2402_15022.adaptive_mta_param_ratio_eq`,
  `Papers.arxiv_2402_15022.adaptive_mta_coupled_param_bounds`
- `Papers.arxiv_2402_15022.adaptive_mta_iterates_bounded_summable`,
  `Papers.arxiv_2402_15022.adaptive_mta_multipliers_bounded`,
  `Papers.arxiv_2402_15022.adaptive_mta_exists_subseq_tendsto_isKKTPoint`,
  `Papers.arxiv_2402_15022.adaptive_mta_min_kktOptimalityMeasure_le_rate`,
  `Papers.arxiv_2402_15022.adaptive_mta_end_to_end_convergence`

## Source correspondence

Compiled TeX `ex_article_rev2.tex` (`arXiv:2402.15022`):
- Section 4.2 Algorithm 2 (`\label{alg:adap1}`, lines 597–634):
  `IsAdaptiveMTATrial`, `IsAdaptiveMTAStep`, `IsAdaptiveMTASeq`, `adaptiveMTAConstC`,
  `adaptive_mta_inner_loop_terminates`, `exists_minimal_adaptive_mta_trial`,
  `adaptive_mta_coupled_param_bounds`, `adaptive_mta_end_to_end_convergence`.

## Formalization Notes

See `README.md#formalization-notes` (Item 6): in Section 4.2 (line 633), the text claims
`M_{p,0} ≤ M_{p,k} ≤ 2(R_p + L_p)` and `M_{q,0}^i ≤ M_{q,k}^i ≤ 2(η_3 + L_q^i)` for all `k ≥ 0`.
This fails when `M_{p,0} > 2(R_p + L_p)` and even when `M_{p,0} = R_p + L_p` for `m ≥ 1` because
Step 1 doubles `M_{p,k}` and all `M_{q,k}^i` with one shared counter `j`, preserving the ratio
`M_{p,k} / M_{q,k}^i = M_{p,0} / M_{q,0}^i` (`counterexample_adaptive_mta_param_bound` in
`Papers/arxiv_2402_15022/AdaptiveMTACounterexample.lean`, repaired in
`adaptive_mta_coupled_param_bounds` and `adaptive_mta_end_to_end_convergence`).
-/

public section

open Filter Set Topology Finset
open scoped BigOperators RealInnerProductSpace Gradient

namespace Papers.arxiv_2402_15022

/-! ### 1. Adaptive Rate Constant -/

private lemma sum_range_sub_succ (f : ℕ → ℝ) (N : ℕ) :
    ∑ t ∈ Finset.range N, (f t - f (t + 1)) = f 0 - f N := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- Global sublinear KKT convergence constant for adaptive moving Taylor iterations with parameter
upper bounds `(M_p_max, M_q_max)`, descent margin `R_p > 0` replacing `M_p - L_p`, and signed
integer diameter powers `(2 * D) ^ (p - q)` and `(2 * D) ^ (q - p)`. -/
noncomputable def adaptiveMTAConstC {m : ℕ} (p q : ℕ) (L_p M_p_max R_p M η₁ η₂ C_u D ΔF : ℝ)
    (L_q M_q_max : Fin m → ℝ) : ℝ :=
  max ((((q + 1).factorial : ℝ) ^ ((q : ℝ) / ((q : ℝ) + 1)) *
      (mtaConstC1 p L_p M_p_max * (2 * D) ^ ((p : ℤ) - (q : ℤ)) + η₁ +
        mtaConstC2 q M η₂ C_u L_q M_q_max) * ΔF ^ ((q : ℝ) / ((q : ℝ) + 1))) /
        M ^ ((q : ℝ) / ((q : ℝ) + 1)))
    ((((p + 1).factorial : ℝ) ^ ((p : ℝ) / ((p : ℝ) + 1)) *
      (mtaConstC1 p L_p M_p_max + η₁ +
        mtaConstC2 q M η₂ C_u L_q M_q_max * (2 * D) ^ ((q : ℤ) - (p : ℤ))) *
        ΔF ^ ((p : ℝ) / ((p : ℝ) + 1))) / R_p ^ ((p : ℝ) / ((p : ℝ) + 1)))

theorem adaptiveMTAConstC_def {m : ℕ} (p q : ℕ) (L_p M_p_max R_p M η₁ η₂ C_u D ΔF : ℝ)
    (L_q M_q_max : Fin m → ℝ) :
    adaptiveMTAConstC p q L_p M_p_max R_p M η₁ η₂ C_u D ΔF L_q M_q_max =
      max ((((q + 1).factorial : ℝ) ^ ((q : ℝ) / ((q : ℝ) + 1)) *
          (mtaConstC1 p L_p M_p_max * (2 * D) ^ ((p : ℤ) - (q : ℤ)) + η₁ +
            mtaConstC2 q M η₂ C_u L_q M_q_max) * ΔF ^ ((q : ℝ) / ((q : ℝ) + 1))) /
            M ^ ((q : ℝ) / ((q : ℝ) + 1)))
        ((((p + 1).factorial : ℝ) ^ ((p : ℝ) / ((p : ℝ) + 1)) *
          (mtaConstC1 p L_p M_p_max + η₁ +
            mtaConstC2 q M η₂ C_u L_q M_q_max * (2 * D) ^ ((q : ℤ) - (p : ℤ))) *
            ΔF ^ ((p : ℝ) / ((p : ℝ) + 1))) / R_p ^ ((p : ℝ) / ((p : ℝ) + 1))) := by rfl

@[simp, grind =]
theorem adaptiveMTAConstC_apply {m : ℕ} (p q : ℕ) (L_p M_p_max R_p M η₁ η₂ C_u D ΔF : ℝ)
    (L_q M_q_max : Fin m → ℝ) :
    adaptiveMTAConstC p q L_p M_p_max R_p M η₁ η₂ C_u D ΔF L_q M_q_max =
      max ((((q + 1).factorial : ℝ) ^ ((q : ℝ) / ((q : ℝ) + 1)) *
          (mtaConstC1 p L_p M_p_max * (2 * D) ^ ((p : ℤ) - (q : ℤ)) + η₁ +
            mtaConstC2 q M η₂ C_u L_q M_q_max) * ΔF ^ ((q : ℝ) / ((q : ℝ) + 1))) /
            M ^ ((q : ℝ) / ((q : ℝ) + 1)))
        ((((p + 1).factorial : ℝ) ^ ((p : ℝ) / ((p : ℝ) + 1)) *
          (mtaConstC1 p L_p M_p_max + η₁ +
            mtaConstC2 q M η₂ C_u L_q M_q_max * (2 * D) ^ ((q : ℤ) - (p : ℤ))) *
            ΔF ^ ((p : ℝ) / ((p : ℝ) + 1))) / R_p ^ ((p : ℝ) / ((p : ℝ) + 1))) := by rfl

/-- Specializing `adaptiveMTAConstC` to fixed regularization parameters `(M_p, M_q)` with margin
`R_p = M_p - L_p` recovers `mtaConstC`. -/
theorem adaptiveMTAConstC_sub_eq_mtaConstC {m : ℕ} (p q : ℕ)
    (L_p M_p M η₁ η₂ C_u D ΔF : ℝ) (L_q M_q : Fin m → ℝ) :
    adaptiveMTAConstC p q L_p M_p (M_p - L_p) M η₁ η₂ C_u D ΔF L_q M_q =
      mtaConstC p q L_p M_p M η₁ η₂ C_u D ΔF L_q M_q := by
  rw [adaptiveMTAConstC_def, mtaConstC_def]

private lemma mtaConstC2_mono {m : ℕ} (q : ℕ) (M : ℝ) {η₂ C_u : ℝ} (L_q : Fin m → ℝ)
    {M_q₁ M_q₂ : Fin m → ℝ} (hη₂ : 0 ≤ η₂) (hCu : 0 ≤ C_u) (hMq : ∀ i, M_q₁ i ≤ M_q₂ i) :
    mtaConstC2 q M η₂ C_u L_q M_q₁ ≤ mtaConstC2 q M η₂ C_u L_q M_q₂ := by
  rw [mtaConstC2_def, mtaConstC2_def]
  have hsum : ∑ i : Fin m, (M_q₁ i + L_q i) ≤ ∑ i : Fin m, (M_q₂ i + L_q i) :=
    Finset.sum_le_sum fun i _ ↦ by linarith [hMq i]
  have hsup₁_nn : 0 ≤ Finset.univ.sup' ⟨none, Finset.mem_univ none⟩
      (fun j : Option (Fin m) ↦ j.elim 0 fun i ↦ (M_q₁ i + L_q i) / ((q + 1).factorial : ℝ)) :=
    Finset.le_sup' (s := Finset.univ)
      (f := fun j : Option (Fin m) ↦ j.elim 0 fun i ↦ (M_q₁ i + L_q i) / ((q + 1).factorial : ℝ))
      (Finset.mem_univ none)
  have hsup : Finset.univ.sup' ⟨none, Finset.mem_univ none⟩
        (fun j : Option (Fin m) ↦ j.elim 0 fun i ↦ (M_q₁ i + L_q i) / ((q + 1).factorial : ℝ)) ≤
      Finset.univ.sup' ⟨none, Finset.mem_univ none⟩
        (fun j : Option (Fin m) ↦ j.elim 0 fun i ↦ (M_q₂ i + L_q i) / ((q + 1).factorial : ℝ)) := by
    refine Finset.sup'_le _ _ fun j hj ↦ le_trans ?_ (Finset.le_sup' (s := Finset.univ)
      (f := fun r : Option (Fin m) ↦ r.elim 0 fun i ↦ (M_q₂ i + L_q i) / ((q + 1).factorial : ℝ))
      hj)
    cases j with
    | none => exact le_rfl
    | some i => exact div_le_div_of_nonneg_right (by linarith [hMq i]) (Nat.cast_nonneg _)
  exact add_le_add
    (div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _))
    (Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity))

/-! ### 2. Inner-Loop Termination, Parameter Bounds, and Adaptive KKT Convergence -/

section AdaptiveConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- For any positive regularization parameters `M_p_cur > 0` and `M_q_cur i > 0`, there exists a
finite doubling exponent `j : ℕ` such that `R_p + L_p ≤ 2^j * M_p_cur`,
`η₃ + L_q i ≤ 2^j * M_q_cur i` for all `i`, and any candidate iterate satisfying `IsMTADescent`
and `IsMTAApproxKKT` with the doubled parameters satisfies the adaptive descent and primal
feasibility acceptance criteria. -/
theorem adaptive_mta_inner_loop_terminates {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ}
    {p q : ℕ} {L_p R_p M η₁ η₂ η₃ M_p_cur : ℝ} {L_q M_q_cur : Fin m → ℝ}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hMp_pos : 0 < M_p_cur) (hMq_pos : ∀ i, 0 < M_q_cur i) :
    ∃ j : ℕ,
      R_p + L_p ≤ (2 : ℝ) ^ j * M_p_cur ∧
      (∀ i : Fin m, η₃ + L_q i ≤ (2 : ℝ) ^ j * M_q_cur i) ∧
      (∀ x_curr x_next u Λ,
        IsMTADescent F₀ h p q ((2 : ℝ) ^ j * M_p_cur) M x_curr x_next →
        IsMTAApproxKKT F₀ h F p q ((2 : ℝ) ^ j * M_p_cur) M
          (fun i ↦ (2 : ℝ) ^ j * M_q_cur i) η₁ η₂ η₃ x_curr x_next u Λ →
        (R_p / ((p + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (p + 1) +
            (M / ((q + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (q + 1) ≤
          compositeObj F₀ h x_curr - compositeObj F₀ h x_next ∧
        x_next ∈ feasibleSet F) := by
  rcases hasSmoothData_iff.mp hsmooth with ⟨hp, hq, _, _, hF₀_cd, hF₀_lip, hF_cd, hF_lip, _, _⟩
  let B : ℝ := max ((R_p + L_p) / M_p_cur) (Finset.univ.sup' ⟨none, Finset.mem_univ none⟩
    (fun j : Option (Fin m) ↦ j.elim 0 fun i ↦ (η₃ + L_q i) / M_q_cur i))
  obtain ⟨j, hj⟩ := exists_nat_gt B
  have hpow_ge : B ≤ (2 : ℝ) ^ j := by
    have hnat : (j : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast Nat.lt_two_pow_self.le
    linarith
  have hMp_ge : R_p + L_p ≤ (2 : ℝ) ^ j * M_p_cur :=
    (div_le_iff₀ hMp_pos).mp ((le_max_left _ _).trans hpow_ge)
  have hMq_ge : ∀ i : Fin m, η₃ + L_q i ≤ (2 : ℝ) ^ j * M_q_cur i := fun i ↦ by
    have h1 : (η₃ + L_q i) / M_q_cur i ≤ B := le_trans
      (Finset.le_sup' (s := Finset.univ)
        (f := fun r : Option (Fin m) ↦ r.elim 0 fun k ↦ (η₃ + L_q k) / M_q_cur k)
        (Finset.mem_univ (some i))) (le_max_right _ _)
    exact (div_le_iff₀ (hMq_pos i)).mp (h1.trans hpow_ge)
  refine ⟨j, hMp_ge, hMq_ge, fun x_curr x_next u Λ hdesc hakkt ↦ ⟨?_, ?_⟩⟩
  · have hd := mta_descent_step hp hF₀_cd hF₀_lip hdesc
    have h1 : R_p / ((p + 1).factorial : ℝ) ≤
        ((2 : ℝ) ^ j * M_p_cur - L_p) / ((p + 1).factorial : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    linarith [mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg (x_next - x_curr)) (p + 1))]
  · exact mem_feasibleSet_of_approxKKT_step hq hF_cd hF_lip
      (fun i ↦ by linarith [hMq_ge i]) (isMTAApproxKKT_iff.mp hakkt).2.2.2.2

/-- Uniform upper bound for an adaptively updated regularization parameter sequence: if `a 0 = a₀`
and `a (k + 1) ≤ max (a k) (2 * T)` for every `k : ℕ`, then `a k ≤ max a₀ (2 * T)` for all `k`. -/
theorem adaptive_mta_param_upper_bound {a : ℕ → ℝ} {a₀ T : ℝ}
    (ha0 : a 0 = a₀)
    (hstep : ∀ k, a (k + 1) ≤ max (a k) (2 * T)) :
    ∀ k, a k ≤ max a₀ (2 * T) := by
  intro k
  induction k with
  | zero => rw [ha0]; exact le_max_left _ _
  | succ k ih => exact (hstep k).trans (max_le ih (le_max_right _ _))

omit [CompleteSpace E] in
/-- Along any adaptive moving Taylor iterate sequence `(x k)` satisfying `x 0 ∈ feasibleSet F`,
step-wise primal feasibility `x (k + 1) ∈ feasibleSet F`, and the adaptive composite decrease
inequality with `0 < R_p` and `0 < M`, every subproblem feasible set is nonempty, every iterate
belongs to `sublevelSet F₀ h F (x 0)`, `Set.range x` is bounded, `(compositeObj F₀ h (x k))`
converges monotonically, and `∑_k (‖x (k + 1) - x k‖ ^ (q + 1) + ‖x (k + 1) - x k‖ ^ (p + 1))`
is summable. -/
theorem adaptive_mta_iterates_bounded_summable {m : ℕ} {F₀ h : E → ℝ}
    {F : Fin m → E → ℝ} {p q : ℕ} {L_p R_p M : ℝ} {L_q : Fin m → ℝ}
    {M_q_seq : ℕ → Fin m → ℝ} {x : ℕ → E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hsub : HasFeasibleBoundedSublevels F₀ h F)
    (hx0 : x 0 ∈ feasibleSet F)
    (hfeas_step : ∀ k, x (k + 1) ∈ feasibleSet F)
    (hRp : 0 < R_p) (hM : 0 < M)
    (hadapt_desc : ∀ k,
      (R_p / ((p + 1).factorial : ℝ)) * ‖x (k + 1) - x k‖ ^ (p + 1) +
          (M / ((q + 1).factorial : ℝ)) * ‖x (k + 1) - x k‖ ^ (q + 1) ≤
        compositeObj F₀ h (x k) - compositeObj F₀ h (x (k + 1))) :
    (∀ k, (mtaSubproblemFeasibleSet F q (M_q_seq k) (x k)).Nonempty) ∧
    (∀ k, x k ∈ feasibleSet F) ∧
    (∀ k, x k ∈ sublevelSet F₀ h F (x 0)) ∧
    Antitone (fun k ↦ compositeObj F₀ h (x k)) ∧
    Bornology.IsBounded (Set.range x) ∧
    (∃ D > 0, ∀ k, ‖x k‖ ≤ D) ∧
    (∃ F_inf : ℝ, Tendsto (fun k ↦ compositeObj F₀ h (x k)) atTop (𝓝 F_inf) ∧
      ∀ k, F_inf ≤ compositeObj F₀ h (x k)) ∧
    Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ (q + 1) + ‖x (k + 1) - x k‖ ^ (p + 1)) := by
  rcases hasSmoothData_iff.mp hsmooth with
    ⟨hp, _, hLp_pos, _, hF₀_cd, hF₀_lip, _, _, hh_conv, hh_cont⟩
  have hfeas : ∀ k, x k ∈ feasibleSet F := fun k ↦ by
    cases k with
    | zero => exact hx0
    | succ k => exact hfeas_step k
  have hsub_ne : ∀ k, (mtaSubproblemFeasibleSet F q (M_q_seq k) (x k)).Nonempty := fun k ↦
    ⟨x k, mem_mtaSubproblemFeasibleSet_iff.mpr fun i ↦ by
      rw [mtaConModel_self]; exact mem_feasibleSet_iff.mp (hfeas k) i⟩
  have hanti : Antitone (fun k ↦ compositeObj F₀ h (x k)) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hnn : 0 ≤ (R_p / ((p + 1).factorial : ℝ)) * ‖x (k + 1) - x k‖ ^ (p + 1) +
        (M / ((q + 1).factorial : ℝ)) * ‖x (k + 1) - x k‖ ^ (q + 1) := by positivity
    linarith [hadapt_desc k]
  have hsublvl : ∀ k, x k ∈ sublevelSet F₀ h F (x 0) := fun k ↦
    mem_sublevelSet_iff.mpr ⟨hfeas k, hanti (Nat.zero_le k)⟩
  have hbdd_range : Bornology.IsBounded (Set.range x) :=
    ((hasFeasibleBoundedSublevels_iff.mp hsub).2 (x 0) hx0).subset
      (by rintro _ ⟨k, rfl⟩; exact hsublvl k)
  obtain ⟨R, hR⟩ := hbdd_range.subset_closedBall (0 : E)
  let D : ℝ := max R 1
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hD_bound : ∀ k, ‖x k‖ ≤ D := fun k ↦ by
    have hmem : x k ∈ Metric.closedBall (0 : E) R := hR ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left R 1)
  obtain ⟨B, hB⟩ := exists_lower_bound_compositeObj_on_ball hp hLp_pos hD_pos hF₀_cd hF₀_lip
    hh_conv hh_cont
  have hbdd_below : BddBelow (Set.range (fun k ↦ compositeObj F₀ h (x k))) :=
    ⟨B, by rintro _ ⟨k, rfl⟩; exact hB (x k) (hD_bound k)⟩
  let F_inf : ℝ := ⨅ k, compositeObj F₀ h (x k)
  have htend : Tendsto (fun k ↦ compositeObj F₀ h (x k)) atTop (𝓝 F_inf) :=
    tendsto_atTop_ciInf hanti hbdd_below
  have hFinf_le : ∀ k, F_inf ≤ compositeObj F₀ h (x k) := fun k ↦ ciInf_le hbdd_below k
  let c : ℝ := min (R_p / ((p + 1).factorial : ℝ)) (M / ((q + 1).factorial : ℝ))
  have hc_pos : 0 < c := lt_min (div_pos hRp (by positivity)) (div_pos hM (by positivity))
  have hsum_bdd : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (‖x (k + 1) - x k‖ ^ (q + 1) + ‖x (k + 1) - x k‖ ^ (p + 1)) ≤
        (compositeObj F₀ h (x 0) - F_inf) / c := fun N ↦ by
    rw [le_div_iff₀ hc_pos, mul_comm, Finset.mul_sum]
    calc ∑ k ∈ Finset.range N,
            c * (‖x (k + 1) - x k‖ ^ (q + 1) + ‖x (k + 1) - x k‖ ^ (p + 1))
        ≤ ∑ k ∈ Finset.range N, (compositeObj F₀ h (x k) - compositeObj F₀ h (x (k + 1))) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have h1 : c * ‖x (k + 1) - x k‖ ^ (p + 1) ≤
              (R_p / ((p + 1).factorial : ℝ)) * ‖x (k + 1) - x k‖ ^ (p + 1) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg (norm_nonneg _) _)
          have h2 : c * ‖x (k + 1) - x k‖ ^ (q + 1) ≤
              (M / ((q + 1).factorial : ℝ)) * ‖x (k + 1) - x k‖ ^ (q + 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg (norm_nonneg _) _)
          linarith [hadapt_desc k]
      _ = compositeObj F₀ h (x 0) - compositeObj F₀ h (x N) :=
          sum_range_sub_succ (fun k ↦ compositeObj F₀ h (x k)) N
      _ ≤ compositeObj F₀ h (x 0) - F_inf := sub_le_sub_left (hFinf_le N) _
  exact ⟨hsub_ne, hfeas, hsublvl, hanti, hbdd_range, ⟨D, hD_pos, hD_bound⟩,
    ⟨F_inf, htend, hFinf_le⟩, summable_of_sum_range_le (fun _ ↦ by positivity) hsum_bdd⟩

/-- Multiplier boundedness under `HasMFCQ` along an adaptive moving Taylor sequence with uniformly
bounded regularization parameters `0 ≤ M_p_seq k ≤ M_p_max` and `0 ≤ M_q_seq k i ≤ M_q_max i`. -/
theorem adaptive_mta_multipliers_bounded [FiniteDimensional ℝ E] {m : ℕ} {F₀ h : E → ℝ}
    {F : Fin m → E → ℝ} {p q : ℕ} {L_p M_p_max M η₁ η₂ η₃ : ℝ} {L_q M_q_max : Fin m → ℝ}
    {M_p_seq : ℕ → ℝ} {M_q_seq : ℕ → Fin m → ℝ}
    {x : ℕ → E} {u : ℕ → Fin m → ℝ} {Λ : ℕ → E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hmfcq : HasMFCQ F)
    (hMp_nn : ∀ k, 0 ≤ M_p_seq k) (hMp_le : ∀ k, M_p_seq k ≤ M_p_max)
    (hMq_nn : ∀ k i, 0 ≤ M_q_seq k i) (hMq_le : ∀ k i, M_q_seq k i ≤ M_q_max i)
    (hfeas : ∀ k, x k ∈ feasibleSet F)
    (hstep_zero : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0))
    (hbdd : Bornology.IsBounded (Set.range x))
    (hakkt : ∀ k, IsMTAApproxKKT F₀ h F p q (M_p_seq k) M (M_q_seq k) η₁ η₂ η₃
      (x k) (x (k + 1)) (u (k + 1)) (Λ (k + 1))) :
    ∃ C_u > 0, (∀ k : ℕ, ∑ i : Fin m, u (k + 1) i ≤ C_u) ∧
      (∀ k : ℕ, ‖u (k + 1)‖ ≤ C_u) := by
  rcases hasSmoothData_iff.mp hsmooth with ⟨hp, hq, _, _, hF₀_cd, _, hF_cd, _, hh_conv, _⟩
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : E)
  let D : ℝ := max R 1
  have hD : ∀ k, ‖x k‖ ≤ D := fun k ↦ by
    have hmem : x k ∈ Metric.closedBall (0 : E) R := hR ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left R 1)
  have hu_nn : ∀ k i, 0 ≤ u (k + 1) i := fun k ↦ (isMTAApproxKKT_iff.mp (hakkt k)).1
  have hsum_bdd : ∃ C_u > 0, ∀ k : ℕ, ∑ i : Fin m, u (k + 1) i ≤ C_u := by
    by_contra hunbdd
    push Not at hunbdd
    let s : ℕ → ℝ := fun k ↦ ∑ i : Fin m, u (k + 1) i
    have hs_nn : ∀ k, 0 ≤ s k := fun k ↦ Finset.sum_nonneg fun i _ ↦ hu_nn k i
    have hex_step : ∀ (N : ℕ) (B : ℝ), ∃ k ≥ N, B < s k := by
      intro N B
      let M0 : ℝ := max B (∑ j ∈ Finset.range N, s j) + 1
      have hM0_pos : 0 < M0 := by
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, s j := Finset.sum_nonneg fun j _ ↦ hs_nn j
        dsimp only [M0]; linarith [le_max_right B (∑ j ∈ Finset.range N, s j)]
      obtain ⟨k, hk⟩ := hunbdd M0 hM0_pos
      have hkN : N ≤ k := by
        by_contra hlt; push Not at hlt
        have hle : s k ≤ ∑ j ∈ Finset.range N, s j :=
          Finset.single_le_sum (fun j _ ↦ hs_nn j) (Finset.mem_range.mpr hlt)
        linarith [le_max_right B (∑ j ∈ Finset.range N, s j)]
      exact ⟨k, hkN, by linarith [le_max_left B (∑ j ∈ Finset.range N, s j)]⟩
    let φ₀ : ℕ → ℕ := Nat.rec (Classical.choose (hex_step 0 1))
      (fun n prev ↦ Classical.choose (hex_step (prev + 1) ((n : ℝ) + 2)))
    have hφ₀_mono : StrictMono φ₀ := strictMono_nat_of_lt_succ fun n ↦
      Nat.lt_of_succ_le (Classical.choose_spec (hex_step (φ₀ n + 1) ((n : ℝ) + 2))).1
    have hφ₀_grow : ∀ n : ℕ, (n : ℝ) + 1 < s (φ₀ n) := fun n ↦ by
      cases n with
      | zero => simpa [φ₀] using (Classical.choose_spec (hex_step 0 1)).2
      | succ n =>
        have h := (Classical.choose_spec (hex_step (φ₀ n + 1) ((n : ℝ) + 2))).2
        change ((n + 1 : ℕ) : ℝ) + 1 < s (Classical.choose (hex_step (φ₀ n + 1) ((n : ℝ) + 2)))
        push_cast; linarith
    have hs_pos_sub : ∀ n, 0 < s (φ₀ n) := fun n ↦ lt_trans (by positivity) (hφ₀_grow n)
    have hsubdiff_comp := isCompact_subgradientImage_closedBall hh_conv D
    let w : ℕ → Fin m → ℝ := fun n i ↦ u (φ₀ n + 1) i / s (φ₀ n)
    have hw_sum : ∀ n, ∑ i : Fin m, w n i = 1 := fun n ↦ by
      simp only [w, ← Finset.sum_div]; exact div_self (hs_pos_sub n).ne'
    let K : Set (E × E × (Fin m → ℝ) × ℝ × (Fin m → ℝ)) :=
      Metric.closedBall (0 : E) D ×ˢ
        (TauCeti.subgradientImage (innerₗ E) (fun z ↦ (h z : EReal))
          (Metric.closedBall (0 : E) D) ×ˢ
          (Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) ×ˢ
            (Set.Icc (0 : ℝ) M_p_max ×ˢ
              Set.pi Set.univ (fun i : Fin m ↦ Set.Icc (0 : ℝ) (M_q_max i)))))
    have hK_comp : IsCompact K :=
      (isCompact_closedBall 0 D).prod
        (hsubdiff_comp.prod
          ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
            (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))))
    let seq : ℕ → E × E × (Fin m → ℝ) × ℝ × (Fin m → ℝ) :=
      fun n ↦ (x (φ₀ n + 1), Λ (φ₀ n + 1), w n, M_p_seq (φ₀ n), M_q_seq (φ₀ n))
    have hseq_mem : ∀ n, seq n ∈ K := fun n ↦
      ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hD _,
        by
          rw [TauCeti.mem_subgradientImage_iff]
          refine ⟨x (φ₀ n + 1), by rw [Metric.mem_closedBall, dist_zero_right]; exact hD _, ?_⟩
          rw [← convexSubdiff_def]; exact (isMTAApproxKKT_iff.mp (hakkt (φ₀ n))).2.1,
        fun i _ ↦ ⟨div_nonneg (hu_nn (φ₀ n) i) (hs_pos_sub n).le,
          (div_le_one (hs_pos_sub n)).mpr
            (Finset.single_le_sum (fun j _ ↦ hu_nn (φ₀ n) j) (Finset.mem_univ i))⟩,
        ⟨hMp_nn (φ₀ n), hMp_le (φ₀ n)⟩,
        fun i _ ↦ ⟨hMq_nn (φ₀ n) i, hMq_le (φ₀ n) i⟩⟩
    obtain ⟨⟨x_inf, Λ_inf, u_lim, Mp_lim, Mq_lim⟩, hu_mem, ψ, hψ_mono, hlim⟩ :=
      hK_comp.tendsto_subseq hseq_mem
    let φ : ℕ → ℕ := φ₀ ∘ ψ
    have hφ_mono : StrictMono φ := hφ₀_mono.comp hψ_mono
    have hx_next_lim : Tendsto (fun n ↦ x (φ n + 1)) atTop (𝓝 x_inf) :=
      continuous_fst.continuousAt.tendsto.comp hlim
    have hΛ_lim : Tendsto (fun n ↦ Λ (φ n + 1)) atTop (𝓝 Λ_inf) :=
      (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hlim
    have hu_lim : Tendsto (fun n ↦ w (ψ n)) atTop (𝓝 u_lim) :=
      (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hlim
    have hMp_lim : Tendsto (fun n ↦ M_p_seq (φ n)) atTop (𝓝 Mp_lim) :=
      (continuous_fst.comp (continuous_snd.comp
        (continuous_snd.comp continuous_snd))).continuousAt.tendsto.comp hlim
    have hMq_lim : Tendsto (fun n ↦ M_q_seq (φ n)) atTop (𝓝 Mq_lim) :=
      (continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp continuous_snd))).continuousAt.tendsto.comp hlim
    have hstep_sub : Tendsto (fun n ↦ ‖x (φ n + 1) - x (φ n)‖) atTop (𝓝 0) :=
      hstep_zero.comp hφ_mono.tendsto_atTop
    have hdiff_zero_vec : Tendsto (fun n ↦ x (φ n + 1) - x (φ n)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hstep_sub
    have hx_curr_lim : Tendsto (fun n ↦ x (φ n)) atTop (𝓝 x_inf) := by
      simpa [sub_zero] using hx_next_lim.sub hdiff_zero_vec
    have hs_inv_lim : Tendsto (fun n ↦ (s (φ n))⁻¹) atTop (𝓝 0) := by
      have hs_atTop : Tendsto (fun n ↦ s (φ n)) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro b
        obtain ⟨N, hN⟩ := exists_nat_gt b
        refine ⟨N, fun n hn ↦ ?_⟩
        have h1 : (ψ n : ℝ) + 1 < s (φ n) := hφ₀_grow (ψ n)
        have h2 : (N : ℝ) ≤ (ψ n : ℝ) := by exact_mod_cast le_trans hn (hψ_mono.id_le n)
        linarith
      exact tendsto_inv_atTop_zero.comp hs_atTop
    have hu_lim_nn : ∀ i, 0 ≤ u_lim i := fun i ↦ (hu_mem.2.2.1 i (Set.mem_univ i)).1
    have hu_lim_sum : ∑ i : Fin m, u_lim i = 1 := by
      have hlim_sum : Tendsto (fun n ↦ ∑ i : Fin m, w (ψ n) i) atTop
          (𝓝 (∑ i : Fin m, u_lim i)) :=
        tendsto_finsetSum _ fun i _ ↦ (continuous_apply i).continuousAt.tendsto.comp hu_lim
      have hconst : (fun n ↦ ∑ i : Fin m, w (ψ n) i) = fun _ ↦ (1 : ℝ) :=
        funext fun n ↦ hw_sum (ψ n)
      rw [hconst] at hlim_sum
      exact tendsto_nhds_unique hlim_sum tendsto_const_nhds
    have hx_inf_feas : x_inf ∈ feasibleSet F := mem_feasibleSet_iff.mpr fun i ↦
      le_of_tendsto ((hF_cd i).continuous.continuousAt.tendsto.comp hx_next_lim)
        (Filter.Eventually.of_forall fun n ↦ mem_feasibleSet_iff.mp (hfeas (φ n + 1)) i)
    have hstat_lim : ∑ i : Fin m, u_lim i • ∇ (F i) x_inf = 0 := by
      have hgrad_obj_lim : Tendsto
          (fun n ↦ ∇ (fun y ↦ mtaObjModel F₀ p q (M_p_seq (φ n)) M y (x (φ n))) (x (φ n + 1)))
          atTop (𝓝 (∇ (fun y ↦ mtaObjModel F₀ p q 0 M y x_inf) x_inf)) := by
        have hrew : (fun n ↦
              ∇ (fun y ↦ mtaObjModel F₀ p q (M_p_seq (φ n)) M y (x (φ n))) (x (φ n + 1))) =
            fun n ↦ ∇ (fun y ↦ mtaObjModel F₀ p q 0 M y (x (φ n))) (x (φ n + 1)) +
              ((M_p_seq (φ n) / (p.factorial : ℝ)) *
                ‖x (φ n + 1) - x (φ n)‖ ^ (p - 1)) • (x (φ n + 1) - x (φ n)) := by
          ext n
          rw [gradient_mtaObjModel hp hq hF₀_cd.contDiffAt (M_p_seq (φ n)) M,
            gradient_mtaObjModel hp hq hF₀_cd.contDiffAt 0 M]
          simp [zero_div, zero_mul, zero_smul]; abel
        rw [hrew]
        have h0 := (continuous_gradient_mtaObjModel hp hq hF₀_cd 0 M).continuousAt.tendsto.comp
          (hx_next_lim.prodMk_nhds hx_curr_lim)
        have hreg : Tendsto (fun n ↦ ((M_p_seq (φ n) / (p.factorial : ℝ)) *
            ‖x (φ n + 1) - x (φ n)‖ ^ (p - 1)) • (x (φ n + 1) - x (φ n))) atTop (𝓝 0) := by
          simpa using ((hMp_lim.div_const _).mul (hstep_sub.pow (p - 1))).smul hdiff_zero_vec
        simpa using h0.add hreg
      have hgrad_con_lim : ∀ i : Fin m, Tendsto
          (fun n ↦
            ∇ (fun y ↦ mtaConModel (F i) q (M_q_seq (φ n) i) y (x (φ n))) (x (φ n + 1)))
          atTop (𝓝 (∇ (F i) x_inf)) := fun i ↦ by
        have hrew : (fun n ↦
              ∇ (fun y ↦ mtaConModel (F i) q (M_q_seq (φ n) i) y (x (φ n))) (x (φ n + 1))) =
            fun n ↦ ∇ (fun y ↦ mtaConModel (F i) q 0 y (x (φ n))) (x (φ n + 1)) +
              ((M_q_seq (φ n) i / (q.factorial : ℝ)) *
                ‖x (φ n + 1) - x (φ n)‖ ^ (q - 1)) • (x (φ n + 1) - x (φ n)) := by
          ext n
          rw [gradient_mtaConModel hq (hF_cd i).contDiffAt (M_q_seq (φ n) i),
            gradient_mtaConModel hq (hF_cd i).contDiffAt 0]
          simp [zero_div, zero_mul, zero_smul]
        rw [hrew]
        have h0 := (continuous_gradient_mtaConModel hq (hF_cd i) 0).continuousAt.tendsto.comp
          (hx_next_lim.prodMk_nhds hx_curr_lim)
        rw [gradient_mtaConModel_self hq (hF_cd i).contDiffAt 0] at h0
        have hMq_i := (continuous_apply i).continuousAt.tendsto.comp hMq_lim
        have hreg : Tendsto (fun n ↦ ((M_q_seq (φ n) i / (q.factorial : ℝ)) *
            ‖x (φ n + 1) - x (φ n)‖ ^ (q - 1)) • (x (φ n + 1) - x (φ n))) atTop (𝓝 0) := by
          simpa using ((hMq_i.div_const _).mul (hstep_sub.pow (q - 1))).smul hdiff_zero_vec
        simpa using h0.add hreg
      have hdiv_tend : Tendsto
          (fun n ↦ (s (φ n))⁻¹ •
            (∇ (fun y ↦ mtaObjModel F₀ p q (M_p_seq (φ n)) M y (x (φ n))) (x (φ n + 1)) +
              Λ (φ n + 1) + ∑ i : Fin m, u (φ n + 1) i •
                ∇ (fun y ↦ mtaConModel (F i) q (M_q_seq (φ n) i) y (x (φ n))) (x (φ n + 1))))
          atTop (𝓝 (∑ i : Fin m, u_lim i • ∇ (F i) x_inf)) := by
        have hrew : (fun n ↦ (s (φ n))⁻¹ •
              (∇ (fun y ↦ mtaObjModel F₀ p q (M_p_seq (φ n)) M y (x (φ n))) (x (φ n + 1)) +
                Λ (φ n + 1) + ∑ i : Fin m, u (φ n + 1) i •
                  ∇ (fun y ↦ mtaConModel (F i) q (M_q_seq (φ n) i) y (x (φ n))) (x (φ n + 1)))) =
            fun n ↦ (s (φ n))⁻¹ •
                (∇ (fun y ↦ mtaObjModel F₀ p q (M_p_seq (φ n)) M y (x (φ n))) (x (φ n + 1)) +
                  Λ (φ n + 1)) +
              ∑ i : Fin m, w (ψ n) i •
                ∇ (fun y ↦ mtaConModel (F i) q (M_q_seq (φ n) i) y (x (φ n))) (x (φ n + 1)) := by
          ext n; rw [smul_add, Finset.smul_sum]; congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul]; congr 1; simp [w, φ, div_eq_inv_mul]
        rw [hrew]
        have h1 : Tendsto
            (fun n ↦ (s (φ n))⁻¹ •
              (∇ (fun y ↦ mtaObjModel F₀ p q (M_p_seq (φ n)) M y (x (φ n))) (x (φ n + 1)) +
                Λ (φ n + 1))) atTop (𝓝 0) := by
          simpa using hs_inv_lim.smul (hgrad_obj_lim.add hΛ_lim)
        have h2 : Tendsto
            (fun n ↦ ∑ i : Fin m, w (ψ n) i •
              ∇ (fun y ↦ mtaConModel (F i) q (M_q_seq (φ n) i) y (x (φ n))) (x (φ n + 1)))
            atTop (𝓝 (∑ i : Fin m, u_lim i • ∇ (F i) x_inf)) :=
          tendsto_finsetSum _ fun i _ ↦
            ((continuous_apply i).continuousAt.tendsto.comp hu_lim).smul (hgrad_con_lim i)
        simpa using h1.add h2
      have hdiv_zero : Tendsto
          (fun n ↦ ‖(s (φ n))⁻¹ •
            (∇ (fun y ↦ mtaObjModel F₀ p q (M_p_seq (φ n)) M y (x (φ n))) (x (φ n + 1)) +
              Λ (φ n + 1) + ∑ i : Fin m, u (φ n + 1) i •
                ∇ (fun y ↦ mtaConModel (F i) q (M_q_seq (φ n) i) y (x (φ n))) (x (φ n + 1)))‖)
          atTop (𝓝 0) := by
        have hpow0 : Tendsto (fun n ↦ (s (φ n))⁻¹ * (η₁ * ‖x (φ n + 1) - x (φ n)‖ ^ min p q))
            atTop (𝓝 0) := by
          have hstep_pow : Tendsto (fun n ↦ ‖x (φ n + 1) - x (φ n)‖ ^ min p q) atTop (𝓝 0) := by
            simpa [zero_pow (by omega : min p q ≠ 0)] using hstep_sub.pow (min p q)
          simpa using hs_inv_lim.mul (hstep_pow.const_mul η₁)
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hpow0
        have hs_pos_n : 0 < s (φ n) := hs_pos_sub (ψ n)
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos_n.le)]
        exact mul_le_mul_of_nonneg_left (isMTAApproxKKT_iff.mp (hakkt (φ n))).2.2.1
          (inv_nonneg.mpr hs_pos_n.le)
      exact norm_eq_zero.mp (tendsto_nhds_unique hdiv_tend.norm hdiv_zero)
    have hcomp_lim : ∀ i : Fin m, u_lim i * F i x_inf = 0 := fun i ↦ by
      have hcon_lim : Tendsto
          (fun n ↦ mtaConModel (F i) q (M_q_seq (φ n) i) (x (φ n + 1)) (x (φ n)))
          atTop (𝓝 (F i x_inf)) := by
        have hrew : (fun n ↦ mtaConModel (F i) q (M_q_seq (φ n) i) (x (φ n + 1)) (x (φ n))) =
            fun n ↦ mtaConModel (F i) q 0 (x (φ n + 1)) (x (φ n)) +
              (M_q_seq (φ n) i / ((q + 1).factorial : ℝ)) *
                ‖x (φ n + 1) - x (φ n)‖ ^ (q + 1) := by
          ext n; simp [mtaConModel_def]
        rw [hrew]
        have h0 := (continuous_mtaConModel (hF_cd i) 0).continuousAt.tendsto.comp
          (hx_next_lim.prodMk_nhds hx_curr_lim)
        rw [mtaConModel_self] at h0
        have hMq_i := (continuous_apply i).continuousAt.tendsto.comp hMq_lim
        have hstep_pow : Tendsto (fun n ↦ ‖x (φ n + 1) - x (φ n)‖ ^ (q + 1)) atTop (𝓝 0) := by
          simpa [zero_pow (Nat.succ_ne_zero q)] using hstep_sub.pow (q + 1)
        have hreg : Tendsto (fun n ↦ (M_q_seq (φ n) i / ((q + 1).factorial : ℝ)) *
            ‖x (φ n + 1) - x (φ n)‖ ^ (q + 1)) atTop (𝓝 0) := by
          simpa using (hMq_i.div_const _).mul hstep_pow
        simpa using h0.add hreg
      have hprod_lim :=
        (((continuous_apply i).continuousAt.tendsto.comp hu_lim).mul hcon_lim).abs
      have hprod_zero : Tendsto
          (fun n ↦ |w (ψ n) i * mtaConModel (F i) q (M_q_seq (φ n) i) (x (φ n + 1)) (x (φ n))|)
          atTop (𝓝 0) := by
        have hrhs0 : Tendsto
            (fun n ↦ (s (φ n))⁻¹ * ((η₂ / ((q + 1).factorial : ℝ)) *
              ‖x (φ n + 1) - x (φ n)‖ ^ (q + 1))) atTop (𝓝 0) := by
          have hstep_pow : Tendsto (fun n ↦ ‖x (φ n + 1) - x (φ n)‖ ^ (q + 1)) atTop (𝓝 0) := by
            simpa [zero_pow (Nat.succ_ne_zero q)] using hstep_sub.pow (q + 1)
          simpa using hs_inv_lim.mul (hstep_pow.const_mul (η₂ / ((q + 1).factorial : ℝ)))
        refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hrhs0
        have hs_pos_n : 0 < s (φ n) := hs_pos_sub (ψ n)
        have hrew : |w (ψ n) i * mtaConModel (F i) q (M_q_seq (φ n) i) (x (φ n + 1)) (x (φ n))| =
            (s (φ n))⁻¹ *
              |u (φ n + 1) i * mtaConModel (F i) q (M_q_seq (φ n) i) (x (φ n + 1)) (x (φ n))| := by
          change |u (φ n + 1) i / s (φ n) *
              mtaConModel (F i) q (M_q_seq (φ n) i) (x (φ n + 1)) (x (φ n))| = _
          rw [div_eq_inv_mul, mul_assoc, abs_mul, abs_of_pos (inv_pos.mpr hs_pos_n)]
        rw [hrew]
        exact mul_le_mul_of_nonneg_left ((isMTAApproxKKT_iff.mp (hakkt (φ n))).2.2.2.1 i)
          (inv_nonneg.mpr hs_pos_n.le)
      exact abs_eq_zero.mp (tendsto_nhds_unique hprod_lim hprod_zero)
    obtain ⟨d, hd⟩ := hasMFCQ_iff.mp hmfcq x_inf hx_inf_feas
    have hex_pos : ∃ i : Fin m, 0 < u_lim i := by
      by_contra hnone; push Not at hnone
      have hsum0 : ∑ i : Fin m, u_lim i = 0 :=
        Finset.sum_eq_zero fun i _ ↦ le_antisymm (hnone i) (hu_lim_nn i)
      linarith [hu_lim_sum]
    obtain ⟨i₀, hi₀_pos⟩ := hex_pos
    have hi₀_act : i₀ ∈ activeSet F x_inf := by
      rw [mem_activeSet_iff]
      rcases mul_eq_zero.mp (hcomp_lim i₀) with h1 | h2
      · linarith
      · exact h2
    have hinner_neg : ⟪∑ i : Fin m, u_lim i • ∇ (F i) x_inf, d⟫ < 0 := by
      rw [sum_inner]
      refine Finset.sum_neg' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · rw [real_inner_smul_left]
        by_cases hi : i ∈ activeSet F x_inf
        · exact mul_nonpos_of_nonneg_of_nonpos (hu_lim_nn i) (hd i hi).le
        · have hui0 : u_lim i = 0 := by
            rcases mul_eq_zero.mp (hcomp_lim i) with h1 | h2
            · exact h1
            · exact absurd (mem_activeSet_iff.mpr h2) hi
          rw [hui0, zero_mul]
      · rw [real_inner_smul_left]
        exact mul_neg_of_pos_of_neg hi₀_pos (hd i₀ hi₀_act)
    rw [hstat_lim, inner_zero_left] at hinner_neg
    exact lt_irrefl 0 hinner_neg
  obtain ⟨C_u, hCu_pos, hCu⟩ := hsum_bdd
  refine ⟨C_u, hCu_pos, hCu, fun k ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg hCu_pos.le]
  intro i
  rw [Real.norm_of_nonneg (hu_nn k i)]
  exact (Finset.single_le_sum (fun j _ ↦ hu_nn k j) (Finset.mem_univ i)).trans (hCu k)

/-- Subsequential KKT convergence for adaptive moving Taylor iterates on a finite-dimensional real
inner product space under uniformly bounded regularization parameters `0 ≤ M_p_seq k ≤ M_p_max` and
`0 ≤ M_q_seq k i ≤ M_q_max i`. -/
theorem adaptive_mta_exists_subseq_tendsto_isKKTPoint [FiniteDimensional ℝ E] {m : ℕ}
    {F₀ h : E → ℝ} {F : Fin m → E → ℝ} {p q : ℕ}
    {L_p M_p_max M η₁ η₂ η₃ C_u D : ℝ} {L_q M_q_max : Fin m → ℝ}
    {M_p_seq : ℕ → ℝ} {M_q_seq : ℕ → Fin m → ℝ} {x : ℕ → E} {u : ℕ → Fin m → ℝ} {Λ : ℕ → E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q) (hM : 0 ≤ M) (hη₂ : 0 ≤ η₂)
    (hMp_nn : ∀ k, 0 ≤ M_p_seq k) (hMp_le : ∀ k, M_p_seq k ≤ M_p_max)
    (hMq_nn : ∀ k i, 0 ≤ M_q_seq k i) (hMq_le : ∀ k i, M_q_seq k i ≤ M_q_max i)
    (hCu : ∀ k i, u (k + 1) i ≤ C_u) (hCu_nn : 0 ≤ C_u) (hD : ∀ k, ‖x k‖ ≤ D)
    (hfeas : ∀ k, x k ∈ feasibleSet F)
    (hstep_zero : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0))
    (hakkt : ∀ k, IsMTAApproxKKT F₀ h F p q (M_p_seq k) M (M_q_seq k) η₁ η₂ η₃
      (x k) (x (k + 1)) (u (k + 1)) (Λ (k + 1))) :
    ∃ xStar : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (x ∘ φ) atTop (𝓝 xStar) ∧ IsKKTPoint F₀ h F xStar := by
  have hp : 1 ≤ p := (hasSmoothData_iff.mp hsmooth).1
  have hq : 1 ≤ q := (hasSmoothData_iff.mp hsmooth).2.1
  have hpow0 : ∀ r : ℕ, r ≠ 0 → Tendsto (fun k ↦ ‖x (k + 1) - x k‖ ^ r) atTop (𝓝 0) :=
    fun r hr ↦ by simpa [zero_pow hr] using hstep_zero.pow r
  have hrhs_zero : Tendsto
      (fun k ↦ mtaConstC1 p L_p M_p_max * ‖x (k + 1) - x k‖ ^ p + η₁ * ‖x (k + 1) - x k‖ ^ min p q +
        mtaConstC2 q M η₂ C_u L_q M_q_max * ‖x (k + 1) - x k‖ ^ q) atTop (𝓝 0) := by
    simpa using (((hpow0 p (by omega)).const_mul _).add
      ((hpow0 (min p q) (by omega)).const_mul _)).add ((hpow0 q (by omega)).const_mul _)
  refine exists_subseq_tendsto_isKKTPoint_of_tendsto_measure_zero hsmooth
    (fun k ↦ (isMTAApproxKKT_iff.mp (hakkt k)).1) hCu
    (fun k ↦ (isMTAApproxKKT_iff.mp (hakkt k)).2.1) hD hfeas
    (squeeze_zero (fun _ ↦ kktOptimalityMeasure_nonneg _ _ _ _ _ _) (fun k ↦ ?_) hrhs_zero)
  have h1 := kktOptimalityMeasure_le_step_norm hsmooth (hMp_nn k) hM (hMq_nn k) hη₂
    (hCu k) hCu_nn (hfeas (k + 1)) (hakkt k)
  have hC1_le : mtaConstC1 p L_p (M_p_seq k) ≤ mtaConstC1 p L_p M_p_max := by
    rw [mtaConstC1_def, mtaConstC1_def]
    exact div_le_div_of_nonneg_right (by linarith [hMp_le k]) (Nat.cast_nonneg _)
  have hC2_le := mtaConstC2_mono q M L_q hη₂ hCu_nn (hMq_le k)
  linarith [mul_le_mul_of_nonneg_right hC1_le (pow_nonneg (norm_nonneg (x (k + 1) - x k)) p),
    mul_le_mul_of_nonneg_right hC2_le (pow_nonneg (norm_nonneg (x (k + 1) - x k)) q)]

/-- Global `O(k^{-min(q/(q+1), p/(p+1))})` sublinear convergence rate for adaptive moving Taylor
iterations satisfying the adaptive composite decrease condition with `R_p > 0`, `M > 0`, `D > 0`,
and uniformly bounded regularization parameters `0 ≤ M_p_seq k ≤ M_p_max` and
`0 ≤ M_q_seq k i ≤ M_q_max i`. -/
theorem adaptive_mta_min_kktOptimalityMeasure_le_rate {m : ℕ} {F₀ h : E → ℝ}
    {F : Fin m → E → ℝ} {p q : ℕ}
    {L_p R_p M η₁ η₂ η₃ M_p_max C_u D F_inf : ℝ} {L_q M_q_max : Fin m → ℝ}
    {M_p_seq : ℕ → ℝ} {M_q_seq : ℕ → Fin m → ℝ} {x : ℕ → E} {u : ℕ → Fin m → ℝ} {Λ : ℕ → E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hRp : 0 < R_p) (hM : 0 < M) (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂)
    (hMp_nn : ∀ k, 0 ≤ M_p_seq k) (hMp_le : ∀ k, M_p_seq k ≤ M_p_max)
    (hMq_nn : ∀ k i, 0 ≤ M_q_seq k i) (hMq_le : ∀ k i, M_q_seq k i ≤ M_q_max i)
    (hCu : ∀ k i, u (k + 1) i ≤ C_u) (hCu_nn : 0 ≤ C_u)
    (hD_pos : 0 < D) (hD : ∀ k, ‖x k‖ ≤ D) (hfeas : ∀ k, x k ∈ feasibleSet F)
    (hFinf : ∀ k, F_inf ≤ compositeObj F₀ h (x k))
    (hadapt_desc : ∀ k,
      (R_p / ((p + 1).factorial : ℝ)) * ‖x (k + 1) - x k‖ ^ (p + 1) +
          (M / ((q + 1).factorial : ℝ)) * ‖x (k + 1) - x k‖ ^ (q + 1) ≤
        compositeObj F₀ h (x k) - compositeObj F₀ h (x (k + 1)))
    (hakkt : ∀ k, IsMTAApproxKKT F₀ h F p q (M_p_seq k) M (M_q_seq k) η₁ η₂ η₃
      (x k) (x (k + 1)) (u (k + 1)) (Λ (k + 1))) {k : ℕ} (hk : 1 ≤ k) :
    ∃ j ∈ Finset.Icc 1 k, kktOptimalityMeasure F₀ F q (x j) (u j) (Λ j) ≤
      adaptiveMTAConstC p q L_p M_p_max R_p M η₁ η₂ C_u D
          (compositeObj F₀ h (x 0) - F_inf) L_q M_q_max /
        (k : ℝ) ^ min ((q : ℝ) / ((q : ℝ) + 1)) ((p : ℝ) / ((p : ℝ) + 1)) := by
  rcases hasSmoothData_iff.mp hsmooth with ⟨hp, hq, hLp_pos, hLq_pos, _, _, _, _, _, _⟩
  have hstep_meas : ∀ t, kktOptimalityMeasure F₀ F q (x (t + 1)) (u (t + 1)) (Λ (t + 1)) ≤
      mtaConstC1 p L_p M_p_max * ‖x (t + 1) - x t‖ ^ p + η₁ * ‖x (t + 1) - x t‖ ^ min p q +
        mtaConstC2 q M η₂ C_u L_q M_q_max * ‖x (t + 1) - x t‖ ^ q := fun t ↦ by
    have h1 := kktOptimalityMeasure_le_step_norm hsmooth (hMp_nn t) hM.le (hMq_nn t) hη₂
      (hCu t) hCu_nn (hfeas (t + 1)) (hakkt t)
    have hC1_le : mtaConstC1 p L_p (M_p_seq t) ≤ mtaConstC1 p L_p M_p_max := by
      rw [mtaConstC1_def, mtaConstC1_def]
      exact div_le_div_of_nonneg_right (by linarith [hMp_le t]) (Nat.cast_nonneg _)
    have hC2_le := mtaConstC2_mono q M L_q hη₂ hCu_nn (hMq_le t)
    linarith [mul_le_mul_of_nonneg_right hC1_le (pow_nonneg (norm_nonneg (x (t + 1) - x t)) p),
      mul_le_mul_of_nonneg_right hC2_le (pow_nonneg (norm_nonneg (x (t + 1) - x t)) q)]
  obtain ⟨j, hj, hle⟩ := min_kktOptimalityMeasure_le_of_step_bounds (s_q := q + 1) (s_p := p + 1)
    hp hq (by omega) (by omega)
    (mtaConstC1_nonneg hLp_pos.le ((hMp_nn 0).trans (hMp_le 0))) hη₁
    (mtaConstC2_nonneg hM.le hη₂ hCu_nn (fun i ↦ (hLq_pos i).le)
      (fun i ↦ (hMq_nn 0 i).trans (hMq_le 0 i)))
    hM hRp hD_pos hD hFinf
    (fun hqp ↦ by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; nlinarith [show (q : ℝ) ≤ (p : ℝ) by exact_mod_cast hqp])
    (fun hpq ↦ by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; nlinarith [show (p : ℝ) ≤ (q : ℝ) by exact_mod_cast hpq])
    hstep_meas
    (fun t ↦ by
      have : 0 ≤ (R_p / ((p + 1).factorial : ℝ)) * ‖x (t + 1) - x t‖ ^ (p + 1) := by positivity
      linarith [hadapt_desc t])
    (fun t ↦ by
      have : 0 ≤ (M / ((q + 1).factorial : ℝ)) * ‖x (t + 1) - x t‖ ^ (q + 1) := by positivity
      linarith [hadapt_desc t]) hk
  exact ⟨j, hj, by rw [adaptiveMTAConstC_def]; simpa [Nat.cast_add, Nat.cast_one] using hle⟩

end AdaptiveConvergence

/-! ### 3. Coupled Algorithm 2 Iteration, Parameter Invariants, and End-to-End Convergence -/

section CoupledAlgorithm2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Candidate trial condition at doubling index `j : ℕ` in Step 1 of Algorithm 2
(`\label{alg:adap1}`, lines 608–617): `(x_next, u_next, Λ_next)`
satisfies `IsMTADescent` and `IsMTAApproxKKT` with parameters `2^j * M_p_cur` and
`2^j * M_q_cur`, together with the adaptive decrease inequality and primal feasibility. -/
def IsAdaptiveMTATrial {m : ℕ} (F₀ h : E → ℝ) (F : Fin m → E → ℝ) (p q : ℕ)
    (R_p M η₁ η₂ η₃ M_p_cur : ℝ) (M_q_cur : Fin m → ℝ) (x_curr : E) (j : ℕ)
    (x_next : E) (u_next : Fin m → ℝ) (Λ_next : E) : Prop :=
  IsMTADescent F₀ h p q ((2 : ℝ) ^ j * M_p_cur) M x_curr x_next ∧
  IsMTAApproxKKT F₀ h F p q ((2 : ℝ) ^ j * M_p_cur) M (fun i ↦ (2 : ℝ) ^ j * M_q_cur i)
    η₁ η₂ η₃ x_curr x_next u_next Λ_next ∧
  (R_p / ((p + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (p + 1) +
      (M / ((q + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (q + 1) ≤
    compositeObj F₀ h x_curr - compositeObj F₀ h x_next ∧
  x_next ∈ feasibleSet F

theorem isAdaptiveMTATrial_def {m : ℕ} (F₀ h : E → ℝ) (F : Fin m → E → ℝ) (p q : ℕ)
    (R_p M η₁ η₂ η₃ M_p_cur : ℝ) (M_q_cur : Fin m → ℝ) (x_curr : E) (j : ℕ)
    (x_next : E) (u_next : Fin m → ℝ) (Λ_next : E) :
    IsAdaptiveMTATrial F₀ h F p q R_p M η₁ η₂ η₃ M_p_cur M_q_cur x_curr j x_next u_next Λ_next =
      (IsMTADescent F₀ h p q ((2 : ℝ) ^ j * M_p_cur) M x_curr x_next ∧
        IsMTAApproxKKT F₀ h F p q ((2 : ℝ) ^ j * M_p_cur) M (fun i ↦ (2 : ℝ) ^ j * M_q_cur i)
          η₁ η₂ η₃ x_curr x_next u_next Λ_next ∧
        (R_p / ((p + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (p + 1) +
            (M / ((q + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (q + 1) ≤
          compositeObj F₀ h x_curr - compositeObj F₀ h x_next ∧
        x_next ∈ feasibleSet F) := by rfl

@[simp, grind =]
theorem isAdaptiveMTATrial_iff {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ} {p q : ℕ}
    {R_p M η₁ η₂ η₃ M_p_cur : ℝ} {M_q_cur : Fin m → ℝ} {x_curr : E} {j : ℕ}
    {x_next : E} {u_next : Fin m → ℝ} {Λ_next : E} :
    IsAdaptiveMTATrial F₀ h F p q R_p M η₁ η₂ η₃ M_p_cur M_q_cur x_curr j x_next u_next Λ_next ↔
      IsMTADescent F₀ h p q ((2 : ℝ) ^ j * M_p_cur) M x_curr x_next ∧
      IsMTAApproxKKT F₀ h F p q ((2 : ℝ) ^ j * M_p_cur) M (fun i ↦ (2 : ℝ) ^ j * M_q_cur i)
        η₁ η₂ η₃ x_curr x_next u_next Λ_next ∧
      (R_p / ((p + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (p + 1) +
          (M / ((q + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (q + 1) ≤
        compositeObj F₀ h x_curr - compositeObj F₀ h x_next ∧
      x_next ∈ feasibleSet F := by rfl

/-- Single outer iteration of Algorithm 2 (`\label{alg:adap1}`, lines 608–621): `j` is the
minimal doubling index whose subproblem candidate satisfies `\eqref{desc:adaptiveMTA}`, and Step 2
updates `M_{p,k+1} = max(2^{j-1} M_{p,k}, M_{p,0})` and
`M_{q,k+1}^i = max(2^{j-1} M_{q,k}^i, M_{q,0}^i)`. -/
def IsAdaptiveMTAStep {m : ℕ} (F₀ h : E → ℝ) (F : Fin m → E → ℝ) (p q : ℕ)
    (R_p M η₁ η₂ η₃ M_p0 : ℝ) (M_q0 : Fin m → ℝ)
    (x_curr : E) (M_p_cur : ℝ) (M_q_cur : Fin m → ℝ)
    (j : ℕ) (x_next : E) (u_next : Fin m → ℝ) (Λ_next : E)
    (M_p_next : ℝ) (M_q_next : Fin m → ℝ) : Prop :=
  IsAdaptiveMTATrial F₀ h F p q R_p M η₁ η₂ η₃ M_p_cur M_q_cur x_curr j x_next u_next Λ_next ∧
  (∀ j' < j, ∃ x' u' Λ',
    IsMTADescent F₀ h p q ((2 : ℝ) ^ j' * M_p_cur) M x_curr x' ∧
    IsMTAApproxKKT F₀ h F p q ((2 : ℝ) ^ j' * M_p_cur) M (fun i ↦ (2 : ℝ) ^ j' * M_q_cur i)
      η₁ η₂ η₃ x_curr x' u' Λ' ∧
    ¬ ((R_p / ((p + 1).factorial : ℝ)) * ‖x' - x_curr‖ ^ (p + 1) +
        (M / ((q + 1).factorial : ℝ)) * ‖x' - x_curr‖ ^ (q + 1) ≤
      compositeObj F₀ h x_curr - compositeObj F₀ h x' ∧
      x' ∈ feasibleSet F)) ∧
  M_p_next = max ((2 : ℝ) ^ ((j : ℤ) - 1) * M_p_cur) M_p0 ∧
  ∀ i : Fin m, M_q_next i = max ((2 : ℝ) ^ ((j : ℤ) - 1) * M_q_cur i) (M_q0 i)

theorem isAdaptiveMTAStep_def {m : ℕ} (F₀ h : E → ℝ) (F : Fin m → E → ℝ) (p q : ℕ)
    (R_p M η₁ η₂ η₃ M_p0 : ℝ) (M_q0 : Fin m → ℝ)
    (x_curr : E) (M_p_cur : ℝ) (M_q_cur : Fin m → ℝ)
    (j : ℕ) (x_next : E) (u_next : Fin m → ℝ) (Λ_next : E)
    (M_p_next : ℝ) (M_q_next : Fin m → ℝ) :
    IsAdaptiveMTAStep F₀ h F p q R_p M η₁ η₂ η₃ M_p0 M_q0 x_curr M_p_cur M_q_cur j x_next
        u_next Λ_next M_p_next M_q_next =
      (IsAdaptiveMTATrial F₀ h F p q R_p M η₁ η₂ η₃ M_p_cur M_q_cur x_curr j x_next u_next Λ_next ∧
        (∀ j' < j, ∃ x' u' Λ',
          IsMTADescent F₀ h p q ((2 : ℝ) ^ j' * M_p_cur) M x_curr x' ∧
          IsMTAApproxKKT F₀ h F p q ((2 : ℝ) ^ j' * M_p_cur) M (fun i ↦ (2 : ℝ) ^ j' * M_q_cur i)
            η₁ η₂ η₃ x_curr x' u' Λ' ∧
          ¬ ((R_p / ((p + 1).factorial : ℝ)) * ‖x' - x_curr‖ ^ (p + 1) +
              (M / ((q + 1).factorial : ℝ)) * ‖x' - x_curr‖ ^ (q + 1) ≤
            compositeObj F₀ h x_curr - compositeObj F₀ h x' ∧
            x' ∈ feasibleSet F)) ∧
        M_p_next = max ((2 : ℝ) ^ ((j : ℤ) - 1) * M_p_cur) M_p0 ∧
        ∀ i : Fin m, M_q_next i = max ((2 : ℝ) ^ ((j : ℤ) - 1) * M_q_cur i) (M_q0 i)) := by rfl

@[simp, grind =]
theorem isAdaptiveMTAStep_iff {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ} {p q : ℕ}
    {R_p M η₁ η₂ η₃ M_p0 : ℝ} {M_q0 : Fin m → ℝ}
    {x_curr : E} {M_p_cur : ℝ} {M_q_cur : Fin m → ℝ}
    {j : ℕ} {x_next : E} {u_next : Fin m → ℝ} {Λ_next : E}
    {M_p_next : ℝ} {M_q_next : Fin m → ℝ} :
    IsAdaptiveMTAStep F₀ h F p q R_p M η₁ η₂ η₃ M_p0 M_q0 x_curr M_p_cur M_q_cur j x_next
        u_next Λ_next M_p_next M_q_next ↔
      IsAdaptiveMTATrial F₀ h F p q R_p M η₁ η₂ η₃ M_p_cur M_q_cur x_curr j x_next u_next Λ_next ∧
      (∀ j' < j, ∃ x' u' Λ',
        IsMTADescent F₀ h p q ((2 : ℝ) ^ j' * M_p_cur) M x_curr x' ∧
        IsMTAApproxKKT F₀ h F p q ((2 : ℝ) ^ j' * M_p_cur) M (fun i ↦ (2 : ℝ) ^ j' * M_q_cur i)
          η₁ η₂ η₃ x_curr x' u' Λ' ∧
        ¬ ((R_p / ((p + 1).factorial : ℝ)) * ‖x' - x_curr‖ ^ (p + 1) +
            (M / ((q + 1).factorial : ℝ)) * ‖x' - x_curr‖ ^ (q + 1) ≤
          compositeObj F₀ h x_curr - compositeObj F₀ h x' ∧
          x' ∈ feasibleSet F)) ∧
      M_p_next = max ((2 : ℝ) ^ ((j : ℤ) - 1) * M_p_cur) M_p0 ∧
      ∀ i : Fin m, M_q_next i = max ((2 : ℝ) ^ ((j : ℤ) - 1) * M_q_cur i) (M_q0 i) := by rfl

/-- Full coupled sequence generated by Algorithm 2 starting from
`(M_p0, M_q0)`. -/
def IsAdaptiveMTASeq {m : ℕ} (F₀ h : E → ℝ) (F : Fin m → E → ℝ) (p q : ℕ)
    (R_p M η₁ η₂ η₃ M_p0 : ℝ) (M_q0 : Fin m → ℝ)
    (M_p_seq : ℕ → ℝ) (M_q_seq : ℕ → Fin m → ℝ) (j_seq : ℕ → ℕ)
    (x : ℕ → E) (u : ℕ → Fin m → ℝ) (Λ : ℕ → E) : Prop :=
  M_p_seq 0 = M_p0 ∧
  (∀ i : Fin m, M_q_seq 0 i = M_q0 i) ∧
  ∀ k : ℕ, IsAdaptiveMTAStep F₀ h F p q R_p M η₁ η₂ η₃ M_p0 M_q0
    (x k) (M_p_seq k) (M_q_seq k) (j_seq k) (x (k + 1)) (u (k + 1)) (Λ (k + 1))
    (M_p_seq (k + 1)) (M_q_seq (k + 1))

theorem isAdaptiveMTASeq_def {m : ℕ} (F₀ h : E → ℝ) (F : Fin m → E → ℝ) (p q : ℕ)
    (R_p M η₁ η₂ η₃ M_p0 : ℝ) (M_q0 : Fin m → ℝ)
    (M_p_seq : ℕ → ℝ) (M_q_seq : ℕ → Fin m → ℝ) (j_seq : ℕ → ℕ)
    (x : ℕ → E) (u : ℕ → Fin m → ℝ) (Λ : ℕ → E) :
    IsAdaptiveMTASeq F₀ h F p q R_p M η₁ η₂ η₃ M_p0 M_q0 M_p_seq M_q_seq j_seq x u Λ =
      (M_p_seq 0 = M_p0 ∧
        (∀ i : Fin m, M_q_seq 0 i = M_q0 i) ∧
        ∀ k : ℕ, IsAdaptiveMTAStep F₀ h F p q R_p M η₁ η₂ η₃ M_p0 M_q0
          (x k) (M_p_seq k) (M_q_seq k) (j_seq k) (x (k + 1)) (u (k + 1)) (Λ (k + 1))
          (M_p_seq (k + 1)) (M_q_seq (k + 1))) := by rfl

@[simp, grind =]
theorem isAdaptiveMTASeq_iff {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ} {p q : ℕ}
    {R_p M η₁ η₂ η₃ M_p0 : ℝ} {M_q0 : Fin m → ℝ}
    {M_p_seq : ℕ → ℝ} {M_q_seq : ℕ → Fin m → ℝ} {j_seq : ℕ → ℕ}
    {x : ℕ → E} {u : ℕ → Fin m → ℝ} {Λ : ℕ → E} :
    IsAdaptiveMTASeq F₀ h F p q R_p M η₁ η₂ η₃ M_p0 M_q0 M_p_seq M_q_seq j_seq x u Λ ↔
      M_p_seq 0 = M_p0 ∧
      (∀ i : Fin m, M_q_seq 0 i = M_q0 i) ∧
      ∀ k : ℕ, IsAdaptiveMTAStep F₀ h F p q R_p M η₁ η₂ η₃ M_p0 M_q0
        (x k) (M_p_seq k) (M_q_seq k) (j_seq k) (x (k + 1)) (u (k + 1)) (Λ (k + 1))
        (M_p_seq (k + 1)) (M_q_seq (k + 1)) := by rfl

/-- Given any candidate subproblem oracle `cand : ℕ → E × (Fin m → ℝ) × E` producing
`IsMTADescent` + `IsMTAApproxKKT` steps at each trial doubling factor `2^j`, Algorithm 2's
inner loop terminates at the minimal accepting index `j : ℕ` and yields a valid
`IsAdaptiveMTAStep`. -/
theorem exists_minimal_adaptive_mta_trial {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ}
    {p q : ℕ} {L_p R_p M η₁ η₂ η₃ M_p0 M_p_cur : ℝ} {L_q M_q0 M_q_cur : Fin m → ℝ}
    {x_curr : E} (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hMp_pos : 0 < M_p_cur) (hMq_pos : ∀ i, 0 < M_q_cur i)
    (cand : ℕ → E × (Fin m → ℝ) × E)
    (hcand : ∀ j : ℕ,
      IsMTADescent F₀ h p q ((2 : ℝ) ^ j * M_p_cur) M x_curr (cand j).1 ∧
      IsMTAApproxKKT F₀ h F p q ((2 : ℝ) ^ j * M_p_cur) M (fun i ↦ (2 : ℝ) ^ j * M_q_cur i)
        η₁ η₂ η₃ x_curr (cand j).1 (cand j).2.1 (cand j).2.2) :
    ∃ j : ℕ, IsAdaptiveMTAStep F₀ h F p q R_p M η₁ η₂ η₃ M_p0 M_q0 x_curr M_p_cur M_q_cur j
      (cand j).1 (cand j).2.1 (cand j).2.2
      (max ((2 : ℝ) ^ ((j : ℤ) - 1) * M_p_cur) M_p0)
      (fun i ↦ max ((2 : ℝ) ^ ((j : ℤ) - 1) * M_q_cur i) (M_q0 i)) := by
  classical
  let P : ℕ → Prop := fun j ↦
    (R_p / ((p + 1).factorial : ℝ)) * ‖(cand j).1 - x_curr‖ ^ (p + 1) +
        (M / ((q + 1).factorial : ℝ)) * ‖(cand j).1 - x_curr‖ ^ (q + 1) ≤
      compositeObj F₀ h x_curr - compositeObj F₀ h (cand j).1 ∧
    (cand j).1 ∈ feasibleSet F
  have hex : ∃ j : ℕ, P j := by
    obtain ⟨j, _, _, hj_ok⟩ := adaptive_mta_inner_loop_terminates hsmooth hMp_pos hMq_pos
    exact ⟨j, hj_ok x_curr (cand j).1 (cand j).2.1 (cand j).2.2 (hcand j).1 (hcand j).2⟩
  refine ⟨Nat.find hex, ?_, ?_, rfl, fun _ ↦ rfl⟩
  · exact ⟨(hcand _).1, (hcand _).2, Nat.find_spec hex⟩
  · intro j' hj'
    exact ⟨(cand j').1, (cand j').2.1, (cand j').2.2, (hcand j').1, (hcand j').2,
      Nat.find_min hex hj'⟩

/-- Coupled upper bound `max M_{p,0} (max (R_p + L_p) (sup_i (M_{p,0}/M_{q,0}^i)(η_3 + L_q^i)))`
for the outer sequence `M_{p,k}` in Algorithm 2. -/
noncomputable def adaptiveMTAMpCap {m : ℕ} (L_p R_p η₃ M_p0 : ℝ) (L_q M_q0 : Fin m → ℝ) : ℝ :=
  max M_p0 (Finset.univ.sup' ⟨none, Finset.mem_univ none⟩
    (fun r : Option (Fin m) ↦ r.elim (R_p + L_p) fun i ↦ (M_p0 / M_q0 i) * (η₃ + L_q i)))

theorem adaptiveMTAMpCap_def {m : ℕ} (L_p R_p η₃ M_p0 : ℝ) (L_q M_q0 : Fin m → ℝ) :
    adaptiveMTAMpCap L_p R_p η₃ M_p0 L_q M_q0 =
      max M_p0 (Finset.univ.sup' ⟨none, Finset.mem_univ none⟩
        (fun r : Option (Fin m) ↦
          r.elim (R_p + L_p) fun i ↦ (M_p0 / M_q0 i) * (η₃ + L_q i))) := by rfl

/-- Coupled upper bound `(M_{q,0}^i / M_{p,0}) * adaptiveMTAMpCap` for `M_{q,k}^i` in
Algorithm 2. -/
noncomputable def adaptiveMTAMqCap {m : ℕ} (L_p R_p η₃ M_p0 : ℝ) (L_q M_q0 : Fin m → ℝ)
    (i : Fin m) : ℝ :=
  (M_q0 i / M_p0) * adaptiveMTAMpCap L_p R_p η₃ M_p0 L_q M_q0

theorem adaptiveMTAMqCap_def {m : ℕ} (L_p R_p η₃ M_p0 : ℝ) (L_q M_q0 : Fin m → ℝ) (i : Fin m) :
    adaptiveMTAMqCap L_p R_p η₃ M_p0 L_q M_q0 i =
      (M_q0 i / M_p0) * adaptiveMTAMpCap L_p R_p η₃ M_p0 L_q M_q0 := by rfl

/-- Exact ratio invariance along Algorithm 2: `M_{p,k} * M_{q,0}^i = M_{p,0} * M_{q,k}^i` for all
`k : ℕ` and `i : Fin m`. -/
theorem adaptive_mta_param_ratio_eq {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ} {p q : ℕ}
    {R_p M η₁ η₂ η₃ M_p0 : ℝ} {M_q0 : Fin m → ℝ}
    {M_p_seq : ℕ → ℝ} {M_q_seq : ℕ → Fin m → ℝ} {j_seq : ℕ → ℕ}
    {x : ℕ → E} {u : ℕ → Fin m → ℝ} {Λ : ℕ → E}
    (hMp0 : 0 < M_p0) (hMq0 : ∀ i, 0 < M_q0 i)
    (hseq : IsAdaptiveMTASeq F₀ h F p q R_p M η₁ η₂ η₃ M_p0 M_q0 M_p_seq M_q_seq j_seq x u Λ) :
    ∀ k : ℕ, ∀ i : Fin m, M_p_seq k * M_q0 i = M_p0 * M_q_seq k i := by
  intro k i
  induction k with
  | zero => rw [hseq.1, hseq.2.1 i, mul_comm]
  | succ k ih =>
    have hstep := hseq.2.2 k
    rw [hstep.2.2.1, hstep.2.2.2 i]
    let r : ℝ := M_q0 i / M_p0
    have hr : 0 < r := div_pos (hMq0 i) hMp0
    have hq_eq : M_q_seq k i = r * M_p_seq k := by
      dsimp only [r]
      rw [div_mul_eq_mul_div, mul_comm (M_q0 i), ih, mul_div_cancel_left₀ _ hMp0.ne']
    have hq0_eq : M_q0 i = r * M_p0 := by
      dsimp only [r]; rw [div_mul_cancel₀ _ hMp0.ne']
    calc max ((2 : ℝ) ^ ((j_seq k : ℤ) - 1) * M_p_seq k) M_p0 * M_q0 i
        = max ((2 : ℝ) ^ ((j_seq k : ℤ) - 1) * M_p_seq k) M_p0 * (r * M_p0) := by
            conv_lhs => rw [hq0_eq]
      _ = M_p0 * (r * max ((2 : ℝ) ^ ((j_seq k : ℤ) - 1) * M_p_seq k) M_p0) := by ring
      _ = M_p0 * max (r * ((2 : ℝ) ^ ((j_seq k : ℤ) - 1) * M_p_seq k)) (r * M_p0) := by
            rw [mul_max_of_nonneg _ _ hr.le]
      _ = M_p0 * max ((2 : ℝ) ^ ((j_seq k : ℤ) - 1) * (r * M_p_seq k)) (r * M_p0) := by
            congr 2; ring
      _ = M_p0 * max ((2 : ℝ) ^ ((j_seq k : ℤ) - 1) * M_q_seq k i) (M_q0 i) := by
            rw [← hq_eq, ← hq0_eq]

/-- Sharp coupled parameter bounds for Algorithm 2 (`ex_article_rev2.tex:618, 633`): both the
outer sequence `(M_{p,k}, M_{q,k}^i)` and the accepted Step-1 trial parameters
`(2^{j_k} M_{p,k}, 2^{j_k} M_{q,k}^i)` stay uniformly bounded in `[M_{p,0}, 2 * adaptiveMTAMpCap]`
and `[M_{q,0}^i, 2 * adaptiveMTAMqCap i]`. -/
theorem adaptive_mta_coupled_param_bounds {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ} {p q : ℕ}
    {L_p R_p M η₁ η₂ η₃ M_p0 : ℝ} {L_q M_q0 : Fin m → ℝ}
    {M_p_seq : ℕ → ℝ} {M_q_seq : ℕ → Fin m → ℝ} {j_seq : ℕ → ℕ}
    {x : ℕ → E} {u : ℕ → Fin m → ℝ} {Λ : ℕ → E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hMp0 : 0 < M_p0) (hMq0 : ∀ i, 0 < M_q0 i)
    (hseq : IsAdaptiveMTASeq F₀ h F p q R_p M η₁ η₂ η₃ M_p0 M_q0 M_p_seq M_q_seq j_seq x u Λ) :
    let capP := adaptiveMTAMpCap L_p R_p η₃ M_p0 L_q M_q0
    let capQ := adaptiveMTAMqCap L_p R_p η₃ M_p0 L_q M_q0
    (∀ k, M_p0 ≤ M_p_seq k ∧ M_p_seq k ≤ capP) ∧
    (∀ k i, M_q0 i ≤ M_q_seq k i ∧ M_q_seq k i ≤ capQ i) ∧
    (∀ k, M_p0 ≤ (2 : ℝ) ^ (j_seq k) * M_p_seq k ∧
      (2 : ℝ) ^ (j_seq k) * M_p_seq k ≤ 2 * capP) ∧
    (∀ k i, M_q0 i ≤ (2 : ℝ) ^ (j_seq k) * M_q_seq k i ∧
      (2 : ℝ) ^ (j_seq k) * M_q_seq k i ≤ 2 * capQ i) := by
  intro capP capQ
  rcases hasSmoothData_iff.mp hsmooth with ⟨hp, hq, _, _, hF₀_cd, hF₀_lip, hF_cd, hF_lip, _, _⟩
  let T_p : ℝ := Finset.univ.sup' ⟨none, Finset.mem_univ none⟩
    (fun r : Option (Fin m) ↦ r.elim (R_p + L_p) fun i ↦ (M_p0 / M_q0 i) * (η₃ + L_q i))
  have hTp_le : T_p ≤ capP := le_max_right M_p0 T_p
  have hMp0_le : M_p0 ≤ capP := le_max_left M_p0 T_p
  have hratio := adaptive_mta_param_ratio_eq hMp0 hMq0 hseq
  have hhalf_lt : ∀ k : ℕ, 1 ≤ j_seq k →
      (2 : ℝ) ^ ((j_seq k : ℤ) - 1) * M_p_seq k < T_p := by
    intro k hk1
    by_contra hge; push Not at hge
    let j' : ℕ := j_seq k - 1
    have hj'_lt : j' < j_seq k := by omega
    have hj'_cast : ((j_seq k : ℤ) - 1) = (j' : ℤ) := by omega
    obtain ⟨x', u', Λ', hdesc', hakkt', hfail'⟩ := (hseq.2.2 k).2.1 j' hj'_lt
    have hpow_eq : (2 : ℝ) ^ ((j_seq k : ℤ) - 1) = (2 : ℝ) ^ j' := by
      rw [hj'_cast, zpow_natCast]
    have hge' : T_p ≤ (2 : ℝ) ^ j' * M_p_seq k := hpow_eq ▸ hge
    have hMp'_ge : R_p + L_p ≤ (2 : ℝ) ^ j' * M_p_seq k := by
      have h1 : R_p + L_p ≤ T_p := Finset.le_sup' (s := Finset.univ)
        (f := fun r : Option (Fin m) ↦
          r.elim (R_p + L_p) fun i ↦ (M_p0 / M_q0 i) * (η₃ + L_q i))
        (Finset.mem_univ none)
      linarith
    have hMq'_ge : ∀ i : Fin m, η₃ + L_q i ≤ (2 : ℝ) ^ j' * M_q_seq k i := by
      intro i
      have h1 : (M_p0 / M_q0 i) * (η₃ + L_q i) ≤ T_p := Finset.le_sup' (s := Finset.univ)
        (f := fun r : Option (Fin m) ↦
          r.elim (R_p + L_p) fun l ↦ (M_p0 / M_q0 l) * (η₃ + L_q l))
        (Finset.mem_univ (some i))
      have h2 : (M_p0 / M_q0 i) * (η₃ + L_q i) ≤ (2 : ℝ) ^ j' * M_p_seq k := by linarith
      have hmul := mul_le_mul_of_nonneg_left h2 (div_nonneg (hMq0 i).le hMp0.le)
      have hlhs : (M_q0 i / M_p0) * ((M_p0 / M_q0 i) * (η₃ + L_q i)) = η₃ + L_q i := by
        field_simp [hMp0.ne', (hMq0 i).ne']
      have hrhs : (M_q0 i / M_p0) * ((2 : ℝ) ^ j' * M_p_seq k) = (2 : ℝ) ^ j' * M_q_seq k i := by
        calc (M_q0 i / M_p0) * ((2 : ℝ) ^ j' * M_p_seq k)
            = (2 : ℝ) ^ j' * ((M_p_seq k * M_q0 i) / M_p0) := by ring
          _ = (2 : ℝ) ^ j' * ((M_p0 * M_q_seq k i) / M_p0) := by rw [hratio k i]
          _ = (2 : ℝ) ^ j' * M_q_seq k i := by rw [mul_div_cancel_left₀ _ hMp0.ne']
      linarith
    apply hfail'; refine ⟨?_, ?_⟩
    · have hd := mta_descent_step hp hF₀_cd hF₀_lip hdesc'
      have h1 : R_p / ((p + 1).factorial : ℝ) ≤
          ((2 : ℝ) ^ j' * M_p_seq k - L_p) / ((p + 1).factorial : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      linarith [mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg (x' - x k)) (p + 1))]
    · exact mem_feasibleSet_of_approxKKT_step hq hF_cd hF_lip
        (fun i ↦ by linarith [hMq'_ge i]) (isMTAApproxKKT_iff.mp hakkt').2.2.2.2
  have hMp_bound : ∀ k : ℕ, M_p0 ≤ M_p_seq k ∧ M_p_seq k ≤ capP := by
    intro k
    induction k with
    | zero => rw [hseq.1]; exact ⟨le_rfl, hMp0_le⟩
    | succ k ih =>
      rw [(hseq.2.2 k).2.2.1]
      refine ⟨le_max_right _ _, max_le ?_ hMp0_le⟩
      by_cases hj0 : j_seq k = 0
      · rw [hj0]; simp only [Nat.cast_zero, zero_sub, zpow_neg, zpow_one]
        linarith [ih.1, ih.2]
      · exact (hhalf_lt k (Nat.pos_of_ne_zero hj0)).le.trans hTp_le
  have hMq_bound : ∀ k i, M_q0 i ≤ M_q_seq k i ∧ M_q_seq k i ≤ capQ i := by
    intro k i
    have hq_eq : M_q_seq k i = (M_q0 i / M_p0) * M_p_seq k := by
      rw [div_mul_eq_mul_div, mul_comm (M_q0 i), hratio k i, mul_div_cancel_left₀ _ hMp0.ne']
    dsimp only [capQ]; rw [hq_eq, adaptiveMTAMqCap_def]
    refine ⟨?_, mul_le_mul_of_nonneg_left (hMp_bound k).2 (div_nonneg (hMq0 i).le hMp0.le)⟩
    calc M_q0 i = (M_q0 i / M_p0) * M_p0 := by rw [div_mul_cancel₀ _ hMp0.ne']
      _ ≤ (M_q0 i / M_p0) * M_p_seq k :=
        mul_le_mul_of_nonneg_left (hMp_bound k).1 (div_nonneg (hMq0 i).le hMp0.le)
  have hMp_acc : ∀ k, M_p0 ≤ (2 : ℝ) ^ (j_seq k) * M_p_seq k ∧
      (2 : ℝ) ^ (j_seq k) * M_p_seq k ≤ 2 * capP := by
    intro k
    have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (j_seq k) := one_le_pow₀ (by norm_num)
    refine ⟨?_, ?_⟩
    · calc M_p0 ≤ 1 * M_p_seq k := by linarith [(hMp_bound k).1]
        _ ≤ (2 : ℝ) ^ (j_seq k) * M_p_seq k :=
          mul_le_mul_of_nonneg_right hpow_ge (hMp0.le.trans (hMp_bound k).1)
    · by_cases hj0 : j_seq k = 0
      · rw [hj0, pow_zero, one_mul]; linarith [(hMp_bound k).2, hMp0.le.trans hMp0_le]
      · have hj1 : 1 ≤ j_seq k := Nat.pos_of_ne_zero hj0
        have hj_eq : (j_seq k : ℤ) - 1 = ((j_seq k - 1 : ℕ) : ℤ) := by omega
        have hp2 : (2 : ℝ) ^ (j_seq k) = 2 * (2 : ℝ) ^ (j_seq k - 1) := by
          conv_lhs => rw [show j_seq k = (j_seq k - 1) + 1 by omega]
          rw [pow_succ']
        have hh := hhalf_lt k hj1
        rw [hj_eq, zpow_natCast] at hh
        rw [hp2, mul_assoc]
        linarith [hh, hTp_le]
  have hMq_acc : ∀ k i, M_q0 i ≤ (2 : ℝ) ^ (j_seq k) * M_q_seq k i ∧
      (2 : ℝ) ^ (j_seq k) * M_q_seq k i ≤ 2 * capQ i := by
    intro k i
    have hq_eq : M_q_seq k i = (M_q0 i / M_p0) * M_p_seq k := by
      rw [div_mul_eq_mul_div, mul_comm (M_q0 i), hratio k i, mul_div_cancel_left₀ _ hMp0.ne']
    dsimp only [capQ]; rw [hq_eq, adaptiveMTAMqCap_def]
    refine ⟨?_, ?_⟩
    · calc M_q0 i = (M_q0 i / M_p0) * M_p0 := by rw [div_mul_cancel₀ _ hMp0.ne']
        _ ≤ (M_q0 i / M_p0) * ((2 : ℝ) ^ (j_seq k) * M_p_seq k) :=
          mul_le_mul_of_nonneg_left (hMp_acc k).1 (div_nonneg (hMq0 i).le hMp0.le)
        _ = (2 : ℝ) ^ (j_seq k) * ((M_q0 i / M_p0) * M_p_seq k) := by ring
    · calc (2 : ℝ) ^ (j_seq k) * ((M_q0 i / M_p0) * M_p_seq k)
          = (M_q0 i / M_p0) * ((2 : ℝ) ^ (j_seq k) * M_p_seq k) := by ring
        _ ≤ (M_q0 i / M_p0) * (2 * capP) :=
          mul_le_mul_of_nonneg_left (hMp_acc k).2 (div_nonneg (hMq0 i).le hMp0.le)
        _ = 2 * ((M_q0 i / M_p0) * capP) := by ring
  exact ⟨hMp_bound, hMq_bound, hMp_acc, hMq_acc⟩

/-- **End-to-end Adaptive-MTA convergence theorem** (`\label{alg:adap1}`, lines
597–634): along any coupled `IsAdaptiveMTASeq` starting from `x 0 ∈ feasibleSet F` with
`M_{p,0} > 0`, `M_{q,0}^i > 0`, `R_p > 0`, and `M > 0`, under `HasSmoothData`,
`HasFeasibleBoundedSublevels`, and `HasMFCQ`, the accepted regularization parameters, iterates,
and multipliers stay uniformly bounded, the step norms are `(q+1)`- and `(p+1)`-summable, the
KKT optimality measure converges at rate `O(k^{-min(q/(q+1), p/(p+1))})` with `M_p - L_p` replaced
by `R_p`, and a subsequence converges to a KKT point of the original problem. -/
theorem adaptive_mta_end_to_end_convergence [FiniteDimensional ℝ E] {m : ℕ} {F₀ h : E → ℝ}
    {F : Fin m → E → ℝ} {p q : ℕ}
    {L_p R_p M η₁ η₂ η₃ M_p0 : ℝ} {L_q M_q0 : Fin m → ℝ}
    {M_p_seq : ℕ → ℝ} {M_q_seq : ℕ → Fin m → ℝ} {j_seq : ℕ → ℕ}
    {x : ℕ → E} {u : ℕ → Fin m → ℝ} {Λ : ℕ → E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hsub : HasFeasibleBoundedSublevels F₀ h F) (hmfcq : HasMFCQ F)
    (hx0 : x 0 ∈ feasibleSet F)
    (hRp : 0 < R_p) (hM : 0 < M) (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂)
    (hMp0 : 0 < M_p0) (hMq0 : ∀ i, 0 < M_q0 i)
    (hseq : IsAdaptiveMTASeq F₀ h F p q R_p M η₁ η₂ η₃ M_p0 M_q0 M_p_seq M_q_seq j_seq x u Λ) :
    let M_p_max := 2 * adaptiveMTAMpCap L_p R_p η₃ M_p0 L_q M_q0
    let M_q_max := fun i ↦ 2 * adaptiveMTAMqCap L_p R_p η₃ M_p0 L_q M_q0 i
    ∃ D > (0 : ℝ), ∃ C_u > (0 : ℝ), ∃ F_inf : ℝ,
      (∀ k, (2 : ℝ) ^ (j_seq k) * M_p_seq k ≤ M_p_max) ∧
      (∀ k i, (2 : ℝ) ^ (j_seq k) * M_q_seq k i ≤ M_q_max i) ∧
      (∀ k, x k ∈ feasibleSet F ∧ ‖x k‖ ≤ D ∧ F_inf ≤ compositeObj F₀ h (x k)) ∧
      Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ (q + 1) + ‖x (k + 1) - x k‖ ^ (p + 1)) ∧
      (∀ k, (∑ i : Fin m, u (k + 1) i ≤ C_u) ∧ ‖u (k + 1)‖ ≤ C_u) ∧
      (∀ k ≥ 1, ∃ j ∈ Finset.Icc 1 k, kktOptimalityMeasure F₀ F q (x j) (u j) (Λ j) ≤
        adaptiveMTAConstC p q L_p M_p_max R_p M η₁ η₂ C_u D
            (compositeObj F₀ h (x 0) - F_inf) L_q M_q_max /
          (k : ℝ) ^ min ((q : ℝ) / ((q : ℝ) + 1)) ((p : ℝ) / ((p : ℝ) + 1))) ∧
      (∃ xStar : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (x ∘ φ) atTop (𝓝 xStar) ∧ IsKKTPoint F₀ h F xStar) := by
  intro M_p_max M_q_max
  obtain ⟨_, _, hMp_acc, hMq_acc⟩ :=
    adaptive_mta_coupled_param_bounds hsmooth hMp0 hMq0 hseq
  let M_p_tr : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (j_seq k) * M_p_seq k
  let M_q_tr : ℕ → Fin m → ℝ := fun k i ↦ (2 : ℝ) ^ (j_seq k) * M_q_seq k i
  have hMp_nn : ∀ k, 0 ≤ M_p_tr k := fun k ↦ hMp0.le.trans (hMp_acc k).1
  have hMq_nn : ∀ k i, 0 ≤ M_q_tr k i := fun k i ↦ (hMq0 i).le.trans (hMq_acc k i).1
  have hMp_le : ∀ k, M_p_tr k ≤ M_p_max := fun k ↦ (hMp_acc k).2
  have hMq_le : ∀ k i, M_q_tr k i ≤ M_q_max i := fun k i ↦ (hMq_acc k i).2
  have hakkt : ∀ k, IsMTAApproxKKT F₀ h F p q (M_p_tr k) M (M_q_tr k) η₁ η₂ η₃
      (x k) (x (k + 1)) (u (k + 1)) (Λ (k + 1)) := fun k ↦ (hseq.2.2 k).1.2.1
  have hadapt_desc : ∀ k,
      (R_p / ((p + 1).factorial : ℝ)) * ‖x (k + 1) - x k‖ ^ (p + 1) +
          (M / ((q + 1).factorial : ℝ)) * ‖x (k + 1) - x k‖ ^ (q + 1) ≤
        compositeObj F₀ h (x k) - compositeObj F₀ h (x (k + 1)) :=
    fun k ↦ (hseq.2.2 k).1.2.2.1
  have hfeas_step : ∀ k, x (k + 1) ∈ feasibleSet F := fun k ↦ (hseq.2.2 k).1.2.2.2
  obtain ⟨_, hfeas, _, _, hbdd, ⟨D, hD_pos, hD⟩, ⟨F_inf, _, hFinf⟩, hsum⟩ :=
    adaptive_mta_iterates_bounded_summable (M_q_seq := M_q_tr) hsmooth hsub hx0 hfeas_step
      hRp hM hadapt_desc
  have hstep_zero : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) :=
    tendsto_step_norm_zero_of_summable hsum
  obtain ⟨C_u, hCu_pos, hCu_sum, hCu_norm⟩ :=
    adaptive_mta_multipliers_bounded hsmooth hmfcq hMp_nn hMp_le hMq_nn hMq_le hfeas
      hstep_zero hbdd hakkt
  have hCu : ∀ k i, u (k + 1) i ≤ C_u := fun k i ↦
    (Real.norm_of_nonneg ((isMTAApproxKKT_iff.mp (hakkt k)).1 i)) ▸
      (norm_le_pi_norm (u (k + 1)) i).trans (hCu_norm k)
  refine ⟨D, hD_pos, C_u, hCu_pos, F_inf, hMp_le, hMq_le,
    fun k ↦ ⟨hfeas k, hD k, hFinf k⟩, hsum, fun k ↦ ⟨hCu_sum k, hCu_norm k⟩,
    fun k hk ↦ adaptive_mta_min_kktOptimalityMeasure_le_rate hsmooth hRp hM hη₁ hη₂
      hMp_nn hMp_le hMq_nn hMq_le hCu hCu_pos.le hD_pos hD hfeas hFinf hadapt_desc hakkt hk,
    adaptive_mta_exists_subseq_tendsto_isKKTPoint hsmooth hM.le hη₂ hMp_nn hMp_le hMq_nn hMq_le
      hCu hCu_pos.le hD hfeas hstep_zero hakkt⟩

end CoupledAlgorithm2

end Papers.arxiv_2402_15022
