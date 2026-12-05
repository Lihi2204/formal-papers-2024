module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sang Bin Moon, Jong Gwang Kim, Ashish
   Chandra, Christopher Brinton, Abolfazl Hashemi, "Beyond Convexity: Proximal-Perturbed
   Lagrangian Methods for Efficient Functional Constrained Optimization", arXiv:2406.17107,
   https://arxiv.org/abs/2406.17107. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2406_17107.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Convex Slow-Rate Counterexample (`Ω(T^{-2/5})` / `Ω(ε^{-5})`) for PLADA and PPALA

Explicit 1D strictly convex quadratic counterexample (`n = 1, m = 1`) satisfying every standing
assumption (Assumptions 1–6) and every algorithmic step-size constraint of both PLADA
(`alg:plada`) and PPALA (`alg:ppala`), demonstrating that primal feasibility violation decays no
faster than `Ω(T^{-1/5})` (squared average `Ω(T^{-2/5})`), dual residual and complementary
slackness decay no faster than `Ω(T^{-2/5})` and `Ω(T^{-1/5})`, and reaching an `ε`-KKT point
(pointwise or on expectation) requires `Ω(ε^{-5})` iterations.

## Main declarations

- `slowProb`, `slowPLADAParams`, `slowPPALAParams`, `slowPLADASeq`, `slowPPALAW0`, `slowPPALASeq`:
  Counterexample problem, algorithm parameters, and explicit trajectories.
- `convexSlowRate_standing_nonvacuous`: Joint verification of all standing assumptions
  (`HasSmoothKKTAssumption`, `HasBoundedConstraintValAndJac`, etc.) and trajectories.
- `refute_lem_feasibility_ppala_rate`, `refute_lem_rate_primal_feasibility_{plada,ppala}`,
  `refute_lem_rate_complementary_slackness_{plada,ppala}`,
  `refute_lem_rate_primal_stationarity_ppala_avg_diff`, `refute_thm_rate_{plada,ppala}`:
  Formal counterexample refutations under standard Lean axioms (`arxiv.tex:365-381, 510-516,
  558-574, 1540-1543`).
-/

public section

open Filter Set
open scoped Topology BigOperators InnerProductSpace Gradient

namespace Papers.arxiv_2406_17107

/-! ### 1. One-Dimensional Euclidean Helpers -/

section Vec1Helpers

private noncomputable def vec1 (a : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ a)

@[simp] private lemma vec1_apply (a : ℝ) (j : Fin 1) : vec1 a j = a := rfl
private lemma eq_vec1 (x : EuclideanSpace ℝ (Fin 1)) : x = vec1 (x 0) := by
  ext j; rw [Fin.eq_zero j]; rfl
@[simp] private lemma vec1_zero : vec1 0 = 0 := by ext j; rfl
@[simp] private lemma vec1_add (a b : ℝ) : vec1 a + vec1 b = vec1 (a + b) := by ext j; rfl
@[simp] private lemma vec1_sub (a b : ℝ) : vec1 a - vec1 b = vec1 (a - b) := by ext j; rfl
@[simp] private lemma vec1_smul (c a : ℝ) : c • vec1 a = vec1 (c * a) := by ext j; rfl
private lemma sum_vec1 {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, vec1 (f i)) = vec1 (∑ i ∈ s, f i) := by ext j; simp [Finset.sum_apply]
@[simp] private lemma inner_vec1 (a b : ℝ) : ⟪vec1 a, vec1 b⟫_ℝ = a * b := by
  rw [PiLp.inner_apply]; simp [RCLike.inner_apply, mul_comm]
private lemma norm_vec1_sq (a : ℝ) : ‖vec1 a‖ ^ 2 = a ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
private lemma norm_vec1 (a : ℝ) : ‖vec1 a‖ = |a| := by
  rw [PiLp.norm_eq_of_L2]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
private lemma posPartVec_vec1 (a : ℝ) : posPartVec (vec1 a) = vec1 (max 0 a) := by
  rw [posPartVec_def]; ext j; rfl
private lemma norm_posPartVec_vec1 (a : ℝ) : ‖posPartVec (vec1 a)‖ = max 0 a := by
  rw [posPartVec_vec1, norm_vec1, abs_of_nonneg (le_max_left 0 a)]
private lemma vec1_mem_nonnegOrthant_iff {a : ℝ} : vec1 a ∈ nonnegOrthant 1 ↔ 0 ≤ a := by
  rw [mem_nonnegOrthant_iff]; exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩
private lemma metricProj_nonnegOrthant_vec1 (a : ℝ) :
    Optimization.metricProj (nonnegOrthant 1) (vec1 a) = vec1 (max 0 a) := by
  rw [metricProj_nonnegOrthant_eq, posPartVec_vec1]

end Vec1Helpers

/-! ### 2. Counterexample Problem, Parameters, and Standing Properties -/

section CounterexampleProb

/-- Counterexample problem (`n = 1, m = 1`): `f(x) = 5 x₀² - x₀`, `g(x) = x₀`, and
`r = ι_{[-1, 1]}`. -/
noncomputable def slowProb : FuncConstrainedProb 1 1 where
  f x := 5 * (x 0) ^ 2 - x 0
  g x := WithLp.toLp 2 (fun _ : Fin 1 ↦ x 0)
  r x := Optimization.erealIndicator {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Icc (-1 : ℝ) 1} x

/-- Definitional unfolding of `slowProb.f`. -/
theorem slowProb_f_def (x : EuclideanSpace ℝ (Fin 1)) :
    slowProb.f x = 5 * (x 0) ^ 2 - x 0 := by rfl

/-- Definitional unfolding of `slowProb.g`. -/
theorem slowProb_g_def (x : EuclideanSpace ℝ (Fin 1)) :
    slowProb.g x = WithLp.toLp 2 (fun _ : Fin 1 ↦ x 0) := by rfl

/-- Definitional unfolding of `slowProb.r`. -/
theorem slowProb_r_def (x : EuclideanSpace ℝ (Fin 1)) :
    slowProb.r x = Optimization.erealIndicator
      {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Icc (-1 : ℝ) 1} x := by rfl

@[simp] private lemma slowProb_g_eq (x : EuclideanSpace ℝ (Fin 1)) : slowProb.g x = x := by
  rw [slowProb_g_def]; exact (eq_vec1 x).symm

private lemma slowProb_r_mem {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 ∈ Set.Icc (-1 : ℝ) 1) :
    slowProb.r x = 0 := slowProb_r_def x ▸ Optimization.erealIndicator_of_mem (Ω := _) hx

private lemma slowProb_r_notMem {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 ∉ Set.Icc (-1 : ℝ) 1) :
    slowProb.r x = ⊤ := slowProb_r_def x ▸ Optimization.erealIndicator_of_notMem (Ω := _) hx

private lemma effDom_slowProb_r_eq_closedBall :
    effDom slowProb.r = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
  ext z; rw [mem_effDom_iff, slowProb_r_def, ne_eq, Optimization.erealIndicator_eq_top_iff,
    not_not, Set.mem_ofPred_eq, Set.mem_Icc, Metric.mem_closedBall, dist_zero_right, eq_vec1 z,
    norm_vec1, abs_le]; rfl

private lemma mem_effDom_slowProb_r_iff {z : EuclideanSpace ℝ (Fin 1)} :
    z ∈ effDom slowProb.r ↔ z 0 ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [effDom_slowProb_r_eq_closedBall, Metric.mem_closedBall, dist_zero_right, eq_vec1 z,
    norm_vec1, abs_le]; rfl

/-- `slowProb.r` is proper, closed, and convex. -/
theorem slowProb_isProperClosedConvex : IsProperClosedConvex slowProb.r := by
  rw [isProperClosedConvex_iff]; refine ⟨?_, ?_, ?_⟩
  · rw [TauCeti.isProper_iff]; refine ⟨fun x ↦ ?_, ⟨0, ?_⟩⟩
    · by_cases hx : x 0 ∈ Set.Icc (-1 : ℝ) 1
      · rw [slowProb_r_mem hx]; exact EReal.coe_ne_bot 0
      · rw [slowProb_r_notMem hx]; exact top_ne_bot
    · rw [← mem_effDom_iff, mem_effDom_slowProb_r_iff]; norm_num
  · intro x a ha; by_cases hx : x 0 ∈ Set.Icc (-1 : ℝ) 1
    · rw [slowProb_r_mem hx] at ha; refine Filter.Eventually.of_forall fun y ↦ ?_
      change a < slowProb.r y; by_cases hy : y 0 ∈ Set.Icc (-1 : ℝ) 1
      · rw [slowProb_r_mem hy]; exact ha
      · rw [slowProb_r_notMem hy]; exact lt_of_lt_of_le ha le_top
    · rw [slowProb_r_notMem hx] at ha
      have hcl : IsClosed {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Icc (-1 : ℝ) 1} :=
        isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
      filter_upwards [hcl.isOpen_compl.mem_nhds hx] with y hy
      change a < slowProb.r y; rw [slowProb_r_notMem hy]; exact ha
  · have hset : {p : EuclideanSpace ℝ (Fin 1) × ℝ | slowProb.r p.1 ≤ (p.2 : EReal)} =
        effDom slowProb.r ×ˢ Set.Ici (0 : ℝ) := by
      ext ⟨z, t⟩; simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ici,
        mem_effDom_slowProb_r_iff]
      by_cases hz : z 0 ∈ Set.Icc (-1 : ℝ) 1
      · rw [slowProb_r_mem hz, ← EReal.coe_zero, EReal.coe_le_coe_iff]
        exact ⟨fun ht ↦ ⟨hz, ht⟩, fun ⟨_, ht⟩ ↦ ht⟩
      · rw [slowProb_r_notMem hz, top_le_iff]
        exact ⟨fun h ↦ absurd h (EReal.coe_ne_top t), fun ⟨hm, _⟩ ↦ absurd hm hz⟩
    rw [hset, effDom_slowProb_r_eq_closedBall]
    exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).prod (convex_Ici 0)

private lemma hasFDerivAt_coord0 (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (vec1 1)) x := by
  rw [show (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) =
      fun z ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (vec1 1)) z from
    funext fun z ↦ by rw [InnerProductSpace.toDual_apply_apply, eq_vec1 z, inner_vec1]; simp]
  exact ContinuousLinearMap.hasFDerivAt _

private lemma slowProb_hasGradientAt_f (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt slowProb.f (vec1 (10 * x 0 - 1)) x := by
  let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (vec1 1)
  have hc := hasFDerivAt_coord0 x; have hsub := ((hc.fun_mul hc).const_mul (5 : ℝ)).sub hc
  have hlin : (5 : ℝ) • ((x 0) • L + (x 0) • L) - L =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (vec1 (10 * x 0 - 1)) := by
    ext y; simp only [L, sub_apply, smul_apply, add_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply]; rw [eq_vec1 y, inner_vec1, inner_vec1]; ring
  rw [show slowProb.f = fun z : EuclideanSpace ℝ (Fin 1) ↦ 5 * (z 0 * z 0) - z 0 from
    funext fun z ↦ by rw [slowProb_f_def, pow_two]]; rw [hlin] at hsub
  have hg := hsub.hasGradientAt; rwa [LinearIsometryEquiv.symm_apply_apply] at hg

private lemma slowProb_grad_f (x : EuclideanSpace ℝ (Fin 1)) :
    ∇ slowProb.f x = vec1 (10 * x 0 - 1) := (slowProb_hasGradientAt_f x).gradient

private lemma slowProb_fderiv_g (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ slowProb.g x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  rw [show slowProb.g = (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) : _ → _) from
    by ext z j; simp]
  exact (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).fderiv

private lemma slowProb_grad_g_coord (j : Fin 1) (x : EuclideanSpace ℝ (Fin 1)) :
    ∇ (fun z ↦ slowProb.g z j) x = vec1 1 := by
  have hg := (hasFDerivAt_coord0 x).hasGradientAt; rw [LinearIsometryEquiv.symm_apply_apply] at hg
  rw [show (fun z ↦ slowProb.g z j) = fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 from
    funext fun z ↦ by rw [slowProb_g_eq, Fin.eq_zero j]]
  exact hg.gradient

private lemma slowProb_smoothJacobianTransposeMul (x lam : EuclideanSpace ℝ (Fin 1)) :
    smoothJacobianTransposeMul slowProb.g x lam = vec1 (lam 0) := by
  rw [smoothJacobianTransposeMul_def, Fin.sum_univ_one, slowProb_grad_g_coord, vec1_smul, mul_one]

private lemma zero_mem_convexSubdiff_slowProb_r_of_mem {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ effDom slowProb.r) :
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ convexSubdiff slowProb.r x := by
  rw [mem_convexSubdiff_iff]; rw [mem_effDom_slowProb_r_iff] at hx
  have hrx := slowProb_r_mem hx
  refine ⟨by rw [hrx]; exact EReal.coe_ne_bot 0, by rw [hrx]; exact EReal.coe_ne_top 0,
    fun y ↦ ?_⟩
  rw [hrx, inner_zero_right, EReal.coe_zero, add_zero]
  by_cases hy : y 0 ∈ Set.Icc (-1 : ℝ) 1
  · rw [slowProb_r_mem hy]
  · rw [slowProb_r_notMem hy]; exact le_top

private lemma slowProb_contDiffAt_g (j : Fin 1) (x : EuclideanSpace ℝ (Fin 1)) :
    ContDiffAt ℝ 1 (fun z ↦ slowProb.g z j) x := by
  let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (vec1 1)
  have h : (fun z ↦ slowProb.g z j) = fun z ↦ L z := by
    ext z; rw [slowProb_g_eq, Fin.eq_zero j, eq_vec1 z]; dsimp [L]; rw [inner_vec1, one_mul]
  rw [h]; exact L.contDiff.contDiffAt

private lemma slowProb_assumptions :
    HasKKTAssumption slowProb ∧ HasSmoothKKTAssumption slowProb ∧
      HasLipschitzGradF slowProb 10 ∧ HasLipschitzGradG slowProb 1 ∧
      HasBoundedDom slowProb 2 ∧ HasBoundedConstraintValAndJac slowProb 1 1 ∧
      HasBoundedSubgradG slowProb 1 := by
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ effDom slowProb.r := by
    rw [mem_effDom_slowProb_r_iff]; norm_num
  have hsmooth_kkt : HasSmoothKKTAssumption slowProb := by
    rw [hasSmoothKKTAssumption_iff]; refine ⟨0, vec1 1, h0_mem, ?_⟩; rw [isSmoothKKTPoint_iff]
    refine ⟨vec1_mem_nonnegOrthant_iff.mpr zero_le_one, ⟨0,
      zero_mem_convexSubdiff_slowProb_r_of_mem h0_mem, by
        rw [slowProb_grad_f, slowProb_smoothJacobianTransposeMul]; simp [vec1_apply]⟩,
      fun _ ↦ by simp, fun _ ↦ by simp⟩
  have hkkt : HasKKTAssumption slowProb := by
    rcases hasSmoothKKTAssumption_iff.mp hsmooth_kkt with ⟨x, nu, hx, hpt⟩
    exact hasKKTAssumption_iff.mpr ⟨x, nu, hx,
      (isKKTPoint_iff_isSmoothKKTPoint_of_contDiffAt fun j ↦ slowProb_contDiffAt_g j x).mpr hpt⟩
  have hLf : HasLipschitzGradF slowProb 10 := by
    refine hasLipschitzGradF_iff.mpr ⟨by norm_num,
      fun x _ ↦ (slowProb_hasGradientAt_f x).differentiableAt, fun x _ y _ ↦ ?_⟩
    rw [slowProb_grad_f, slowProb_grad_f, vec1_sub, norm_vec1, eq_vec1 x, eq_vec1 y, vec1_sub,
      norm_vec1, vec1_apply, vec1_apply, show 10 * x 0 - 1 - (10 * y 0 - 1) =
        10 * (x 0 - y 0) by ring, abs_mul, show |(10 : ℝ)| = 10 by norm_num]
  have hLg : HasLipschitzGradG slowProb 1 := by
    refine hasLipschitzGradG_iff.mpr ⟨one_pos, fun _ _ ↦ ?_, fun x _ y _ ↦ ?_⟩
    · rw [show slowProb.g = (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) : _ → _) from
        by ext z j; simp]
      exact (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).differentiableAt
    · rw [slowProb_fderiv_g, slowProb_fderiv_g, sub_self, norm_zero]
      exact mul_nonneg zero_le_one (norm_nonneg _)
  have hDom : HasBoundedDom slowProb 2 := by
    rw [hasBoundedDom_iff, effDom_slowProb_r_eq_closedBall]
    refine ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩,
      isCompact_closedBall 0 1, fun x hx y hy ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy; linarith [norm_sub_le x y]
  have hValJac : HasBoundedConstraintValAndJac slowProb 1 1 := by
    refine hasBoundedConstraintValAndJac_iff.mpr
      ⟨one_pos, one_pos, fun x hx ↦ ?_, fun _ _ ↦ ?_, fun _ _ _ _ ↦ ?_⟩
    · rw [effDom_slowProb_r_eq_closedBall, Metric.mem_closedBall, dist_zero_right] at hx
      rwa [slowProb_g_eq]
    · rw [slowProb_fderiv_g]; exact ContinuousLinearMap.norm_id_le
    · rw [slowProb_g_eq, slowProb_g_eq, one_mul]
  have hlim (j : Fin 1) (x d : EuclideanSpace ℝ (Fin 1)) :
      d ∈ limitingSubgradVec (fun z ↦ slowProb.g z j) x ↔ d = vec1 1 := by
    rw [mem_limitingSubgradVec_iff,
      VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
        (slowProb_contDiffAt_g j x), Set.mem_singleton_iff]
    have hg : fderiv ℝ (fun z ↦ slowProb.g z j) x =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (vec1 1) :=
      (show (fun z ↦ slowProb.g z j) = fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 from
        funext fun z ↦ by rw [slowProb_g_eq, Fin.eq_zero j]) ▸ (hasFDerivAt_coord0 x).fderiv
    rw [hg, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).injective.eq_iff]
  have hSubg : HasBoundedSubgradG slowProb 1 :=
    hasBoundedSubgradG_iff.mpr ⟨one_pos,
      (show slowProb.g = id from funext slowProb_g_eq) ▸ continuous_id.continuousOn,
      fun x _ j ↦ ⟨vec1 1, (hlim j x (vec1 1)).mpr rfl⟩,
      fun x _ d hd ↦ by
        rw [Fin.sum_univ_one, (hlim 0 x (d 0)).mp (hd 0), norm_vec1_sq]; norm_num,
      fun _ _ _ _ ↦ by rw [slowProb_g_eq, slowProb_g_eq, one_mul]⟩
  exact ⟨hkkt, hsmooth_kkt, hLf, hLg, hDom, hValJac, hSubg⟩

/-- PLADA hyperparameters for `slowProb`: `α = 2, β = 1/2, η = 1/20, τ = 1/4, σ₀ = 1, κ = 1`. -/
noncomputable def slowPLADAParams : PLADAParams 10 1 :=
  { alpha := 2, beta := 1 / 2, eta := 1 / 20, tau := 1 / 4, sigma0 := 1, kappa := 1
    alpha_gt_one := by norm_num, beta_pos := by norm_num, beta_lt_one := by norm_num
    eta_pos := by norm_num, eta_lt := by rw [rhoParam_def]; norm_num
    tau_pos := by norm_num, tau_lt := by rw [rhoParam_def]; norm_num
    sigma0_pos := by norm_num, kappa_pos := by norm_num, delta0_le_one := by norm_num }

/-- PPALA hyperparameters for `slowProb`: `α = 2, β = 1/2, η = 1/20, τ = 1/4, p = 1, q = 1`. -/
noncomputable def slowPPALAParams : PPALAParams 14 1 :=
  { alpha := 2, beta := 1 / 2, eta := 1 / 20, tau := 1 / 4, p := 1, q := 1
    alpha_gt_one := by norm_num, beta_pos := by norm_num, beta_lt_one := by norm_num
    eta_pos := by norm_num, eta_lt := by rw [rhoParam_def]; norm_num
    tau_pos := by norm_num, tau_lt := by rw [rhoParam_def]; norm_num
    p_pos := by norm_num, q_gt := by norm_num, q_le := by norm_num }

private lemma rho_slow : rhoParam 2 (1 / 2) = 1 := by rw [rhoParam_def]; norm_num

end CounterexampleProb

/-! ### 3. Bernoulli `T^{-1/5}` Lower Bound and Asymptotic Obstructions -/

section Asymptotics

private lemma one_sub_div_five_pow_five_ge {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) / ((k : ℝ) + 1) ≤ (1 - 1 / (5 * ((k : ℝ) + 1))) ^ 5 := by
  set t : ℝ := 1 / (5 * ((k : ℝ) + 1)); have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by dsimp [t]; rw [div_le_one (by positivity)]; linarith
  have h1 : 1 - 5 * t = (k : ℝ) / ((k : ℝ) + 1) := by dsimp [t]; field_simp; ring
  have hdiff : (1 - t) ^ 5 - (1 - 5 * t) = t ^ 2 * (10 * (1 - t) + t ^ 2 * (5 - t)) := by ring
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1; have h5t : 0 ≤ 5 - t := sub_nonneg.mpr (by linarith)
  linarith [show 0 ≤ t ^ 2 * (10 * (1 - t) + t ^ 2 * (5 - t)) by positivity]

private lemma bernoulli_mu_lower_bound {mu : ℕ → ℝ} (h0 : mu 0 = 0)
    (hstep : ∀ k : ℕ, (1 - 1 / (5 * ((k : ℝ) + 1))) * (1 - mu k) ≤ 1 - mu (k + 1))
    (hle : ∀ k : ℕ, mu k ≤ 1) :
    ∀ k : ℕ, 1 ≤ k → (4 / 5 : ℝ) * (k : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 1 - mu k := by
  have hpow : ∀ k : ℕ, 1 ≤ k → (4 / 5 : ℝ) ^ 5 ≤ (k : ℝ) * (1 - mu k) ^ 5 := by
    intro k hk; induction k, hk using Nat.le_induction with
    | base =>
      have h1 := hstep 0; rw [h0, sub_zero, Nat.cast_zero, zero_add, mul_one, mul_one] at h1
      simpa using pow_le_pow_left₀ (by norm_num) (show (4 / 5 : ℝ) ≤ 1 - mu 1 by linarith) 5
    | succ m hm ih =>
      have hle_m : 0 ≤ 1 - mu m := sub_nonneg.mpr (hle m)
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hc0 : 0 ≤ 1 - 1 / (5 * ((m : ℝ) + 1)) := by
        rw [sub_nonneg, div_le_one (by positivity)]; linarith
      have hpow5 := pow_le_pow_left₀ (mul_nonneg hc0 hle_m) (hstep m) 5; rw [mul_pow] at hpow5
      have hmul := mul_le_mul_of_nonneg_left hpow5 (show (0 : ℝ) ≤ (m : ℝ) + 1 by positivity)
      have hmid := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (one_sub_div_five_pow_five_ge hm) (pow_nonneg hle_m 5))
        (show (0 : ℝ) ≤ (m : ℝ) + 1 by positivity)
      have hcancel : ((m : ℝ) + 1) * (((m : ℝ) / ((m : ℝ) + 1)) * (1 - mu m) ^ 5) =
          (m : ℝ) * (1 - mu m) ^ 5 := by field_simp
      rw [Nat.cast_succ]; linarith
  intro k hk; have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1mu : 0 ≤ 1 - mu k := sub_nonneg.mpr (hle k)
  have hrpow := Real.rpow_le_rpow (by positivity) (hpow k hk) (show (0 : ℝ) ≤ 1 / 5 by norm_num)
  rw [show ((4 / 5 : ℝ) ^ 5) ^ ((1 : ℝ) / 5) = 4 / 5 by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num,
    show ((k : ℝ) * (1 - mu k) ^ 5) ^ ((1 : ℝ) / 5) = (k : ℝ) ^ (1 / 5 : ℝ) * (1 - mu k) by
      rw [Real.mul_rpow hk_pos.le (pow_nonneg h1mu 5), ← Real.rpow_natCast,
        ← Real.rpow_mul h1mu]; norm_num] at hrpow
  rw [Real.rpow_neg hk_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hk_pos _)]; linarith

private lemma tendsto_log_add_one_rpow_div_rpow_atTop (p : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun x : ℝ ↦ (Real.log x + 1) ^ p / x ^ s) atTop (𝓝 0) := by
  by_cases hp : p ≤ 0
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_rpow_neg_atTop hs) ?_ ?_ <;> filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    · exact div_nonneg (Real.rpow_nonneg (by linarith [Real.log_nonneg hx]) p)
        (Real.rpow_nonneg (by linarith) s)
    · have hxpos : 0 < x := by linarith
      exact (div_le_div_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith [Real.log_nonneg hx]) hp) (Real.rpow_nonneg hxpos.le s)).trans_eq
        (by rw [one_div, Real.rpow_neg hxpos.le])
  · push Not at hp
    have hlim : Tendsto (fun x : ℝ ↦ (2 : ℝ) ^ p * (Real.log x ^ p / x ^ s)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ) ^ p)).mul
        (isLittleO_log_rpow_rpow_atTop p hs).tendsto_div_nhds_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_ <;>
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx <;>
    have h1 : 1 ≤ Real.log x := (Real.log_exp 1).symm ▸ Real.log_le_log (Real.exp_pos 1) hx <;>
    have hxpos : 0 ≤ x := (lt_of_lt_of_le (Real.exp_pos 1) hx).le
    · exact div_nonneg (Real.rpow_nonneg (by linarith) p) (Real.rpow_nonneg hxpos s)
    · have hle := Real.rpow_le_rpow (by linarith)
        (by linarith : Real.log x + 1 ≤ 2 * Real.log x) hp.le
      rw [Real.mul_rpow (by norm_num) (by linarith)] at hle
      exact (div_le_div_of_nonneg_right hle (Real.rpow_nonneg hxpos s)).trans_eq (by ring)

private lemma exists_nat_rate_beat {c a : ℝ} (hc : 0 < c) (p : ℝ) {q : ℝ} (hq : a < q)
    (C : ℝ) (T0 : ℕ) :
    ∃ T : ℕ, T0 ≤ T ∧ 2 ≤ T ∧ C * (Real.log T + 1) ^ p / (T : ℝ) ^ q < c * (T : ℝ) ^ (-a) := by
  have hlim : Tendsto (fun x : ℝ ↦ C * ((Real.log x + 1) ^ p / x ^ (q - a))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul
      (tendsto_log_add_one_rpow_div_rpow_atTop p (sub_pos.mpr hq))
  rcases eventually_atTop.mp (hlim.eventually (gt_mem_nhds hc)) with ⟨M, hM⟩
  obtain ⟨T, hT_ge⟩ := exists_nat_ge (max M (max (T0 : ℝ) 2))
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    linarith [le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT_ge)]
  refine ⟨T, by exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hT_ge),
    by exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT_ge), ?_⟩
  have hmul := mul_lt_mul_of_pos_right (hM (T : ℝ) (le_trans (le_max_left _ _) hT_ge))
    (Real.rpow_pos_of_pos hT_pos (-a))
  rw [show C * ((Real.log T + 1) ^ p / (T : ℝ) ^ (q - a)) * (T : ℝ) ^ (-a) =
      C * (Real.log T + 1) ^ p / (T : ℝ) ^ q by
    rw [show (T : ℝ) ^ q = (T : ℝ) ^ (q - a) * (T : ℝ) ^ a by
      rw [← Real.rpow_add hT_pos]; congr 1; ring, Real.rpow_neg hT_pos.le]; field_simp] at hmul
  exact hmul

private lemma exists_eps_complexity_beat {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (p : ℝ)
    {r : ℝ} (hr : r < 5) {eps0 : ℝ} (heps0 : 0 < eps0) :
    ∃ eps ∈ Set.Ioo (0 : ℝ) (min 1 eps0),
      ∀ K : ℕ, 1 ≤ K → (K : ℝ) ≤ C * (Real.log (1 / eps) + 1) ^ p / eps ^ r →
        eps < c * (K : ℝ) ^ (-(1 / 5 : ℝ)) := by
  set d : ℝ := c * C ^ (-(1 / 5 : ℝ)); set s : ℝ := 1 - r / 5
  have hd : 0 < d := mul_pos hc (Real.rpow_pos_of_pos hC _)
  have hs : 0 < s := by dsimp [s]; linarith
  rcases eventually_atTop.mp ((tendsto_log_add_one_rpow_div_rpow_atTop (p / 5) hs).eventually
    (gt_mem_nhds hd)) with ⟨M, hM⟩
  set T : ℝ := max M (max 2 (2 / eps0))
  have hT_ge_2 : 2 ≤ T := le_trans (le_max_left _ _) (le_max_right _ _)
  have hT_pos : 0 < T := by linarith
  set eps : ℝ := 1 / T
  have heps_lt_1 : eps < 1 := by dsimp [eps]; rw [div_lt_one hT_pos]; linarith
  have heps_lt_eps0 : eps < eps0 := by
    dsimp [eps]; rw [div_lt_iff₀ hT_pos]
    have h2 : 2 / eps0 ≤ T := le_trans (le_max_right _ _) (le_max_right _ _)
    rw [div_le_iff₀' heps0] at h2; linarith
  refine ⟨eps, ⟨one_div_pos.mpr hT_pos, lt_min heps_lt_1 heps_lt_eps0⟩, fun K hK1 hK_le ↦ ?_⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hlog1 : 0 < Real.log T + 1 := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ T)]
  rw [show (1 / eps : ℝ) = T by dsimp [eps]; rw [one_div_one_div], show eps ^ r = T ^ (-r) by
    dsimp [eps]; rw [one_div, Real.rpow_neg hT_pos.le, ← Real.inv_rpow hT_pos.le]] at hK_le
  have hKrpow := Real.rpow_le_rpow_of_nonpos hK_pos hK_le (show (-(1 / 5 : ℝ)) ≤ 0 by norm_num)
  rw [Real.div_rpow (mul_nonneg hC.le (Real.rpow_nonneg hlog1.le p))
      (Real.rpow_pos_of_pos hT_pos _).le,
    Real.mul_rpow hC.le (Real.rpow_nonneg hlog1.le p), ← Real.rpow_mul hlog1.le,
    ← Real.rpow_mul hT_pos.le, show p * -(1 / 5 : ℝ) = -(p / 5) by ring,
    show (-r) * -(1 / 5 : ℝ) = r / 5 by ring, div_eq_mul_inv,
    ← Real.rpow_neg hT_pos.le] at hKrpow
  have hmul := mul_lt_mul_of_pos_right (hM T (le_max_left _ _))
    (show 0 < (1 / T) * (Real.log T + 1) ^ (-(p / 5)) * T ^ s by positivity)
  have hTs : T ^ s ≠ 0 := (Real.rpow_pos_of_pos hT_pos s).ne'
  have hlogp : (Real.log T + 1) ^ (p / 5) * (Real.log T + 1) ^ (-(p / 5)) = 1 := by
    rw [← Real.rpow_add hlog1, add_neg_cancel, Real.rpow_zero]
  have hTs1 : (1 / T) * T ^ s = T ^ (-(r / 5)) := by
    rw [one_div, ← Real.rpow_neg_one T, ← Real.rpow_add hT_pos]; congr 1; dsimp [s]; ring
  rw [show ((Real.log T + 1) ^ (p / 5) / T ^ s) * ((1 / T) * (Real.log T + 1) ^ (-(p / 5)) *
      T ^ s) = 1 / T by calc
        _ = (1 / T) * ((Real.log T + 1) ^ (p / 5) * (Real.log T + 1) ^ (-(p / 5))) *
            (T ^ s / T ^ s) := by ring
        _ = 1 / T := by rw [hlogp, div_self hTs]; ring,
    show d * ((1 / T) * (Real.log T + 1) ^ (-(p / 5)) * T ^ s) =
      c * (C ^ (-(1 / 5 : ℝ)) * (Real.log T + 1) ^ (-(p / 5)) * T ^ (-(r / 5))) by
      dsimp [d]; rw [← hTs1]; ring] at hmul
  exact lt_of_lt_of_le hmul (mul_le_mul_of_nonneg_left hKrpow hc.le)

end Asymptotics

/-! ### 4. PLADA and PPALA Shared Invariant Helpers -/

section SharedSeqHelpers

private lemma step_mu_of_upper {x mu : ℝ} {k : ℕ} (hmu1 : mu < 1) (hx0 : 0 ≤ x)
    (hhi : x ≤ (1 - mu) / 10) :
    (1 - 1 / (5 * ((k : ℝ) + 1))) * (1 - mu) ≤
      1 - (mu + (1 / (((k : ℝ) + 1) * (x ^ 2 + 1))) * x) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hden_ge : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) * (x ^ 2 + 1) := by nlinarith [sq_nonneg x]
  have hprod := mul_le_mul (one_div_le_one_div_of_le hk_pos hden_ge) hhi hx0
    (one_div_nonneg.mpr hk_pos.le)
  have hc : (1 / ((k : ℝ) + 1)) / 10 ≤ 1 / (5 * ((k : ℝ) + 1)) := by
    rw [div_div, mul_comm ((k : ℝ) + 1) 10]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  nlinarith [show 0 ≤ 1 - mu by linarith]

private lemma hasBoundedMultipliers_of_lam_Icc {wSeq : ℕ → AlgoState 1 1}
    (hb : ∀ k, (wSeq k).lam 0 ∈ Set.Icc (0 : ℝ) 1) :
    HasBoundedMultipliers (fun k ↦ (wSeq k).lam) ∧ ∀ k, ‖(wSeq k).lam‖ ≤ 1 := by
  refine ⟨hasBoundedMultipliers_iff.mpr ⟨Metric.closedBall (vec1 (1 / 2)) (1 / 2),
    convex_closedBall _ _, isCompact_closedBall _ _, fun k ↦ ?_⟩, fun k ↦ ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm, eq_vec1 (wSeq k).lam, vec1_sub, norm_vec1, abs_le]
    exact ⟨by linarith [(hb k).1], by linarith [(hb k).2]⟩
  · rw [eq_vec1 (wSeq k).lam, norm_vec1, abs_of_nonneg (hb k).1]; exact (hb k).2

private lemma x_lower_of_inv {x mu : ℕ → ℝ} {c d : ℝ} (hd : 0 < d) (hc0 : c ≤ x 0)
    (hc_le : c ≤ (4 / 5 : ℝ) / d) (h0 : mu 0 = 0)
    (hstep : ∀ k : ℕ, (1 - 1 / (5 * ((k : ℝ) + 1))) * (1 - mu k) ≤ 1 - mu (k + 1))
    (hle : ∀ k : ℕ, mu k ≤ 1) (hlo : ∀ k : ℕ, (1 - mu k) / d ≤ x k) :
    ∀ k : ℕ, c * (max 1 k : ℝ) ^ (-(1 / 5 : ℝ)) ≤ x k := by
  intro k; rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using hc0
  · rw [show (max 1 k : ℝ) = (k : ℝ) by norm_cast; exact max_eq_right hk]
    have hmu := bernoulli_mu_lower_bound h0 hstep hle k hk
    have h1 := mul_le_mul_of_nonneg_right hc_le
      (Real.rpow_nonneg (Nat.cast_nonneg k) (-(1 / 5 : ℝ)))
    exact h1.trans ((show ((4 / 5 : ℝ) / d) * (k : ℝ) ^ (-(1 / 5 : ℝ)) =
        ((4 / 5 : ℝ) * (k : ℝ) ^ (-(1 / 5 : ℝ))) / d by ring) ▸
      (div_le_div_of_nonneg_right hmu hd.le).trans (hlo k))

end SharedSeqHelpers

/-! ### 5. PLADA and PPALA Slow-Rate Trajectories -/

section PLADATrajectory

/-- Explicit PLADA trajectory for `slowProb` (`x₀ = 1/11`, `u_k = 0`, `μ₀ = 0`). -/
noncomputable def slowPLADASeq : ℕ → AlgoState 1 1
  | 0 => ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 / 11), 0,
      WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 / 22), WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 / 11), 0⟩
  | k + 1 =>
    let w := slowPLADASeq k; let x := w.x 0; let mu := w.mu 0
    let x1 := (9 * x + 1 - mu) / 20
    let mu1 := mu + (1 / (((k : ℝ) + 1) * (x ^ 2 + 1))) * x
    ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ x1), 0, WithLp.toLp 2 (fun _ : Fin 1 ↦ x1 / 2),
      WithLp.toLp 2 (fun _ : Fin 1 ↦ mu1 + x1), WithLp.toLp 2 (fun _ : Fin 1 ↦ mu1)⟩

private noncomputable def slowPLADAX (k : ℕ) : ℝ := (slowPLADASeq k).x 0
private noncomputable def slowPLADAMu (k : ℕ) : ℝ := (slowPLADASeq k).mu 0

private lemma slowPLADASeq_eq (k : ℕ) :
    slowPLADASeq k = ⟨vec1 (slowPLADAX k), 0, vec1 (slowPLADAX k / 2),
      vec1 (slowPLADAMu k + slowPLADAX k), vec1 (slowPLADAMu k)⟩ := by
  cases k; · dsimp only [slowPLADASeq, slowPLADAX, slowPLADAMu, vec1]; ext <;> norm_num
  · rfl

private lemma slowPLADAX_zero : slowPLADAX 0 = 1 / 11 := rfl
private lemma slowPLADAMu_zero : slowPLADAMu 0 = 0 := rfl
private lemma slowPLADAX_succ (k : ℕ) :
    slowPLADAX (k + 1) = (9 * slowPLADAX k + 1 - slowPLADAMu k) / 20 := rfl
private lemma slowPLADAMu_succ (k : ℕ) :
    slowPLADAMu (k + 1) =
      slowPLADAMu k + (1 / (((k : ℝ) + 1) * (slowPLADAX k ^ 2 + 1))) * slowPLADAX k := rfl

private lemma slowPLADA_inv (k : ℕ) :
    0 ≤ slowPLADAMu k ∧ slowPLADAMu k < 1 ∧
      (1 - slowPLADAMu k) / 11 ≤ slowPLADAX k ∧ slowPLADAX k ≤ (1 - slowPLADAMu k) / 10 := by
  induction k with
  | zero => rw [slowPLADAX_zero, slowPLADAMu_zero]; norm_num
  | succ k ih =>
    rcases ih with ⟨hmu0, hmu1, hlo, hhi⟩
    set x := slowPLADAX k; set mu := slowPLADAMu k; set sig := 1 / (((k : ℝ) + 1) * (x ^ 2 + 1))
    have hx_pos : 0 < x := by linarith
    have hden_ge : 1 ≤ ((k : ℝ) + 1) * (x ^ 2 + 1) := by
      nlinarith [sq_nonneg x, Nat.cast_nonneg (α := ℝ) k]
    have hsig_pos : 0 < sig := one_div_pos.mpr (by linarith)
    have := mul_le_mul ((div_le_one (by linarith)).mpr hden_ge) hhi hx_pos.le zero_le_one
    rw [slowPLADAX_succ, slowPLADAMu_succ]
    refine ⟨by nlinarith [mul_nonneg hsig_pos.le hx_pos.le], by linarith,
      by nlinarith [mul_nonneg hsig_pos.le hx_pos.le], ?_⟩
    rcases k with _ | k
    · rw [slowPLADAX_zero, slowPLADAMu_zero]; norm_num
    · have hsig_half : sig ≤ 1 / 2 := by
        dsimp [sig]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        push_cast; nlinarith [sq_nonneg x, Nat.cast_nonneg (α := ℝ) k]
      have := mul_le_mul (by linarith : 9 + 2 * sig ≤ 10) hhi hx_pos.le (by norm_num); nlinarith

private lemma slowPLADAX_nonneg (k : ℕ) : 0 ≤ slowPLADAX k := by
  linarith [(slowPLADA_inv k).2.2.1, (slowPLADA_inv k).2.1]

private lemma slowPLADA_rho : rhoParam slowPLADAParams.alpha slowPLADAParams.beta = 1 := rho_slow

private lemma slowPLADASeq_isTrajectory :
    IsPLADATrajectory slowProb slowPLADAParams slowPLADASeq := by
  rw [isPLADATrajectory_iff]; intro k; dsimp only
  rw [slowPLADA_rho, show slowPLADAParams.alpha = 2 from rfl,
    show slowPLADAParams.eta = 1 / 20 from rfl, show slowPLADAParams.tau = 1 / 4 from rfl,
    show slowPLADAParams.sigma0 = 1 from rfl, show slowPLADAParams.kappa = 1 from rfl,
    pladaDelta_def, pladaSigma_def]
  have hsig_eq : min (1 : ℝ) (1 * (1 / ((k : ℝ) + 1)) /
      (‖(slowPLADASeq k).lam - (slowPLADASeq k).mu‖ ^ 2 + 1)) =
      1 / (((k : ℝ) + 1) * (slowPLADAX k ^ 2 + 1)) := by
    rw [slowPLADASeq_eq]; dsimp only
    rw [vec1_sub, norm_vec1_sq, show slowPLADAMu k + slowPLADAX k - slowPLADAMu k =
      slowPLADAX k by ring]
    have hden : 1 ≤ ((k : ℝ) + 1) * (slowPLADAX k ^ 2 + 1) := by
      nlinarith [sq_nonneg (slowPLADAX k), Nat.cast_nonneg (α := ℝ) k]
    rw [show 1 * (1 / ((k : ℝ) + 1)) / (slowPLADAX k ^ 2 + 1) =
        1 / (((k : ℝ) + 1) * (slowPLADAX k ^ 2 + 1)) by field_simp,
      min_eq_right ((div_le_one (by linarith)).mpr hden)]
  rw [hsig_eq]; rcases slowPLADA_inv k with ⟨hmu0, hmu1, hlo, _⟩
  rcases slowPLADA_inv (k + 1) with ⟨hmu0', hmu1', hlo', hhi'⟩
  refine ⟨fun y _ ↦ ?_, ?_, ?_, ?_, ?_⟩
  · change pladaXSubprobObj slowProb (1 / 20) _ _ (slowPLADASeq (k + 1)).x ≤
      pladaXSubprobObj slowProb (1 / 20) _ _ y
    rw [pladaXSubprobObj_def, pladaXSubprobObj_def, slowPLADASeq_eq, slowPLADASeq_eq]; dsimp only
    rw [slowProb_grad_f, slowProb_g_eq, slowProb_g_eq, eq_vec1 y, inner_vec1, inner_vec1,
      inner_vec1, inner_vec1, vec1_sub, vec1_sub, norm_vec1_sq, norm_vec1_sq, vec1_apply,
      slowProb_r_mem ⟨by rw [vec1_apply]; linarith, by rw [vec1_apply]; linarith⟩, add_zero]
    by_cases hy : y 0 ∈ Set.Icc (-1 : ℝ) 1
    · rw [slowProb_r_mem (by simpa [vec1_apply] using hy), add_zero, EReal.coe_le_coe_iff]
      have hdiff : ((10 * slowPLADAX k - 1) * y 0 + (slowPLADAMu k + slowPLADAX k) * y 0 +
          1 / (2 * (1 / 20)) * (y 0 - slowPLADAX k) ^ 2) - ((10 * slowPLADAX k - 1) *
            slowPLADAX (k + 1) + (slowPLADAMu k + slowPLADAX k) * slowPLADAX (k + 1) +
            1 / (2 * (1 / 20)) * (slowPLADAX (k + 1) - slowPLADAX k) ^ 2) =
          10 * (y 0 - slowPLADAX (k + 1)) ^ 2 := by rw [slowPLADAX_succ k]; ring
      nlinarith [sq_nonneg (y 0 - slowPLADAX (k + 1))]
    · rw [slowProb_r_notMem (by simpa [vec1_apply] using hy), EReal.coe_add_top]; exact le_top
  · rw [slowPLADASeq_eq, slowPLADASeq_eq]; dsimp only; rw [← vec1_zero, vec1_smul, vec1_sub,
      zero_sub, metricProj_nonnegOrthant_vec1, max_eq_left (by nlinarith)]
  · rw [slowPLADASeq_eq, slowPLADASeq_eq]; dsimp only; rw [div_one, vec1_sub, vec1_smul,
      vec1_add, show slowPLADAMu k + (1 / (((k : ℝ) + 1) * (slowPLADAX k ^ 2 + 1))) *
        (slowPLADAMu k + slowPLADAX k - slowPLADAMu k) = slowPLADAMu (k + 1) by
        rw [slowPLADAMu_succ]; ring]
  · rw [slowPLADASeq_eq]; dsimp only; rw [slowProb_g_eq, add_zero, one_smul, vec1_add]
  · rw [slowPLADASeq_eq, optZ_def]; dsimp only; rw [vec1_sub, vec1_smul]; congr 1; ring

private lemma slowPLADASeq_isTrajectoryLit :
    IsPLADATrajectoryLit slowProb slowPLADAParams slowPLADASeq :=
  (isPLADATrajectory_iff_lit_of_rho_eq_one _ _ slowPLADA_rho _).mp slowPLADASeq_isTrajectory

private lemma slowPLADALam_bounds (k : ℕ) : (slowPLADASeq k).lam 0 ∈ Set.Icc (1 / 12 : ℝ) 1 := by
  rcases slowPLADA_inv k with ⟨hmu0, hmu1, hlo, _⟩
  rw [slowPLADASeq_eq]; dsimp only; rw [vec1_apply]; exact ⟨by linarith, by linarith⟩

private lemma slowPLADAX_lower_bound :
    ∀ k : ℕ, (1 / 20 : ℝ) * (max 1 k : ℝ) ^ (-(1 / 5 : ℝ)) ≤ slowPLADAX k :=
  x_lower_of_inv (d := 11) (by norm_num) (by rw [slowPLADAX_zero]; norm_num) (by norm_num)
    slowPLADAMu_zero (fun k ↦ by
      rw [slowPLADAMu_succ]; have h := slowPLADA_inv k
      exact step_mu_of_upper h.2.1 (slowPLADAX_nonneg k) h.2.2.2)
    (fun k ↦ (slowPLADA_inv k).2.1.le) (fun k ↦ (slowPLADA_inv k).2.2.1)

end PLADATrajectory

section PPALATrajectory

/-- Initial PPALA state for `slowProb`
(`x₀ = 1/12`, `u₀ = 0`, `z₀ = 1/24`, `λ₀ = 1/12`, `μ₀ = 0`). -/
noncomputable def slowPPALAW0 : AlgoState 1 1 :=
  ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 / 12), 0, WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 / 24),
    WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 / 12), 0⟩

/-- Definitional unfolding of `slowPPALAW0`. -/
theorem slowPPALAW0_def :
    slowPPALAW0 =
      ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 / 12), 0, WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 / 24),
        WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 / 12), 0⟩ := by rfl

private lemma slowPPALAW0_eq :
    slowPPALAW0 = ⟨vec1 (1 / 12), 0, vec1 (1 / 24), vec1 (1 / 12), 0⟩ := by
  rw [slowPPALAW0_def]; rfl

/-- Explicit PPALA trajectory generated from `slowPPALAW0` via `ppalaSeq`. -/
noncomputable def slowPPALASeq : ℕ → AlgoState 1 1 :=
  ppalaSeq slowProb slowPPALAParams slowPPALAW0

/-- Definitional unfolding of `slowPPALASeq`. -/
theorem slowPPALASeq_def : slowPPALASeq = ppalaSeq slowProb slowPPALAParams slowPPALAW0 := by rfl

private noncomputable def slowPPALAPair : ℕ → ℝ × ℝ
  | 0 => (1 / 12, 0)
  | k + 1 =>
    let (x, mu) := slowPPALAPair k
    ((8 * x + 1 - mu) / 20, mu + (1 / (((k : ℝ) + 1) * (x ^ 2 + 1))) * x)

private noncomputable def slowPPALAX (k : ℕ) : ℝ := (slowPPALAPair k).1
private noncomputable def slowPPALAMu (k : ℕ) : ℝ := (slowPPALAPair k).2
private lemma slowPPALAX_zero : slowPPALAX 0 = 1 / 12 := rfl
private lemma slowPPALAMu_zero : slowPPALAMu 0 = 0 := rfl
private lemma slowPPALAX_succ (k : ℕ) :
    slowPPALAX (k + 1) = (8 * slowPPALAX k + 1 - slowPPALAMu k) / 20 := rfl
private lemma slowPPALAMu_succ (k : ℕ) :
    slowPPALAMu (k + 1) =
      slowPPALAMu k + (1 / (((k : ℝ) + 1) * (slowPPALAX k ^ 2 + 1))) * slowPPALAX k := rfl

private lemma slowPPALA_inv (k : ℕ) :
    0 ≤ slowPPALAMu k ∧ slowPPALAMu k < 1 ∧
      (1 - slowPPALAMu k) / 12 ≤ slowPPALAX k ∧ slowPPALAX k ≤ (1 - slowPPALAMu k) / 10 := by
  induction k with
  | zero => rw [slowPPALAX_zero, slowPPALAMu_zero]; norm_num
  | succ k ih =>
    rcases ih with ⟨hmu0, hmu1, hlo, hhi⟩
    set x := slowPPALAX k; set mu := slowPPALAMu k; set sig := 1 / (((k : ℝ) + 1) * (x ^ 2 + 1))
    have hx_pos : 0 < x := by linarith
    have hden_ge : 1 ≤ ((k : ℝ) + 1) * (x ^ 2 + 1) := by
      nlinarith [sq_nonneg x, Nat.cast_nonneg (α := ℝ) k]
    have hsig_pos : 0 < sig := one_div_pos.mpr (by linarith)
    have := mul_le_mul ((div_le_one (by linarith)).mpr hden_ge) hhi hx_pos.le zero_le_one
    rw [slowPPALAX_succ, slowPPALAMu_succ]
    refine ⟨by nlinarith [mul_nonneg hsig_pos.le hx_pos.le], by linarith,
      by nlinarith [mul_nonneg hsig_pos.le hx_pos.le], by linarith⟩

private lemma slowPPALAX_nonneg (k : ℕ) : 0 ≤ slowPPALAX k := by
  linarith [(slowPPALA_inv k).2.2.1, (slowPPALA_inv k).2.1]

private lemma slowPPALA_rho : rhoParam slowPPALAParams.alpha slowPPALAParams.beta = 1 := rho_slow

private lemma proxMap_slowProb_r_of_mem {eta : ℝ} (heta : 0 < eta)
    {y : EuclideanSpace ℝ (Fin 1)} (hy : y ∈ effDom slowProb.r) :
    proxMap slowProb.r eta y = y := by
  have hr := isProperClosedConvex_iff.mp slowProb_isProperClosedConvex
  let tau : NNReal := ⟨eta, heta.le⟩; have htau : (0 : NNReal) < tau := by exact_mod_cast heta
  rw [proxMap_eq_tauCeti slowProb.r heta.le y]
  have hsub : ((tau : NNReal) : ℝ)⁻¹ • (y - y) ∈
      TauCeti.subdifferential (innerPair 1) slowProb.r y := by
    rw [sub_self, smul_zero]
    simpa [convexSubdiff_def] using zero_mem_convexSubdiff_slowProb_r_of_mem hy
  exact TauCeti.subsingleton_moreauYosidaResolvent hr.1 hr.2.2 htau y
    (TauCeti.proximalMap_mem_moreauYosidaResolvent hr.1 hr.2.2 hr.2.1 htau y)
    ((TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hr.1 hr.2.2 htau).mpr hsub)

private lemma slowPPALASeq_eq (k : ℕ) :
    slowPPALASeq k = ⟨vec1 (slowPPALAX k), 0, vec1 (slowPPALAX k / 2),
      vec1 (slowPPALAMu k + slowPPALAX k), vec1 (slowPPALAMu k)⟩ := by
  induction k with
  | zero =>
    rw [slowPPALASeq_def, ppalaSeq_zero, slowPPALAW0_eq, slowPPALAX_zero,
      slowPPALAMu_zero]; ext <;> norm_num [vec1]
  | succ k ih =>
    rcases slowPPALA_inv k with ⟨hmu0, hmu1, hlo, _⟩
    rcases slowPPALA_inv (k + 1) with ⟨hmu0', hmu1', hlo', hhi'⟩
    rw [slowPPALASeq_def, ppalaSeq_succ, ← slowPPALASeq_def, ih, ppalaStep_def]; dsimp only
    rw [slowPPALA_rho, show slowPPALAParams.alpha = 2 from rfl,
      show slowPPALAParams.eta = 1 / 20 from rfl, show slowPPALAParams.tau = 1 / 4 from rfl,
      show slowPPALAParams.p = 1 from rfl, show slowPPALAParams.q = 1 from rfl,
      gradXppalSmooth_def, slowProb_grad_f, slowProb_g_eq, add_zero, one_smul, vec1_add,
      slowProb_smoothJacobianTransposeMul, vec1_add, vec1_apply, vec1_apply, vec1_smul, vec1_sub,
      show slowPPALAX k - (1 / 20 : ℝ) * (10 * slowPPALAX k - 1 + (slowPPALAMu k +
        slowPPALAX k + slowPPALAX k)) = slowPPALAX (k + 1) by rw [slowPPALAX_succ]; ring,
      proxMap_slowProb_r_of_mem (by norm_num) (by
        rw [mem_effDom_slowProb_r_iff, vec1_apply]; exact ⟨by linarith, by linarith⟩),
      slowProb_g_eq, add_zero, one_smul, vec1_add, ← vec1_zero, vec1_smul, vec1_sub, zero_sub,
      metricProj_nonnegOrthant_vec1, max_eq_left (by nlinarith), vec1_zero, ppalaDelta_q_one,
      ppalaSigma_def, one_mul, vec1_sub, norm_vec1_sq,
      show slowPPALAMu k + slowPPALAX k - slowPPALAMu k = slowPPALAX k by ring, vec1_smul,
      vec1_add, show slowPPALAMu k + 1 / ((k : ℝ) + 1) / (slowPPALAX k ^ 2 + 1) *
        slowPPALAX k = slowPPALAMu (k + 1) by rw [slowPPALAMu_succ, div_div],
      add_zero, one_smul, vec1_add, optZ_def, vec1_sub, vec1_smul,
      show 1 / (2 : ℝ) * (slowPPALAMu (k + 1) + slowPPALAX (k + 1) - slowPPALAMu (k + 1)) =
        slowPPALAX (k + 1) / 2 by ring]

private lemma slowPPALASeq_isTrajectory :
    IsPPALATrajectory slowProb slowPPALAParams slowPPALASeq :=
  ppalaSeq_isPPALATrajectory slowProb slowPPALAParams slowProb_isProperClosedConvex slowPPALAW0

private lemma slowPPALALam_bounds (k : ℕ) : (slowPPALASeq k).lam 0 ∈ Set.Icc (1 / 13 : ℝ) 1 := by
  rcases slowPPALA_inv k with ⟨hmu0, hmu1, hlo, _⟩
  rw [slowPPALASeq_eq]; dsimp only; rw [vec1_apply]; exact ⟨by linarith, by linarith⟩

private lemma slowPPALAX_lower_bound :
    ∀ k : ℕ, (1 / 15 : ℝ) * (max 1 k : ℝ) ^ (-(1 / 5 : ℝ)) ≤ slowPPALAX k :=
  x_lower_of_inv (d := 12) (by norm_num) (by rw [slowPPALAX_zero]; norm_num) (by norm_num)
    slowPPALAMu_zero (fun k ↦ by
      rw [slowPPALAMu_succ]; have h := slowPPALA_inv k
      exact step_mu_of_upper h.2.1 (slowPPALAX_nonneg k) h.2.2.2)
    (fun k ↦ (slowPPALA_inv k).2.1.le) (fun k ↦ (slowPPALA_inv k).2.2.1)

end PPALATrajectory

/-! ### 6. Standing Non-Vacuity and Formal Refutations -/

section Refutations

private lemma rpow_max_ge {a : ℝ} (ha : a ≤ 0) {k T : ℕ} (hk : k ≤ T) (hT : 1 ≤ T) :
    (T : ℝ) ^ a ≤ (max 1 k : ℝ) ^ a := by
  simpa only [Nat.cast_max, Nat.cast_one] using Real.rpow_le_rpow_of_nonpos
    (Nat.cast_pos.mpr (le_max_left 1 k)) (by exact_mod_cast max_le hT hk) ha

private lemma avg_rpow_ge_of_lower {x y : ℕ → ℝ} {c a : ℝ} (hc : 0 ≤ c) (ha : a ≤ 0)
    (hx : ∀ k : ℕ, c * (max 1 k : ℝ) ^ a ≤ x k) (hy : ∀ k, x (k + 1) ≤ y k) {T : ℕ}
    (hT : 1 ≤ T) :
    c * (T : ℝ) ^ a ≤ (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, y k := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsum : (∑ _ ∈ Finset.range T, c * (T : ℝ) ^ a) ≤ ∑ k ∈ Finset.range T, y k :=
    Finset.sum_le_sum fun k hk ↦ ((mul_le_mul_of_nonneg_left
      (rpow_max_ge ha (Finset.mem_range.mp hk) hT) hc).trans (hx (k + 1))).trans (hy k)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr hT_pos.le)
  rwa [← mul_assoc, one_div_mul_cancel hT_pos.ne', one_mul] at hmul

private lemma avg_sq_ge_of_lower {x y : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hx : ∀ k : ℕ, c * (max 1 k : ℝ) ^ (-(1 / 5 : ℝ)) ≤ x k)
    (hy : ∀ k, y k = (x (k + 1)) ^ 2) {T : ℕ} (hT : 1 ≤ T) :
    c ^ 2 * (T : ℝ) ^ (-(2 / 5 : ℝ)) ≤ (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, y k :=
  avg_rpow_ge_of_lower (x := fun k ↦ (x k) ^ 2) (sq_nonneg c) (by norm_num) (fun k ↦ by
    have hk_pos : (0 : ℝ) ≤ (max 1 k : ℝ) := le_max_of_le_left zero_le_one
    have hpow := pow_le_pow_left₀ (mul_nonneg hc (Real.rpow_nonneg hk_pos _)) (hx k) 2
    rw [mul_pow, ← Real.rpow_natCast ((max 1 k : ℝ) ^ _), ← Real.rpow_mul hk_pos,
      show (-(1 / 5 : ℝ)) * ((2 : ℕ) : ℝ) = -(2 / 5 : ℝ) by norm_num] at hpow
    exact hpow) (fun k ↦ (hy k).ge) hT

private lemma not_isEpsKKTSolution_slowProb_of_lt {eps x : ℝ} (h0 : 0 ≤ x) (hlt : eps < x) :
    ¬ IsEpsKKTSolution slowProb eps (vec1 x) := by
  intro h; rcases isEpsKKTSolution_iff.mp h with ⟨_, _, _, _, hfeas, _⟩
  rw [slowProb_g_eq, norm_posPartVec_vec1, max_eq_right h0] at hfeas; linarith

private lemma nat_rate_contra {f : ℕ → ℝ} {c a : ℝ} (hc : 0 < c) (p : ℝ) {q : ℝ} (hq : a < q)
    (C : ℝ) (T₀ : ℕ) (hlb : ∀ {T : ℕ}, 1 ≤ T → c * (T : ℝ) ^ (-a) ≤ f T)
    (hub : ∀ T : ℕ, T₀ ≤ T → 2 ≤ T → f T ≤ C * (Real.log T + 1) ^ p / (T : ℝ) ^ q) :
    False := by
  rcases exists_nat_rate_beat hc p hq C T₀ with ⟨T, hT0, hT2, _⟩
  linarith [hlb (by omega : 1 ≤ T), hub T hT0 hT2]

/-- All standing problem assumptions, multiplier bounds, initial consistency conditions, and
trajectory properties for both PLADA and PPALA hold simultaneously on `slowProb`. -/
theorem convexSlowRate_standing_nonvacuous :
    IsProperClosedConvex slowProb.r ∧ HasKKTAssumption slowProb ∧
      HasSmoothKKTAssumption slowProb ∧ HasLipschitzGradF slowProb 10 ∧
      HasLipschitzGradG slowProb 1 ∧ HasBoundedDom slowProb 2 ∧
      HasBoundedConstraintValAndJac slowProb 1 1 ∧ HasBoundedSubgradG slowProb 1 ∧
      HasBoundedMultipliers (fun k ↦ (slowPLADASeq k).lam) ∧
      HasBoundedMultipliers (fun k ↦ (slowPPALASeq k).lam) ∧
      (∀ k, ‖(slowPLADASeq k).lam‖ ≤ 1 ∧ (slowPLADASeq k).u = 0) ∧
      (∀ k, ‖(slowPPALASeq k).lam‖ ≤ 1 ∧ (slowPPALASeq k).u = 0) ∧
      IsPLADATrajectory slowProb slowPLADAParams slowPLADASeq ∧
      IsPLADATrajectoryLit slowProb slowPLADAParams slowPLADASeq ∧
      IsPPALATrajectory slowProb slowPPALAParams slowPPALASeq ∧
      (slowPLADASeq 0).x ∈ effDom slowProb.r ∧ (slowPLADASeq 0).u ∈ nonnegOrthant 1 ∧
      (slowPLADASeq 0).lam = optLambda slowProb
        (rhoParam slowPLADAParams.alpha slowPLADAParams.beta)
        (slowPLADASeq 0).x (slowPLADASeq 0).u (slowPLADASeq 0).mu ∧
      (slowPLADASeq 0).z = optZ slowPLADAParams.alpha
        (slowPLADASeq 0).lam (slowPLADASeq 0).mu ∧
      slowPPALAW0.x ∈ effDom slowProb.r ∧ slowPPALAW0.u ∈ nonnegOrthant 1 ∧
      slowPPALAW0.lam = optLambda slowProb
        (rhoParam slowPPALAParams.alpha slowPPALAParams.beta)
        slowPPALAW0.x slowPPALAW0.u slowPPALAW0.mu ∧
      slowPPALAW0.z = optZ slowPPALAParams.alpha slowPPALAW0.lam slowPPALAW0.mu ∧
      (14 : ℝ) = 10 + 1 * 1 +
        rhoParam slowPPALAParams.alpha slowPPALAParams.beta * (1 * 1 + 1 * 1 + 1 ^ 2) := by
  rcases slowProb_assumptions with ⟨hkkt, hskkt, hLf, hLg, hDom, hValJac, hSubg⟩
  have hplada_m := hasBoundedMultipliers_of_lam_Icc (wSeq := slowPLADASeq) fun k ↦
    ⟨by linarith [(slowPLADALam_bounds k).1], (slowPLADALam_bounds k).2⟩
  have hppala_m := hasBoundedMultipliers_of_lam_Icc (wSeq := slowPPALASeq) fun k ↦
    ⟨by linarith [(slowPPALALam_bounds k).1], (slowPPALALam_bounds k).2⟩
  refine ⟨slowProb_isProperClosedConvex, hkkt, hskkt, hLf, hLg, hDom, hValJac, hSubg,
    hplada_m.1, hppala_m.1, fun k ↦ ⟨hplada_m.2 k, by rw [slowPLADASeq_eq]⟩,
    fun k ↦ ⟨hppala_m.2 k, by rw [slowPPALASeq_eq]⟩, slowPLADASeq_isTrajectory,
    slowPLADASeq_isTrajectoryLit, slowPPALASeq_isTrajectory, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [slowPLADASeq_eq, mem_effDom_slowProb_r_iff, vec1_apply, slowPLADAX_zero]; norm_num
  · rw [slowPLADASeq_eq, ← vec1_zero, vec1_mem_nonnegOrthant_iff]
  · rw [slowPLADASeq_eq, optLambda_def, slowPLADA_rho, slowProb_g_eq]; dsimp only
    rw [slowPLADAX_zero, slowPLADAMu_zero, add_zero, one_smul, vec1_add, zero_add]
  · rw [slowPLADASeq_eq, optZ_def]; dsimp only
    rw [show slowPLADAParams.alpha = 2 from rfl, slowPLADAX_zero, slowPLADAMu_zero, zero_add,
      vec1_sub, sub_zero, vec1_smul]; congr 1; norm_num
  · rw [slowPPALAW0_eq, mem_effDom_slowProb_r_iff, vec1_apply]; norm_num
  · rw [slowPPALAW0_eq, ← vec1_zero, vec1_mem_nonnegOrthant_iff]
  · rw [slowPPALAW0_eq, optLambda_def, slowPPALA_rho, slowProb_g_eq]; dsimp only; norm_num
  · rw [slowPPALAW0_eq, optZ_def]; dsimp only; rw [show slowPPALAParams.alpha = 2 from rfl,
      sub_zero, vec1_smul]; congr 1; norm_num
  · rw [slowPPALA_rho]; norm_num

private lemma slowPLADA_apply
    {Q : ∀ (n m : ℕ), FuncConstrainedProb n m → ∀ (Lf : ℝ), ℝ → ℝ → ℝ → ∀ (Mg : ℝ),
      PLADAParams Lf Mg → (ℕ → AlgoState n m) → Prop}
    (h : ∀ (n m : ℕ) (P : FuncConstrainedProb n m) (Lf Lg Dx Bg Mg : ℝ)
        (hp : PLADAParams Lf Mg) (wSeq : ℕ → AlgoState n m),
        IsProperClosedConvex P.r → HasKKTAssumption P → HasSmoothKKTAssumption P →
        HasLipschitzGradF P Lf → HasLipschitzGradG P Lg → HasBoundedDom P Dx →
        HasBoundedConstraintValAndJac P Bg Mg → HasBoundedSubgradG P Mg →
        HasBoundedMultipliers (fun k ↦ (wSeq k).lam) →
        (wSeq 0).x ∈ effDom P.r → (wSeq 0).u ∈ nonnegOrthant m →
        (wSeq 0).lam = optLambda P (rhoParam hp.alpha hp.beta) (wSeq 0).x (wSeq 0).u (wSeq 0).mu →
        (wSeq 0).z = optZ hp.alpha (wSeq 0).lam (wSeq 0).mu → IsPLADATrajectory P hp wSeq →
        IsPLADATrajectoryLit P hp wSeq → Q n m P Lf Lg Dx Bg Mg hp wSeq) :
    Q 1 1 slowProb 10 1 2 1 1 slowPLADAParams slowPLADASeq := by
  rcases convexSlowRate_standing_nonvacuous with
    ⟨hr, hk, hsk, hLf, hLg, hDom, hVJ, hSg, hMp, _, _, _, hT1, hT2, _, hx0, hu0, hl0, hz0, _⟩
  exact h _ _ _ _ _ _ _ _ _ _ hr hk hsk hLf hLg hDom hVJ hSg hMp hx0 hu0 hl0 hz0 hT1 hT2

private lemma slowPPALA_apply
    {Q : ∀ (n m : ℕ), FuncConstrainedProb n m → ℝ → ℝ → ℝ → ℝ → ∀ (Mg : ℝ), ℝ → ℝ →
      ∀ (Ll : ℝ), PPALAParams Ll Mg → AlgoState n m → (ℕ → AlgoState n m) → Prop}
    (h : ∀ (n m : ℕ) (P : FuncConstrainedProb n m) (Lf Lg Dx Bg Mg B_lam B_u Ll : ℝ)
        (hp : PPALAParams Ll Mg) (w0 : AlgoState n m) (wSeq : ℕ → AlgoState n m),
        IsProperClosedConvex P.r → HasKKTAssumption P → HasSmoothKKTAssumption P →
        HasLipschitzGradF P Lf → HasLipschitzGradG P Lg → HasBoundedDom P Dx →
        HasBoundedConstraintValAndJac P Bg Mg → HasBoundedSubgradG P Mg →
        HasBoundedMultipliers (fun k ↦ (wSeq k).lam) →
        (∀ k, ‖(wSeq k).lam‖ ≤ B_lam) → (∀ k, ‖(wSeq k).u‖ ≤ B_u) →
        Ll = Lf + Lg * B_lam + rhoParam hp.alpha hp.beta * (Lg * B_u + Lg * Bg + Mg ^ 2) →
        w0.x ∈ effDom P.r → w0.u ∈ nonnegOrthant m →
        w0.lam = optLambda P (rhoParam hp.alpha hp.beta) w0.x w0.u w0.mu →
        w0.z = optZ hp.alpha w0.lam w0.mu → wSeq = ppalaSeq P hp w0 →
        IsPPALATrajectory P hp wSeq → Q n m P Lf Lg Dx Bg Mg B_lam B_u Ll hp w0 wSeq) :
    Q 1 1 slowProb 10 1 2 1 1 1 1 14 slowPPALAParams slowPPALAW0 slowPPALASeq := by
  rcases convexSlowRate_standing_nonvacuous with
    ⟨hr, hk, hsk, hLf, hLg, hDom, hVJ, hSg, _, hMp, _, hbu, _, _, hT, _, _, _, _,
      hx0, hu0, hl0, hz0, hLl⟩
  exact h _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr hk hsk hLf hLg hDom hVJ hSg hMp (fun k ↦ (hbu k).1)
    (fun k ↦ by rw [(hbu k).2, norm_zero]; exact zero_le_one) hLl hx0 hu0 hl0 hz0
    slowPPALASeq_def hT

private lemma slowPPALADualRes_avg_lb {T : ℕ} (hT : 1 ≤ T) :
    (1 / 225 : ℝ) * (T : ℝ) ^ (-(2 / 5 : ℝ)) ≤ (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
      ‖ppalaDualResidual (rhoParam slowPPALAParams.alpha slowPPALAParams.beta)
        slowPPALASeq k‖ ^ 2 := by
  have h := avg_sq_ge_of_lower (x := slowPPALAX) (y := fun k ↦ ‖ppalaDualResidual
    (rhoParam slowPPALAParams.alpha slowPPALAParams.beta) slowPPALASeq k‖ ^ 2)
    (by norm_num) slowPPALAX_lower_bound (fun k ↦ ?_) hT
  · rwa [show ((1 / 15 : ℝ) ^ 2) = 1 / 225 by norm_num] at h
  · rw [ppalaDualResidual_def, slowPPALA_rho, one_div_one, one_smul, slowPPALASeq_eq]; dsimp only
    rw [vec1_sub, show slowPPALAMu (k + 1) + slowPPALAX (k + 1) - slowPPALAMu (k + 1) =
        slowPPALAX (k + 1) by ring, Prod.norm_def, norm_zero, norm_vec1,
      abs_of_nonneg (slowPPALAX_nonneg (k + 1)), max_eq_right (slowPPALAX_nonneg (k + 1))]

/-- Refutation of any polylogarithmic-over-`T^q` (`q > 2/5`) dual residual rate bound for
PPALA. -/
theorem refute_lem_feasibility_ppala_rate_polylog :
    ∀ (p q : ℝ), 2 / 5 < q →
      ¬ ∀ (n m : ℕ) (P : FuncConstrainedProb n m) (Lf Lg Dx Bg Mg B_lam B_u Ll : ℝ)
          (hp : PPALAParams Ll Mg) (w0 : AlgoState n m) (wSeq : ℕ → AlgoState n m),
          IsProperClosedConvex P.r → HasKKTAssumption P → HasSmoothKKTAssumption P →
          HasLipschitzGradF P Lf → HasLipschitzGradG P Lg → HasBoundedDom P Dx →
          HasBoundedConstraintValAndJac P Bg Mg → HasBoundedSubgradG P Mg →
          HasBoundedMultipliers (fun k ↦ (wSeq k).lam) →
          (∀ k, ‖(wSeq k).lam‖ ≤ B_lam) → (∀ k, ‖(wSeq k).u‖ ≤ B_u) →
          Ll = Lf + Lg * B_lam + rhoParam hp.alpha hp.beta * (Lg * B_u + Lg * Bg + Mg ^ 2) →
          w0.x ∈ effDom P.r → w0.u ∈ nonnegOrthant m →
          w0.lam = optLambda P (rhoParam hp.alpha hp.beta) w0.x w0.u w0.mu →
          w0.z = optZ hp.alpha w0.lam w0.mu → wSeq = ppalaSeq P hp w0 →
          IsPPALATrajectory P hp wSeq → ∃ C : ℝ, ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → 2 ≤ T →
            (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
              ‖ppalaDualResidual (rhoParam hp.alpha hp.beta) wSeq k‖ ^ 2 ≤
              C * (Real.log T + 1) ^ p / (T : ℝ) ^ q := by
  intro p q hq h; rcases slowPPALA_apply h with ⟨C, T₀, hC⟩
  exact nat_rate_contra (by norm_num) p hq C T₀ slowPPALADualRes_avg_lb hC

/-- Refutation of the claimed `O(log(T)/T)` dual residual convergence rate for PPALA. -/
theorem refute_lem_feasibility_ppala_rate :
    ¬ ∀ (n m : ℕ) (P : FuncConstrainedProb n m) (Lf Lg Dx Bg Mg B_lam B_u Ll : ℝ)
        (hp : PPALAParams Ll Mg) (w0 : AlgoState n m) (wSeq : ℕ → AlgoState n m),
        IsProperClosedConvex P.r → HasKKTAssumption P → HasSmoothKKTAssumption P →
        HasLipschitzGradF P Lf → HasLipschitzGradG P Lg → HasBoundedDom P Dx →
        HasBoundedConstraintValAndJac P Bg Mg → HasBoundedSubgradG P Mg →
        HasBoundedMultipliers (fun k ↦ (wSeq k).lam) →
        (∀ k, ‖(wSeq k).lam‖ ≤ B_lam) → (∀ k, ‖(wSeq k).u‖ ≤ B_u) →
        Ll = Lf + Lg * B_lam + rhoParam hp.alpha hp.beta * (Lg * B_u + Lg * Bg + Mg ^ 2) →
        w0.x ∈ effDom P.r → w0.u ∈ nonnegOrthant m →
        w0.lam = optLambda P (rhoParam hp.alpha hp.beta) w0.x w0.u w0.mu →
        w0.z = optZ hp.alpha w0.lam w0.mu → wSeq = ppalaSeq P hp w0 →
        IsPPALATrajectory P hp wSeq → ∃ C : ℝ, ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → 2 ≤ T →
          (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
            ‖ppalaDualResidual (rhoParam hp.alpha hp.beta) wSeq k‖ ^ 2 ≤
            C * Real.log T / (T : ℝ) := by
  intro h; rcases slowPPALA_apply h with ⟨C, T₀, hC⟩
  exact nat_rate_contra (by norm_num) 1 (q := 1) (by norm_num) (max C 0) T₀
    slowPPALADualRes_avg_lb fun T hT0 hT2 ↦ (hC T hT0 hT2).trans (by
      rw [Real.rpow_one, Real.rpow_one]
      have hlog : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
      exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right (le_max_left C 0) hlog).trans
        (mul_le_mul_of_nonneg_left (by linarith) (le_max_right C 0))) (Nat.cast_nonneg T))

private lemma slowPLADA_feas_avg_lb {T : ℕ} (hT : 1 ≤ T) :
    (1 / 400 : ℝ) * (T : ℝ) ^ (-(2 / 5 : ℝ)) ≤ (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
      ‖posPartVec (slowProb.g (slowPLADASeq (k + 1)).x)‖ ^ 2 := by
  have h := avg_sq_ge_of_lower (x := slowPLADAX)
    (y := fun k ↦ ‖posPartVec (slowProb.g (slowPLADASeq (k + 1)).x)‖ ^ 2)
    (by norm_num) slowPLADAX_lower_bound (fun k ↦ by
      rw [slowPLADASeq_eq]; dsimp only
      rw [slowProb_g_eq, norm_posPartVec_vec1, max_eq_right (slowPLADAX_nonneg (k + 1))]) hT
  rwa [show ((1 / 20 : ℝ) ^ 2) = 1 / 400 by norm_num] at h

private lemma slowPPALA_feas_avg_lb {T : ℕ} (hT : 1 ≤ T) :
    (1 / 225 : ℝ) * (T : ℝ) ^ (-(2 / 5 : ℝ)) ≤ (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
      ‖posPartVec (slowProb.g (slowPPALASeq (k + 1)).x)‖ ^ 2 := by
  have h := avg_sq_ge_of_lower (x := slowPPALAX)
    (y := fun k ↦ ‖posPartVec (slowProb.g (slowPPALASeq (k + 1)).x)‖ ^ 2)
    (by norm_num) slowPPALAX_lower_bound (fun k ↦ by
      rw [slowPPALASeq_eq]; dsimp only
      rw [slowProb_g_eq, norm_posPartVec_vec1, max_eq_right (slowPPALAX_nonneg (k + 1))]) hT
  rwa [show ((1 / 15 : ℝ) ^ 2) = 1 / 225 by norm_num] at h

/-- Refutation of any polylogarithmic-over-`T^q` (`q > 2/5`) primal feasibility rate bound for
PLADA under both `(eq:mu_update)` and literal Algorithm 1 recurrences. -/
theorem refute_lem_rate_primal_feasibility_plada :
    ∀ (p q : ℝ), 2 / 5 < q →
      ¬ ∀ (n m : ℕ) (P : FuncConstrainedProb n m) (Lf Lg Dx Bg Mg : ℝ)
          (hp : PLADAParams Lf Mg) (wSeq : ℕ → AlgoState n m),
          IsProperClosedConvex P.r → HasKKTAssumption P → HasSmoothKKTAssumption P →
          HasLipschitzGradF P Lf → HasLipschitzGradG P Lg → HasBoundedDom P Dx →
          HasBoundedConstraintValAndJac P Bg Mg → HasBoundedSubgradG P Mg →
          HasBoundedMultipliers (fun k ↦ (wSeq k).lam) →
          (wSeq 0).x ∈ effDom P.r → (wSeq 0).u ∈ nonnegOrthant m →
          (wSeq 0).lam = optLambda P (rhoParam hp.alpha hp.beta)
            (wSeq 0).x (wSeq 0).u (wSeq 0).mu →
          (wSeq 0).z = optZ hp.alpha (wSeq 0).lam (wSeq 0).mu → IsPLADATrajectory P hp wSeq →
          IsPLADATrajectoryLit P hp wSeq → ∃ C : ℝ, ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → 2 ≤ T →
            (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
              ‖posPartVec (P.g (wSeq (k + 1)).x)‖ ^ 2 ≤
              C * (Real.log T + 1) ^ p / (T : ℝ) ^ q := by
  intro p q hq h; rcases slowPLADA_apply h with ⟨C, T₀, hC⟩
  exact nat_rate_contra (by norm_num) p hq C T₀ slowPLADA_feas_avg_lb hC

/-- Refutation of the claimed `Õ(1/T)` primal feasibility rate bound for PLADA. -/
theorem refute_lem_rate_primal_feasibility_plada_tilde :
    ¬ ∀ (n m : ℕ) (P : FuncConstrainedProb n m) (Lf Lg Dx Bg Mg : ℝ)
        (hp : PLADAParams Lf Mg) (wSeq : ℕ → AlgoState n m),
        IsProperClosedConvex P.r → HasKKTAssumption P → HasSmoothKKTAssumption P →
        HasLipschitzGradF P Lf → HasLipschitzGradG P Lg → HasBoundedDom P Dx →
        HasBoundedConstraintValAndJac P Bg Mg → HasBoundedSubgradG P Mg →
        HasBoundedMultipliers (fun k ↦ (wSeq k).lam) →
        (wSeq 0).x ∈ effDom P.r → (wSeq 0).u ∈ nonnegOrthant m →
        (wSeq 0).lam = optLambda P (rhoParam hp.alpha hp.beta) (wSeq 0).x (wSeq 0).u (wSeq 0).mu →
        (wSeq 0).z = optZ hp.alpha (wSeq 0).lam (wSeq 0).mu → IsPLADATrajectory P hp wSeq →
        IsPLADATrajectoryLit P hp wSeq → ∃ (p C : ℝ), ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → 2 ≤ T →
          (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
            ‖posPartVec (P.g (wSeq (k + 1)).x)‖ ^ 2 ≤ C * (Real.log T + 1) ^ p / (T : ℝ) := by
  intro h; rcases slowPLADA_apply h with ⟨p, C, T₀, hC⟩
  exact nat_rate_contra (by norm_num) p (q := 1) (by norm_num) C T₀ slowPLADA_feas_avg_lb
    fun T hT0 hT2 ↦ by simpa only [Real.rpow_one] using hC T hT0 hT2

/-- Refutation of any polylogarithmic-over-`T^q` (`q > 2/5`) primal feasibility rate bound for
PPALA. -/
theorem refute_lem_rate_primal_feasibility_ppala :
    ∀ (p q : ℝ), 2 / 5 < q →
      ¬ ∀ (n m : ℕ) (P : FuncConstrainedProb n m) (Lf Lg Dx Bg Mg B_lam B_u Ll : ℝ)
          (hp : PPALAParams Ll Mg) (w0 : AlgoState n m) (wSeq : ℕ → AlgoState n m),
          IsProperClosedConvex P.r → HasKKTAssumption P → HasSmoothKKTAssumption P →
          HasLipschitzGradF P Lf → HasLipschitzGradG P Lg → HasBoundedDom P Dx →
          HasBoundedConstraintValAndJac P Bg Mg → HasBoundedSubgradG P Mg →
          HasBoundedMultipliers (fun k ↦ (wSeq k).lam) →
          (∀ k, ‖(wSeq k).lam‖ ≤ B_lam) → (∀ k, ‖(wSeq k).u‖ ≤ B_u) →
          Ll = Lf + Lg * B_lam + rhoParam hp.alpha hp.beta * (Lg * B_u + Lg * Bg + Mg ^ 2) →
          w0.x ∈ effDom P.r → w0.u ∈ nonnegOrthant m →
          w0.lam = optLambda P (rhoParam hp.alpha hp.beta) w0.x w0.u w0.mu →
          w0.z = optZ hp.alpha w0.lam w0.mu → wSeq = ppalaSeq P hp w0 →
          IsPPALATrajectory P hp wSeq → ∃ C : ℝ, ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → 2 ≤ T →
            (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
              ‖posPartVec (P.g (wSeq (k + 1)).x)‖ ^ 2 ≤
              C * (Real.log T + 1) ^ p / (T : ℝ) ^ q := by
  intro p q hq h; rcases slowPPALA_apply h with ⟨C, T₀, hC⟩
  exact nat_rate_contra (by norm_num) p hq C T₀ slowPPALA_feas_avg_lb hC

/-- Refutation of the claimed `Õ(1/T)` primal feasibility rate bound for PPALA. -/
theorem refute_lem_rate_primal_feasibility_ppala_tilde :
    ¬ ∀ (n m : ℕ) (P : FuncConstrainedProb n m) (Lf Lg Dx Bg Mg B_lam B_u Ll : ℝ)
        (hp : PPALAParams Ll Mg) (w0 : AlgoState n m) (wSeq : ℕ → AlgoState n m),
        IsProperClosedConvex P.r → HasKKTAssumption P → HasSmoothKKTAssumption P →
        HasLipschitzGradF P Lf → HasLipschitzGradG P Lg → HasBoundedDom P Dx →
        HasBoundedConstraintValAndJac P Bg Mg → HasBoundedSubgradG P Mg →
        HasBoundedMultipliers (fun k ↦ (wSeq k).lam) →
        (∀ k, ‖(wSeq k).lam‖ ≤ B_lam) → (∀ k, ‖(wSeq k).u‖ ≤ B_u) →
        Ll = Lf + Lg * B_lam + rhoParam hp.alpha hp.beta * (Lg * B_u + Lg * Bg + Mg ^ 2) →
        w0.x ∈ effDom P.r → w0.u ∈ nonnegOrthant m →
        w0.lam = optLambda P (rhoParam hp.alpha hp.beta) w0.x w0.u w0.mu →
        w0.z = optZ hp.alpha w0.lam w0.mu → wSeq = ppalaSeq P hp w0 →
        IsPPALATrajectory P hp wSeq → ∃ (p C : ℝ), ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → 2 ≤ T →
          (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
            ‖posPartVec (P.g (wSeq (k + 1)).x)‖ ^ 2 ≤ C * (Real.log T + 1) ^ p / (T : ℝ) := by
  intro h; rcases slowPPALA_apply h with ⟨p, C, T₀, hC⟩
  exact nat_rate_contra (by norm_num) p (q := 1) (by norm_num) C T₀ slowPPALA_feas_avg_lb
    fun T hT0 hT2 ↦ by simpa only [Real.rpow_one] using hC T hT0 hT2

private lemma slowPLADA_comp_avg_lb {T : ℕ} (hT : 1 ≤ T) :
    (1 / 240 : ℝ) * (T : ℝ) ^ (-(1 / 5 : ℝ)) ≤ (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
      ∑ j : Fin 1, |pladaNu slowPLADAParams.tau slowPLADASeq k j *
        slowProb.g (slowPLADASeq (k + 1)).x j| := by
  have h := avg_rpow_ge_of_lower (x := slowPLADAX) (y := fun k ↦ (12 : ℝ) * ∑ j : Fin 1,
    |pladaNu slowPLADAParams.tau slowPLADASeq k j * slowProb.g (slowPLADASeq (k + 1)).x j|)
    (by norm_num) (by norm_num) slowPLADAX_lower_bound (fun k ↦ ?_) hT
  · rw [← Finset.mul_sum, mul_left_comm] at h; linarith
  · have hlam := slowPLADALam_bounds k
    rw [slowPLADASeq_eq] at hlam; dsimp only at hlam; rw [vec1_apply] at hlam
    rw [Fin.sum_univ_one, pladaNu_def, slowPLADASeq_eq, slowPLADASeq_eq]; dsimp only
    rw [sub_zero, smul_zero, add_zero, slowProb_g_eq, vec1_apply, vec1_apply, abs_mul,
      abs_of_nonneg (by linarith [hlam.1]), abs_of_nonneg (slowPLADAX_nonneg (k + 1)),
      ← mul_assoc]
    exact le_mul_of_one_le_left (slowPLADAX_nonneg (k + 1)) (by linarith [hlam.1])

private lemma slowPPALA_comp_avg_lb {T : ℕ} (hT : 1 ≤ T) :
    (1 / 195 : ℝ) * (T : ℝ) ^ (-(1 / 5 : ℝ)) ≤ (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
      ∑ j : Fin 1, |ppalaNu (rhoParam slowPPALAParams.alpha slowPPALAParams.beta)
        slowPPALAParams.tau slowPPALASeq k j * slowProb.g (slowPPALASeq (k + 1)).x j| := by
  have h := avg_rpow_ge_of_lower (x := slowPPALAX) (y := fun k ↦ (13 : ℝ) * ∑ j : Fin 1,
    |ppalaNu (rhoParam slowPPALAParams.alpha slowPPALAParams.beta)
      slowPPALAParams.tau slowPPALASeq k j * slowProb.g (slowPPALASeq (k + 1)).x j|)
    (by norm_num) (by norm_num) slowPPALAX_lower_bound (fun k ↦ ?_) hT
  · rw [← Finset.mul_sum, mul_left_comm] at h; linarith
  · have hlam := slowPPALALam_bounds k
    rw [slowPPALASeq_eq] at hlam; dsimp only at hlam; rw [vec1_apply] at hlam
    rw [Fin.sum_univ_one, ppalaNu_def, slowPPALASeq_eq, slowPPALASeq_eq]; dsimp only
    rw [sub_zero, smul_zero, add_zero, vec1_sub, vec1_add,
      show slowPPALAMu (k + 1) + slowPPALAX (k + 1) - slowPPALAMu (k + 1) =
        slowPPALAX (k + 1) by ring, slowProb_g_eq, vec1_apply, vec1_apply, abs_mul,
      abs_of_nonneg (by linarith [hlam.1, slowPPALAX_nonneg (k + 1)]),
      abs_of_nonneg (slowPPALAX_nonneg (k + 1)), ← mul_assoc]
    exact le_mul_of_one_le_left (slowPPALAX_nonneg (k + 1))
      (by linarith [hlam.1, slowPPALAX_nonneg (k + 1)])

/-- Refutation of any polylogarithmic-over-`T^q` (`q > 1/5`) complementary slackness rate bound
for PLADA. -/
theorem refute_lem_rate_complementary_slackness_plada :
    ∀ (p q : ℝ), 1 / 5 < q →
      ¬ ∀ (n m : ℕ) (P : FuncConstrainedProb n m) (Lf Lg Dx Bg Mg : ℝ)
          (hp : PLADAParams Lf Mg) (wSeq : ℕ → AlgoState n m),
          IsProperClosedConvex P.r → HasKKTAssumption P → HasSmoothKKTAssumption P →
          HasLipschitzGradF P Lf → HasLipschitzGradG P Lg → HasBoundedDom P Dx →
          HasBoundedConstraintValAndJac P Bg Mg → HasBoundedSubgradG P Mg →
          HasBoundedMultipliers (fun k ↦ (wSeq k).lam) →
          (wSeq 0).x ∈ effDom P.r → (wSeq 0).u ∈ nonnegOrthant m →
          (wSeq 0).lam = optLambda P (rhoParam hp.alpha hp.beta)
            (wSeq 0).x (wSeq 0).u (wSeq 0).mu →
          (wSeq 0).z = optZ hp.alpha (wSeq 0).lam (wSeq 0).mu → IsPLADATrajectory P hp wSeq →
          IsPLADATrajectoryLit P hp wSeq → ∃ C : ℝ, ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → 2 ≤ T →
            (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
              ∑ j : Fin m, |pladaNu hp.tau wSeq k j * P.g (wSeq (k + 1)).x j| ≤
              C * (Real.log T + 1) ^ p / (T : ℝ) ^ q := by
  intro p q hq h; rcases slowPLADA_apply h with ⟨C, T₀, hC⟩
  exact nat_rate_contra (by norm_num) p hq C T₀ slowPLADA_comp_avg_lb hC

/-- Refutation of the claimed `Õ(1/√T)` complementary slackness rate bound for PLADA. -/
theorem refute_lem_rate_complementary_slackness_plada_tilde :
    ¬ ∀ (n m : ℕ) (P : FuncConstrainedProb n m) (Lf Lg Dx Bg Mg : ℝ)
        (hp : PLADAParams Lf Mg) (wSeq : ℕ → AlgoState n m),
        IsProperClosedConvex P.r → HasKKTAssumption P → HasSmoothKKTAssumption P →
        HasLipschitzGradF P Lf → HasLipschitzGradG P Lg → HasBoundedDom P Dx →
        HasBoundedConstraintValAndJac P Bg Mg → HasBoundedSubgradG P Mg →
        HasBoundedMultipliers (fun k ↦ (wSeq k).lam) →
        (wSeq 0).x ∈ effDom P.r → (wSeq 0).u ∈ nonnegOrthant m →
        (wSeq 0).lam = optLambda P (rhoParam hp.alpha hp.beta) (wSeq 0).x (wSeq 0).u (wSeq 0).mu →
        (wSeq 0).z = optZ hp.alpha (wSeq 0).lam (wSeq 0).mu → IsPLADATrajectory P hp wSeq →
        IsPLADATrajectoryLit P hp wSeq → ∃ (p C : ℝ), ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → 2 ≤ T →
          (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
            ∑ j : Fin m, |pladaNu hp.tau wSeq k j * P.g (wSeq (k + 1)).x j| ≤
            C * (Real.log T + 1) ^ p / Real.sqrt T := by
  intro h; rcases slowPLADA_apply h with ⟨p, C, T₀, hC⟩
  exact nat_rate_contra (by norm_num) p (q := 1 / 2) (by norm_num) C T₀ slowPLADA_comp_avg_lb
    fun T hT0 hT2 ↦ by simpa only [Real.sqrt_eq_rpow] using hC T hT0 hT2

/-- Refutation of any polylogarithmic-over-`T^q` (`q > 1/5`) complementary slackness rate bound
for PPALA. -/
theorem refute_lem_rate_complementary_slackness_ppala :
    ∀ (p q : ℝ), 1 / 5 < q →
      ¬ ∀ (n m : ℕ) (P : FuncConstrainedProb n m) (Lf Lg Dx Bg Mg B_lam B_u Ll : ℝ)
          (hp : PPALAParams Ll Mg) (w0 : AlgoState n m) (wSeq : ℕ → AlgoState n m),
          IsProperClosedConvex P.r → HasKKTAssumption P → HasSmoothKKTAssumption P →
          HasLipschitzGradF P Lf → HasLipschitzGradG P Lg → HasBoundedDom P Dx →
          HasBoundedConstraintValAndJac P Bg Mg → HasBoundedSubgradG P Mg →
          HasBoundedMultipliers (fun k ↦ (wSeq k).lam) →
          (∀ k, ‖(wSeq k).lam‖ ≤ B_lam) → (∀ k, ‖(wSeq k).u‖ ≤ B_u) →
          Ll = Lf + Lg * B_lam + rhoParam hp.alpha hp.beta * (Lg * B_u + Lg * Bg + Mg ^ 2) →
          w0.x ∈ effDom P.r → w0.u ∈ nonnegOrthant m →
          w0.lam = optLambda P (rhoParam hp.alpha hp.beta) w0.x w0.u w0.mu →
          w0.z = optZ hp.alpha w0.lam w0.mu → wSeq = ppalaSeq P hp w0 →
          IsPPALATrajectory P hp wSeq → ∃ C : ℝ, ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → 2 ≤ T →
            (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
              ∑ j : Fin m, |ppalaNu (rhoParam hp.alpha hp.beta) hp.tau wSeq k j *
                P.g (wSeq (k + 1)).x j| ≤ C * (Real.log T + 1) ^ p / (T : ℝ) ^ q := by
  intro p q hq h; rcases slowPPALA_apply h with ⟨C, T₀, hC⟩
  exact nat_rate_contra (by norm_num) p hq C T₀ slowPPALA_comp_avg_lb hC

/-- Refutation of the claimed `Õ(1/√T)` complementary slackness rate bound for PPALA. -/
theorem refute_lem_rate_complementary_slackness_ppala_tilde :
    ¬ ∀ (n m : ℕ) (P : FuncConstrainedProb n m) (Lf Lg Dx Bg Mg B_lam B_u Ll : ℝ)
        (hp : PPALAParams Ll Mg) (w0 : AlgoState n m) (wSeq : ℕ → AlgoState n m),
        IsProperClosedConvex P.r → HasKKTAssumption P → HasSmoothKKTAssumption P →
        HasLipschitzGradF P Lf → HasLipschitzGradG P Lg → HasBoundedDom P Dx →
        HasBoundedConstraintValAndJac P Bg Mg → HasBoundedSubgradG P Mg →
        HasBoundedMultipliers (fun k ↦ (wSeq k).lam) →
        (∀ k, ‖(wSeq k).lam‖ ≤ B_lam) → (∀ k, ‖(wSeq k).u‖ ≤ B_u) →
        Ll = Lf + Lg * B_lam + rhoParam hp.alpha hp.beta * (Lg * B_u + Lg * Bg + Mg ^ 2) →
        w0.x ∈ effDom P.r → w0.u ∈ nonnegOrthant m →
        w0.lam = optLambda P (rhoParam hp.alpha hp.beta) w0.x w0.u w0.mu →
        w0.z = optZ hp.alpha w0.lam w0.mu → wSeq = ppalaSeq P hp w0 →
        IsPPALATrajectory P hp wSeq → ∃ (p C : ℝ), ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → 2 ≤ T →
          (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
            ∑ j : Fin m, |ppalaNu (rhoParam hp.alpha hp.beta) hp.tau wSeq k j *
              P.g (wSeq (k + 1)).x j| ≤ C * (Real.log T + 1) ^ p / Real.sqrt T := by
  intro h; rcases slowPPALA_apply h with ⟨p, C, T₀, hC⟩
  exact nat_rate_contra (by norm_num) p (q := 1 / 2) (by norm_num) C T₀ slowPPALA_comp_avg_lb
    fun T hT0 hT2 ↦ by simpa only [Real.sqrt_eq_rpow] using hC T hT0 hT2

/-- Lower bound `‖bar_ν_T - bar_λ_T‖ ≥ (1/15) T^{-1/5}` for `slowPPALASeq`. -/
theorem slowPPALA_avg_nu_sub_lam_lower_bound {T : ℕ} (hT : 1 ≤ T) :
    (1 / 15 : ℝ) * (T : ℝ) ^ (-(1 / 5 : ℝ)) ≤
      ‖(1 / (T : ℝ)) • ∑ k ∈ Finset.range T,
          ppalaNu (rhoParam slowPPALAParams.alpha slowPPALAParams.beta)
            slowPPALAParams.tau slowPPALASeq k -
        (1 / (T : ℝ)) • ∑ k ∈ Finset.range T, (slowPPALASeq k).lam‖ := by
  have hdiff (k : ℕ) : ppalaNu (rhoParam slowPPALAParams.alpha slowPPALAParams.beta)
      slowPPALAParams.tau slowPPALASeq k - (slowPPALASeq k).lam = vec1 (slowPPALAX (k + 1)) := by
    rw [ppalaNu_def, slowPPALASeq_eq, slowPPALASeq_eq]; dsimp only
    rw [sub_zero, smul_zero, add_zero, vec1_sub, vec1_add, vec1_sub]; congr 1; ring
  rw [show (1 / (T : ℝ)) • ∑ k ∈ Finset.range T, ppalaNu (rhoParam slowPPALAParams.alpha
        slowPPALAParams.beta) slowPPALAParams.tau slowPPALASeq k -
      (1 / (T : ℝ)) • ∑ k ∈ Finset.range T, (slowPPALASeq k).lam =
      vec1 ((1 / (T : ℝ)) * ∑ k ∈ Finset.range T, slowPPALAX (k + 1)) by
      rw [← smul_sub, ← Finset.sum_sub_distrib]; simp_rw [hdiff, sum_vec1, vec1_smul],
    norm_vec1, abs_of_nonneg (mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg T))
      (Finset.sum_nonneg fun k _ ↦ slowPPALAX_nonneg (k + 1)))]
  exact avg_rpow_ge_of_lower (by norm_num) (by norm_num)
    slowPPALAX_lower_bound (fun _ ↦ le_rfl) hT

/-- Refutation of any polylogarithmic-over-`T^q` (`q > 1/5`) bound for `‖bar_ν_T - bar_λ_T‖`
in PPALA. -/
theorem refute_lem_rate_primal_stationarity_ppala_avg_diff_polylog :
    ∀ (p q : ℝ), 1 / 5 < q →
      ¬ ∀ (n m : ℕ) (P : FuncConstrainedProb n m) (Lf Lg Dx Bg Mg B_lam B_u Ll : ℝ)
          (hp : PPALAParams Ll Mg) (w0 : AlgoState n m) (wSeq : ℕ → AlgoState n m),
          IsProperClosedConvex P.r → HasKKTAssumption P → HasSmoothKKTAssumption P →
          HasLipschitzGradF P Lf → HasLipschitzGradG P Lg → HasBoundedDom P Dx →
          HasBoundedConstraintValAndJac P Bg Mg → HasBoundedSubgradG P Mg →
          HasBoundedMultipliers (fun k ↦ (wSeq k).lam) →
          (∀ k, ‖(wSeq k).lam‖ ≤ B_lam) → (∀ k, ‖(wSeq k).u‖ ≤ B_u) →
          Ll = Lf + Lg * B_lam + rhoParam hp.alpha hp.beta * (Lg * B_u + Lg * Bg + Mg ^ 2) →
          w0.x ∈ effDom P.r → w0.u ∈ nonnegOrthant m →
          w0.lam = optLambda P (rhoParam hp.alpha hp.beta) w0.x w0.u w0.mu →
          w0.z = optZ hp.alpha w0.lam w0.mu → wSeq = ppalaSeq P hp w0 →
          IsPPALATrajectory P hp wSeq → ∃ C : ℝ, ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → 2 ≤ T →
            ‖(1 / (T : ℝ)) • ∑ k ∈ Finset.range T,
                ppalaNu (rhoParam hp.alpha hp.beta) hp.tau wSeq k -
              (1 / (T : ℝ)) • ∑ k ∈ Finset.range T, (wSeq k).lam‖ ≤
              C * (Real.log T + 1) ^ p / (T : ℝ) ^ q := by
  intro p q hq h; rcases slowPPALA_apply h with ⟨C, T₀, hC⟩
  exact nat_rate_contra (by norm_num) p hq C T₀ slowPPALA_avg_nu_sub_lam_lower_bound hC

/-- Refutation of the claimed `O(1/√T)` bound on `‖bar_ν_T - bar_λ_T‖` for PPALA. -/
theorem refute_lem_rate_primal_stationarity_ppala_avg_diff :
    ¬ ∀ (n m : ℕ) (P : FuncConstrainedProb n m) (Lf Lg Dx Bg Mg B_lam B_u Ll : ℝ)
        (hp : PPALAParams Ll Mg) (w0 : AlgoState n m) (wSeq : ℕ → AlgoState n m),
        IsProperClosedConvex P.r → HasKKTAssumption P → HasSmoothKKTAssumption P →
        HasLipschitzGradF P Lf → HasLipschitzGradG P Lg → HasBoundedDom P Dx →
        HasBoundedConstraintValAndJac P Bg Mg → HasBoundedSubgradG P Mg →
        HasBoundedMultipliers (fun k ↦ (wSeq k).lam) →
        (∀ k, ‖(wSeq k).lam‖ ≤ B_lam) → (∀ k, ‖(wSeq k).u‖ ≤ B_u) →
        Ll = Lf + Lg * B_lam + rhoParam hp.alpha hp.beta * (Lg * B_u + Lg * Bg + Mg ^ 2) →
        w0.x ∈ effDom P.r → w0.u ∈ nonnegOrthant m →
        w0.lam = optLambda P (rhoParam hp.alpha hp.beta) w0.x w0.u w0.mu →
        w0.z = optZ hp.alpha w0.lam w0.mu → wSeq = ppalaSeq P hp w0 →
        IsPPALATrajectory P hp wSeq → ∃ C : ℝ, ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → 2 ≤ T →
          ‖(1 / (T : ℝ)) • ∑ k ∈ Finset.range T,
              ppalaNu (rhoParam hp.alpha hp.beta) hp.tau wSeq k -
            (1 / (T : ℝ)) • ∑ k ∈ Finset.range T, (wSeq k).lam‖ ≤ C / Real.sqrt T := by
  intro h; rcases slowPPALA_apply h with ⟨C, T₀, hC⟩
  exact nat_rate_contra (a := 1 / 5) (by norm_num) 0 (q := 1 / 2) (by norm_num) C T₀
    slowPPALA_avg_nu_sub_lam_lower_bound fun T hT0 hT2 ↦ by
      rw [Real.rpow_zero, mul_one, ← Real.sqrt_eq_rpow]; exact hC T hT0 hT2

private lemma seq_rate_obstruction {wSeq : ℕ → AlgoState 1 1} {x : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hx_nonneg : ∀ k, 0 ≤ x k) (hx_lb : ∀ k : ℕ, c * (max 1 k : ℝ) ^ (-(1 / 5 : ℝ)) ≤ x k)
    (hx_eq : ∀ k, (wSeq k).x = vec1 (x k)) {r : ℝ} (hr : r < 5) (p : ℝ) {C eps0 : ℝ}
    (hC : 0 < C) (heps0 : 0 < eps0) :
    ∃ eps ∈ Set.Ioo (0 : ℝ) eps0, ∀ K : ℕ, 1 ≤ K →
      (K : ℝ) ≤ C * (Real.log (1 / eps) + 1) ^ p / eps ^ r →
      (∀ k < K, ¬ IsEpsKKTSolution slowProb eps (wSeq k).x ∧
        ¬ IsEpsKKTSolution slowProb eps (wSeq (k + 1)).x) ∧
      eps < (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ‖posPartVec (slowProb.g (wSeq k).x)‖ ∧
      eps < (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ‖posPartVec (slowProb.g (wSeq (k + 1)).x)‖ ∧
      ∀ w : ℕ → ℝ, (∀ k < K, 0 ≤ w k) → (∑ k ∈ Finset.range K, w k = 1) →
        eps < ∑ k ∈ Finset.range K, w k * ‖posPartVec (slowProb.g (wSeq k).x)‖ ∧
        eps < ∑ k ∈ Finset.range K, w k * ‖posPartVec (slowProb.g (wSeq (k + 1)).x)‖ := by
  rcases exists_eps_complexity_beat hc hC p hr heps0 with ⟨eps, heps_mem, hbeat⟩
  refine ⟨eps, ⟨heps_mem.1, lt_of_lt_of_le heps_mem.2 (min_le_right _ _)⟩, fun K hK1 hK_le ↦ ?_⟩
  have hm_lt : ∀ m ≤ K, eps < x m := fun m hmK ↦ lt_of_lt_of_le (hbeat K hK1 hK_le)
    ((mul_le_mul_of_nonneg_left (rpow_max_ge (by norm_num) hmK hK1) hc.le).trans (hx_lb m))
  have hnorm (k : ℕ) : ‖posPartVec (slowProb.g (wSeq k).x)‖ = x k := by
    rw [hx_eq k, slowProb_g_eq, norm_posPartVec_vec1, max_eq_right (hx_nonneg k)]
  have hw_of (s : ℕ → ℕ) (hs : ∀ k < K, s k ≤ K) (w : ℕ → ℝ) (hw0 : ∀ k < K, 0 ≤ w k)
      (hw1 : ∑ k ∈ Finset.range K, w k = 1) :
      eps < ∑ k ∈ Finset.range K, w k * ‖posPartVec (slowProb.g (wSeq (s k)).x)‖ := by
    obtain ⟨k0, hk0, hwk0⟩ : ∃ k0 ∈ Finset.range K, 0 < w k0 := by
      by_contra hnone; push Not at hnone
      linarith [Finset.sum_eq_zero fun k hk ↦
        le_antisymm (hnone k hk) (hw0 k (Finset.mem_range.mp hk))]
    rw [show eps = ∑ k ∈ Finset.range K, w k * eps by rw [← Finset.sum_mul, hw1, one_mul]]
    refine Finset.sum_lt_sum (fun k hk ↦ ?_) ⟨k0, hk0, ?_⟩
    · rw [hnorm (s k)]; exact mul_le_mul_of_nonneg_left
        (hm_lt (s k) (hs k (Finset.mem_range.mp hk))).le (hw0 k (Finset.mem_range.mp hk))
    · rw [hnorm (s k0)]
      exact mul_lt_mul_of_pos_left (hm_lt (s k0) (hs k0 (Finset.mem_range.mp hk0))) hwk0
  have hw0 := hw_of id fun _ hk ↦ hk.le; have hw1 := hw_of (· + 1) fun _ hk ↦ hk
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hK_sum : ∑ _ ∈ Finset.range K, (1 / (K : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div_cancel hK_pos.ne']
  refine ⟨fun k hk ↦ ⟨hx_eq k ▸ not_isEpsKKTSolution_slowProb_of_lt (hx_nonneg k) (hm_lt k hk.le),
      hx_eq (k + 1) ▸
        not_isEpsKKTSolution_slowProb_of_lt (hx_nonneg (k + 1)) (hm_lt (k + 1) hk)⟩,
    by simpa [Finset.mul_sum] using hw0 _ (fun _ _ ↦ one_div_nonneg.mpr hK_pos.le) hK_sum,
    by simpa [Finset.mul_sum] using hw1 _ (fun _ _ ↦ one_div_nonneg.mpr hK_pos.le) hK_sum,
    fun w hwa hwb ↦ ⟨hw0 w hwa hwb, hw1 w hwa hwb⟩⟩

/-- Quantitative `Ω(ε^{-5})` iteration-complexity obstruction for `slowPLADASeq`. -/
theorem slowPLADASeq_rate_obstruction {r : ℝ} (hr : r < 5) (p : ℝ) {C eps0 : ℝ}
    (hC : 0 < C) (heps0 : 0 < eps0) :
    ∃ eps ∈ Set.Ioo (0 : ℝ) eps0, ∀ K : ℕ, 1 ≤ K →
      (K : ℝ) ≤ C * (Real.log (1 / eps) + 1) ^ p / eps ^ r →
      (∀ k < K, ¬ IsEpsKKTSolution slowProb eps (slowPLADASeq k).x ∧
        ¬ IsEpsKKTSolution slowProb eps (slowPLADASeq (k + 1)).x) ∧
      eps < (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ‖posPartVec (slowProb.g (slowPLADASeq k).x)‖ ∧
      eps < (1 / (K : ℝ)) *
        ∑ k ∈ Finset.range K, ‖posPartVec (slowProb.g (slowPLADASeq (k + 1)).x)‖ ∧
      ∀ w : ℕ → ℝ, (∀ k < K, 0 ≤ w k) → (∑ k ∈ Finset.range K, w k = 1) →
        eps < ∑ k ∈ Finset.range K, w k * ‖posPartVec (slowProb.g (slowPLADASeq k).x)‖ ∧
        eps < ∑ k ∈ Finset.range K, w k * ‖posPartVec (slowProb.g (slowPLADASeq (k + 1)).x)‖ :=
  seq_rate_obstruction (by norm_num) slowPLADAX_nonneg
    slowPLADAX_lower_bound (fun k ↦ by rw [slowPLADASeq_eq]) hr p hC heps0

/-- Quantitative `Ω(ε^{-5})` iteration-complexity obstruction for `slowPPALASeq`. -/
theorem slowPPALASeq_rate_obstruction {r : ℝ} (hr : r < 5) (p : ℝ) {C eps0 : ℝ}
    (hC : 0 < C) (heps0 : 0 < eps0) :
    ∃ eps ∈ Set.Ioo (0 : ℝ) eps0, ∀ K : ℕ, 1 ≤ K →
      (K : ℝ) ≤ C * (Real.log (1 / eps) + 1) ^ p / eps ^ r →
      (∀ k < K, ¬ IsEpsKKTSolution slowProb eps (slowPPALASeq k).x ∧
        ¬ IsEpsKKTSolution slowProb eps (slowPPALASeq (k + 1)).x) ∧
      eps < (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ‖posPartVec (slowProb.g (slowPPALASeq k).x)‖ ∧
      eps < (1 / (K : ℝ)) *
        ∑ k ∈ Finset.range K, ‖posPartVec (slowProb.g (slowPPALASeq (k + 1)).x)‖ ∧
      ∀ w : ℕ → ℝ, (∀ k < K, 0 ≤ w k) → (∑ k ∈ Finset.range K, w k = 1) →
        eps < ∑ k ∈ Finset.range K, w k * ‖posPartVec (slowProb.g (slowPPALASeq k).x)‖ ∧
        eps < ∑ k ∈ Finset.range K, w k * ‖posPartVec (slowProb.g (slowPPALASeq (k + 1)).x)‖ :=
  seq_rate_obstruction (by norm_num) slowPPALAX_nonneg
    slowPPALAX_lower_bound (fun k ↦ by rw [slowPPALASeq_eq]) hr p hC heps0

/-- Refutation of the claimed `Õ(1/ε²)` iteration complexity to reach an `ε`-KKT point
(pointwise or on expectation) for PLADA. -/
theorem refute_thm_rate_plada :
    ¬ ∀ (n m : ℕ) (P : FuncConstrainedProb n m) (Lf Lg Dx Bg Mg : ℝ)
        (hp : PLADAParams Lf Mg) (wSeq : ℕ → AlgoState n m),
        IsProperClosedConvex P.r → HasKKTAssumption P → HasSmoothKKTAssumption P →
        HasLipschitzGradF P Lf → HasLipschitzGradG P Lg → HasBoundedDom P Dx →
        HasBoundedConstraintValAndJac P Bg Mg → HasBoundedSubgradG P Mg →
        HasBoundedMultipliers (fun k ↦ (wSeq k).lam) →
        (wSeq 0).x ∈ effDom P.r → (wSeq 0).u ∈ nonnegOrthant m →
        (wSeq 0).lam = optLambda P (rhoParam hp.alpha hp.beta) (wSeq 0).x (wSeq 0).u (wSeq 0).mu →
        (wSeq 0).z = optZ hp.alpha (wSeq 0).lam (wSeq 0).mu → IsPLADATrajectory P hp wSeq →
        IsPLADATrajectoryLit P hp wSeq → ∃ (p C eps0 : ℝ), 0 < C ∧ 0 < eps0 ∧
          ∀ eps ∈ Set.Ioo (0 : ℝ) eps0, ∃ K : ℕ, 1 ≤ K ∧
            (K : ℝ) ≤ C * (Real.log (1 / eps) + 1) ^ p / eps ^ (2 : ℝ) ∧
            ((∃ k < K, IsEpsKKTSolution P eps (wSeq k).x ∨
                IsEpsKKTSolution P eps (wSeq (k + 1)).x) ∨
              ∃ w : ℕ → ℝ, (∀ k < K, 0 ≤ w k) ∧ (∑ k ∈ Finset.range K, w k = 1) ∧
                (∑ k ∈ Finset.range K, w k * ‖posPartVec (P.g (wSeq k).x)‖ ≤ eps ∨
                  ∑ k ∈ Finset.range K, w k * ‖posPartVec (P.g (wSeq (k + 1)).x)‖ ≤ eps)) := by
  intro h; rcases slowPLADA_apply h with ⟨p, C, eps0, hC, heps0, hbound⟩
  rcases slowPLADASeq_rate_obstruction (r := 2) (by norm_num) p hC heps0 with ⟨eps, heps, hobs⟩
  rcases hbound eps heps with ⟨K, hK1, hK_le, hres⟩; rcases hobs K hK1 hK_le with ⟨hkkt, _, _, hw⟩
  rcases hres with ⟨k, hk, hpt⟩ | ⟨w, hw0, hw1, hle⟩
  · exact hpt.elim (hkkt k hk).1 (hkkt k hk).2
  · rcases hle with h0 | h1 <;> linarith [(hw w hw0 hw1).1, (hw w hw0 hw1).2]

/-- Refutation of the claimed `Õ(1/ε²)` iteration complexity to reach an `ε`-KKT point
(pointwise or on expectation) for PPALA. -/
theorem refute_thm_rate_ppala :
    ¬ ∀ (n m : ℕ) (P : FuncConstrainedProb n m) (Lf Lg Dx Bg Mg B_lam B_u Ll : ℝ)
        (hp : PPALAParams Ll Mg) (w0 : AlgoState n m) (wSeq : ℕ → AlgoState n m),
        IsProperClosedConvex P.r → HasKKTAssumption P → HasSmoothKKTAssumption P →
        HasLipschitzGradF P Lf → HasLipschitzGradG P Lg → HasBoundedDom P Dx →
        HasBoundedConstraintValAndJac P Bg Mg → HasBoundedSubgradG P Mg →
        HasBoundedMultipliers (fun k ↦ (wSeq k).lam) →
        (∀ k, ‖(wSeq k).lam‖ ≤ B_lam) → (∀ k, ‖(wSeq k).u‖ ≤ B_u) →
        Ll = Lf + Lg * B_lam + rhoParam hp.alpha hp.beta * (Lg * B_u + Lg * Bg + Mg ^ 2) →
        w0.x ∈ effDom P.r → w0.u ∈ nonnegOrthant m →
        w0.lam = optLambda P (rhoParam hp.alpha hp.beta) w0.x w0.u w0.mu →
        w0.z = optZ hp.alpha w0.lam w0.mu → wSeq = ppalaSeq P hp w0 →
        IsPPALATrajectory P hp wSeq → ∃ (p C eps0 : ℝ), 0 < C ∧ 0 < eps0 ∧
          ∀ eps ∈ Set.Ioo (0 : ℝ) eps0, ∃ K : ℕ, 1 ≤ K ∧
            (K : ℝ) ≤ C * (Real.log (1 / eps) + 1) ^ p / eps ^ (2 : ℝ) ∧
            ((∃ k < K, IsEpsKKTSolution P eps (wSeq k).x ∨
                IsEpsKKTSolution P eps (wSeq (k + 1)).x) ∨
              ∃ w : ℕ → ℝ, (∀ k < K, 0 ≤ w k) ∧ (∑ k ∈ Finset.range K, w k = 1) ∧
                (∑ k ∈ Finset.range K, w k * ‖posPartVec (P.g (wSeq k).x)‖ ≤ eps ∨
                  ∑ k ∈ Finset.range K, w k * ‖posPartVec (P.g (wSeq (k + 1)).x)‖ ≤ eps)) := by
  intro h; rcases slowPPALA_apply h with ⟨p, C, eps0, hC, heps0, hbound⟩
  rcases slowPPALASeq_rate_obstruction (r := 2) (by norm_num) p hC heps0 with ⟨eps, heps, hobs⟩
  rcases hbound eps heps with ⟨K, hK1, hK_le, hres⟩; rcases hobs K hK1 hK_le with ⟨hkkt, _, _, hw⟩
  rcases hres with ⟨k, hk, hpt⟩ | ⟨w, hw0, hw1, hle⟩
  · exact hpt.elim (hkkt k hk).1 (hkkt k hk).2
  · rcases hle with h0 | h1 <;> linarith [(hw w hw0 hw1).1, (hw w hw0 hw1).2]

end Refutations

end Papers.arxiv_2406_17107
