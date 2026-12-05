module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony M. Bloch, Peter E. Crouch, Tudor S.
   Ratiu, "Symmetric Discrete Optimal Control and Deep Learning", arXiv:2404.06556,
   https://arxiv.org/abs/2404.06556v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteMaximumPrinciple
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2404_06556.Defs
public import Papers.arxiv_2404_06556.DiscreteOptimalControl

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Multi-Trajectory Machine Learning Discrete Optimal Control (Section 2)

Formalization of the multi-trajectory machine learning discrete optimal control formulation
(Definition `prob8.1m` and Proposition `gendiscpropm`, lines 275–395) of Anthony M. Bloch, Peter E.
Crouch, and Tudor S. Ratiu, *Symmetric Discrete Optimal Control and Deep Learning*
(`arXiv:2404.06556`, `OptDeep_2024m2.tex`).

## Main declarations

- `discrete_ml_optimal_control_extremal`: normal discrete Pontryagin maximum principle for
  `DiscreteMLControlProblem` with repaired terminal costate sign `p_N^a = -∇φ(x_N^a)` (eq. `m8`).
- `discrete_ml_optimal_control_witness`: non-degenerate positive joint-hypothesis witness for
  `discrete_ml_optimal_control_extremal` (`M = 2, N = 2, n = 1, m = 2, l = 1`) with nontrivial
  terminal costates.
- `gendiscpropm_counterexample_terminal_sign`: explicit `N = 1, M = 1` global minimizer refuting
  the positive terminal costate sign `+∂φ(x_N^a)/∂x_N^a` printed at L340.
- `gendiscpropm_counterexample_constant_sigma`: explicit `N = 2, M = 1` global minimizer refuting
  constant multiplier `σ ∈ ℝˡ` (`L324–L334, L360`).

## Source notes

Statement discrepancies in Definition `prob8.1m` (L295, free vs. fixed terminal states) and
Proposition `gendiscpropm` (L340, terminal costate sign `m8`; L324–L334, time-varying `σ`) are
documented under `## Formalization Notes` in `Papers/arxiv_2404_06556/README.md` and witnessed by
`gendiscpropm_counterexample_terminal_sign` and `gendiscpropm_counterexample_constant_sigma`.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators InnerProductSpace Topology Gradient ContDiff

namespace Papers.arxiv_2404_06556

section MultiTrajectoryHelpers

private lemma hasFDerivAt_sum_update {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ι → E → ℝ} {v : ι → E} (a : ι)
    {F' : StrongDual ℝ E} (hF : HasFDerivAt (F a) F' (v a)) :
    HasFDerivAt (fun y : E ↦ ∑ b : ι, F b (Function.update v a y b)) F' (v a) := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ) (A := fun b y ↦ F b (Function.update v a y b))
    (A' := fun b ↦ if b = a then F' else 0) fun b _ ↦ by
      by_cases hba : b = a
      · subst hba; simpa [Function.update_self] using hF
      · simp only [Function.update_of_ne hba, hba, ↓reduceIte]; exact hasFDerivAt_const _ _
  simpa [Finset.sum_ite_eq'] using h

private lemma ml_trajectory_eq_stateRollout {n m l M : ℕ} (P : DiscreteMLControlProblem n m l M)
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (t : ℕ) (a : Fin M) : P.trajectory u t a =
      PaperLib.Dynamics.stateRollout (fun _ y v ↦ P.dynamics y v (P.x₀ a)) (P.x₀ a) u t := by
  induction t with | zero => simp | succ t ih => simp [ih]

end MultiTrajectoryHelpers

/-! ### 1. Multi-Trajectory ML Discrete Maximum Principle (Proposition `gendiscpropm`) -/

section MultiTrajectoryML

/-- **Multi-trajectory ML Discrete Maximum Principle** (Proposition `gendiscpropm`, L307–L392,
with repaired terminal transversality sign `p P.horizon a = -∇φ(x P.horizon a)` in `\label{m8}`):
for any local minimizer `u` of `discreteMLCost P` subject to `∀ k, P.constraint (u k) = 0` where
`P.constraint` is a `C¹` submersion at each `u k`, there exist costates `p` and multipliers `σ`
satisfying the state, adjoint, control stationarity, and terminal transversality equations. -/
theorem discrete_ml_optimal_control_extremal {n m l M : ℕ}
    (P : DiscreteMLControlProblem n m l M)
    (u : Fin P.horizon → EuclideanSpace ℝ (Fin m))
    (hfeas : ∀ k : Fin P.horizon, P.constraint (u k) = 0)
    (hmin : IsLocalMinOn (discreteMLCost P) {w | ∀ k : Fin P.horizon, P.constraint (w k) = 0} u)
    (hf : ∀ (k : Fin P.horizon) (a : Fin M),
      DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        P.dynamics q.1 q.2 (P.x₀ a)) (P.trajectory (Dynamics.extendFinControl u) k.1 a, u k))
    (hg : ∀ (k : Fin P.horizon) (a : Fin M),
      DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        P.cost q.1 q.2) (P.trajectory (Dynamics.extendFinControl u) k.1 a, u k))
    (hφ : ∀ a : Fin M,
      DifferentiableAt ℝ P.terminalCost (P.trajectory (Dynamics.extendFinControl u) P.horizon a))
    (hh : ∀ k : Fin P.horizon, ContDiffAt ℝ 1 P.constraint (u k))
    (hsub : ∀ k : Fin P.horizon, Function.Surjective (fderiv ℝ P.constraint (u k))) :
    let x := P.trajectory (Dynamics.extendFinControl u)
    ∃ (p : ℕ → Fin M → EuclideanSpace ℝ (Fin n)) (σ : Fin P.horizon → EuclideanSpace ℝ (Fin l)),
      (∀ (k : Fin P.horizon) (a : Fin M),
        x (k.1 + 1) a = P.dynamics (x k.1 a) (u k) (P.x₀ a) ∧
        x (k.1 + 1) a =
          ∇ (fun q ↦ multiDiscreteHam P (Function.update (p (k.1 + 1)) a q) (x k.1) (u k))
            (p (k.1 + 1) a) ∧
        p k.1 a =
          ∇ (fun y ↦ ⟪p (k.1 + 1) a, P.dynamics y (u k) (P.x₀ a)⟫_ℝ - P.cost y (u k)) (x k.1 a) ∧
        p k.1 a =
          ∇ (fun y ↦ multiDiscreteHam P (p (k.1 + 1)) (Function.update (x k.1) a y) (u k))
            (x k.1 a)) ∧
      (∀ k : Fin P.horizon,
        ∇ (fun v ↦ multiAugmentedDiscreteHam P (p (k.1 + 1)) (x k.1) v (σ k)) (u k) = 0 ∧
        P.constraint (u k) = 0) ∧
      (∀ a : Fin M, p P.horizon a = -∇ P.terminalCost (x P.horizon a)) := by
  classical intro x; set uExt := Dynamics.extendFinControl u
  let gx := fun a t ↦ fderiv ℝ (fun y ↦ P.cost y (uExt t)) (x t a)
  let gu := fun a t ↦ fderiv ℝ (fun v ↦ P.cost (x t a) v) (uExt t)
  let fx := fun a t ↦ fderiv ℝ (fun y ↦ P.dynamics y (uExt t) (P.x₀ a)) (x t a)
  let fu := fun a t ↦ fderiv ℝ (fun v ↦ P.dynamics (x t a) v (P.x₀ a)) (uExt t)
  let φ' := fun a ↦ fderiv ℝ P.terminalCost (x P.horizon a)
  let q := fun a ↦ Dynamics.discreteAdjoint (gx a) (fx a) (φ' a) P.horizon
  have hcost_eq : discreteMLCost P = fun w ↦
      ∑ a : Fin M, Dynamics.discreteBolzaCost (fun _ y v ↦ P.cost y v) P.terminalCost
        (fun _ y v ↦ P.dynamics y v (P.x₀ a)) (P.x₀ a) (Dynamics.extendFinControl w) P.horizon := by
    funext w; rw [discreteMLCost_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ by
      rw [Dynamics.discreteBolzaCost_apply, ← Fin.sum_univ_eq_sum_range,
        ← ml_trajectory_eq_stateRollout]
      refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ by
        rw [← Dynamics.extendFinControl_def w, Dynamics.extendFinControl_apply_of_lt w k.2,
          ml_trajectory_eq_stateRollout]) (by rw [← Dynamics.extendFinControl_def w])
  have hJ_fd : HasFDerivAt (discreteMLCost P)
      (∑ a : Fin M, ∑ k : Fin P.horizon,
        (gu a k.1 + (q a (k.1 + 1)).comp (fu a k.1)).comp (ctrlProj P.horizon m k)) u := by
    rw [hcost_eq]
    refine HasFDerivAt.fun_sum fun a _ ↦ Dynamics.hasFDerivAt_discreteBolzaCost_fin
      (L := fun _ y v ↦ P.cost y v) (φ := P.terminalCost)
      (f := fun _ y v ↦ P.dynamics y v (P.x₀ a)) (x₀ := P.x₀ a) (T := P.horizon) (u := u)
      (Lx := gx a) (Lu := gu a) (fx := fx a) (fu := fu a) (pT := φ' a)
      (fun k ↦ by simpa only [x, ← ml_trajectory_eq_stateRollout, uExt,
        Dynamics.extendFinControl_apply_of_lt u k.2, gx, gu] using
        hasFDerivAt_coprod_partials (hg k a))
      (fun k ↦ by simpa only [x, ← ml_trajectory_eq_stateRollout, uExt,
        Dynamics.extendFinControl_apply_of_lt u k.2, fx, fu] using
        hasFDerivAt_coprod_partials (f := fun y v ↦ P.dynamics y v (P.x₀ a)) (hf k a))
      (by simpa only [x, ← ml_trajectory_eq_stateRollout, φ'] using (hφ a).hasFDerivAt)
  let NLP : Optimization.NonlinearProgram
      (Fin P.horizon → EuclideanSpace ℝ (Fin m)) (Fin P.horizon × Fin l) Empty :=
    { obj := discreteMLCost P, eqCon := fun idx w ↦ P.constraint (w idx.1) idx.2,
      ineqCon := Empty.elim }
  have hfeas_set : NLP.feasibleSet = {w | ∀ k : Fin P.horizon, P.constraint (w k) = 0} := by
    ext w; change NLP.IsFeasible w ↔ ∀ k : Fin P.horizon, P.constraint (w k) = 0
    rw [NLP.isFeasible_iff]
    exact ⟨fun ⟨heq, _⟩ k ↦ PiLp.ext fun j ↦ heq (k, j),
      fun h ↦ ⟨fun ⟨k, j⟩ ↦ by simp [NLP, h k], fun e ↦ e.elim⟩⟩
  have hEq_s : ∀ idx : Fin P.horizon × Fin l,
      HasStrictFDerivAt (NLP.eqCon idx)
        (((EuclideanSpace.proj (𝕜 := ℝ) idx.2).comp (fderiv ℝ P.constraint (u idx.1))).comp
          (ctrlProj P.horizon m idx.1)) u := fun ⟨k, j⟩ ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasStrictFDerivAt.comp u
      (((hh k).hasStrictFDerivAt_fderiv one_ne_zero).comp u
        (ctrlProj P.horizon m k).hasStrictFDerivAt)
  have hEq_fd : ∀ idx, fderiv ℝ (NLP.eqCon idx) u = _ := fun idx ↦ (hEq_s idx).hasFDerivAt.fderiv
  have hLICQ : NLP.HasLICQ u := by
    rw [NLP.hasLICQ_iff_forall_sum_eq_zero u]; intro μ _ _ hsum
    refine ⟨funext fun ⟨k, j⟩ ↦ ?_, funext fun e ↦ e.elim⟩
    obtain ⟨v, hv⟩ := hsub k (WithLp.toLp 2 (fun r ↦ μ (k, r)))
    have heval := congr_arg (fun φ : StrongDual ℝ _ ↦ φ (Pi.single k v)) hsum
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fintype.sum_prod_type,
      FunLike.coe_sum, Finset.sum_apply, smul_apply, zero_apply, smul_eq_mul, hEq_fd,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at heval
    rw [Finset.sum_eq_single k
      (fun k' _ hk' ↦ Finset.sum_eq_zero fun r _ ↦ by simp [Pi.single_eq_of_ne hk'])
      (fun h ↦ absurd (Finset.mem_univ k) h)] at heval
    simp only [Pi.single_eq_same, hv, PiLp.proj_apply, ← sq] at heval
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      heval j (Finset.mem_univ j))
  obtain ⟨μ, _, hkkt⟩ := NLP.exists_isKKTPoint_of_isLocalMinOn_hasLICQ
    (by rw [← NLP.mem_feasibleSet_iff, hfeas_set]; exact hfeas) (by rwa [hfeas_set])
    hJ_fd.differentiableAt (fun idx ↦ by rw [hEq_fd idx]; exact hEq_s idx) (fun e ↦ e.elim) hLICQ
  let σ : Fin P.horizon → EuclideanSpace ℝ (Fin l) := fun k ↦ WithLp.toLp 2 (fun j ↦ μ (k, j))
  let p : ℕ → Fin M → EuclideanSpace ℝ (Fin n) :=
    fun t a ↦ -(InnerProductSpace.toDual ℝ _).symm (q a t)
  have hq_eq : ∀ t a, q a t = -(InnerProductSpace.toDual ℝ _ (p t a)) := fun t a ↦ by simp [p]
  have hstat := hkkt.stationarity
  simp only [NLP, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, hJ_fd.fderiv] at hstat
  refine ⟨p, σ, fun k a ↦ ?_, fun k ↦ ?_, fun a ↦ by simp [p, q, φ', gradient]⟩
  · have hx_succ : x (k.1 + 1) a = P.dynamics (x k.1 a) (u k) (P.x₀ a) := by
      simp only [x, P.trajectory_succ, Dynamics.extendFinControl_apply_of_lt u k.2]
    have hrec := Dynamics.discreteAdjoint_lt (gx a) (fx a) (φ' a) k.2
    change q a k.1 = gx a k.1 + (q a (k.1 + 1)).comp (fx a k.1) at hrec
    rw [hq_eq k.1 a, hq_eq (k.1 + 1) a] at hrec
    have hH_x : HasFDerivAt
        (fun y ↦ ⟪p (k.1 + 1) a, P.dynamics y (u k) (P.x₀ a)⟫_ℝ - P.cost y (u k))
        (InnerProductSpace.toDual ℝ _ (p k.1 a)) (x k.1 a) := by
      have h1 := hasFDerivAt_compFun
        (hasFDerivAt_fst_partial (f := fun y v ↦ P.dynamics y v (P.x₀ a)) (hf k a))
        (hasFDerivAt_inner_left (p (k.1 + 1) a) _)
      exact hasFDerivAt_congr_fderiv (h1.fun_sub (hasFDerivAt_fst_partial (hg k a))) <| by
        ext y; have hy := congr_arg (fun φ : StrongDual ℝ _ ↦ φ y) hrec
        simp only [neg_apply, add_apply, sub_apply, ContinuousLinearMap.comp_apply, gx, fx, uExt,
          Dynamics.extendFinControl_apply_of_lt u k.2] at hy ⊢; linarith
    have hgrad_p : HasFDerivAt
        (fun r ↦ multiDiscreteHam P (Function.update (p (k.1 + 1)) a r) (x k.1) (u k))
        (InnerProductSpace.toDual ℝ _ (P.dynamics (x k.1 a) (u k) (P.x₀ a))) (p (k.1 + 1) a) := by
      have heq : (fun r ↦ multiDiscreteHam P (Function.update (p (k.1 + 1)) a r) (x k.1) (u k)) =
          fun r ↦ ∑ b : Fin M, (⟪Function.update (p (k.1 + 1)) a r b,
            P.dynamics (x k.1 b) (u k) (P.x₀ b)⟫_ℝ - P.cost (x k.1 b) (u k)) :=
        funext fun r ↦ multiDiscreteHam_apply P _ _ _; rw [heq]
      exact hasFDerivAt_sum_update
        (F := fun b r ↦ ⟪r, P.dynamics (x k.1 b) (u k) (P.x₀ b)⟫_ℝ - P.cost (x k.1 b) (u k))
        (v := p (k.1 + 1)) a ((hasFDerivAt_inner_right _ _).sub_const _)
    have hmulti_x : HasFDerivAt
        (fun y ↦ multiDiscreteHam P (p (k.1 + 1)) (Function.update (x k.1) a y) (u k))
        (InnerProductSpace.toDual ℝ _ (p k.1 a)) (x k.1 a) := by
      have heq : (fun y ↦ multiDiscreteHam P (p (k.1 + 1)) (Function.update (x k.1) a y) (u k)) =
          fun y ↦ ∑ b : Fin M, (⟪p (k.1 + 1) b,
            P.dynamics (Function.update (x k.1) a y b) (u k) (P.x₀ b)⟫_ℝ -
            P.cost (Function.update (x k.1) a y b) (u k)) :=
        funext fun y ↦ multiDiscreteHam_apply P _ _ _; rw [heq]
      exact hasFDerivAt_sum_update
        (F := fun b y ↦ ⟪p (k.1 + 1) b, P.dynamics y (u k) (P.x₀ b)⟫_ℝ - P.cost y (u k))
        (v := x k.1) a hH_x
    exact ⟨hx_succ, by rw [gradient_eq_of_hasFDerivAt_toDual hgrad_p, hx_succ],
      (gradient_eq_of_hasFDerivAt_toDual hH_x).symm,
      (gradient_eq_of_hasFDerivAt_toDual hmulti_x).symm⟩
  · refine ⟨?_, hfeas k⟩
    have hzero : HasFDerivAt
        (fun v ↦ multiAugmentedDiscreteHam P (p (k.1 + 1)) (x k.1) v (σ k))
        (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin m))) (u k) := by
      have heq : (fun v ↦ multiAugmentedDiscreteHam P (p (k.1 + 1)) (x k.1) v (σ k)) =
          fun v ↦ (∑ a : Fin M, (⟪p (k.1 + 1) a, P.dynamics (x k.1 a) v (P.x₀ a)⟫_ℝ -
            P.cost (x k.1 a) v)) + ⟪σ k, P.constraint v⟫_ℝ :=
        funext fun v ↦ multiAugmentedDiscreteHam_apply P _ _ _ _; rw [heq]
      have hsum_d : HasFDerivAt
          (fun v ↦ ∑ a : Fin M, (⟪p (k.1 + 1) a, P.dynamics (x k.1 a) v (P.x₀ a)⟫_ℝ -
            P.cost (x k.1 a) v))
          (∑ a : Fin M, ((InnerProductSpace.toDual ℝ _ (p (k.1 + 1) a)).comp
            (fderiv ℝ (fun v ↦ P.dynamics (x k.1 a) v (P.x₀ a)) (u k)) -
            fderiv ℝ (fun v ↦ P.cost (x k.1 a) v) (u k))) (u k) :=
        HasFDerivAt.fun_sum fun a _ ↦
          (hasFDerivAt_compFun
            (hasFDerivAt_snd_partial (f := fun y v ↦ P.dynamics y v (P.x₀ a)) (hf k a))
            (hasFDerivAt_inner_left (p (k.1 + 1) a) _)).fun_sub (hasFDerivAt_snd_partial (hg k a))
      have hcon_d := hasFDerivAt_compFun ((hh k).differentiableAt one_ne_zero).hasFDerivAt
        (hasFDerivAt_inner_left (σ k) _)
      exact hasFDerivAt_congr_fderiv (hsum_d.fun_add hcon_d) <| by
        ext v; have hstat_δ := congr_arg (fun φ : StrongDual ℝ _ ↦ φ (Pi.single k v)) hstat
        simp only [sub_apply, zero_apply, Fintype.sum_prod_type, FunLike.coe_sum, Finset.sum_apply,
          smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          smul_eq_mul] at hstat_δ
        have h1 : ∑ a : Fin M, ∑ j : Fin P.horizon,
            (gu a j.1 + (q a (j.1 + 1)).comp (fu a j.1)) ((Pi.single k v : Fin P.horizon → _) j) =
            -(∑ a : Fin M, (⟪p (k.1 + 1) a, fu a k.1 v⟫_ℝ - gu a k.1 v)) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Pi.single_eq_of_ne hjk])
            (fun h ↦ absurd (Finset.mem_univ k) h), Pi.single_eq_same, hq_eq (k.1 + 1) a]
          simp only [add_apply, neg_apply, ContinuousLinearMap.comp_apply,
            InnerProductSpace.toDual_apply_apply]; ring
        have h2 : ∑ j : Fin P.horizon, ∑ r : Fin l,
            μ (j, r) * fderiv ℝ (NLP.eqCon (j, r)) u (Pi.single k v) =
            ⟪σ k, fderiv ℝ P.constraint (u k) v⟫_ℝ := by
          rw [Finset.sum_eq_single k
            (fun j _ hjk ↦ Finset.sum_eq_zero fun r _ ↦ by simp [hEq_fd, Pi.single_eq_of_ne hjk])
            (fun h ↦ absurd (Finset.mem_univ k) h)]
          simp only [hEq_fd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
            PiLp.proj_apply, Pi.single_eq_same, sum_mul_proj_eq_inner, σ]
        rw [h1, h2] at hstat_δ; simp only [zero_apply, add_apply, FunLike.coe_sum, Finset.sum_apply,
          sub_apply, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, fu, gu,
          uExt, Dynamics.extendFinControl_apply_of_lt u k.2] at hstat_δ ⊢; linarith
    rw [gradient, hzero.fderiv, map_zero]

end MultiTrajectoryML

/-! ### 2. Non-Vacuity Witness and Statement Discrepancy Counterexamples -/

section MultiTrajectoryWitnessAndCounterexamples

/-- **Positive intended-domain non-vacuity witness** for `discrete_ml_optimal_control_extremal`:
a 2-step, 2-trajectory problem (`M = 2, N = 2, n = 1, m = 2, l = 1`) with distinct initial states
`X₀⁰ = 0, X₀¹ = 1`, linear dynamics `f(x, u, x₀) = x + u₁`, nonnegative quadratic running cost
`g(x, u) = u₀² + u₁²`, nonnegative terminal cost `φ(y) = (y₀ - 1)²`, linear submersion constraint
`h(u) = u₀`, unique feasible global minimizer `u₀ = u₁ = (0, 1/6)` (`J(u) = 2/3`), strictly
worse feasible competitor `uAlt`, and nontrivial terminal costates `p_N⁰ = 4/3 ≠ 0`. -/
theorem discrete_ml_optimal_control_witness :
    ∃ (P : DiscreteMLControlProblem 1 2 1 2) (u : Fin P.horizon → EuclideanSpace ℝ (Fin 2)),
      P.horizon = 2 ∧ (∀ x v, 0 ≤ P.cost x v) ∧ (∀ y, 0 ≤ P.terminalCost y) ∧
      (∀ a, ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦
        P.dynamics q.1 q.2 (P.x₀ a))) ∧
      ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦ P.cost q.1 q.2) ∧
      ContDiff ℝ ⊤ P.terminalCost ∧ ContDiff ℝ ⊤ P.constraint ∧
      (∀ k : Fin P.horizon, Function.Surjective (fderiv ℝ P.constraint (u k))) ∧
      (∀ k : Fin P.horizon, P.constraint (u k) = 0) ∧
      IsMinOn (discreteMLCost P) {w | ∀ k : Fin P.horizon, P.constraint (w k) = 0} u ∧
      (∃ uAlt, (∀ k : Fin P.horizon, P.constraint (uAlt k) = 0) ∧
        discreteMLCost P u < discreteMLCost P uAlt) ∧
      ∃ (p : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1)) (σ : Fin P.horizon → EuclideanSpace ℝ (Fin 1)),
        let x := P.trajectory (Dynamics.extendFinControl u)
        p P.horizon 0 ≠ 0 ∧
        (∀ (k : Fin P.horizon) (a : Fin 2),
          x (k.1 + 1) a = P.dynamics (x k.1 a) (u k) (P.x₀ a) ∧
          x (k.1 + 1) a =
            ∇ (fun q ↦ multiDiscreteHam P (Function.update (p (k.1 + 1)) a q) (x k.1) (u k))
              (p (k.1 + 1) a) ∧
          p k.1 a =
            ∇ (fun y ↦ ⟪p (k.1 + 1) a, P.dynamics y (u k) (P.x₀ a)⟫_ℝ - P.cost y (u k))
              (x k.1 a) ∧
          p k.1 a =
            ∇ (fun y ↦ multiDiscreteHam P (p (k.1 + 1)) (Function.update (x k.1) a y) (u k))
              (x k.1 a)) ∧
        (∀ k : Fin P.horizon,
          ∇ (fun v ↦ multiAugmentedDiscreteHam P (p (k.1 + 1)) (x k.1) v (σ k)) (u k) = 0 ∧
          P.constraint (u k) = 0) ∧
        (∀ a : Fin 2, p P.horizon a = -∇ P.terminalCost (x P.horizon a)) := by
  let proj2 : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun i ↦ EuclideanSpace.proj (𝕜 := ℝ) i
  let projX : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) := EuclideanSpace.proj (𝕜 := ℝ) 0
  let toE1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)
  let P : DiscreteMLControlProblem 1 2 1 2 :=
    { horizon := 2, horizon_pos := by omega, x₀ := ![0, WithLp.toLp 2 ![1]],
      dynamics := fun x v _ ↦ x + toE1 (v 1),
      cost := fun _ v ↦ (v 0) ^ 2 + (v 1) ^ 2,
      terminalCost := fun y ↦ (y 0 - 1) ^ 2,
      constraint := fun v ↦ toE1 (v 0) }
  let u : Fin P.horizon → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![0, 1 / 6]
  have htoE1_apply (r : ℝ) : toE1 r 0 = r := rfl
  have htraj2 (w : Fin P.horizon → EuclideanSpace ℝ (Fin 2)) (a : Fin 2) :
      P.trajectory (Dynamics.extendFinControl w) 2 a = P.x₀ a + toE1 (w 0 1 + w 1 1) := by
    simp [P, Dynamics.extendFinControl_apply_of_lt, map_add, add_assoc]
  have hcon_eq : P.constraint = toE1.comp (proj2 0) := rfl
  have hcon_fd : ∀ v, fderiv ℝ P.constraint v = toE1.comp (proj2 0) := fun v ↦ by
    rw [hcon_eq]; exact (toE1.comp (proj2 0)).hasFDerivAt.fderiv
  have hsub : ∀ k : Fin P.horizon, Function.Surjective (fderiv ℝ P.constraint (u k)) := fun k y ↦
    ⟨WithLp.toLp 2 ![y 0, 0], PiLp.ext fun i ↦ by
      fin_cases i; rw [hcon_fd]; simp [proj2, htoE1_apply]⟩
  have hfeas_u : ∀ k : Fin P.horizon, P.constraint (u k) = 0 := fun k ↦ PiLp.ext fun i ↦ by
    fin_cases i; simp [P, u, toE1]
  have hcost (w : Fin P.horizon → EuclideanSpace ℝ (Fin 2)) :
      discreteMLCost P w =
        2 * ((w 0 0) ^ 2 + (w 0 1) ^ 2 + ((w 1 0) ^ 2 + (w 1 1) ^ 2)) +
          ((w 0 1 + w 1 1 - 1) ^ 2 + (w 0 1 + w 1 1) ^ 2) := by
    rw [discreteMLCost_apply]
    change (∑ a : Fin 2, ∑ k : Fin 2,
        P.cost (P.trajectory (Dynamics.extendFinControl w) k.1 a) (w k)) +
      ∑ a : Fin 2, P.terminalCost (P.trajectory (Dynamics.extendFinControl w) 2 a) = _
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
    rw [htraj2 w 0, htraj2 w 1]
    simp [P, htoE1_apply]; ring
  have hmin_u : IsMinOn (discreteMLCost P)
      {w | ∀ k : Fin P.horizon, P.constraint (w k) = 0} u := fun w hw ↦ by
    have hw00 : w 0 0 = 0 := by simpa [P, htoE1_apply] using congr_arg (· 0) (hw 0)
    have hw10 : w 1 0 = 0 := by simpa [P, htoE1_apply] using congr_arg (· 0) (hw 1)
    change discreteMLCost P u ≤ discreteMLCost P w
    rw [hcost u, hcost w, hw00, hw10]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
    nlinarith [sq_nonneg (w 0 1 - w 1 1), sq_nonneg (w 0 1 + w 1 1 - 1 / 3)]
  have halt : ∃ uAlt, (∀ k : Fin P.horizon, P.constraint (uAlt k) = 0) ∧
      discreteMLCost P u < discreteMLCost P uAlt := by
    let uAlt : Fin P.horizon → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    refine ⟨uAlt, fun _ ↦ PiLp.ext fun i ↦ by fin_cases i; simp [P, uAlt, toE1], ?_⟩
    rw [hcost u, hcost uAlt]
    simp [u, uAlt]; norm_num
  have hfd_dyn : ∀ a, ContDiff ℝ ⊤
      (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦
        P.dynamics q.1 q.2 (P.x₀ a)) :=
    fun _ ↦ contDiff_fst.add (toE1.contDiff.comp ((proj2 1).contDiff.comp contDiff_snd))
  have hfd_cost : ContDiff ℝ ⊤
      (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦ P.cost q.1 q.2) :=
    (((proj2 0).contDiff.comp contDiff_snd).pow 2).add
      (((proj2 1).contDiff.comp contDiff_snd).pow 2)
  have hfd_term : ContDiff ℝ ⊤ P.terminalCost := (projX.contDiff.sub contDiff_const).pow 2
  have hfd_con : ContDiff ℝ ⊤ P.constraint := (toE1.comp (proj2 0)).contDiff
  obtain ⟨p, σ, hext1, hext2, hext3⟩ := discrete_ml_optimal_control_extremal P u hfeas_u
    hmin_u.isLocalMinOn
    (fun _ a ↦ ((hfd_dyn a).contDiffAt.of_le (m := 1) le_top).differentiableAt one_ne_zero)
    (fun _ _ ↦ (hfd_cost.contDiffAt.of_le (m := 1) le_top).differentiableAt one_ne_zero)
    (fun _ ↦ (hfd_term.contDiffAt.of_le (m := 1) le_top).differentiableAt one_ne_zero)
    (fun _ ↦ hfd_con.contDiffAt.of_le le_top) hsub
  have hp20 : p P.horizon 0 ≠ 0 := by
    rw [hext3 0]
    have hx20 : P.trajectory (Dynamics.extendFinControl u) P.horizon 0 =
        WithLp.toLp 2 ![1 / 3] := by
      change P.trajectory (Dynamics.extendFinControl u) 2 0 = _
      rw [htraj2 u 0]; refine PiLp.ext fun i ↦ ?_; fin_cases i
      simp [P, u, htoE1_apply]; norm_num
    have hgrad : ∇ P.terminalCost (P.trajectory (Dynamics.extendFinControl u) P.horizon 0) =
        WithLp.toLp 2 ![-4 / 3] := by
      rw [hx20]; refine gradient_eq_of_hasFDerivAt_toDual ?_
      have hpow := (projX.hasFDerivAt (x := WithLp.toLp 2 ![1 / 3]) |>.sub_const (1 : ℝ)).pow 2
      exact hasFDerivAt_congr_fderiv hpow (by ext v; simp [projX, PiLp.inner_apply]; ring)
    rw [hgrad]; intro h0
    have h0' := congr_arg (· 0) h0
    norm_num at h0'
  exact ⟨P, u, rfl, fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _), fun _ ↦ sq_nonneg _,
    hfd_dyn, hfd_cost, hfd_term, hfd_con, hsub, hfeas_u, hmin_u, halt,
    p, σ, hp20, hext1, hext2, hext3⟩

/-- **Statement discrepancy counterexample 1 (`gendiscpropm`, terminal costate sign in eq.
`m8`)**: for `N = 1, M = 1, n = 1, m = 1, l = 0`, `X₀ = 0`, `f(x, u, x₀) = u`,
`g(x, u) = (1/2) u² ≥ 0`, and `φ(x) = (x - 2)² ≥ 0`, the unique global minimizer `u₀ = 4/3` with
`x₁ = 4/3` uniquely forces `p₁ = 4/3 = -∇φ(x₁) ≠ +∇φ(x₁)`, refuting the positive sign in eq.
`m8` (L340); see `## Formalization Notes` in `Papers/arxiv_2404_06556/README.md`. -/
theorem gendiscpropm_counterexample_terminal_sign :
    ∃ (P : DiscreteMLControlProblem 1 1 0 1) (u : Fin P.horizon → EuclideanSpace ℝ (Fin 1)),
      P.horizon = 1 ∧ (∀ x v, 0 ≤ P.cost x v) ∧ (∀ x, 0 ≤ P.terminalCost x) ∧
      (∀ a, ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        P.dynamics q.1 q.2 (P.x₀ a))) ∧
      ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ P.cost q.1 q.2) ∧
      ContDiff ℝ ⊤ P.terminalCost ∧ ContDiff ℝ ⊤ P.constraint ∧
      (∀ k : Fin P.horizon, Function.Surjective (fderiv ℝ P.constraint (u k))) ∧
      (∀ k : Fin P.horizon, P.constraint (u k) = 0) ∧
      IsMinOn (discreteMLCost P) {w | ∀ k : Fin P.horizon, P.constraint (w k) = 0} u ∧
      ∀ (p : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 1)) (σ : Fin P.horizon → EuclideanSpace ℝ (Fin 0)),
        ∇ (fun v ↦ multiAugmentedDiscreteHam P (p 1)
          (P.trajectory (Dynamics.extendFinControl u) 0) v (σ ⟨0, P.horizon_pos⟩))
          (u ⟨0, P.horizon_pos⟩) = 0 →
        p 1 0 = -∇ P.terminalCost (P.trajectory (Dynamics.extendFinControl u) 1 0) ∧
        p 1 0 ≠ ∇ P.terminalCost (P.trajectory (Dynamics.extendFinControl u) 1 0) := by
  let proj1 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) := EuclideanSpace.proj (𝕜 := ℝ) 0
  let P : DiscreteMLControlProblem 1 1 0 1 :=
    { horizon := 1, horizon_pos := by omega, x₀ := fun _ ↦ 0,
      dynamics := fun _ v _ ↦ v, cost := fun _ v ↦ (1 / 2 : ℝ) * (v 0) ^ 2,
      terminalCost := fun x ↦ (x 0 - 2) ^ 2, constraint := fun _ ↦ 0 }
  let u : Fin P.horizon → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![4 / 3]
  have hx1 : P.trajectory (Dynamics.extendFinControl u) 1 0 = WithLp.toLp 2 ![4 / 3] := by
    simp [P, u]
  have hgradφ : ∇ P.terminalCost (P.trajectory (Dynamics.extendFinControl u) 1 0) =
      WithLp.toLp 2 ![-4 / 3] := by
    rw [hx1]; refine gradient_eq_of_hasFDerivAt_toDual ?_
    have hpow := (proj1.hasFDerivAt (x := WithLp.toLp 2 ![4 / 3]) |>.sub_const (2 : ℝ)).pow 2
    exact hasFDerivAt_congr_fderiv hpow (by ext v; simp [proj1, PiLp.inner_apply]; ring)
  refine ⟨P, u, rfl, fun _ _ ↦ by positivity, fun _ ↦ sq_nonneg _, fun _ ↦ contDiff_snd,
    contDiff_const.mul ((proj1.contDiff.comp contDiff_snd).pow 2),
    (proj1.contDiff.sub contDiff_const).pow 2, contDiff_const,
    fun _ _ ↦ ⟨0, PiLp.ext fun i ↦ Fin.elim0 i⟩, fun _ ↦ rfl,
    fun w _ ↦ by
      simp only [discreteMLCost_apply, Fin.sum_univ_one, P, P.trajectory_succ, u]; norm_num
      nlinarith [sq_nonneg (w 0 0 - 4 / 3)], fun p σ hstat ↦ ?_⟩
  have hHu : HasFDerivAt (fun v ↦ multiAugmentedDiscreteHam P (p 1)
      (P.trajectory (Dynamics.extendFinControl u) 0) v (σ ⟨0, P.horizon_pos⟩))
      ((p 1 0 0 - 4 / 3) • proj1) (u ⟨0, P.horizon_pos⟩) := by
    have heq : (fun v ↦ multiAugmentedDiscreteHam P (p 1)
        (P.trajectory (Dynamics.extendFinControl u) 0) v (σ ⟨0, P.horizon_pos⟩)) =
        fun v ↦ p 1 0 0 * v 0 - (1 / 2 : ℝ) * (v 0) ^ 2 := funext fun v ↦ by
      rw [multiAugmentedDiscreteHam_apply, Fin.sum_univ_one]; simp [P, PiLp.inner_apply, mul_comm]
    rw [heq]
    have hd := (proj1.hasFDerivAt (x := u ⟨0, P.horizon_pos⟩) |>.const_mul (p 1 0 0)).fun_sub
      ((proj1.hasFDerivAt.pow (x := u ⟨0, P.horizon_pos⟩) 2).const_mul (1 / 2 : ℝ))
    exact hasFDerivAt_congr_fderiv hd (by ext v; simp [proj1, u]; ring)
  have hp10 : p 1 0 0 = 4 / 3 := sub_eq_zero.mp (coeff_eq_zero_of_hasFDerivAt_proj1 hHu hstat)
  have hp1_eq : p 1 0 = WithLp.toLp 2 ![4 / 3] := PiLp.ext fun i ↦ by fin_cases i; exact hp10
  rw [hgradφ, hp1_eq]; exact ⟨PiLp.ext fun i ↦ by fin_cases i; norm_num, fun h ↦ by
    have h0 := congr_arg (· 0) h; norm_num at h0⟩

/-- **Statement discrepancy counterexample 2 (`gendiscpropm`, time-varying vs. constant multiplier
`σ`)**: for `N = 2, M = 1, n = 1, m = 2, l = 1`, `X₀ = 0`, `f(x, u, x₀) = x + u₁`,
`g(x, u) = (u₀ - x₀ - 1)² + u₁² ≥ 0`, `φ(x) = x₀² ≥ 0`, and `h(u) = u₀`, `u₀ = (0, -2/5)`,
`u₁ = (0, 1/5)` is the unique global minimizer under surjective `h'`, yet `σ 0` is forced to `-2`
at `k = 0` and `-6/5` at `k = 1`, refuting constant `σ ∈ ℝˡ` (`L324–L334, L360`); see
`## Formalization Notes` in `Papers/arxiv_2404_06556/README.md`. -/
theorem gendiscpropm_counterexample_constant_sigma :
    ∃ (P : DiscreteMLControlProblem 1 2 1 1) (u : Fin P.horizon → EuclideanSpace ℝ (Fin 2)),
      P.horizon = 2 ∧ (∀ x v, 0 ≤ P.cost x v) ∧ (∀ x, 0 ≤ P.terminalCost x) ∧
      (∀ a, ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦
        P.dynamics q.1 q.2 (P.x₀ a))) ∧
      ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦ P.cost q.1 q.2) ∧
      ContDiff ℝ ⊤ P.terminalCost ∧ ContDiff ℝ ⊤ P.constraint ∧
      (∀ v, Function.Surjective (fderiv ℝ P.constraint v)) ∧
      (∀ k : Fin P.horizon, P.constraint (u k) = 0) ∧
      IsMinOn (discreteMLCost P) {w | ∀ k : Fin P.horizon, P.constraint (w k) = 0} u ∧
      ¬ ∃ (p : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 1)) (σ : EuclideanSpace ℝ (Fin 1)),
        ∀ k : Fin P.horizon,
          ∇ (fun v ↦ multiAugmentedDiscreteHam P (p (k.1 + 1))
            (P.trajectory (Dynamics.extendFinControl u) k.1) v σ) (u k) = 0 := by
  let proj2 : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun i ↦ EuclideanSpace.proj (𝕜 := ℝ) i
  let projX : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) := EuclideanSpace.proj (𝕜 := ℝ) 0
  let toE1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)
  let P : DiscreteMLControlProblem 1 2 1 1 :=
    { horizon := 2, horizon_pos := by omega, x₀ := fun _ ↦ 0,
      dynamics := fun x v _ ↦ x + toE1 (v 1),
      cost := fun x v ↦ (v 0 - x 0 - 1) ^ 2 + (v 1) ^ 2,
      terminalCost := fun x ↦ (x 0) ^ 2, constraint := fun v ↦ toE1 (v 0) }
  let u : Fin P.horizon → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, -2 / 5], WithLp.toLp 2 ![0, 1 / 5]]
  have htoE1_apply (r : ℝ) : toE1 r 0 = r := rfl
  have htraj1 (w : Fin P.horizon → EuclideanSpace ℝ (Fin 2)) :
      P.trajectory (Dynamics.extendFinControl w) 1 0 = toE1 (w 0 1) := by
    simp [P, Dynamics.extendFinControl_apply_of_lt]
  have htraj2 (w : Fin P.horizon → EuclideanSpace ℝ (Fin 2)) :
      P.trajectory (Dynamics.extendFinControl w) 2 0 = toE1 (w 0 1 + w 1 1) := by
    simp [P, Dynamics.extendFinControl_apply_of_lt, map_add]
  have hcon_eq : P.constraint = toE1.comp (proj2 0) := rfl
  have hcon_fd : ∀ v, fderiv ℝ P.constraint v = toE1.comp (proj2 0) := fun v ↦ by
    rw [hcon_eq]; exact (toE1.comp (proj2 0)).hasFDerivAt.fderiv
  have hsub : ∀ v, Function.Surjective (fderiv ℝ P.constraint v) := fun v y ↦
    ⟨WithLp.toLp 2 ![y 0, 0], PiLp.ext fun i ↦ by
      fin_cases i; rw [hcon_fd]; simp [proj2, htoE1_apply]⟩
  have hfeas_u : ∀ k : Fin P.horizon, P.constraint (u k) = 0 := fun k ↦ PiLp.ext fun i ↦ by
    fin_cases k <;> fin_cases i <;> simp [P, u, toE1]
  have hcost (w : Fin P.horizon → EuclideanSpace ℝ (Fin 2)) :
      discreteMLCost P w = (w 0 0 - 1) ^ 2 + (w 0 1) ^ 2 +
        ((w 1 0 - w 0 1 - 1) ^ 2 + (w 1 1) ^ 2) + (w 0 1 + w 1 1) ^ 2 := by
    simp only [discreteMLCost_apply, Fin.sum_univ_one]
    change (∑ k : Fin 2, P.cost (P.trajectory (Dynamics.extendFinControl w) k.1 0) (w k)) +
      P.terminalCost (P.trajectory (Dynamics.extendFinControl w) 2 0) = _
    rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, P.trajectory_zero, htraj1, htraj2]
    simp [P, htoE1_apply]
  have hmin_u : IsMinOn (discreteMLCost P)
      {w | ∀ k : Fin P.horizon, P.constraint (w k) = 0} u := fun w hw ↦ by
    have hw00 : w 0 0 = 0 := by simpa [P, htoE1_apply] using congr_arg (· 0) (hw 0)
    have hw10 : w 1 0 = 0 := by simpa [P, htoE1_apply] using congr_arg (· 0) (hw 1)
    change discreteMLCost P u ≤ discreteMLCost P w
    rw [hcost u, hcost w, hw00, hw10]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      PiLp.toLp_apply]
    norm_num
    nlinarith [sq_nonneg (w 0 1 + 2 / 5), sq_nonneg (w 0 1 + 2 / 5 + (w 1 1 - 1 / 5)),
      sq_nonneg (w 1 1 - 1 / 5)]
  have hfd_dyn : ∀ a, ContDiff ℝ ⊤
      (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦ P.dynamics q.1 q.2 (P.x₀ a)) :=
    fun _ ↦ contDiff_fst.add (toE1.contDiff.comp ((proj2 1).contDiff.comp contDiff_snd))
  have hfd_cost : ContDiff ℝ ⊤
      (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦ P.cost q.1 q.2) :=
    ((((proj2 0).contDiff.comp contDiff_snd).sub (projX.contDiff.comp contDiff_fst)).sub
      contDiff_const).pow 2 |>.add (((proj2 1).contDiff.comp contDiff_snd).pow 2)
  refine ⟨P, u, rfl, fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _), fun _ ↦ sq_nonneg _,
    hfd_dyn, hfd_cost, (projX.contDiff.pow 2), (toE1.comp (proj2 0)).contDiff, hsub, hfeas_u,
    hmin_u, ?_⟩
  rintro ⟨p, σ, hstat⟩
  have hσ_eq : ∀ k : Fin P.horizon,
      2 * (P.trajectory (Dynamics.extendFinControl u) k.1 0 0 + 1) + σ 0 = 0 := by
    intro k; set xk := P.trajectory (Dynamics.extendFinControl u) k.1
    have hu0 : u k 0 = 0 := by fin_cases k <;> simp [u]
    have hHu : HasFDerivAt (fun v ↦ multiAugmentedDiscreteHam P (p (k.1 + 1)) xk v σ)
        ((2 * (xk 0 0 + 1) + σ 0) • proj2 0 + (p (k.1 + 1) 0 0 - 2 * u k 1) • proj2 1) (u k) := by
      have heq : (fun v ↦ multiAugmentedDiscreteHam P (p (k.1 + 1)) xk v σ) =
          fun v ↦ p (k.1 + 1) 0 0 * (xk 0 0 + v 1) - ((v 0 - xk 0 0 - 1) ^ 2 + (v 1) ^ 2) +
            σ 0 * v 0 := funext fun v ↦ by
        rw [multiAugmentedDiscreteHam_apply, Fin.sum_univ_one]
        simp [P, PiLp.inner_apply, htoE1_apply]; ring
      rw [heq]
      have hd := (((((proj2 1).hasFDerivAt (x := u k)).const_add (xk 0 0)).const_mul
          (p (k.1 + 1) 0 0)).fun_sub
        ((((((proj2 0).hasFDerivAt (x := u k)).sub_const (xk 0 0)).sub_const (1 : ℝ)).pow 2).fun_add
          ((proj2 1).hasFDerivAt.pow (x := u k) 2))).fun_add
        (((proj2 0).hasFDerivAt (x := u k)).const_mul (σ 0))
      exact hasFDerivAt_congr_fderiv hd (by ext v; simp [proj2, hu0]; ring)
    have hz : fderiv ℝ (fun v ↦ multiAugmentedDiscreteHam P (p (k.1 + 1)) xk v σ) (u k) = 0 := by
      have h0 := congr_arg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) (hstat k)
      rwa [gradient, LinearIsometryEquiv.apply_symm_apply, map_zero] at h0
    rw [hHu.fderiv] at hz
    simpa [proj2] using congr_arg (fun φ : StrongDual ℝ _ ↦ φ (WithLp.toLp 2 ![1, 0])) hz
  have h0 := hσ_eq ⟨0, show 0 < 2 by omega⟩
  have h1 := hσ_eq ⟨1, show 1 < 2 by omega⟩
  change 2 * (P.trajectory (Dynamics.extendFinControl u) 0 0 0 + 1) + σ 0 = 0 at h0
  change 2 * (P.trajectory (Dynamics.extendFinControl u) 1 0 0 + 1) + σ 0 = 0 at h1
  rw [P.trajectory_zero] at h0; rw [htraj1] at h1
  simp only [P, PiLp.zero_apply, htoE1_apply, u, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  linarith

end MultiTrajectoryWitnessAndCounterexamples

end Papers.arxiv_2404_06556
