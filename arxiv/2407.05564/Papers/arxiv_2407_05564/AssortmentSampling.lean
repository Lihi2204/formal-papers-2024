module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Mo Liu, Yining Wang, Yuan Zhou, "A
   Re-solving Heuristic for Dynamic Assortment Optimization with Knapsack Constraints",
   arXiv:2407.05564, https://arxiv.org/abs/2407.05564. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Birkhoff
public import Mathlib.Data.Nat.Log
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2407_05564.Defs
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Topology.Order.Compact

/-!
# Fluid Bisection Solver and Birkhoff–von Neumann Assortment Sampling

Algorithms and correctness proofs for solving the fractional fluid approximation `Φ(γ)` via LP
bisection and for sampling discrete capacity-constrained assortments via Birkhoff–von Neumann
(BvN) decomposition (`arXiv:2407.05564`).

## Main declarations

- `Papers.arxiv_2407_05564.lambdaFluidObj`, `solveLambdaFluidLP`: parameterized LP objective
  and maximizer over the compact fluid feasible polytope.
- `Papers.arxiv_2407_05564.fluidBisectionStep`, `fluidBisectionSteps`, `fluidBisectionSolver`,
  `lem_fluid_solver`: bisection solver for `Φ(γ)` and its `O(log(1 / ε))` optimality guarantee.
- `Papers.arxiv_2407_05564.extendFluidVec`, `assortmentDoublyStochastic`,
  `assortmentDoublyStochastic_mem_doublyStochastic`: `(N + K) × (N + K)` doubly stochastic matrix.
- `Papers.arxiv_2407_05564.bvnPermWeights`, `permToAssortment`, `sampleAssortmentPMF`,
  `prop_sampling_fluid`: BvN assortment sampling distribution with hard capacity `|S| ≤ K` and
  exact marginal expectation `x_i`.
- `Papers.arxiv_2407_05564.topKFinset`, `reducedBvnDecomp`, `reducedBvnDecomp_spec`:
  `O(N)`-step reduced BvN convex decomposition into size-`K` assortments.
- `Papers.arxiv_2407_05564.staticBvnCounterexampleVec`, `reducedBvn_static_x_counterexample`:
  concrete `N = 3, K = 2` counterexample refuting static `x_i` selection in the reduced BvN loop.

## Source correspondence

- Fluid LP bisection solver: `arxiv.tex`.
- BvN assortment sampling: `arxiv.tex`.
- Reduced `O(N)`-step BvN decomposition: `arxiv.tex`.

## Formalization notes

- In `arxiv.tex` (`\label{alg:reduced-bvn}`, line 5), selecting
  `S_ℓ` by the `K` largest entries of the static initial `x` rather than the current residual `y`
  stalls or drives `ȳ` negative on step 2 (`reducedBvn_static_x_counterexample`);
  `reducedBvnDecomp` selects `S_ℓ` by the `K` largest entries of the current residual `y`.
-/

namespace Papers.arxiv_2407_05564

public section

open Finset Matrix

section FluidSolver

variable {N M : ℕ} (model : MNLAssortmentModel N M)

/-- Linear objective `∑ i, (r_i - λ) v_i x_i` of the parameterized LP subproblem at `lam`. -/
def lambdaFluidObj (lam : ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (model.r i - lam) * model.v i * x i

lemma lambdaFluidObj_def (lam : ℝ) (x : Fin N → ℝ) :
    lambdaFluidObj model lam x = ∑ i : Fin N, (model.r i - lam) * model.v i * x i := by rfl

/-- Characterization of `FluidFeasible` by the linear inequalities of the parameterized LP. -/
lemma fluidFeasible_iff_linear (K : ℕ) (γ : Fin M → ℝ) (x : Fin N → ℝ) :
    FluidFeasible model K γ x ↔
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ (∑ i : Fin N, x i ≤ (K : ℝ)) ∧
        ∀ j, ∑ i : Fin N, model.A i j * model.v i * x i ≤
          γ j * (1 + ∑ i : Fin N, model.v i * x i) := by
  rw [fluidFeasible_iff]
  refine and_congr_right fun hx01 ↦ and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
  rw [fluidResourceUse_apply]
  simp only [fluidPurchaseProb_apply, mul_div_assoc', ← Finset.sum_div]
  rw [div_le_iff₀ (mnlDenom_pos model fun i ↦ (hx01 i).1), mnlDenom_def]
  simp only [mul_assoc]

/-- Compactness of `{x ∈ [0, 1]^N | FluidFeasible model K γ x}`. -/
lemma isCompact_fluidFeasible (K : ℕ) (γ : Fin M → ℝ) :
    IsCompact {x : Fin N → ℝ | FluidFeasible model K γ x} := by
  have heq : {x : Fin N → ℝ | FluidFeasible model K γ x} =
      Set.Icc (0 : Fin N → ℝ) 1 ∩ ({x | ∑ i : Fin N, x i ≤ (K : ℝ)} ∩
        ⋂ j : Fin M, {x | ∑ i : Fin N, model.A i j * model.v i * x i ≤
          γ j * (1 + ∑ i : Fin N, model.v i * x i)}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc, Set.mem_iInter, Pi.le_def,
      Pi.zero_apply, Pi.one_apply, fluidFeasible_iff_linear, forall_and]
  rw [heq]
  exact isCompact_Icc.inter_right ((isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) (by fun_prop)))

private lemma continuousOn_fluidRevenue (K : ℕ) (γ : Fin M → ℝ) :
    ContinuousOn (fluidRevenue model) {x : Fin N → ℝ | FluidFeasible model K γ x} := by
  rw [funext (fluidRevenue_def model), funext (mnlDenom_def model)]
  refine ContinuousOn.div (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop)) fun x hx ↦ ?_
  rw [Set.mem_ofPred_eq, fluidFeasible_iff] at hx
  have hpos : 0 < 1 + ∑ i : Fin N, model.v i * x i := by
    rw [← mnlDenom_def]; exact mnlDenom_pos model fun i ↦ (hx.1 i).1
  exact hpos.ne'

/-- Attainment of the maximum of `lambdaFluidObj` over the fluid feasible polytope for `γ ≥ 0`. -/
lemma exists_max_lambdaFluidObj (K : ℕ) (γ : Fin M → ℝ) (hγ : ∀ j, 0 ≤ γ j) (lam : ℝ) :
    ∃ x : Fin N → ℝ, FluidFeasible model K γ x ∧
      ∀ y : Fin N → ℝ, FluidFeasible model K γ y →
        lambdaFluidObj model lam y ≤ lambdaFluidObj model lam x := by
  have hcont : Continuous (lambdaFluidObj model lam) := by
    rw [funext (lambdaFluidObj_def model lam)]; fun_prop
  obtain ⟨x, hx, hmax⟩ := (isCompact_fluidFeasible model K γ).exists_isMaxOn
    ⟨0, fluidFeasible_zero model hγ⟩ hcont.continuousOn
  exact ⟨x, hx, fun y hy ↦ hmax hy⟩

/-- Optimal solution `x_λ^F` to the parameterized LP subproblem at threshold `lam`. -/
noncomputable def solveLambdaFluidLP (K : ℕ) (γ : Fin M → ℝ) (hγ : ∀ j, 0 ≤ γ j)
    (lam : ℝ) : Fin N → ℝ :=
  (exists_max_lambdaFluidObj model K γ hγ lam).choose

lemma solveLambdaFluidLP_feasible (K : ℕ) (γ : Fin M → ℝ) (hγ : ∀ j, 0 ≤ γ j) (lam : ℝ) :
    FluidFeasible model K γ (solveLambdaFluidLP model K γ hγ lam) :=
  (exists_max_lambdaFluidObj model K γ hγ lam).choose_spec.1

lemma le_solveLambdaFluidLP (K : ℕ) (γ : Fin M → ℝ) (hγ : ∀ j, 0 ≤ γ j) (lam : ℝ)
    {y : Fin N → ℝ} (hy : FluidFeasible model K γ y) :
    lambdaFluidObj model lam y ≤
      lambdaFluidObj model lam (solveLambdaFluidLP model K γ hγ lam) :=
  (exists_max_lambdaFluidObj model K γ hγ lam).choose_spec.2 y hy

/-- Pointwise fractional equivalence: for `x ≥ 0`, `R(x) ≥ λ` iff `∑ i, (r_i - λ) v_i x_i ≥ λ`. -/
lemma le_fluidRevenue_iff_le_lambdaFluidObj {lam : ℝ} {x : Fin N → ℝ} (hx : ∀ i, 0 ≤ x i) :
    lam ≤ fluidRevenue model x ↔ lam ≤ lambdaFluidObj model lam x := by
  rw [fluidRevenue_def, le_div_iff₀ (mnlDenom_pos model hx), mnlDenom_def, lambdaFluidObj_def]
  have hident : ∑ i : Fin N, (model.r i - lam) * model.v i * x i =
      (∑ i : Fin N, model.r i * model.v i * x i) - lam * ∑ i : Fin N, model.v i * x i := by
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro i _; ring
  rw [hident]; constructor <;> intro h <;> linarith

/-- Value-level fractional equivalence: `Φ(γ) ≥ λ` iff the parameterized LP optimum at `λ` is at
least `λ`. -/
lemma le_fluidOptVal_iff_le_lambdaFluidObj (K : ℕ) (γ : Fin M → ℝ) (hγ : ∀ j, 0 ≤ γ j)
    (lam : ℝ) :
    lam ≤ fluidOptVal model K γ ↔
      lam ≤ lambdaFluidObj model lam (solveLambdaFluidLP model K γ hγ lam) := by
  obtain ⟨xStar, hxStar, hSup, hMax⟩ :=
    (isCompact_fluidFeasible model K γ).exists_sSup_image_eq_and_ge
      ⟨0, fluidFeasible_zero model hγ⟩ (continuousOn_fluidRevenue model K γ)
  rw [fluidOptVal_def, hSup]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hx0 : ∀ i, 0 ≤ xStar i :=
      fun i ↦ ((fluidFeasible_iff model K γ xStar).mp hxStar).1 i |>.1
    exact ((le_fluidRevenue_iff_le_lambdaFluidObj model hx0).mp h).trans
      (le_solveLambdaFluidLP model K γ hγ lam hxStar)
  · have hfeas := solveLambdaFluidLP_feasible model K γ hγ lam
    have hx0 : ∀ i, 0 ≤ solveLambdaFluidLP model K γ hγ lam i :=
      fun i ↦ ((fluidFeasible_iff model K γ _).mp hfeas).1 i |>.1
    exact ((le_fluidRevenue_iff_le_lambdaFluidObj model hx0).mpr h).trans
      (hMax (solveLambdaFluidLP model K γ hγ lam) hfeas)

/-- One bisection iteration on `(λ_L, λ_U, x̂^F)` for solving `Φ(γ)`. -/
noncomputable def fluidBisectionStep (K : ℕ) (γ : Fin M → ℝ) (hγ : ∀ j, 0 ≤ γ j)
    (st : ℝ × ℝ × (Fin N → ℝ)) : ℝ × ℝ × (Fin N → ℝ) :=
  let lam := (st.1 + st.2.1) / 2
  let xLam := solveLambdaFluidLP model K γ hγ lam
  if lam ≤ lambdaFluidObj model lam xLam then (lam, st.2.1, xLam) else (st.1, lam, st.2.2)

lemma fluidBisectionStep_def (K : ℕ) (γ : Fin M → ℝ) (hγ : ∀ j, 0 ≤ γ j)
    (st : ℝ × ℝ × (Fin N → ℝ)) :
    fluidBisectionStep model K γ hγ st =
      if (st.1 + st.2.1) / 2 ≤
          lambdaFluidObj model ((st.1 + st.2.1) / 2)
            (solveLambdaFluidLP model K γ hγ ((st.1 + st.2.1) / 2)) then
        ((st.1 + st.2.1) / 2, st.2.1, solveLambdaFluidLP model K γ hγ ((st.1 + st.2.1) / 2))
      else (st.1, (st.1 + st.2.1) / 2, st.2.2) := by rfl

/-- Iterated bisection state `(λ_L, λ_U, x̂^F)` after `k` steps starting from `(0, 1, 0)`. -/
noncomputable def fluidBisectionState (K : ℕ) (γ : Fin M → ℝ) (hγ : ∀ j, 0 ≤ γ j) :
    ℕ → ℝ × ℝ × (Fin N → ℝ)
  | 0 => (0, 1, 0)
  | k + 1 => fluidBisectionStep model K γ hγ (fluidBisectionState K γ hγ k)

@[simp]
lemma fluidBisectionState_zero (K : ℕ) (γ : Fin M → ℝ) (hγ : ∀ j, 0 ≤ γ j) :
    fluidBisectionState model K γ hγ 0 = (0, 1, 0) := by rfl

lemma fluidBisectionState_succ (K : ℕ) (γ : Fin M → ℝ) (hγ : ∀ j, 0 ≤ γ j) (k : ℕ) :
    fluidBisectionState model K γ hγ (k + 1) =
      fluidBisectionStep model K γ hγ (fluidBisectionState model K γ hγ k) := by rfl

/-- Exact number of bisection iterations `⌈log_2(⌊1 / ε⌋ + 1)⌉` until `λ_U - λ_L < ε`. -/
noncomputable def fluidBisectionSteps (ε : ℝ) : ℕ := Nat.clog 2 (⌊1 / ε⌋₊ + 1)

lemma fluidBisectionSteps_def (ε : ℝ) :
    fluidBisectionSteps ε = Nat.clog 2 (⌊1 / ε⌋₊ + 1) := by rfl

/-- Output fractional assortment `x̂^F` returned by the bisection solver at tolerance `ε`. -/
noncomputable def fluidBisectionSolver (K : ℕ) (γ : Fin M → ℝ) (hγ : ∀ j, 0 ≤ γ j)
    (ε : ℝ) : Fin N → ℝ :=
  (fluidBisectionState model K γ hγ (fluidBisectionSteps ε)).2.2

lemma fluidBisectionSolver_def (K : ℕ) (γ : Fin M → ℝ) (hγ : ∀ j, 0 ≤ γ j) (ε : ℝ) :
    fluidBisectionSolver model K γ hγ ε =
      (fluidBisectionState model K γ hγ (fluidBisectionSteps ε)).2.2 := by rfl

private lemma fluidBisectionState_invariant (K : ℕ) (γ : Fin M → ℝ) (hγ : ∀ j, 0 ≤ γ j) (k : ℕ) :
    let st := fluidBisectionState model K γ hγ k
    FluidFeasible model K γ st.2.2 ∧ st.1 ≤ fluidRevenue model st.2.2 ∧
      fluidOptVal model K γ ≤ st.2.1 ∧ st.2.1 - st.1 = (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero =>
    dsimp only [fluidBisectionState_zero]
    refine ⟨fluidFeasible_zero model hγ, fluidRevenue_nonneg model fun _ ↦ le_rfl, ?_,
      by norm_num⟩
    rw [fluidOptVal_def]
    refine csSup_le ⟨fluidRevenue model 0, 0, fluidFeasible_zero model hγ, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (fluidRevenue_lt_one model fun i ↦ ((fluidFeasible_iff model K γ y).mp hy).1 i |>.1).le
  | succ k ih =>
    rcases ih with ⟨hfeas, hlow, hhigh, hgap⟩
    dsimp only; rw [fluidBisectionState_succ, fluidBisectionStep_def]
    split_ifs with hcond
    · have hxFeas := solveLambdaFluidLP_feasible model K γ hγ
        (((fluidBisectionState model K γ hγ k).1 + (fluidBisectionState model K γ hγ k).2.1) / 2)
      have hx0 : ∀ i, 0 ≤ solveLambdaFluidLP model K γ hγ
          (((fluidBisectionState model K γ hγ k).1 +
            (fluidBisectionState model K γ hγ k).2.1) / 2) i :=
        fun i ↦ ((fluidFeasible_iff model K γ _).mp hxFeas).1 i |>.1
      refine ⟨hxFeas, (le_fluidRevenue_iff_le_lambdaFluidObj model hx0).mpr hcond, hhigh, ?_⟩
      dsimp only; rw [pow_succ]; linarith
    · have hnot : ¬ ((fluidBisectionState model K γ hγ k).1 +
          (fluidBisectionState model K γ hγ k).2.1) / 2 ≤ fluidOptVal model K γ := by
        rwa [le_fluidOptVal_iff_le_lambdaFluidObj model K γ hγ]
      refine ⟨hfeas, hlow, le_of_not_ge hnot, ?_⟩
      dsimp only; rw [pow_succ]; linarith

private lemma two_pow_le_inv_of_lt {ε : ℝ} (hε0 : 0 < ε) {k : ℕ} (hk : 2 ^ k < ⌊1 / ε⌋₊ + 1) :
    (2 : ℝ) ^ k ≤ 1 / ε :=
  calc (2 : ℝ) ^ k = ((2 ^ k : ℕ) : ℝ) := by norm_cast
    _ ≤ (⌊1 / ε⌋₊ : ℝ) := by exact_mod_cast Nat.le_of_lt_succ hk
    _ ≤ 1 / ε := Nat.floor_le (by positivity)

/-- Logarithmic step bound and exact while-loop termination behavior of `fluidBisectionSteps`. -/
theorem fluidBisectionSteps_spec (K : ℕ) (γ : Fin M → ℝ) (hγ : ∀ j, 0 ≤ γ j)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∀ k < fluidBisectionSteps ε,
      ε ≤ (fluidBisectionState model K γ hγ k).2.1 -
        (fluidBisectionState model K γ hγ k).1) ∧
    (fluidBisectionState model K γ hγ (fluidBisectionSteps ε)).2.1 -
        (fluidBisectionState model K γ hγ (fluidBisectionSteps ε)).1 < ε ∧
    (fluidBisectionSteps ε : ℝ) ≤ Real.log (1 / ε) / Real.log 2 + 1 := by
  have hinv_gt_one : 1 < 1 / ε := (one_lt_div hε0).mpr hε1
  have hfloor_pos : 1 ≤ ⌊1 / ε⌋₊ := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    linarith [Nat.floor_eq_zero.mp h0]
  refine ⟨fun k hk ↦ ?_, ?_, ?_⟩
  · rw [(fluidBisectionState_invariant model K γ hγ k).2.2.2]
    rw [fluidBisectionSteps_def] at hk
    have hpow_le := two_pow_le_inv_of_lt hε0 (Nat.pow_lt_of_lt_clog hk)
    have h1 : ε * (2 : ℝ) ^ k ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hpow_le hε0.le
      rwa [mul_one_div_cancel hε0.ne'] at this
    calc ε = ε * ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) := by rw [← mul_pow]; norm_num
      _ = ε * (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k := (mul_assoc _ _ _).symm
      _ ≤ 1 * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (1 / 2 : ℝ) ^ k := one_mul _
  · rw [(fluidBisectionState_invariant model K γ hγ (fluidBisectionSteps ε)).2.2.2,
      fluidBisectionSteps_def]
    set c := Nat.clog 2 (⌊1 / ε⌋₊ + 1)
    have hlt : 1 / ε < (2 : ℝ) ^ c :=
      calc 1 / ε < ((⌊1 / ε⌋₊ + 1 : ℕ) : ℝ) := by
            simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (1 / ε)
        _ ≤ ((2 ^ c : ℕ) : ℝ) := by exact_mod_cast Nat.le_pow_clog (by decide) (⌊1 / ε⌋₊ + 1)
        _ = (2 : ℝ) ^ c := by norm_cast
    have h1 : 1 < ε * (2 : ℝ) ^ c := by
      have := mul_lt_mul_of_pos_left hlt hε0
      rwa [mul_one_div_cancel hε0.ne'] at this
    calc (1 / 2 : ℝ) ^ c = 1 * (1 / 2 : ℝ) ^ c := (one_mul _).symm
      _ < ε * (2 : ℝ) ^ c * (1 / 2 : ℝ) ^ c := mul_lt_mul_of_pos_right h1 (by positivity)
      _ = ε := by rw [mul_assoc, ← mul_pow]; norm_num
  · rw [fluidBisectionSteps_def]
    set m := ⌊1 / ε⌋₊ + 1
    have hm : 1 < m := by omega
    have hc_pos : 0 < Nat.clog 2 m := Nat.clog_pos (by decide) hm
    have hpred_lt : 2 ^ (Nat.clog 2 m - 1) < m :=
      Nat.pow_pred_clog_lt_self 2 hm
    have hpow_le := two_pow_le_inv_of_lt hε0 hpred_lt
    have hlog_le : ((Nat.clog 2 m - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (1 / ε) := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow_le
    have hdiv : ((Nat.clog 2 m - 1 : ℕ) : ℝ) ≤ Real.log (1 / ε) / Real.log 2 :=
      (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog_le
    have hcast : (Nat.clog 2 m : ℝ) = ((Nat.clog 2 m - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hc_pos, Nat.cast_one]; ring
    linarith

/-- Feasibility, `ε`-optimality `R(x̂^F) ≥ Φ(γ) - ε`, and `O(log(1 / ε))` LP iteration bound
for the fluid bisection solver. -/
theorem lem_fluid_solver (K : ℕ) (γ : Fin M → ℝ) (hγ : ∀ j, 0 ≤ γ j)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    FluidFeasible model K γ (fluidBisectionSolver model K γ hγ ε) ∧
      fluidOptVal model K γ - ε ≤
        fluidRevenue model (fluidBisectionSolver model K γ hγ ε) ∧
      (fluidBisectionSteps ε : ℝ) ≤ Real.log (1 / ε) / Real.log 2 + 1 := by
  obtain ⟨hfeas, hlow, hhigh, _⟩ :=
    fluidBisectionState_invariant model K γ hγ (fluidBisectionSteps ε)
  obtain ⟨_, hgap_lt, hsteps⟩ := fluidBisectionSteps_spec model K γ hγ hε0 hε1
  rw [fluidBisectionSolver_def]
  exact ⟨hfeas, by linarith, hsteps⟩

end FluidSolver

section AssortmentSampling

variable {N : ℕ}

/-- Extend `x : Fin N → ℝ` to `Fin (N + K)` with `K` dummy coordinates `1 - (∑ i, x i) / K`. -/
noncomputable def extendFluidVec (K : ℕ) (x : Fin N → ℝ) (j : Fin (N + K)) : ℝ :=
  if h : (j : ℕ) < N then x ⟨j, h⟩ else 1 - (∑ i : Fin N, x i) / (K : ℝ)

lemma extendFluidVec_def (K : ℕ) (x : Fin N → ℝ) :
    extendFluidVec K x = fun (j : Fin (N + K)) ↦
      if h : (j : ℕ) < N then x ⟨j, h⟩ else 1 - (∑ i : Fin N, x i) / (K : ℝ) := by rfl

lemma extendFluidVec_apply (K : ℕ) (x : Fin N → ℝ) (j : Fin (N + K)) :
    extendFluidVec K x j =
      if h : (j : ℕ) < N then x ⟨j, h⟩ else 1 - (∑ i : Fin N, x i) / (K : ℝ) := by rfl

@[simp]
lemma extendFluidVec_castAdd (K : ℕ) (x : Fin N → ℝ) (i : Fin N) :
    extendFluidVec K x (Fin.castAdd K i) = x i := by simp [extendFluidVec_apply, i.isLt]

@[simp]
lemma extendFluidVec_natAdd (K : ℕ) (x : Fin N → ℝ) (k : Fin K) :
    extendFluidVec K x (Fin.natAdd N k) = 1 - (∑ i : Fin N, x i) / (K : ℝ) := by
  simp [extendFluidVec_apply]

lemma extendFluidVec_bounds {K : ℕ} (hK : 0 < K) {x : Fin N → ℝ}
    (hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxK : ∑ i : Fin N, x i ≤ (K : ℝ)) (j : Fin (N + K)) :
    0 ≤ extendFluidVec K x j ∧ extendFluidVec K x j ≤ 1 := by
  rw [extendFluidVec_apply]; split_ifs with h
  · exact hx01 ⟨j, h⟩
  · have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    exact ⟨sub_nonneg.mpr ((div_le_one hKpos).mpr hxK),
      sub_le_self 1 (div_nonneg (Finset.sum_nonneg fun i _ ↦ (hx01 i).1) hKpos.le)⟩

lemma sum_extendFluidVec {K : ℕ} (hK : 0 < K) (x : Fin N → ℝ) :
    ∑ j : Fin (N + K), extendFluidVec K x j = (K : ℝ) := by
  rw [Fin.sum_univ_add]
  simp only [extendFluidVec_castAdd, extendFluidVec_natAdd, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  field_simp [hKne]; ring

/-- The `(N + K) × (N + K)` matrix whose first `K` rows equal `extendFluidVec K x / K` and
whose last `N` rows equal `(1 - extendFluidVec K x) / N`. -/
noncomputable def assortmentDoublyStochastic (K : ℕ) (x : Fin N → ℝ) :
    Matrix (Fin (N + K)) (Fin (N + K)) ℝ :=
  Matrix.of fun r j ↦
    if (r : ℕ) < K then extendFluidVec K x j / (K : ℝ)
    else (1 - extendFluidVec K x j) / (N : ℝ)

lemma assortmentDoublyStochastic_def (K : ℕ) (x : Fin N → ℝ) :
    assortmentDoublyStochastic K x = Matrix.of fun (r j : Fin (N + K)) ↦
      if (r : ℕ) < K then extendFluidVec K x j / (K : ℝ)
      else (1 - extendFluidVec K x j) / (N : ℝ) := by rfl

@[simp]
lemma assortmentDoublyStochastic_apply (K : ℕ) (x : Fin N → ℝ) (r j : Fin (N + K)) :
    assortmentDoublyStochastic K x r j =
      if (r : ℕ) < K then extendFluidVec K x j / (K : ℝ)
      else (1 - extendFluidVec K x j) / (N : ℝ) := by rfl

/-- For `0 < N`, `0 < K`, `x ∈ [0, 1]^N`, and `∑ x_i ≤ K`, `assortmentDoublyStochastic K x` is
doubly stochastic. -/
theorem assortmentDoublyStochastic_mem_doublyStochastic {K : ℕ} (hN : 0 < N) (hK : 0 < K)
    {x : Fin N → ℝ} (hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxK : ∑ i : Fin N, x i ≤ (K : ℝ)) :
    assortmentDoublyStochastic K x ∈ doublyStochastic ℝ (Fin (N + K)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun r j ↦ ?_, fun r ↦ ?_, fun j ↦ ?_⟩
  · rw [assortmentDoublyStochastic_apply]
    obtain ⟨h0, h1⟩ := extendFluidVec_bounds hK hx01 hxK j
    split_ifs
    · exact div_nonneg h0 hKpos.le
    · exact div_nonneg (sub_nonneg.mpr h1) hNpos.le
  · simp only [assortmentDoublyStochastic_apply]; split_ifs
    · rw [← Finset.sum_div, sum_extendFluidVec hK x, div_self hKpos.ne']
    · rw [← Finset.sum_div, Finset.sum_sub_distrib, sum_extendFluidVec hK x]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_add]
      rw [add_sub_cancel_right, div_self hNpos.ne']
  · let e : Fin (K + N) ≃ Fin (N + K) := finCongr (Nat.add_comm K N)
    rw [← Equiv.sum_comp e, Fin.sum_univ_add]
    have hleft : ∀ k : Fin K, assortmentDoublyStochastic K x (e (Fin.castAdd N k)) j =
        extendFluidVec K x j / (K : ℝ) := fun k ↦ by
      have hk : ((e (Fin.castAdd N k) : Fin (N + K)) : ℕ) < K := by simp [e]
      simp [assortmentDoublyStochastic_apply, hk]
    have hright : ∀ i : Fin N, assortmentDoublyStochastic K x (e (Fin.natAdd K i)) j =
        (1 - extendFluidVec K x j) / (N : ℝ) := fun i ↦ by
      have hi : ¬ (((e (Fin.natAdd K i) : Fin (N + K)) : ℕ) < K) := by simp [e]
      simp [assortmentDoublyStochastic_apply, hi]
    simp only [hleft, hright, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hKpos.ne', mul_div_cancel₀ _ hNpos.ne']; ring

/-- Birkhoff–von Neumann convex weights decomposing `assortmentDoublyStochastic K x`. -/
noncomputable def bvnPermWeights {K : ℕ} (hN : 0 < N) (hK : 0 < K) {x : Fin N → ℝ}
    (hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxK : ∑ i : Fin N, x i ≤ (K : ℝ)) :
    Equiv.Perm (Fin (N + K)) → ℝ :=
  (exists_eq_sum_perm_of_mem_doublyStochastic
    (assortmentDoublyStochastic_mem_doublyStochastic hN hK hx01 hxK)).choose

lemma bvnPermWeights_spec {K : ℕ} (hN : 0 < N) (hK : 0 < K) {x : Fin N → ℝ}
    (hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxK : ∑ i : Fin N, x i ≤ (K : ℝ)) :
    let w := bvnPermWeights hN hK hx01 hxK
    (∀ σ, 0 ≤ w σ) ∧ (∑ σ, w σ = 1) ∧
      (∑ σ, w σ • σ.permMatrix ℝ = assortmentDoublyStochastic K x) :=
  (exists_eq_sum_perm_of_mem_doublyStochastic
    (assortmentDoublyStochastic_mem_doublyStochastic hN hK hx01 hxK)).choose_spec

/-- Assortment `S ⊆ Fin N` read off from the first `K` rows of `σ.permMatrix`. -/
def permToAssortment {K : ℕ} (σ : Equiv.Perm (Fin (N + K))) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N ↦
    ∃ k : Fin K, σ (Fin.castLE (Nat.le_add_left K N) k) = Fin.castAdd K i

lemma permToAssortment_def {K : ℕ} (σ : Equiv.Perm (Fin (N + K))) :
    permToAssortment σ = Finset.univ.filter fun i : Fin N ↦
      ∃ k : Fin K, σ (Fin.castLE (Nat.le_add_left K N) k) = Fin.castAdd K i := by rfl

@[simp]
lemma mem_permToAssortment_iff {K : ℕ} (σ : Equiv.Perm (Fin (N + K))) (i : Fin N) :
    i ∈ permToAssortment σ ↔
      ∃ k : Fin K, σ (Fin.castLE (Nat.le_add_left K N) k) = Fin.castAdd K i := by
  simp [permToAssortment_def]

/-- Indicator of `permToAssortment σ` equals the column sum over the first `K` rows of `P_σ`. -/
lemma indicatorVec_permToAssortment_eq_sum_permMatrix {K : ℕ}
    (σ : Equiv.Perm (Fin (N + K))) (i : Fin N) :
    indicatorVec (permToAssortment σ) i =
      ∑ k : Fin K, (σ.permMatrix ℝ) (Fin.castLE (Nat.le_add_left K N) k) (Fin.castAdd K i) := by
  have hEntry : ∀ k : Fin K,
      (σ.permMatrix ℝ) (Fin.castLE (Nat.le_add_left K N) k) (Fin.castAdd K i) =
        if σ (Fin.castLE (Nat.le_add_left K N) k) = Fin.castAdd K i then (1 : ℝ) else 0 :=
    fun k ↦ by simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]
  simp only [hEntry, indicatorVec_apply, mem_permToAssortment_iff]
  by_cases hex : ∃ k : Fin K, σ (Fin.castLE (Nat.le_add_left K N) k) = Fin.castAdd K i
  · rcases hex with ⟨k₀, hk₀⟩
    have hex' : ∃ k : Fin K, σ (Fin.castLE (Nat.le_add_left K N) k) = Fin.castAdd K i := ⟨k₀, hk₀⟩
    simp only [hex', ↓reduceIte]
    rw [Finset.sum_eq_single k₀]
    · simp [hk₀]
    · intro k _ hne
      have hneq : σ (Fin.castLE (Nat.le_add_left K N) k) ≠ Fin.castAdd K i := fun heq ↦
        hne (Fin.castLE_injective (Nat.le_add_left K N) (σ.injective (heq.trans hk₀.symm)))
      simp [hneq]
    · simp
  · simp only [hex, ↓reduceIte]; push Not at hex
    exact (Finset.sum_eq_zero fun k _ ↦ by simp [hex k]).symm

/-- Equivalence with the `∑_{k=1}^K P_{σ, k, i} = 1` extraction criterion. -/
lemma mem_permToAssortment_iff_sum_permMatrix {K : ℕ}
    (σ : Equiv.Perm (Fin (N + K))) (i : Fin N) :
    i ∈ permToAssortment σ ↔ ∑ k : Fin K,
      (σ.permMatrix ℝ) (Fin.castLE (Nat.le_add_left K N) k) (Fin.castAdd K i) = 1 := by
  rw [← indicatorVec_permToAssortment_eq_sum_permMatrix, indicatorVec_apply]
  split_ifs with h <;> simp [h]

/-- Every permutation induces an assortment of cardinality at most `K`. -/
lemma card_permToAssortment_le {K : ℕ} (σ : Equiv.Perm (Fin (N + K))) :
    (permToAssortment σ).card ≤ K := by
  have hreal : ((permToAssortment σ).card : ℝ) ≤ (K : ℝ) := by
    rw [← sum_indicatorVec]
    simp only [indicatorVec_permToAssortment_eq_sum_permMatrix]; rw [Finset.sum_comm]
    have hds := permMatrix_mem_doublyStochastic (R := ℝ) (σ := σ)
    have hrow : ∀ k : Fin K, ∑ i : Fin N,
        (σ.permMatrix ℝ) (Fin.castLE (Nat.le_add_left K N) k) (Fin.castAdd K i) ≤ 1 := fun k ↦ by
      have hsum1 := sum_row_of_mem_doublyStochastic hds (Fin.castLE (Nat.le_add_left K N) k)
      rw [Fin.sum_univ_add] at hsum1
      have hnn : 0 ≤ ∑ r : Fin K,
          (σ.permMatrix ℝ) (Fin.castLE (Nat.le_add_left K N) k) (Fin.natAdd N r) :=
        Finset.sum_nonneg fun _ _ ↦ nonneg_of_mem_doublyStochastic hds
      linarith
    exact (Finset.sum_le_sum fun k _ ↦ hrow k).trans_eq (by simp)
  exact_mod_cast hreal

private noncomputable def bvnPermPMF {K : ℕ} (hN : 0 < N) (hK : 0 < K) {x : Fin N → ℝ}
    (hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxK : ∑ i : Fin N, x i ≤ (K : ℝ)) :
    PMF (Equiv.Perm (Fin (N + K))) :=
  let hw := bvnPermWeights_spec hN hK hx01 hxK
  PMF.ofFintype (fun σ ↦ ENNReal.ofReal (bvnPermWeights hN hK hx01 hxK σ))
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦ hw.1 σ), hw.2.1, ENNReal.ofReal_one])

/-- Probability mass function over `Finset (Fin N)` returned by BvN assortment sampling for
`x ∈ [0, 1]^N` with `∑ i, x i ≤ K`. -/
noncomputable def sampleAssortmentPMF (K : ℕ) (x : Fin N → ℝ)
    (hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxK : ∑ i : Fin N, x i ≤ (K : ℝ)) :
    PMF (Finset (Fin N)) :=
  if h : 0 < N ∧ 0 < K then (bvnPermPMF h.1 h.2 hx01 hxK).map permToAssortment else PMF.pure ∅

private lemma sampleAssortmentPMF_def (K : ℕ) (x : Fin N → ℝ)
    (hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxK : ∑ i : Fin N, x i ≤ (K : ℝ)) :
    sampleAssortmentPMF K x hx01 hxK =
      if h : 0 < N ∧ 0 < K then (bvnPermPMF h.1 h.2 hx01 hxK).map permToAssortment
      else PMF.pure ∅ := by rfl

/-- Every assortment in the support of `sampleAssortmentPMF` has cardinality at most `K`. -/
theorem sampleAssortmentPMF_card_le (K : ℕ) (x : Fin N → ℝ)
    (hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxK : ∑ i : Fin N, x i ≤ (K : ℝ))
    {S : Finset (Fin N)} (hS : S ∈ (sampleAssortmentPMF K x hx01 hxK).support) :
    S.card ≤ K := by
  rw [sampleAssortmentPMF_def] at hS; split_ifs at hS with h
  · rw [PMF.mem_support_map_iff] at hS; rcases hS with ⟨σ, _, rfl⟩
    exact card_permToAssortment_le σ
  · rw [PMF.mem_support_pure_iff] at hS; subst hS; exact Nat.zero_le K

/-- Almost-sure `ℓ₁` capacity bound `‖z‖₁ ≤ K` for `sampleAssortmentPMF`. -/
theorem sampleAssortmentPMF_sum_indicatorVec_le (K : ℕ) (x : Fin N → ℝ)
    (hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxK : ∑ i : Fin N, x i ≤ (K : ℝ))
    {S : Finset (Fin N)} (hS : S ∈ (sampleAssortmentPMF K x hx01 hxK).support) :
    ∑ i : Fin N, indicatorVec S i ≤ (K : ℝ) := by
  rw [sum_indicatorVec]; exact_mod_cast sampleAssortmentPMF_card_le K x hx01 hxK hS

/-- Total real probability mass of `sampleAssortmentPMF` over `Finset (Fin N)` equals `1`. -/
theorem sampleAssortmentPMF_sum_toReal (K : ℕ) (x : Fin N → ℝ)
    (hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxK : ∑ i : Fin N, x i ≤ (K : ℝ)) :
    ∑ S : Finset (Fin N), ((sampleAssortmentPMF K x hx01 hxK) S).toReal = 1 := by
  set p := sampleAssortmentPMF K x hx01 hxK
  have htsum : ∑ S : Finset (Fin N), p S = 1 := by simpa [tsum_fintype] using p.tsum_coe
  rw [← ENNReal.toReal_sum (fun S _ ↦ p.apply_ne_top S), htsum, ENNReal.toReal_one]

/-- Unbiased marginal expectation `𝔼[z_i] = x_i` of `sampleAssortmentPMF` for all `i ∈ Fin N`. -/
theorem sampleAssortmentPMF_expect_indicatorVec (K : ℕ) (x : Fin N → ℝ)
    (hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxK : ∑ i : Fin N, x i ≤ (K : ℝ)) (i : Fin N) :
    ∑ S : Finset (Fin N), ((sampleAssortmentPMF K x hx01 hxK) S).toReal * indicatorVec S i =
      x i := by
  rw [sampleAssortmentPMF_def]; split_ifs with h
  · obtain ⟨hN, hK⟩ := h
    set w := bvnPermWeights hN hK hx01 hxK
    obtain ⟨hw0, _, hwM⟩ := bvnPermWeights_spec hN hK hx01 hxK
    have htoReal : ∀ S : Finset (Fin N),
        (((bvnPermPMF hN hK hx01 hxK).map permToAssortment) S).toReal =
          ∑ σ : Equiv.Perm (Fin (N + K)), if S = permToAssortment σ then w σ else 0 := fun S ↦ by
      rw [PMF.map_apply, tsum_fintype]; simp only [bvnPermPMF, PMF.ofFintype_apply]
      rw [ENNReal.toReal_sum (fun σ _ ↦ by split_ifs <;> simp)]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      split_ifs
      · exact ENNReal.toReal_ofReal (hw0 σ)
      · simp
    have hlhs : (∑ S : Finset (Fin N),
        (((bvnPermPMF hN hK hx01 hxK).map permToAssortment) S).toReal * indicatorVec S i) =
        ∑ S : Finset (Fin N), ∑ σ : Equiv.Perm (Fin (N + K)),
          (if S = permToAssortment σ then w σ else 0) * indicatorVec S i :=
      Finset.sum_congr rfl fun S _ ↦ by rw [htoReal S, Finset.sum_mul]
    rw [hlhs, Finset.sum_comm]
    have hcollapse : ∀ σ : Equiv.Perm (Fin (N + K)),
        (∑ S : Finset (Fin N), (if S = permToAssortment σ then w σ else 0) * indicatorVec S i) =
        w σ * indicatorVec (permToAssortment σ) i := fun σ ↦ by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hcollapse, indicatorVec_permToAssortment_eq_sum_permMatrix, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hmat : ∀ k : Fin K,
        (∑ σ : Equiv.Perm (Fin (N + K)),
          w σ * (σ.permMatrix ℝ) (Fin.castLE (Nat.le_add_left K N) k) (Fin.castAdd K i)) =
        assortmentDoublyStochastic K x
          (Fin.castLE (Nat.le_add_left K N) k) (Fin.castAdd K i) := fun k ↦ by
      rw [← hwM]; simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, w]
    simp only [hmat, assortmentDoublyStochastic_apply, Fin.val_castLE, Fin.is_lt, ↓reduceIte,
      extendFluidVec_castAdd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ (x i) (Nat.cast_ne_zero.mpr hK.ne')
  · have hNpos : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i
    have hK0 : K = 0 := by omega
    subst hK0
    have hsum0 : ∑ r : Fin N, x r = 0 :=
      le_antisymm (by simpa using hxK) (Finset.sum_nonneg fun r _ ↦ (hx01 r).1)
    rw [(Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ (hx01 r).1).mp hsum0 i (Finset.mem_univ i)]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    by_cases hS : S = ∅
    · subst hS; simp [indicatorVec_apply]
    · simp [PMF.pure_apply, hS]

/-- Linearity of expectation over `sampleAssortmentPMF`: `𝔼[∑_{i ∈ S} c_i] = ∑_i c_i x_i`. -/
theorem sampleAssortmentPMF_expect_sum (K : ℕ) (x : Fin N → ℝ)
    (hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxK : ∑ i : Fin N, x i ≤ (K : ℝ)) (c : Fin N → ℝ) :
    ∑ S : Finset (Fin N), ((sampleAssortmentPMF K x hx01 hxK) S).toReal * (∑ i ∈ S, c i) =
      ∑ i : Fin N, c i * x i := by
  have hrew : ∀ S : Finset (Fin N), ∑ i ∈ S, c i = ∑ i : Fin N, c i * indicatorVec S i :=
    fun S ↦ by simp [indicatorVec_apply, mul_ite, Finset.sum_ite_mem]
  simp only [hrew, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← sampleAssortmentPMF_expect_indicatorVec K x hx01 hxK i, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ ↦ by ring

/-- Almost-sure hard capacity `|S| ≤ K` (`‖z‖₁ ≤ K`) and exact marginal unbiasedness
`𝔼[z_i] = x_i` for the BvN assortment sampling routine. -/
theorem prop_sampling_fluid (K : ℕ) (x : Fin N → ℝ)
    (hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxK : ∑ i : Fin N, x i ≤ (K : ℝ)) :
    (∀ S ∈ (sampleAssortmentPMF K x hx01 hxK).support,
      S.card ≤ K ∧ ∑ i : Fin N, indicatorVec S i ≤ (K : ℝ)) ∧
    (∀ i : Fin N,
      ∑ S : Finset (Fin N),
        ((sampleAssortmentPMF K x hx01 hxK) S).toReal * indicatorVec S i = x i) :=
  ⟨fun _ hS ↦ ⟨sampleAssortmentPMF_card_le K x hx01 hxK hS,
      sampleAssortmentPMF_sum_indicatorVec_le K x hx01 hxK hS⟩,
    sampleAssortmentPMF_expect_indicatorVec K x hx01 hxK⟩

end AssortmentSampling

section ReducedBvN

variable {N : ℕ}

/-- Subset of `Fin N` of cardinality `K` consisting of the first `K` indices in stable
descending order of `y`. -/
noncomputable def topKFinset (K : ℕ) (hKN : K ≤ N) (y : Fin N → ℝ) : Finset (Fin N) :=
  (Finset.univ : Finset (Fin K)).map
    ⟨fun k ↦ Tuple.sortDesc y (Fin.castLE hKN k),
      (Tuple.sortDesc y).injective.comp (Fin.castLE_injective hKN)⟩

lemma topKFinset_def (K : ℕ) (hKN : K ≤ N) (y : Fin N → ℝ) :
    topKFinset K hKN y = (Finset.univ : Finset (Fin K)).map
      ⟨fun k ↦ Tuple.sortDesc y (Fin.castLE hKN k),
        (Tuple.sortDesc y).injective.comp (Fin.castLE_injective hKN)⟩ := by rfl

@[simp]
lemma topKFinset_card (K : ℕ) (hKN : K ≤ N) (y : Fin N → ℝ) :
    (topKFinset K hKN y).card = K := by simp [topKFinset_def]

lemma mem_topKFinset_iff (K : ℕ) (hKN : K ≤ N) (y : Fin N → ℝ) (i : Fin N) :
    i ∈ topKFinset K hKN y ↔ (((Tuple.sortDesc y).symm i : Fin N) : ℕ) < K := by
  rw [topKFinset_def, Finset.mem_map]
  exact ⟨by rintro ⟨k, _, rfl⟩; simp [k.isLt],
    fun hi ↦ ⟨⟨(Tuple.sortDesc y).symm i, hi⟩, Finset.mem_univ _, by simp⟩⟩

/-- Every selected element in `topKFinset K hKN y` dominates every unselected element. -/
lemma topKFinset_ge_of_notMem (K : ℕ) (hKN : K ≤ N) (y : Fin N → ℝ)
    {i j : Fin N} (hi : i ∈ topKFinset K hKN y) (hj : j ∉ topKFinset K hKN y) :
    y j ≤ y i := by
  rw [mem_topKFinset_iff] at hi hj
  have hle : (Tuple.sortDesc y).symm i ≤ (Tuple.sortDesc y).symm j := by
    rw [Fin.le_iff_val_le_val]; omega
  simpa [Function.comp_apply] using Tuple.antitone_sortDesc y hle

/-- Step weight `α_ℓ = (min_{i ∈ S_ℓ} y_i) ⊓ (min_{i ∈ S_ℓᶜ} ȳ_i)` of the reduced BvN loop. -/
noncomputable def reducedBvnAlpha (K : ℕ) (hK0 : 0 < K) (hKN : K < N)
    (y yBar : Fin N → ℝ) : ℝ :=
  let S := topKFinset K hKN.le y
  have hS : S.Nonempty := Finset.card_pos.mp (by rw [topKFinset_card]; exact hK0)
  have hSc : Sᶜ.Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_compl, topKFinset_card, Fintype.card_fin]; omega)
  (S.inf' hS y) ⊓ (Sᶜ.inf' hSc yBar)

lemma reducedBvnAlpha_def (K : ℕ) (hK0 : 0 < K) (hKN : K < N) (y yBar : Fin N → ℝ) :
    reducedBvnAlpha K hK0 hKN y yBar =
      let S := topKFinset K hKN.le y
      have hS : S.Nonempty := Finset.card_pos.mp (by rw [topKFinset_card]; exact hK0)
      have hSc : Sᶜ.Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_compl, topKFinset_card, Fintype.card_fin]; omega)
      (S.inf' hS y) ⊓ (Sᶜ.inf' hSc yBar) := by rfl

/-- Fuel-bounded loop extracting `(α_ℓ, S_ℓ)` pairs by sorting current residuals `y` until
`y_i = ȳ_i = 0` for all `i`. -/
noncomputable def reducedBvnLoop (K : ℕ) (hK0 : 0 < K) (hKN : K < N) :
    ℕ → (Fin N → ℝ) → (Fin N → ℝ) → List (ℝ × Finset (Fin N))
  | 0, _, _ => []
  | fuel + 1, y, yBar =>
    @ite _ (∀ i : Fin N, y i = 0 ∧ yBar i = 0) (Classical.propDecidable _) []
      (let S := topKFinset K hKN.le y
       let α := reducedBvnAlpha K hK0 hKN y yBar
       let y' : Fin N → ℝ := fun i ↦ if i ∈ S then y i - α else y i
       let yBar' : Fin N → ℝ := fun i ↦ if i ∈ S then yBar i else yBar i - α
       (α, S) :: reducedBvnLoop K hK0 hKN fuel y' yBar')

/-- Reduced Birkhoff–von Neumann convex decomposition of `x ∈ (0, 1)^N` (`∑ x_i = K`) into at
most `N` assortments of cardinality `K`, sorting by current residual `y` at each step. -/
noncomputable def reducedBvnDecomp (K : ℕ) (hK0 : 0 < K) (hKN : K < N)
    (x : Fin N → ℝ) : List (ℝ × Finset (Fin N)) :=
  reducedBvnLoop K hK0 hKN N x (fun i ↦ 1 - x i)

lemma reducedBvnDecomp_def (K : ℕ) (hK0 : 0 < K) (hKN : K < N) (x : Fin N → ℝ) :
    reducedBvnDecomp K hK0 hKN x = reducedBvnLoop K hK0 hKN N x (fun i ↦ 1 - x i) := by rfl

private noncomputable def bvnZeroSet (v : Fin N → ℝ) : Finset (Fin N) :=
  @Finset.filter _ (fun i : Fin N ↦ v i = 0) (Classical.decPred _) Finset.univ

@[simp]
private lemma mem_bvnZeroSet {v : Fin N → ℝ} {i : Fin N} : i ∈ bvnZeroSet v ↔ v i = 0 := by
  simp [bvnZeroSet]

private noncomputable def bvnZeroCount (y yBar : Fin N → ℝ) : ℕ :=
  (bvnZeroSet y).card + (bvnZeroSet yBar).card

private lemma pos_on_topK_and_compl {K : ℕ} (hK0 : 0 < K) (hKN : K < N)
    {y yBar : Fin N → ℝ} {R : ℝ} (hR : 0 < R) (hy0 : ∀ i, 0 ≤ y i) (hyB0 : ∀ i, 0 ≤ yBar i)
    (hsumR : ∀ i, y i + yBar i = R) (hsumY : ∑ i : Fin N, y i = (K : ℝ) * R) :
    (∀ i ∈ topKFinset K hKN.le y, 0 < y i) ∧ (∀ j ∈ (topKFinset K hKN.le y)ᶜ, 0 < yBar j) := by
  set S := topKFinset K hKN.le y
  have hy_le_R : ∀ i, y i ≤ R := fun i ↦ by linarith [hsumR i, hyB0 i]
  refine ⟨fun i₀ hi₀ ↦ ?_, fun j₀ hj₀ ↦ ?_⟩
  · by_contra hle
    have hyi0 : y i₀ = 0 := le_antisymm (not_lt.mp hle) (hy0 i₀)
    have hcompl_sum : ∑ j ∈ Sᶜ, y j = 0 := Finset.sum_eq_zero fun j hj ↦
      le_antisymm ((topKFinset_ge_of_notMem K hKN.le y hi₀
        (Finset.mem_compl.mp hj)).trans_eq hyi0) (hy0 j)
    have hsplit := (Finset.sum_add_sum_compl S y).symm
    have hS_sum : ∑ i ∈ S, y i ≤ ((K : ℝ) - 1) * R := by
      rw [← Finset.sum_erase_add S y hi₀, hyi0, add_zero]
      calc ∑ i ∈ S.erase i₀, y i ≤ ∑ _i ∈ S.erase i₀, R := Finset.sum_le_sum fun i _ ↦ hy_le_R i
        _ = ((K : ℝ) - 1) * R := by
            simp [S, Finset.card_erase_of_mem hi₀, topKFinset_card, Nat.cast_sub hK0]
    linarith
  · by_contra hle
    have hyj0 : y j₀ = R := by linarith [hsumR j₀, le_antisymm (not_lt.mp hle) (hyB0 j₀)]
    have hS_eq_R : ∀ i ∈ S, y i = R := fun i hi ↦ le_antisymm (hy_le_R i)
      (hyj0 ▸ topKFinset_ge_of_notMem K hKN.le y hi (Finset.mem_compl.mp hj₀))
    have hsplit := (Finset.sum_add_sum_compl S y).symm
    have hS_sum : ∑ i ∈ S, y i = (K : ℝ) * R :=
      (Finset.sum_congr rfl hS_eq_R).trans (by simp [S, topKFinset_card])
    have hSc_ge : R ≤ ∑ j ∈ Sᶜ, y j := hyj0 ▸ Finset.single_le_sum (fun j _ ↦ hy0 j) hj₀
    linarith

private lemma bvnZeroCount_le_and_ne {K : ℕ} (hKN : K < N) {y yBar : Fin N → ℝ} {R : ℝ}
    (hR : 0 < R) (hy0 : ∀ i, 0 ≤ y i) (hyB0 : ∀ i, 0 ≤ yBar i)
    (hsumR : ∀ i, y i + yBar i = R) (hsumY : ∑ i : Fin N, y i = (K : ℝ) * R) :
    bvnZeroCount y yBar ≤ N ∧ bvnZeroCount y yBar ≠ N - 1 := by
  classical
  have hdisj : Disjoint (bvnZeroSet y) (bvnZeroSet yBar) := Finset.disjoint_left.mpr
    fun i hiA hiB ↦ by rw [mem_bvnZeroSet] at hiA hiB; linarith [hsumR i]
  have hZ : bvnZeroCount y yBar = (bvnZeroSet y ∪ bvnZeroSet yBar).card :=
    (Finset.card_union_of_disjoint hdisj).symm
  refine ⟨hZ ▸ by simpa using Finset.card_le_univ (bvnZeroSet y ∪ bvnZeroSet yBar), ?_⟩
  rw [hZ]; intro hcard
  have hcompl_card : (bvnZeroSet y ∪ bvnZeroSet yBar)ᶜ.card = 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hcard]; omega
  obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hcompl_card
  have hi₀_not : i₀ ∉ bvnZeroSet y ∪ bvnZeroSet yBar :=
    Finset.mem_compl.mp (hi₀_eq ▸ Finset.mem_singleton_self i₀)
  let m : ℕ := ∑ i ∈ Finset.univ.erase i₀, if y i = 0 then 0 else 1
  have herase_sum : ∑ i ∈ Finset.univ.erase i₀, y i = (m : ℝ) * R := by
    have hterm : ∀ i ∈ Finset.univ.erase i₀,
        y i = ((if y i = 0 then (0 : ℕ) else 1 : ℕ) : ℝ) * R := fun i hi ↦ by
      by_cases hyz : y i = 0
      · simp [hyz]
      · have hiAB : i ∈ bvnZeroSet y ∪ bvnZeroSet yBar := by
          by_contra hnot
          have : i ∈ (bvnZeroSet y ∪ bvnZeroSet yBar)ᶜ := Finset.mem_compl.mpr hnot
          rw [hi₀_eq, Finset.mem_singleton] at this
          exact Finset.ne_of_mem_erase hi this
        rw [Finset.mem_union, mem_bvnZeroSet, mem_bvnZeroSet] at hiAB
        have hyR : y i = R := by linarith [hsumR i, hiAB.resolve_left hyz]
        simp [hyR, hR.ne']
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]; simp [m]
  have htot := Finset.add_sum_erase Finset.univ y (Finset.mem_univ i₀)
  rw [herase_sum, hsumY] at htot
  have hyi0_eq : y i₀ = ((K : ℝ) - (m : ℝ)) * R := by linarith
  rw [Finset.mem_union, not_or, mem_bvnZeroSet, mem_bvnZeroSet] at hi₀_not
  have hyi0_pos : 0 < y i₀ := lt_of_le_of_ne (hy0 i₀) (Ne.symm hi₀_not.1)
  have hyBi0_pos : 0 < yBar i₀ := lt_of_le_of_ne (hyB0 i₀) (Ne.symm hi₀_not.2)
  have hm_lt_K : m < K := by
    exact_mod_cast sub_pos.mp (pos_of_mul_pos_left (hyi0_eq ▸ hyi0_pos) hR.le)
  have hK_lt_m1 : K < m + 1 := by
    have hlt : ((K : ℝ) - (m : ℝ)) * R < 1 * R := by linarith [hsumR i₀]
    have : (K : ℝ) < (m : ℝ) + 1 := by linarith [lt_of_mul_lt_mul_right hlt hR.le]
    exact_mod_cast this
  omega

private lemma reducedBvnStep_preserves {K : ℕ} (hK0 : 0 < K) (hKN : K < N)
    {y yBar : Fin N → ℝ} {R : ℝ} (hR : 0 < R) (hy0 : ∀ i, 0 ≤ y i) (hyB0 : ∀ i, 0 ≤ yBar i)
    (hsumR : ∀ i, y i + yBar i = R) (hsumY : ∑ i : Fin N, y i = (K : ℝ) * R) :
    let S := topKFinset K hKN.le y
    let α := reducedBvnAlpha K hK0 hKN y yBar
    let y' : Fin N → ℝ := fun i ↦ if i ∈ S then y i - α else y i
    let yBar' : Fin N → ℝ := fun i ↦ if i ∈ S then yBar i else yBar i - α
    0 < α ∧ α ≤ R ∧ (∀ i, 0 ≤ y' i) ∧ (∀ i, 0 ≤ yBar' i) ∧
      (∀ i, y' i + yBar' i = R - α) ∧ (∑ i : Fin N, y' i = (K : ℝ) * (R - α)) ∧
      bvnZeroCount y yBar + 1 ≤ bvnZeroCount y' yBar' := by
  set S := topKFinset K hKN.le y
  set α := reducedBvnAlpha K hK0 hKN y yBar
  set y' : Fin N → ℝ := fun i ↦ if i ∈ S then y i - α else y i
  set yBar' : Fin N → ℝ := fun i ↦ if i ∈ S then yBar i else yBar i - α
  have hS : S.Nonempty := Finset.card_pos.mp (by rw [topKFinset_card]; exact hK0)
  have hSc : Sᶜ.Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_compl, topKFinset_card, Fintype.card_fin]; omega)
  obtain ⟨hS_pos, hSc_pos⟩ := pos_on_topK_and_compl hK0 hKN hR hy0 hyB0 hsumR hsumY
  have hα_eq : α = (S.inf' hS y) ⊓ (Sᶜ.inf' hSc yBar) := by rfl
  have hα_pos : 0 < α := by
    rw [hα_eq, lt_inf_iff, Finset.lt_inf'_iff, Finset.lt_inf'_iff]; exact ⟨hS_pos, hSc_pos⟩
  have hy'0 : ∀ i, 0 ≤ y' i := fun i ↦ by
    dsimp [y']; split_ifs with hi
    · exact sub_nonneg.mpr (by rw [hα_eq]; exact inf_le_left.trans (Finset.inf'_le y hi))
    · exact hy0 i
  have hyB'0 : ∀ i, 0 ≤ yBar' i := fun i ↦ by
    dsimp [yBar']; split_ifs with hi
    · exact hyB0 i
    · exact sub_nonneg.mpr (by
        rw [hα_eq]; exact inf_le_right.trans (Finset.inf'_le yBar (Finset.mem_compl.mpr hi)))
  have hsumR' : ∀ i, y' i + yBar' i = R - α := fun i ↦ by
    dsimp [y', yBar']; split_ifs <;> linarith [hsumR i]
  have ⟨i₀, _⟩ := hS
  have hsumY' : ∑ i : Fin N, y' i = (K : ℝ) * (R - α) := by
    rw [← Finset.sum_add_sum_compl S y']
    have h1 : ∑ i ∈ S, y' i = (∑ i ∈ S, y i) - (K : ℝ) * α := by
      have hc : ∑ i ∈ S, y' i = ∑ i ∈ S, (y i - α) :=
        Finset.sum_congr rfl fun i hi ↦ by simp [y', hi]
      rw [hc, Finset.sum_sub_distrib]; simp [S]
    have h2 : ∑ i ∈ Sᶜ, y' i = ∑ i ∈ Sᶜ, y i :=
      Finset.sum_congr rfl fun i hi ↦ by simp [y', Finset.mem_compl.mp hi]
    linarith [Finset.sum_add_sum_compl S y]
  refine ⟨hα_pos, by linarith [hy'0 i₀, hyB'0 i₀, hsumR' i₀], hy'0, hyB'0, hsumR', hsumY', ?_⟩
  have hA_sub : bvnZeroSet y ⊆ bvnZeroSet y' := fun i hi ↦ by
    rw [mem_bvnZeroSet] at hi ⊢
    have hnotS : i ∉ S := fun hiS ↦ (hS_pos i hiS).ne' hi
    simp [y', hnotS, hi]
  have hB_sub : bvnZeroSet yBar ⊆ bvnZeroSet yBar' := fun i hi ↦ by
    rw [mem_bvnZeroSet] at hi ⊢
    have hiS : i ∈ S := by
      by_contra hnotS; exact (hSc_pos i (Finset.mem_compl.mpr hnotS)).ne' hi
    simp [yBar', hiS, hi]
  change (bvnZeroSet y).card + (bvnZeroSet yBar).card + 1 ≤
    (bvnZeroSet y').card + (bvnZeroSet yBar').card
  by_cases hcmp : S.inf' hS y ≤ Sᶜ.inf' hSc yBar
  · obtain ⟨iStar, hiStarS, hiStarEq⟩ := Finset.exists_mem_eq_inf' hS y
    have hα_left : α = y iStar := by rw [hα_eq, inf_eq_left.mpr hcmp, hiStarEq]
    have hA_lt := Finset.card_lt_card ⟨hA_sub, fun hsub ↦ by
      have hm : iStar ∈ bvnZeroSet y' := mem_bvnZeroSet.mpr (by simp [y', hiStarS, hα_left])
      exact (hS_pos iStar hiStarS).ne' (mem_bvnZeroSet.mp (hsub hm))⟩
    have hB_le := Finset.card_le_card hB_sub; omega
  · obtain ⟨jStar, hjStarSc, hjStarEq⟩ := Finset.exists_mem_eq_inf' hSc yBar
    have hα_right : α = yBar jStar := by
      rw [hα_eq, inf_eq_right.mpr (le_of_not_ge hcmp), hjStarEq]
    have hnotS : jStar ∉ S := Finset.mem_compl.mp hjStarSc
    have hB_lt := Finset.card_lt_card ⟨hB_sub, fun hsub ↦ by
      have hm : jStar ∈ bvnZeroSet yBar' := mem_bvnZeroSet.mpr (by simp [yBar', hnotS, hα_right])
      exact (hSc_pos jStar hjStarSc).ne' (mem_bvnZeroSet.mp (hsub hm))⟩
    have hA_le := Finset.card_le_card hA_sub; omega

private lemma reducedBvnLoop_spec {K : ℕ} (hK0 : 0 < K) (hKN : K < N) :
    ∀ (fuel : ℕ) (y yBar : Fin N → ℝ) (R : ℝ), 0 ≤ R → (∀ i, 0 ≤ y i) → (∀ i, 0 ≤ yBar i) →
      (∀ i, y i + yBar i = R) → (∑ i : Fin N, y i = (K : ℝ) * R) →
      (0 < R → N + 1 ≤ fuel + (if bvnZeroCount y yBar < N - 1 then bvnZeroCount y yBar + 1
        else bvnZeroCount y yBar)) →
      let L := reducedBvnLoop K hK0 hKN fuel y yBar
      L.length ≤ fuel ∧ (∀ p ∈ L, 0 < p.1 ∧ p.2.card = K) ∧
        (L.map Prod.fst).sum = R ∧
        (∀ i : Fin N, (L.map fun p ↦ p.1 * indicatorVec p.2 i).sum = y i)
  | 0, y, yBar, R, hR0, hy0, hyB0, hsumR, hsumY, hfuel => by
    have hR_eq0 : R = 0 := by
      by_contra hne
      have hRpos : 0 < R := lt_of_le_of_ne hR0 (Ne.symm hne)
      obtain ⟨hZle, _⟩ := bvnZeroCount_le_and_ne hKN hRpos hy0 hyB0 hsumR hsumY
      have hf := hfuel hRpos; split_ifs at hf <;> omega
    have hy_eq0 : ∀ i, y i = 0 := fun i ↦ by linarith [hy0 i, hyB0 i, hsumR i, hR_eq0]
    simp [reducedBvnLoop, hR_eq0, hy_eq0]
  | fuel + 1, y, yBar, R, hR0, hy0, hyB0, hsumR, hsumY, hfuel => by
    dsimp only [reducedBvnLoop]; split_ifs with hterm
    · have i₀ : Fin N := ⟨0, by omega⟩
      have hR_eq0 : R = 0 := by
        have h0 := hsumR i₀; rw [(hterm i₀).1, (hterm i₀).2, add_zero] at h0; exact h0.symm
      exact ⟨Nat.zero_le _, by simp, by simp [hR_eq0], fun i ↦ by simp [(hterm i).1]⟩
    · have hRpos : 0 < R := lt_of_le_of_ne hR0 (Ne.symm fun h0 ↦ hterm fun i ↦ by
        have hs : y i + yBar i = 0 := (hsumR i).trans h0
        exact ⟨by linarith [hy0 i, hyB0 i], by linarith [hy0 i, hyB0 i]⟩)
      obtain ⟨hα_pos, hα_le_R, hy'0, hyB'0, hsumR', hsumY', hZ_step⟩ :=
        reducedBvnStep_preserves hK0 hKN hRpos hy0 hyB0 hsumR hsumY
      set S := topKFinset K hKN.le y
      set α := reducedBvnAlpha K hK0 hKN y yBar
      set y' : Fin N → ℝ := fun i ↦ if i ∈ S then y i - α else y i
      set yBar' : Fin N → ℝ := fun i ↦ if i ∈ S then yBar i else yBar i - α
      have hfuel' : 0 < R - α → N + 1 ≤ fuel +
          (if bvnZeroCount y' yBar' < N - 1 then bvnZeroCount y' yBar' + 1
           else bvnZeroCount y' yBar') := fun hR'pos ↦ by
        obtain ⟨hZle, hZne⟩ := bvnZeroCount_le_and_ne hKN hRpos hy0 hyB0 hsumR hsumY
        obtain ⟨hZ'le, hZ'ne⟩ := bvnZeroCount_le_and_ne hKN hR'pos hy'0 hyB'0 hsumR' hsumY'
        have hf := hfuel hRpos; split_ifs at hf ⊢ <;> omega
      obtain ⟨hlen, hmem, hsum_fst, hsum_ind⟩ := reducedBvnLoop_spec hK0 hKN fuel y' yBar'
        (R - α) (sub_nonneg.mpr hα_le_R) hy'0 hyB'0 hsumR' hsumY' hfuel'
      refine ⟨Nat.succ_le_succ hlen, fun p hp ↦ ?_, ?_, fun i ↦ ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨hα_pos, topKFinset_card K hKN.le y⟩
        · exact hmem p hp'
      · simp only [List.map_cons, List.sum_cons, hsum_fst]; ring
      · rw [List.map_cons, List.sum_cons, hsum_ind i]
        simp only [indicatorVec_apply, y']; split_ifs <;> ring

/-- Termination in at most `N` steps and exact convex-combination guarantee for
`reducedBvnDecomp`. -/
theorem reducedBvnDecomp_spec {K : ℕ} (hK0 : 0 < K) (hKN : K < N)
    (x : Fin N → ℝ) (hx : ∀ i, 0 < x i ∧ x i < 1) (hsum : ∑ i : Fin N, x i = (K : ℝ)) :
    let decomp := reducedBvnDecomp K hK0 hKN x
    decomp.length ≤ N ∧ (∀ p ∈ decomp, 0 < p.1 ∧ p.1 ≤ 1 ∧ p.2.card = K) ∧
      (decomp.map Prod.fst).sum = 1 ∧
      (∀ i : Fin N, (decomp.map fun p ↦ p.1 * indicatorVec p.2 i).sum = x i) := by
  have hy0 : ∀ i, 0 ≤ x i := fun i ↦ (hx i).1.le
  have hyB0 : ∀ i, 0 ≤ 1 - x i := fun i ↦ sub_nonneg.mpr (hx i).2.le
  have hZ0 : bvnZeroCount x (fun i ↦ 1 - x i) = 0 := by
    have hA : bvnZeroSet x = ∅ := by ext i; simp [(hx i).1.ne']
    have hB : bvnZeroSet (fun i ↦ 1 - x i) = ∅ := by ext i; simp [sub_ne_zero.mpr (hx i).2.ne']
    change (bvnZeroSet x).card + (bvnZeroSet (fun i ↦ 1 - x i)).card = 0
    rw [hA, hB]; rfl
  have hfuel : (0 : ℝ) < 1 → N + 1 ≤ N +
      (if bvnZeroCount x (fun i ↦ 1 - x i) < N - 1 then bvnZeroCount x (fun i ↦ 1 - x i) + 1
       else bvnZeroCount x (fun i ↦ 1 - x i)) := fun _ ↦ by
    rw [hZ0]; have hN2 : 0 < N - 1 := by omega
    simp only [hN2, ↓reduceIte]; omega
  obtain ⟨hlen, hmem, hsum1, hind⟩ := reducedBvnLoop_spec hK0 hKN N x (fun i ↦ 1 - x i) 1
    zero_le_one hy0 hyB0 (fun i ↦ by ring) (by rw [mul_one, hsum]) hfuel
  rw [reducedBvnDecomp_def]
  refine ⟨hlen, fun p hp ↦ ⟨(hmem p hp).1, ?_, (hmem p hp).2⟩, hsum1, hind⟩
  rw [← hsum1]
  exact List.single_le_sum (fun r hr ↦ by
    rcases List.mem_map.mp hr with ⟨q, hq, rfl⟩; exact (hmem q hq).1.le) p.1
    (List.mem_map_of_mem hp)

/-- Concrete fractional vector `x = (4/5, 7/10, 1/2)` (`N = 3, K = 2`) witnessing the step-2
failure of static-`x` top-`K` selection. -/
noncomputable def staticBvnCounterexampleVec : Fin 3 → ℝ := ![4 / 5, 7 / 10, 1 / 2]

lemma staticBvnCounterexampleVec_def :
    staticBvnCounterexampleVec = ![4 / 5, 7 / 10, 1 / 2] := by rfl

private lemma finset_inf'_eq_of_eq {α β : Type*} [SemilatticeInf β] {s t : Finset α}
    (hs : s.Nonempty) (ht : t.Nonempty) (h : s = t) (f : α → β) :
    s.inf' hs f = t.inf' ht f := by subst h; rfl

/-- Concrete counterexample on `N = 3, K = 2, x = (4/5, 7/10, 1/2)` refuting static selection
of `S_ℓ` by the initial `x_i` values: after step 1 (`α₁ = 1/2`), `y₁ 2 = 1/2 > 0`, yet on step 2
under static `S_static = {0, 1}` the positive-`ȳ` filter set `{i ∈ S_staticᶜ | 0 < ȳ₁ i}` is
empty, subtracting `min_{i ∈ S_static} y₁ i = 1/5` drives `ȳ₂ 2 = -1/5 < 0`, and no linear
combination of `indicatorVec S_static` can recover `x 2 = 1/2`. -/
theorem reducedBvn_static_x_counterexample :
    let x := staticBvnCounterexampleVec
    let S_static := topKFinset 2 (by decide) x
    let hS_ne : S_static.Nonempty := Finset.card_pos.mp (by rw [topKFinset_card]; decide)
    let α₁ := reducedBvnAlpha 2 (by decide) (by decide) x (fun i ↦ 1 - x i)
    let y₁ : Fin 3 → ℝ := fun i ↦ if i ∈ S_static then x i - α₁ else x i
    let yBar₁ : Fin 3 → ℝ := fun i ↦ if i ∈ S_static then (1 - x i) else (1 - x i) - α₁
    ((∀ i : Fin 3, 0 < x i ∧ x i < 1) ∧ ∑ i : Fin 3, x i = (2 : ℝ)) ∧
      S_static = ({0, 1} : Finset (Fin 3)) ∧ α₁ = 1 / 2 ∧ y₁ 2 = 1 / 2 ∧
      (S_staticᶜ.filter fun i : Fin 3 ↦ 0 < yBar₁ i) = ∅ ∧
      yBar₁ 2 - S_static.inf' hS_ne y₁ = -1 / 5 ∧
      (∀ ws : List ℝ,
        (ws.map fun α ↦ α * indicatorVec S_static 2).sum = 0 ∧ (0 : ℝ) ≠ x 2) := by
  dsimp only
  set x := staticBvnCounterexampleVec
  set S_static := topKFinset 2 (by decide) x
  have hx_valid : (∀ i : Fin 3, 0 < x i ∧ x i < 1) ∧ ∑ i : Fin 3, x i = (2 : ℝ) :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [x, staticBvnCounterexampleVec_def],
      by norm_num [Fin.sum_univ_three, x, staticBvnCounterexampleVec_def]⟩
  have hS_eq : S_static = ({0, 1} : Finset (Fin 3)) := by
    have hcard : S_static.card = 2 := topKFinset_card 2 (by decide) x
    have hnot2 : (2 : Fin 3) ∉ S_static := fun h2 ↦ by
      by_cases h0 : (0 : Fin 3) ∈ S_static
      · by_cases h1 : (1 : Fin 3) ∈ S_static
        · have hsub : (Finset.univ : Finset (Fin 3)) ⊆ S_static := fun i _ ↦ by
            fin_cases i <;> assumption
          have h3 := Finset.card_le_card hsub; simp [hcard] at h3
        · have hge := topKFinset_ge_of_notMem 2 (by decide) x h2 h1
          norm_num [x, staticBvnCounterexampleVec_def] at hge
      · have hge := topKFinset_ge_of_notMem 2 (by decide) x h2 h0
        norm_num [x, staticBvnCounterexampleVec_def] at hge
    have hsub : S_static ⊆ ({0, 1} : Finset (Fin 3)) := by
      intro i hi; fin_cases i
      · simp
      · simp
      · exact False.elim (hnot2 hi)
    exact Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
  have hSc_eq : S_staticᶜ = ({2} : Finset (Fin 3)) := by
    ext i; rw [Finset.mem_compl, hS_eq]; fin_cases i <;> decide
  have hα₁ : reducedBvnAlpha 2 (by decide) (by decide) x (fun i ↦ 1 - x i) = 1 / 2 := by
    rw [reducedBvnAlpha_def]
    change (S_static.inf' _ x) ⊓ (S_staticᶜ.inf' _ (fun i ↦ 1 - x i)) = 1 / 2
    rw [finset_inf'_eq_of_eq _ (by decide : ({0, 1} : Finset (Fin 3)).Nonempty) hS_eq,
      finset_inf'_eq_of_eq _ (by decide : ({2} : Finset (Fin 3)).Nonempty) hSc_eq]
    norm_num [x, staticBvnCounterexampleVec_def]
  set α₁ := reducedBvnAlpha 2 (by decide) (by decide) x (fun i ↦ 1 - x i)
  set y₁ : Fin 3 → ℝ := fun i ↦ if i ∈ S_static then x i - α₁ else x i
  set yBar₁ : Fin 3 → ℝ := fun i ↦ if i ∈ S_static then (1 - x i) else (1 - x i) - α₁
  have hy₁_2 : y₁ 2 = 1 / 2 := by norm_num [y₁, hS_eq, x, staticBvnCounterexampleVec_def]
  have hyBar₁_2 : yBar₁ 2 = 0 := by
    norm_num [yBar₁, hS_eq, hα₁, x, staticBvnCounterexampleVec_def]
  have hfilter : (S_staticᶜ.filter fun i : Fin 3 ↦ 0 < yBar₁ i) = ∅ := by
    rw [hSc_eq]; ext i
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl; simp [hyBar₁_2]
  refine ⟨hx_valid, hS_eq, hα₁, hy₁_2, hfilter, ?_, fun ws ↦ ?_⟩
  · change yBar₁ 2 - S_static.inf' _ y₁ = -1 / 5
    rw [hyBar₁_2, finset_inf'_eq_of_eq _ (by decide : ({0, 1} : Finset (Fin 3)).Nonempty) hS_eq]
    norm_num [y₁, hS_eq, hα₁, x, staticBvnCounterexampleVec_def]
  · have h2not : (2 : Fin 3) ∉ S_static := by rw [hS_eq]; decide
    have hmap : (ws.map fun α ↦ α * indicatorVec S_static 2) = ws.map fun _ ↦ (0 : ℝ) := by
      congr 1; ext α; simp [indicatorVec_apply, h2not]
    refine ⟨by rw [hmap]; simp, ?_⟩
    change (0 : ℝ) ≠ staticBvnCounterexampleVec 2
    norm_num [staticBvnCounterexampleVec_def]

end ReducedBvN

end

end Papers.arxiv_2407_05564
