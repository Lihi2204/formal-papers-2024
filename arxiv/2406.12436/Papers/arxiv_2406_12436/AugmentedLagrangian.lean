module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto De Marchi, "Affordable
   mixed-integer Lagrangian methods: optimality conditions and convergence analysis",
   arXiv:2406.12436, https://arxiv.org/abs/2406.12436. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12436.Lagrangian

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Safeguarded Augmented Lagrangian Method and Convergence Analysis

This module formalizes prox-boundedness, the safeguarded augmented Lagrangian algorithm, iterate
dichotomy, convergence of feasible accumulation points to AKKT-critical points, and convergence to
minimal-infeasibility critical points under standard Lean axioms.

## Main declarations

- Prox-boundedness `MixedIntegerNLP.IsProxBounded` and sufficient conditions from objective lower
  boundedness (`isProxBounded_of_bddBelow_obj`) and compactness
  (`isProxBounded_of_isCompact_mixedIntSet`).
- Safeguarded augmented Lagrangian traces `ALMTrace`, penalty monotonicity and dichotomy, iterate
  properties (`ALMTrace.iterates_properties`), and AKKT convergence of feasible accumulation
  points (`ALMTrace.isAKKTCritical_of_isFeasible`).
- Minimal-infeasibility criticality under a positive penalty floor
  (`ALMTrace.isCriticalPoint_feasibilityObj_of_mu_bddBelow`), under a uniform positive
  criticality-radius lower bound (`ALMTrace.isCriticalPoint_feasibilityObj_of_uniformRadius`), and
  a counterexample without a uniform radius floor (`counterexThm34`,
  `thm_minimalInfeasibility_counterexample`).

## Source correspondence

- Assumption 3.1 `\label{ass:P:proxbounded}` (`main.tex:720`, `734-739`, `arXiv:2406.12436`):
  `MixedIntegerNLP.IsProxBounded`, `MixedIntegerNLP.isProxBounded_of_bddBelow_obj`,
  `MixedIntegerNLP.isProxBounded_of_isCompact_mixedIntSet`.
- Algorithm 3.1 `\label{alg:AbstractALM}` (`main.tex:746-766`) and Lemma 3.2 `\label{lem:iterates}`
  (`main.tex:814-837`): `ALMTrace`, `ALMTrace.μ_pos`, `ALMTrace.μ_antitone`,
  `ALMTrace.μ_le_μBar`, `ALMTrace.tendsto_v_zero_or_tendsto_μ_zero`,
  `ALMTrace.iterates_properties`.
- Theorem 3.3 `\label{thm:globalConvergence}` (`main.tex:845-878`):
  `ALMTrace.isAKKTCritical_of_isFeasible`.
- Theorem 3.4 `\label{thm:minimalInfeasibility}` (`main.tex:901-972`):
  `ALMTrace.isCriticalPoint_feasibilityObj_of_mu_bddBelow`,
  `ALMTrace.isCriticalPoint_feasibilityObj_of_uniformRadius`, `counterexThm34`,
  `counterexThm34Trace`, `thm_minimalInfeasibility_counterexample`.

## Formalization Notes

- In `\label{thm:minimalInfeasibility}` (`main.tex:947-949` of `arXiv:2406.12436`), when
  $\mu_j \searrow 0$, citing Lemma 3.5 of `demarchi2025mixed` assumes a fixed subproblem objective,
  whereas the scaled augmented Lagrangian varies with $\mu_j$ and `\label{alg:AbstractALM}` enforces
  no uniform positive lower bound on the certificate radii $\Delta_j$. Shrinking radii isolating an
  infeasible integer fiber can yield a non-critical limit
  (`thm_minimalInfeasibility_counterexample`); criticality holds unconditionally when
  $\inf_j \mu_j > 0$ (`ALMTrace.isCriticalPoint_feasibilityObj_of_mu_bddBelow`) and under a uniform
  positive subsequence radius floor (`ALMTrace.isCriticalPoint_feasibilityObj_of_uniformRadius`).
-/

public section

namespace Papers.arxiv_2406_12436

open scoped Topology InnerProductSpace Gradient

/-! ### Prox-boundedness of augmented Lagrangian subproblems -/

namespace MixedIntegerNLP

/-- Prox-boundedness of `P` relative to a dual safeguarding set `Ys`: existence of `μBar > 0` such
that `x ↦ P.augLagrangian μ x yHat` is bounded below on `P.mixedIntSet` for all `μ ∈ (0, μBar]`
and `yHat ∈ Ys`. -/
def IsProxBounded {n m : ℕ} (P : MixedIntegerNLP n m)
    (Ys : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  ∃ μBar > 0, ∀ μ, 0 < μ → μ ≤ μBar → ∀ yHat ∈ Ys,
    BddBelow ((fun x ↦ P.augLagrangian μ x yHat) '' P.mixedIntSet)

/-- Definitional equality for `IsProxBounded`. -/
lemma isProxBounded_def {n m : ℕ} (P : MixedIntegerNLP n m)
    (Ys : Set (EuclideanSpace ℝ (Fin m))) :
    P.IsProxBounded Ys = (∃ μBar > 0, ∀ μ, 0 < μ → μ ≤ μBar → ∀ yHat ∈ Ys,
      BddBelow ((fun x ↦ P.augLagrangian μ x yHat) '' P.mixedIntSet)) := by rfl

/-- Equivalence characterization for `IsProxBounded`. -/
@[simp, grind =]
lemma isProxBounded_iff {n m : ℕ} (P : MixedIntegerNLP n m)
    (Ys : Set (EuclideanSpace ℝ (Fin m))) :
    P.IsProxBounded Ys ↔ ∃ μBar > 0, ∀ μ, 0 < μ → μ ≤ μBar → ∀ yHat ∈ Ys,
      BddBelow ((fun x ↦ P.augLagrangian μ x yHat) '' P.mixedIntSet) := by
  rw [isProxBounded_def]

/-- Lower boundedness of `P.obj` on `P.mixedIntSet` implies `P.IsProxBounded Ys`. -/
theorem isProxBounded_of_bddBelow_obj {n m : ℕ} (P : MixedIntegerNLP n m)
    (hBdd : BddBelow (P.obj '' P.mixedIntSet)) (Ys : Set (EuclideanSpace ℝ (Fin m))) :
    P.IsProxBounded Ys := by
  rw [isProxBounded_iff]
  obtain ⟨B, hB⟩ := hBdd
  refine ⟨1, zero_lt_one, fun μ hμ _ yHat _ ↦ ⟨B - (μ / 2) * ‖yHat‖ ^ 2, ?_⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  dsimp only; rw [augLagrangian_apply]
  have hObj : B ≤ P.obj x := hB ⟨x, hx, rfl⟩
  have hPen : 0 ≤ (1 / (2 * μ)) * Metric.infDist (P.constr x + μ • yHat) P.constrSet ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  linarith

/-- Compactness of `P.mixedIntSet` under $C^1$ smoothness implies `P.IsProxBounded Ys`. -/
theorem isProxBounded_of_isCompact_mixedIntSet {n m : ℕ} (P : MixedIntegerNLP n m)
    (hSmooth : P.IsSmooth) (hK : IsCompact P.mixedIntSet)
    (Ys : Set (EuclideanSpace ℝ (Fin m))) : P.IsProxBounded Ys :=
  P.isProxBounded_of_bddBelow_obj (hK.image hSmooth.continuous_obj).bddBelow Ys

end MixedIntegerNLP

/-! ### Safeguarded augmented Lagrangian iterate traces and basic properties -/

/-- Infinite iterate sequence generated by the safeguarded augmented Lagrangian method with
nonnegative inner tolerances `ε` and primal violation tolerances `η → 0`. -/
structure ALMTrace {n m : ℕ} (P : MixedIntegerNLP n m) (N : PLNorm n P.intVars) where
  /-- Prox-boundedness penalty threshold $\bar{\mu} > 0$. -/
  μBar : ℝ
  /-- Bounded dual safeguarding set $\mathcal{Y}_s \subseteq \mathbb{R}^m$. -/
  Ys : Set (EuclideanSpace ℝ (Fin m))
  /-- Penalty contraction factor $\kappa_\mu \in (0, 1)$. -/
  κμ : ℝ
  /-- Constraint-violation sufficient-decrease factor $\theta_\mu \in (0, 1)$. -/
  θμ : ℝ
  /-- Primal iterate sequence $\{x^j\}$. -/
  x : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Safeguarded dual estimate sequence $\{\widehat{y}^j\}$. -/
  yHat : ℕ → EuclideanSpace ℝ (Fin m)
  /-- Projected slack sequence $\{z^j\}$. -/
  z : ℕ → EuclideanSpace ℝ (Fin m)
  /-- Constraint-violation residual sequence $\{v^j\}$. -/
  v : ℕ → EuclideanSpace ℝ (Fin m)
  /-- Updated dual multiplier sequence $\{y^j\}$. -/
  y : ℕ → EuclideanSpace ℝ (Fin m)
  /-- Penalty parameter sequence $\{\mu_j\}$. -/
  μ : ℕ → ℝ
  /-- Subproblem criticality tolerance sequence $\{\varepsilon_j\}$. -/
  ε : ℕ → ℝ
  /-- Primal violation tolerance sequence $\{\eta_j\}$. -/
  η : ℕ → ℝ
  /-- Positivity of the prox-boundedness threshold. -/
  μBar_pos : 0 < μBar
  /-- Lower boundedness of augmented Lagrangian subproblems up to `μBar` over `Ys`. -/
  proxBounded_at_μBar : ∀ μVal, 0 < μVal → μVal ≤ μBar → ∀ yH ∈ Ys,
    BddBelow ((fun w ↦ P.augLagrangian μVal w yH) '' P.mixedIntSet)
  /-- Positivity of the initial penalty parameter. -/
  μ_zero_pos : 0 < μ 0
  /-- Initial penalty bound $\mu_0 \le \bar{\mu}$. -/
  μ_zero_le : μ 0 ≤ μBar
  /-- Positivity of the initial criticality tolerance. -/
  ε_zero_pos : 0 < ε 0
  /-- Positivity of the initial primal tolerance. -/
  η_zero_pos : 0 < η 0
  /-- Positivity of $\kappa_\mu$. -/
  κμ_pos : 0 < κμ
  /-- Strict contraction bound $\kappa_\mu < 1$. -/
  κμ_lt_one : κμ < 1
  /-- Positivity of $\theta_\mu$. -/
  θμ_pos : 0 < θμ
  /-- Strict contraction bound $\theta_\mu < 1$. -/
  θμ_lt_one : θμ < 1
  /-- Boundedness of the dual safeguarding set `Ys`. -/
  isBounded_Ys : Bornology.IsBounded Ys
  /-- Dual safeguarding membership $\widehat{y}^j \in \mathcal{Y}_s$. -/
  yHat_mem : ∀ j, yHat j ∈ Ys
  /-- Approximate criticality of $x^j$ for $\mathcal{L}_{\mu_j}(\cdot, \widehat{y}^j)$. -/
  x_isEpsCritical : ∀ j,
    IsEpsCritical N (fun w ↦ P.augLagrangian (μ j) w (yHat j)) P.mixedIntSet (ε j) (x j)
  /-- Projected slack assignment $z^j = s_{\mu_j}(x^j, \widehat{y}^j)$. -/
  z_eq : ∀ j, z j = P.augSlack (μ j) (x j) (yHat j)
  /-- Primal residual assignment $v^j = c(x^j) - z^j$. -/
  v_eq : ∀ j, v j = P.constr (x j) - z j
  /-- Multiplier update $y^j = y_{\mu_j}(x^j, \widehat{y}^j)$. -/
  y_eq : ∀ j, y j = P.augMultiplier (μ j) (x j) (yHat j)
  /-- Initial penalty retention $\mu_1 = \mu_0$ at $j = 0$. -/
  μ_one_eq : μ 1 = μ 0
  /-- Penalty update rule for $j \ge 1$. -/
  μ_succ_succ : ∀ j,
    (‖v (j + 1)‖ ≤ max (η (j + 1)) (θμ * ‖v j‖) → μ (j + 2) = μ (j + 1)) ∧
    (¬ ‖v (j + 1)‖ ≤ max (η (j + 1)) (θμ * ‖v j‖) →
      0 < μ (j + 2) ∧ μ (j + 2) ≤ κμ * μ (j + 1))
  /-- Nonnegativity of inner criticality tolerances. -/
  ε_nonneg : ∀ j, 0 ≤ ε j
  /-- Nonnegativity of primal violation tolerances. -/
  η_nonneg : ∀ j, 0 ≤ η j
  /-- Convergence of primal violation tolerances to zero. -/
  tendsto_η : Filter.Tendsto η Filter.atTop (𝓝 0)

private lemma tendsto_zero_of_le_max_mul {a η : ℕ → ℝ} {θ : ℝ} {J₀ : ℕ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (ha : ∀ j, 0 ≤ a j)
    (hη : Filter.Tendsto η Filter.atTop (𝓝 0))
    (hRec : ∀ j ≥ J₀, a (j + 1) ≤ max (η (j + 1)) (θ * a j)) :
    Filter.Tendsto a Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hη (ε / 2) (half_pos hε)
  let N₁ := max J₀ N₀
  have hStep : ∀ k : ℕ, a (N₁ + k) ≤ max (ε / 2) (θ ^ k * a N₁) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hJ : J₀ ≤ N₁ + k := (le_max_left J₀ N₀).trans (Nat.le_add_right N₁ k)
      have hN : N₀ ≤ N₁ + k + 1 :=
        (le_max_right J₀ N₀).trans ((Nat.le_add_right N₁ k).trans (Nat.le_succ _))
      have hηBound : η (N₁ + k + 1) ≤ ε / 2 := by
        have hDist := hN₀ (N₁ + k + 1) hN
        rw [Real.dist_eq, sub_zero] at hDist
        exact (le_abs_self _).trans hDist.le
      refine (hRec (N₁ + k) hJ).trans (max_le (hηBound.trans (le_max_left _ _)) ?_)
      rcases le_max_iff.mp ih with hLeft | hRight
      · have hMul : θ * a (N₁ + k) ≤ 1 * (ε / 2) :=
          mul_le_mul hθ₁.le hLeft (ha (N₁ + k)) zero_le_one
        exact (by linarith : θ * a (N₁ + k) ≤ ε / 2).trans (le_max_left _ _)
      · rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left hRight hθ₀).trans (le_max_right _ _)
  have hPowLim : Filter.Tendsto (fun k : ℕ ↦ θ ^ k * a N₁) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀ hθ₁).mul_const (a N₁)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hPowLim (ε / 2) (half_pos hε)
  refine ⟨N₁ + K, fun j hj ↦ ?_⟩
  have hEq : N₁ + (j - N₁) = j := Nat.add_sub_of_le ((Nat.le_add_right N₁ K).trans hj)
  have hPowLt : θ ^ (j - N₁) * a N₁ < ε / 2 := by
    have hDist := hK (j - N₁) (Nat.le_sub_of_add_le' hj)
    rw [Real.dist_eq, sub_zero] at hDist
    exact (le_abs_self _).trans_lt hDist
  have hLeHalf : a j ≤ ε / 2 := by
    rw [← hEq]
    exact (hStep (j - N₁)).trans (max_le le_rfl hPowLt.le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha j)]
  linarith

private lemma tendsto_clm_apply_seq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : ℕ → F →L[ℝ] E} {AStar : F →L[ℝ] E}
    {r : ℕ → F} {rStar : F} (hA : Filter.Tendsto A Filter.atTop (𝓝 AStar))
    (hr : Filter.Tendsto r Filter.atTop (𝓝 rStar)) :
    Filter.Tendsto (fun k ↦ A k (r k)) Filter.atTop (𝓝 (AStar rStar)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hA hr ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (by simpa using ((hA.mul hr).add (hA.mul_const ‖rStar‖)).add (hr.const_mul ‖AStar‖))
  have hSplit : A k (r k) - AStar rStar =
      (A k - AStar) (r k - rStar) + (A k - AStar) rStar + AStar (r k - rStar) := by
    simp only [sub_apply, map_sub]; abel
  rw [hSplit]
  calc
    ‖(A k - AStar) (r k - rStar) + (A k - AStar) rStar + AStar (r k - rStar)‖ ≤
        ‖(A k - AStar) (r k - rStar)‖ + ‖(A k - AStar) rStar‖ + ‖AStar (r k - rStar)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖A k - AStar‖ * ‖r k - rStar‖ + ‖A k - AStar‖ * ‖rStar‖ + ‖AStar‖ * ‖r k - rStar‖ :=
      add_le_add (add_le_add (ContinuousLinearMap.le_opNorm _ _)
        (ContinuousLinearMap.le_opNorm _ _)) (ContinuousLinearMap.le_opNorm _ _)

private lemma tendsto_adjoint_seq {n m : ℕ}
    {L : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {LStar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hL : Filter.Tendsto L Filter.atTop (𝓝 LStar)) :
    Filter.Tendsto (fun k ↦ (L k).adjoint) Filter.atTop (𝓝 LStar.adjoint) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hL ⊢
  exact hL.congr fun k ↦ by rw [← map_sub, LinearIsometryEquiv.norm_map]

private lemma tendsto_euclidean_of_forall_coord {m : ℕ}
    {u : ℕ → EuclideanSpace ℝ (Fin m)} {v : EuclideanSpace ℝ (Fin m)}
    (h : ∀ i, Filter.Tendsto (fun k ↦ u k i) Filter.atTop (𝓝 (v i))) :
    Filter.Tendsto u Filter.atTop (𝓝 v) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hSqSum : ∀ s : Finset (Fin m),
      Filter.Tendsto (fun k ↦ ∑ i ∈ s, ‖(u k - v) i‖ ^ 2) Filter.atTop (𝓝 0) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have hSub : Filter.Tendsto (fun k ↦ (u k - v) i) Filter.atTop (𝓝 0) := by
        simpa [PiLp.sub_apply] using (h i).sub_const (v i)
      simpa [Finset.sum_insert hi] using (hSub.norm.pow 2).add ih
  have hSqrt := (Real.continuous_sqrt.tendsto 0).comp (hSqSum Finset.univ)
  rw [Real.sqrt_zero] at hSqrt
  exact hSqrt.congr fun k ↦ (EuclideanSpace.norm_eq (u k - v)).symm

namespace ALMTrace

variable {n m : ℕ} {P : MixedIntegerNLP n m} {N : PLNorm n P.intVars}

/-- Every `ALMTrace` witnesses `P.IsProxBounded T.Ys`. -/
lemma isProxBounded (T : ALMTrace P N) : P.IsProxBounded T.Ys :=
  (P.isProxBounded_iff T.Ys).mpr ⟨T.μBar, T.μBar_pos, T.proxBounded_at_μBar⟩

/-- Explicit dual multiplier formula $y^j = \widehat{y}^j + \mu_j^{-1} v^j$. -/
lemma y_eq_yHat_add_inv_smul_v (T : ALMTrace P N) (j : ℕ) :
    T.y j = T.yHat j + (T.μ j)⁻¹ • T.v j := by
  rw [T.y_eq j, P.augMultiplier_apply, T.v_eq j, T.z_eq j]

/-- Positivity of the penalty parameter $\mu_j > 0$ at every outer iteration. -/
theorem μ_pos (T : ALMTrace P N) (j : ℕ) : 0 < T.μ j := by
  induction j with
  | zero => exact T.μ_zero_pos
  | succ j ih =>
    cases j with
    | zero => exact T.μ_one_eq ▸ T.μ_zero_pos
    | succ k =>
      by_cases h : ‖T.v (k + 1)‖ ≤ max (T.η (k + 1)) (T.θμ * ‖T.v k‖)
      · exact (T.μ_succ_succ k).1 h ▸ ih
      · exact ((T.μ_succ_succ k).2 h).1

/-- Stepwise nonincreasing property $\mu_{j+1} \le \mu_j$ of the penalty sequence. -/
lemma μ_succ_le (T : ALMTrace P N) (j : ℕ) : T.μ (j + 1) ≤ T.μ j := by
  cases j with
  | zero => exact T.μ_one_eq.le
  | succ k =>
    by_cases h : ‖T.v (k + 1)‖ ≤ max (T.η (k + 1)) (T.θμ * ‖T.v k‖)
    · exact ((T.μ_succ_succ k).1 h).le
    · have hLe := ((T.μ_succ_succ k).2 h).2
      have hMul : T.κμ * T.μ (k + 1) ≤ 1 * T.μ (k + 1) :=
        mul_le_mul_of_nonneg_right T.κμ_lt_one.le (T.μ_pos (k + 1)).le
      linarith

/-- Monotone nonincreasing property of `T.μ`. -/
theorem μ_antitone (T : ALMTrace P N) : Antitone T.μ :=
  antitone_nat_of_succ_le T.μ_succ_le

/-- Upper bound $\mu_j \le \bar{\mu}$ at every outer iteration. -/
theorem μ_le_μBar (T : ALMTrace P N) (j : ℕ) : T.μ j ≤ T.μBar :=
  (T.μ_antitone (Nat.zero_le j)).trans T.μ_zero_le

/-- When the penalty sequence is bounded away from zero, `‖T.v j‖ → 0`. -/
theorem tendsto_norm_v_zero_of_mu_bddBelow (T : ALMTrace P N)
    (hμMin : ∃ μMin > 0, ∀ j, μMin ≤ T.μ j) :
    Filter.Tendsto (fun j ↦ ‖T.v j‖) Filter.atTop (𝓝 0) := by
  obtain ⟨μMin, hμMinPos, hμMinLe⟩ := hμMin
  have hBdd : BddBelow (Set.range T.μ) := ⟨0, by rintro _ ⟨j, rfl⟩; exact (T.μ_pos j).le⟩
  let L := ⨅ j, T.μ j
  have hLim : Filter.Tendsto T.μ Filter.atTop (𝓝 L) := tendsto_atTop_ciInf T.μ_antitone hBdd
  have hLPos : 0 < L := lt_of_lt_of_le hμMinPos (le_ciInf hμMinLe)
  have hDiffLim : Filter.Tendsto (fun j ↦ T.μ (j + 2) - T.κμ * T.μ (j + 1))
      Filter.atTop (𝓝 (L - T.κμ * L)) :=
    (hLim.comp (Filter.tendsto_add_atTop_nat 2)).sub
      ((hLim.comp (Filter.tendsto_add_atTop_nat 1)).const_mul T.κμ)
  have hEv := (tendsto_order.mp hDiffLim).1 0 (by nlinarith [T.κμ_lt_one])
  obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.mp hEv
  have hRec : ∀ j ≥ J₀, ‖T.v (j + 1)‖ ≤ max (T.η (j + 1)) (T.θμ * ‖T.v j‖) := fun j hj ↦ by
    by_contra hNot
    linarith [((T.μ_succ_succ j).2 hNot).2, hJ₀ j hj]
  exact tendsto_zero_of_le_max_mul T.θμ_pos.le T.θμ_lt_one (fun _ ↦ norm_nonneg _) T.tendsto_η hRec

/-- Asymptotic penalty dichotomy: either `T.μ` stays bounded away from zero and `‖T.v j‖ → 0`, or
`T.μ → 0`. -/
theorem tendsto_v_zero_or_tendsto_μ_zero (T : ALMTrace P N) :
    ((∃ μMin > 0, ∀ j, μMin ≤ T.μ j) ∧
      Filter.Tendsto (fun j ↦ ‖T.v j‖) Filter.atTop (𝓝 0)) ∨
      Filter.Tendsto T.μ Filter.atTop (𝓝 0) := by
  have hBdd : BddBelow (Set.range T.μ) := ⟨0, by rintro _ ⟨j, rfl⟩; exact (T.μ_pos j).le⟩
  let L := ⨅ j, T.μ j
  have hLim : Filter.Tendsto T.μ Filter.atTop (𝓝 L) := tendsto_atTop_ciInf T.μ_antitone hBdd
  rcases eq_or_lt_of_le (le_ciInf fun j ↦ (T.μ_pos j).le : 0 ≤ L) with hZero | hPos
  · exact Or.inr (hZero ▸ hLim)
  · have hMin : ∃ μMin > 0, ∀ j, μMin ≤ T.μ j := ⟨L, hPos, fun j ↦ ciInf_le hBdd j⟩
    exact Or.inl ⟨hMin, T.tendsto_norm_v_zero_of_mu_bddBelow hMin⟩

/-- Safeguarded multiplier scaling: `T.μ j • T.yHat j → 0` whenever `T.μ → 0`. -/
lemma tendsto_smul_yHat_zero (T : ALMTrace P N)
    (hμ0 : Filter.Tendsto T.μ Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun j ↦ T.μ j • T.yHat j) Filter.atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp T.isBounded_Ys
  refine squeeze_zero_norm (fun j ↦ ?_) (by simpa using hμ0.norm.mul_const (max C 0))
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ((hC (T.yHat j) (T.yHat_mem j)).trans (le_max_left C 0))
    (norm_nonneg _)

/-- Subproblem well-posedness and primal-dual iterate properties at iteration `j` under $C^1$
smoothness. -/
theorem iterates_properties (T : ALMTrace P N) (hSmooth : P.IsSmooth) (j : ℕ) :
    (P.mixedIntSet.Nonempty ∧
      BddBelow ((fun w ↦ P.augLagrangian (T.μ j) w (T.yHat j)) '' P.mixedIntSet)) ∧
    T.x j ∈ P.mixedIntSet ∧
    T.z j ∈ P.constrSet ∧
    T.y j ∈ Optimization.normalCone P.constrSet (T.z j) ∧
    ∇ (fun w ↦ P.augLagrangian (T.μ j) w (T.yHat j)) (T.x j) =
      ∇ (fun w ↦ P.lagrangian w (T.y j)) (T.x j) ∧
    ∃ Δ > 0, psiMeas N (fun w ↦ P.lagrangian w (T.y j)) P.mixedIntSet (T.x j) Δ ≤ T.ε j := by
  have hWell := And.intro P.mixedIntSet_nonempty'
    (T.proxBounded_at_μBar (T.μ j) (T.μ_pos j) (T.μ_le_μBar j) (T.yHat j) (T.yHat_mem j))
  obtain ⟨hxMem, Δ, hΔPos, hPsiAug⟩ := (isEpsCritical_iff _ _ _ _ _).mp (T.x_isEpsCritical j)
  have hzMem : T.z j ∈ P.constrSet := T.z_eq j ▸ P.augSlack_mem (T.μ j) (T.x j) (T.yHat j)
  have hyCone : T.y j ∈ Optimization.normalCone P.constrSet (T.z j) := by
    rw [T.y_eq j, T.z_eq j]
    exact P.augMultiplier_mem_normalCone (T.μ_pos j) (T.x j) (T.yHat j)
  have hGrad : ∇ (fun w ↦ P.augLagrangian (T.μ j) w (T.yHat j)) (T.x j) =
      ∇ (fun w ↦ P.lagrangian w (T.y j)) (T.x j) := by
    rw [T.y_eq j]
    exact P.gradient_augLagrangian_primal_eq_lagrangian hSmooth (T.μ_pos j) (T.x j) (T.yHat j)
  refine ⟨hWell, hxMem, hzMem, hyCone, hGrad, Δ, hΔPos, ?_⟩
  rwa [← psiMeas_congr_gradient N P.mixedIntSet Δ hGrad]

/-! ### Global convergence to AKKT-critical points -/

/-- Under the standing MINLP assumptions and vanishing criticality tolerances `T.ε → 0`, every
feasible accumulation point of `T.x` is AKKT-critical. -/
theorem isAKKTCritical_of_isFeasible (T : ALMTrace P N) (hStd : P.IsStandardMINLP)
    (hε : Filter.Tendsto T.ε Filter.atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxLim : Filter.Tendsto (T.x ∘ φ) Filter.atTop (𝓝 xStar))
    (hFeas : P.IsFeasible xStar) : P.IsAKKTCritical N xStar := by
  obtain ⟨hxStar, hcStar⟩ := P.isFeasible_iff.mp hFeas
  have hIter := fun j ↦ T.iterates_properties hStd.isSmooth j
  choose ΔSeq hΔPos hPsiLe using fun j ↦ (hIter j).2.2.2.2.2
  rw [P.isAKKTCritical_iff N xStar]
  refine ⟨hxStar, T.x ∘ φ, T.y ∘ φ, T.z ∘ φ, ΔSeq ∘ φ, fun k ↦ (hIter (φ k)).2.1,
    fun k ↦ (hIter (φ k)).2.2.1, fun k ↦ hΔPos (φ k), hxLim, ?_,
    fun k ↦ (hIter (φ k)).2.2.2.1, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hε.comp hφ.tendsto_atTop) (fun k ↦ ?_) (fun k ↦ hPsiLe (φ k))
    exact psiMeas_nonneg N _
      (P.isCompact_mixedIntSet_inter_plBall hStd.isIntegerBounded N (T.x (φ k)) (ΔSeq (φ k)))
      (hIter (φ k)).2.1 (hΔPos (φ k)).le
  · rcases T.tendsto_v_zero_or_tendsto_μ_zero with ⟨_, hvZero⟩ | hμZero
    · have hvLim : Filter.Tendsto (T.v ∘ φ) Filter.atTop (𝓝 0) :=
        (tendsto_zero_iff_norm_tendsto_zero.mpr hvZero).comp hφ.tendsto_atTop
      simpa [Function.comp_def, T.v_eq] using hvLim
    · have hConstrLim : Filter.Tendsto (fun k ↦ P.constr (T.x (φ k))) Filter.atTop
          (𝓝 (P.constr xStar)) :=
        (hStd.isSmooth.continuous_constr.tendsto xStar).comp hxLim
      have hSmulLim : Filter.Tendsto (fun k ↦ T.μ (φ k) • T.yHat (φ k)) Filter.atTop (𝓝 0) :=
        (T.tendsto_smul_yHat_zero hμZero).comp hφ.tendsto_atTop
      have hArgLim : Filter.Tendsto (fun k ↦ P.constr (T.x (φ k)) + T.μ (φ k) • T.yHat (φ k))
          Filter.atTop (𝓝 (P.constr xStar)) := by simpa using hConstrLim.add hSmulLim
      have hzLim : Filter.Tendsto (fun k ↦ T.z (φ k)) Filter.atTop (𝓝 (P.constr xStar)) := by
        have hProjLim := ((Optimization.continuous_metricProj P.constrSet).tendsto
          (P.constr xStar)).comp hArgLim
        rw [Optimization.metricProj_eq_self hcStar] at hProjLim
        simpa [Function.comp_def, T.z_eq, P.augSlack_apply] using hProjLim
      simpa [sub_self] using hConstrLim.sub hzLim

/-! ### Minimal infeasibility and criticality for `feasibilityObj` -/

/-- When `T.μ` stays bounded away from zero, every accumulation point of `T.x` is feasible and a
critical point of `P.feasibilityObj` over `P.mixedIntSet`, without any assumption on `T.ε` or on
the criticality radii. -/
theorem isCriticalPoint_feasibilityObj_of_mu_bddBelow (T : ALMTrace P N)
    (hSmooth : P.IsSmooth) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hxLim : Filter.Tendsto (T.x ∘ φ) Filter.atTop (𝓝 xStar))
    (hμMin : ∃ μMin > 0, ∀ j, μMin ≤ T.μ j) :
    P.IsFeasible xStar ∧ IsCriticalPoint N P.feasibilityObj P.mixedIntSet xStar := by
  have hIter := fun j ↦ T.iterates_properties hSmooth j
  have hxStar : xStar ∈ P.mixedIntSet := P.isClosed_mixedIntSet.mem_of_tendsto hxLim
    (Filter.Eventually.of_forall fun k ↦ (hIter (φ k)).2.1)
  have hvSub : Filter.Tendsto (fun k ↦ T.v (φ k)) Filter.atTop (𝓝 0) :=
    (tendsto_zero_iff_norm_tendsto_zero.mpr
      (T.tendsto_norm_v_zero_of_mu_bddBelow hμMin)).comp hφ.tendsto_atTop
  have hConstrLim : Filter.Tendsto (fun k ↦ P.constr (T.x (φ k))) Filter.atTop
      (𝓝 (P.constr xStar)) := (hSmooth.continuous_constr.tendsto xStar).comp hxLim
  have hzLim : Filter.Tendsto (fun k ↦ T.z (φ k)) Filter.atTop (𝓝 (P.constr xStar)) := by
    have hEq : (fun k ↦ P.constr (T.x (φ k)) - T.v (φ k)) = fun k ↦ T.z (φ k) := by
      ext k; rw [T.v_eq (φ k), sub_sub_cancel]
    simpa [hEq] using hConstrLim.sub hvSub
  have hcStar : P.constr xStar ∈ P.constrSet := P.isClosed_constrSet.mem_of_tendsto hzLim
    (Filter.Eventually.of_forall fun k ↦ (hIter (φ k)).2.2.1)
  refine ⟨P.isFeasible_iff.mpr ⟨hxStar, hcStar⟩, ?_⟩
  rw [isCriticalPoint_iff]
  refine ⟨hxStar, 1, zero_lt_one, ?_⟩
  have hGradZero : ∇ P.feasibilityObj xStar = 0 := by
    simp [P.gradient_feasibilityObj hSmooth xStar, Optimization.metricProj_eq_self hcStar]
  rw [psiMeas_def, hGradZero]
  have hImg : ((fun w ↦ ⟪(0 : EuclideanSpace ℝ (Fin n)), xStar - w⟫_ℝ) ''
      (P.mixedIntSet ∩ plBall N xStar 1)) = {0} := by
    simpa only [inner_zero_left] using
      (P.mixedIntSet_inter_plBall_nonempty hxStar N zero_le_one).image_const (0 : ℝ)
  rw [hImg, csSup_singleton]

/-- Subsequential convergence of the scaled augmented Lagrangian primal gradients
`T.μ (φ k) • ∇_x L_{μ} (T.x (φ k), T.yHat (φ k))` to `∇ P.feasibilityObj xStar` when `T.μ → 0`. -/
theorem tendsto_mu_smul_gradient_augLagrangian (T : ALMTrace P N) (hSmooth : P.IsSmooth)
    (hμ0 : Filter.Tendsto T.μ Filter.atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxLim : Filter.Tendsto (T.x ∘ φ) Filter.atTop (𝓝 xStar)) :
    Filter.Tendsto
      (fun k ↦ T.μ (φ k) •
        ∇ (fun w ↦ P.augLagrangian (T.μ (φ k)) w (T.yHat (φ k))) (T.x (φ k)))
      Filter.atTop (𝓝 (∇ P.feasibilityObj xStar)) := by
  have hTerm1 : Filter.Tendsto (fun k ↦ T.μ (φ k) • ∇ P.obj (T.x (φ k))) Filter.atTop (𝓝 0) := by
    simpa using (hμ0.comp hφ.tendsto_atTop).smul
      ((hSmooth.continuous_gradient_obj.tendsto xStar).comp hxLim)
  have hAdjLim := tendsto_adjoint_seq ((hSmooth.continuous_fderiv_constr.tendsto xStar).comp hxLim)
  have hConstrLim : Filter.Tendsto (fun k ↦ P.constr (T.x (φ k))) Filter.atTop
      (𝓝 (P.constr xStar)) := (hSmooth.continuous_constr.tendsto xStar).comp hxLim
  have hSmulLim : Filter.Tendsto (fun k ↦ T.μ (φ k) • T.yHat (φ k)) Filter.atTop (𝓝 0) :=
    (T.tendsto_smul_yHat_zero hμ0).comp hφ.tendsto_atTop
  have hProjLim : Filter.Tendsto
      (fun k ↦ P.augSlack (T.μ (φ k)) (T.x (φ k)) (T.yHat (φ k))) Filter.atTop
      (𝓝 (Optimization.metricProj P.constrSet (P.constr xStar))) := by
    have hArg : Filter.Tendsto (fun k ↦ P.constr (T.x (φ k)) + T.μ (φ k) • T.yHat (φ k))
        Filter.atTop (𝓝 (P.constr xStar)) := by simpa using hConstrLim.add hSmulLim
    simpa [Function.comp_def, P.augSlack_apply] using
      ((Optimization.continuous_metricProj P.constrSet).tendsto (P.constr xStar)).comp hArg
  have hMultLim : Filter.Tendsto
      (fun k ↦ T.μ (φ k) • P.augMultiplier (T.μ (φ k)) (T.x (φ k)) (T.yHat (φ k))) Filter.atTop
      (𝓝 (P.constr xStar - Optimization.metricProj P.constrSet (P.constr xStar))) := by
    have hEq : (fun k ↦ T.μ (φ k) • P.augMultiplier (T.μ (φ k)) (T.x (φ k)) (T.yHat (φ k))) =
        fun k ↦ T.μ (φ k) • T.yHat (φ k) +
          (P.constr (T.x (φ k)) - P.augSlack (T.μ (φ k)) (T.x (φ k)) (T.yHat (φ k))) := by
      ext k; rw [P.augMultiplier_apply, smul_add, smul_inv_smul₀ (T.μ_pos (φ k)).ne']
    rw [hEq]; simpa using hSmulLim.add (hConstrLim.sub hProjLim)
  have hSum := hTerm1.add (tendsto_clm_apply_seq hAdjLim hMultLim)
  rw [zero_add, ← P.gradient_feasibilityObj hSmooth xStar] at hSum
  refine hSum.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
  dsimp only [Function.comp_def]
  rw [P.gradient_augLagrangian_primal hSmooth (T.μ_pos (φ k)) (T.x (φ k)) (T.yHat (φ k)),
    smul_add, map_smul]

/-- Under the standing MINLP assumptions, bounded tolerances `T.ε`, and a uniform positive lower
bound `ΔStar > 0` on the subsequence criticality radii, every accumulation point of `T.x` along `φ`
is a critical point of `P.feasibilityObj` over `P.mixedIntSet`. -/
theorem isCriticalPoint_feasibilityObj_of_uniformRadius (T : ALMTrace P N)
    (hStd : P.IsStandardMINLP) (hεBdd : ∃ E, ∀ j, T.ε j ≤ E)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxLim : Filter.Tendsto (T.x ∘ φ) Filter.atTop (𝓝 xStar))
    (hΔ : ∃ ΔStar > 0, ∀ k, ∃ Δk ≥ ΔStar,
      IsEpsDeltaCritical N (fun w ↦ P.augLagrangian (T.μ (φ k)) w (T.yHat (φ k)))
        P.mixedIntSet (T.ε (φ k)) Δk (T.x (φ k))) :
    IsCriticalPoint N P.feasibilityObj P.mixedIntSet xStar := by
  rcases T.tendsto_v_zero_or_tendsto_μ_zero with ⟨hμMin, _⟩ | hμ0
  · exact (T.isCriticalPoint_feasibilityObj_of_mu_bddBelow hStd.isSmooth hφ hxLim hμMin).2
  · obtain ⟨E, hE⟩ := hεBdd
    obtain ⟨ΔStar, hΔStarPos, hΔSeq⟩ := hΔ
    have hIter := fun j ↦ T.iterates_properties hStd.isSmooth j
    have hxStar : xStar ∈ P.mixedIntSet := P.isClosed_mixedIntSet.mem_of_tendsto hxLim
      (Filter.Eventually.of_forall fun k ↦ (hIter (φ k)).2.1)
    let ΔTilde := ΔStar / 2
    have hΔTildePos : 0 < ΔTilde := half_pos hΔStarPos
    rw [isCriticalPoint_iff]
    refine ⟨hxStar, ΔTilde, hΔTildePos, ?_⟩
    rw [psiMeas_le_iff N P.feasibilityObj
      (P.isCompact_mixedIntSet_inter_plBall hStd.isIntegerBounded N xStar ΔTilde)
      hxStar hΔTildePos.le]
    intro w hw
    have hNormLim : Filter.Tendsto (fun k ↦ N (T.x (φ k) - xStar)) Filter.atTop (𝓝 0) := by
      have hSub : Filter.Tendsto (fun k ↦ T.x (φ k) - xStar) Filter.atTop (𝓝 0) := by
        simpa using hxLim.sub_const xStar
      simpa only [Function.comp_def, N.map_zero] using
        ((continuous_plNorm N).tendsto (0 : EuclideanSpace ℝ (Fin n))).comp hSub
    have hEvClose : ∀ᶠ k in Filter.atTop, N (T.x (φ k) - xStar) < ΔTilde :=
      (tendsto_order.mp hNormLim).2 ΔTilde hΔTildePos
    have hInnerLim : Filter.Tendsto
        (fun k ↦ ⟪T.μ (φ k) •
          ∇ (fun u ↦ P.augLagrangian (T.μ (φ k)) u (T.yHat (φ k))) (T.x (φ k)),
          T.x (φ k) - w⟫_ℝ)
        Filter.atTop (𝓝 ⟪∇ P.feasibilityObj xStar, xStar - w⟫_ℝ) :=
      (T.tendsto_mu_smul_gradient_augLagrangian hStd.isSmooth hμ0 hφ hxLim).inner
        (hxLim.sub_const w)
    let M := max E 0
    have hRhsLim : Filter.Tendsto (fun k ↦ T.μ (φ k) * M) Filter.atTop (𝓝 0) := by
      simpa using (hμ0.comp hφ.tendsto_atTop).mul_const M
    refine le_of_tendsto_of_tendsto hInnerLim hRhsLim (hEvClose.mono fun k hkClose ↦ ?_)
    obtain ⟨Δk, hΔkGe, hCrit⟩ := hΔSeq k
    obtain ⟨_, _, hPsiLe⟩ := (isEpsDeltaCritical_iff _ _ _ _ _ _).mp hCrit
    have hwMemk : w ∈ P.mixedIntSet ∩ plBall N (T.x (φ k)) Δk := by
      refine ⟨hw.1, mem_plBall_iff.mpr ?_⟩
      have hSplit : w - T.x (φ k) = (w - xStar) - (T.x (φ k) - xStar) := by abel
      calc
        N (w - T.x (φ k)) = N ((w - xStar) - (T.x (φ k) - xStar)) := by rw [hSplit]
        _ ≤ N (w - xStar) + N (T.x (φ k) - xStar) := N.map_sub_le_add _ _
        _ ≤ ΔTilde + ΔTilde := add_le_add (mem_plBall_iff.mp hw.2) hkClose.le
        _ = ΔStar := add_halves ΔStar
        _ ≤ Δk := hΔkGe
    have hInnerUnscaled :
        ⟪∇ (fun u ↦ P.augLagrangian (T.μ (φ k)) u (T.yHat (φ k))) (T.x (φ k)),
          T.x (φ k) - w⟫_ℝ ≤ T.ε (φ k) :=
      (le_psiMeas_of_mem N _
        (P.isCompact_mixedIntSet_inter_plBall hStd.isIntegerBounded N (T.x (φ k)) Δk)
        hwMemk).trans hPsiLe
    dsimp only
    rw [inner_smul_left, RCLike.conj_to_real]
    calc
      T.μ (φ k) * ⟪∇ (fun u ↦ P.augLagrangian (T.μ (φ k)) u (T.yHat (φ k))) (T.x (φ k)),
          T.x (φ k) - w⟫_ℝ ≤ T.μ (φ k) * T.ε (φ k) :=
        mul_le_mul_of_nonneg_left hInnerUnscaled (T.μ_pos (φ k)).le
      _ ≤ T.μ (φ k) * M :=
        mul_le_mul_of_nonneg_left ((hE (φ k)).trans (le_max_left E 0)) (T.μ_pos (φ k)).le

end ALMTrace

/-! ### Counterexample to minimal infeasibility without a uniform criticality-radius floor -/

private def linearSubConstAffine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (c : ℝ) : E →ᴬ[ℝ] ℝ where
  toAffineMap := L.toLinearMap.toAffineMap - AffineMap.const ℝ E c
  cont := L.continuous.sub continuous_const

private lemma isConvexPolyhedron_clm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (c : ℝ) : TauCeti.IsConvexPolyhedron {x : E | L x ≤ c} := by
  have hEq : {x : E | L x ≤ c} = {x : E | linearSubConstAffine L c x ≤ 0} := by
    ext x; exact sub_nonpos.symm
  rw [hEq]; exact TauCeti.isConvexPolyhedron_setOf_le (linearSubConstAffine L c)

private noncomputable def projFin2 (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i

private noncomputable def projFirstToFin1 :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (projFin2 0).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

private lemma projFirstToFin1_eq_toLp (x : EuclideanSpace ℝ (Fin 2)) :
    projFirstToFin1 x = WithLp.toLp 2 ![x 0] := by
  ext i; fin_cases i; simp [projFirstToFin1, projFin2]

private lemma tendsto_half_pow_succ :
    Filter.Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1)) Filter.atTop (𝓝 0) := by
  simpa [pow_succ'] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (1 / 2 : ℝ)

private lemma bddBelow_augLagrangian_of_obj_nonneg {n m : ℕ} (P : MixedIntegerNLP n m)
    (hObj : ∀ w, 0 ≤ P.obj w) {μ : ℝ} (hμ : 0 < μ) (yH : EuclideanSpace ℝ (Fin m)) :
    BddBelow ((fun w ↦ P.augLagrangian μ w yH) '' P.mixedIntSet) := by
  refine ⟨-(μ / 2) * ‖yH‖ ^ 2, ?_⟩
  rintro _ ⟨w, _, rfl⟩
  dsimp only; rw [MixedIntegerNLP.augLagrangian_apply]
  have hPen : 0 ≤ (1 / (2 * μ)) * Metric.infDist (P.constr w + μ • yH) P.constrSet ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  linarith [hObj w]

/-- Two-variable mixed-integer problem with continuous coordinate $x_0$, binary integer coordinate
$x_1 \in \{0, 1\}$, polyhedron $0 \le x_1 \le 1 \wedge x_1 \le x_0 \le 1 + x_1$, zero objective,
and constraint $x_0 = 0$. -/
noncomputable def counterexThm34 : MixedIntegerNLP 2 1 where
  obj := fun _ ↦ 0
  constr x := WithLp.toLp 2 ![x 0]
  polySet := {x | 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1 + x 1}
  intVars := {1}
  constrSet := {0}
  isConvexPolyhedron_polySet := by
    have h := ((isConvexPolyhedron_clm_le (-projFin2 1) 0).inter
      (isConvexPolyhedron_clm_le (projFin2 1) 1)).inter
      (isConvexPolyhedron_clm_le (projFin2 1 - projFin2 0) 0) |>.inter
      (isConvexPolyhedron_clm_le (projFin2 0 - projFin2 1) 1)
    have hEq : {x : EuclideanSpace ℝ (Fin 2) |
        0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1 + x 1} =
        {x | (-projFin2 1) x ≤ 0} ∩ {x | projFin2 1 x ≤ 1} ∩
          {x | (projFin2 1 - projFin2 0) x ≤ 0} ∩ {x | (projFin2 0 - projFin2 1) x ≤ 1} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, neg_apply, sub_apply, projFin2,
        PiLp.proj_apply]
      exact ⟨fun ⟨a, b, c, d⟩ ↦ ⟨⟨⟨by linarith, b⟩, by linarith⟩, by linarith⟩,
        fun ⟨⟨⟨a, b⟩, c⟩, d⟩ ↦ ⟨by linarith, b, by linarith, by linarith⟩⟩
    exact hEq ▸ h
  mixedIntSet_nonempty := ⟨0, ⟨by simp, by simp, by simp, by simp⟩,
    mem_mixedIntPoints_iff.mpr fun _ _ ↦ ⟨0, by simp⟩⟩
  constrSet_nonempty := ⟨0, rfl⟩
  isClosed_constrSet := isClosed_singleton
  convex_constrSet := convex_singleton 0

private lemma counterexThm34_constr_eq : counterexThm34.constr = projFirstToFin1 := by
  ext x i; rw [projFirstToFin1_eq_toLp]; rfl

private lemma counterexThm34_isSmooth : counterexThm34.IsSmooth :=
  MixedIntegerNLP.isSmooth_iff _ |>.mpr
    ⟨contDiff_const, counterexThm34_constr_eq ▸ projFirstToFin1.contDiff⟩

private lemma counterexThm34_isIntegerBounded : counterexThm34.IsIntegerBounded := by
  rw [MixedIntegerNLP.isIntegerBounded_iff]
  intro i hi
  rw [Set.mem_singleton_iff.mp hi]
  refine ⟨⟨0, fun a ⟨x, hx, hxa⟩ ↦ ?_⟩, ⟨1, fun a ⟨x, hx, hxa⟩ ↦ ?_⟩⟩
  · exact_mod_cast (hxa ▸ (counterexThm34.mem_mixedIntSet_iff.mp hx).1.1 : (0 : ℝ) ≤ a)
  · exact_mod_cast (hxa ▸ (counterexThm34.mem_mixedIntSet_iff.mp hx).1.2.1 : (a : ℝ) ≤ 1)

private lemma counterexThm34_plNormSup_apply (u : EuclideanSpace ℝ (Fin 2)) :
    plNormSup 2 counterexThm34.intVars u = |u 0| :=
  plNormSup_eq_abs_of_unique (fun i ↦ by fin_cases i <;> simp [counterexThm34]) u

private lemma metricProj_zero_singleton {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    Optimization.metricProj ({0} : Set (EuclideanSpace ℝ (Fin m))) v = 0 :=
  Set.mem_singleton_iff.mp
    (Optimization.metricProj_mem ⟨0, rfl⟩ isClosed_singleton (convex_singleton 0) v)

private lemma norm_fin1_toLp (r : ℝ) :
    ‖(WithLp.toLp 2 ![r] : EuclideanSpace ℝ (Fin 1))‖ = |r| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private noncomputable def counterexMu : ℕ → ℝ
  | 0 => 1 / 2
  | k + 1 => (1 / 2 : ℝ) ^ (k + 1)

private lemma counterexMu_pos (j : ℕ) : 0 < counterexMu j := by
  cases j <;> simp [counterexMu]

private lemma pow_le_counterexMu (j : ℕ) : (1 / 2 : ℝ) ^ (j + 1) ≤ counterexMu j := by
  cases j with
  | zero => norm_num [counterexMu]
  | succ k => exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

private noncomputable def counterexX (j : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 + (1 / 2 : ℝ) ^ (2 * j + 4), 1]

/-- Safeguarded augmented Lagrangian trace on `counterexThm34` whose iterates lie on the $x_1 = 1$
integer fiber with shrinking criticality radii $\Delta_j = 2^{-(2j+5)}$ and converge to $(1, 1)$.
-/
noncomputable def counterexThm34Trace :
    ALMTrace counterexThm34 (plNormSup 2 counterexThm34.intVars) where
  μBar := 1
  Ys := {0}
  κμ := 1 / 2
  θμ := 1 / 2
  x := counterexX
  yHat _ := 0
  z j := counterexThm34.augSlack (counterexMu j) (counterexX j) 0
  v j := counterexThm34.constr (counterexX j) -
    counterexThm34.augSlack (counterexMu j) (counterexX j) 0
  y j := counterexThm34.augMultiplier (counterexMu j) (counterexX j) 0
  μ := counterexMu
  ε j := (1 / 2 : ℝ) ^ (j + 1)
  η j := (1 / 2 : ℝ) ^ (j + 1)
  μBar_pos := zero_lt_one
  proxBounded_at_μBar := fun _ hμ _ yH _ ↦
    bddBelow_augLagrangian_of_obj_nonneg counterexThm34 (fun _ ↦ le_rfl) hμ yH
  μ_zero_pos := by norm_num [counterexMu]
  μ_zero_le := by norm_num [counterexMu]
  ε_zero_pos := by norm_num
  η_zero_pos := by norm_num
  κμ_pos := by norm_num
  κμ_lt_one := by norm_num
  θμ_pos := by norm_num
  θμ_lt_one := by norm_num
  isBounded_Ys := Bornology.isBounded_singleton
  yHat_mem _ := Set.mem_singleton 0
  x_isEpsCritical j := by
    let rj : ℝ := (1 / 2 : ℝ) ^ (2 * j + 4)
    let Δj : ℝ := (1 / 2 : ℝ) ^ (2 * j + 5)
    have hrPos : 0 < rj := by positivity
    have hrLe1 : rj ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hxjMem : counterexX j ∈ counterexThm34.mixedIntSet := by
      rw [counterexThm34.mem_mixedIntSet_iff]
      refine ⟨?_, mem_mixedIntPoints_iff.mpr fun i hi ↦ ?_⟩
      · change 0 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 + rj ∧ 1 + rj ≤ 1 + 1
        exact ⟨zero_le_one, le_rfl, by linarith, by linarith⟩
      · rw [Set.mem_singleton_iff.mp hi]; exact ⟨1, by simp [counterexX]⟩
    have hμPos := counterexMu_pos j
    have hΔPos : 0 < Δj := by positivity
    rw [isEpsCritical_iff]
    refine ⟨hxjMem, Δj, hΔPos, ?_⟩
    rw [psiMeas_le_iff _ _ (counterexThm34.isCompact_mixedIntSet_inter_plBall
      counterexThm34_isIntegerBounded _ (counterexX j) Δj) hxjMem hΔPos.le]
    intro w hw
    have hwBall : |w 0 - (1 + rj)| ≤ Δj := by
      have hPl := mem_plBall_iff.mp hw.2
      rw [counterexThm34_plNormSup_apply, PiLp.sub_apply] at hPl
      simpa [counterexX, rj] using hPl
    have hDiffLe : (1 + rj) - w 0 ≤ Δj := by linarith [(abs_le.mp hwBall).1]
    rw [counterexThm34.gradient_augLagrangian_primal counterexThm34_isSmooth hμPos (counterexX j) 0]
    have hObjGrad : ∇ counterexThm34.obj (counterexX j) = 0 := by
      change ∇ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) (counterexX j) = 0; simp
    have hFderiv : fderiv ℝ counterexThm34.constr (counterexX j) = projFirstToFin1 := by
      rw [counterexThm34_constr_eq]; exact projFirstToFin1.fderiv
    have hSlack0 : counterexThm34.augSlack (counterexMu j) (counterexX j) 0 = 0 := by
      rw [MixedIntegerNLP.augSlack_apply]
      exact metricProj_zero_singleton (counterexThm34.constr (counterexX j) + counterexMu j • 0)
    rw [hObjGrad, zero_add, hFderiv, ContinuousLinearMap.adjoint_inner_left,
      MixedIntegerNLP.augMultiplier_apply, zero_add, hSlack0, sub_zero, inner_smul_left,
      RCLike.conj_to_real]
    have hInner : ⟪counterexThm34.constr (counterexX j), projFirstToFin1 (counterexX j - w)⟫_ℝ =
        (1 + rj) * ((1 + rj) - w 0) := by
      rw [projFirstToFin1_eq_toLp, PiLp.inner_apply, Fin.sum_univ_one]
      simp [counterexThm34, counterexX, rj, mul_comm]
    rw [hInner]
    have hInvLe : (counterexMu j)⁻¹ ≤ 2 ^ (j + 1) :=
      (inv_anti₀ (by positivity) (pow_le_counterexMu j)).trans_eq
        (by rw [one_div, inv_pow, inv_inv])
    have hEqProd : (2 : ℝ) ^ (j + 1) * (2 * Δj) = (1 / 2 : ℝ) ^ (j + 3) := by
      have hSplit : Δj = (1 / 2 : ℝ) ^ (j + 1) * (1 / 2) * (1 / 2) ^ (j + 3) := by
        dsimp [Δj]; rw [← pow_succ, ← pow_add]; congr 1; omega
      have hCancel : (2 : ℝ) ^ (j + 1) * (1 / 2 : ℝ) ^ (j + 1) = 1 := by
        rw [← mul_pow]; norm_num
      calc
        (2 : ℝ) ^ (j + 1) * (2 * Δj) =
            ((2 : ℝ) ^ (j + 1) * (1 / 2 : ℝ) ^ (j + 1)) * (2 * (1 / 2)) * (1 / 2) ^ (j + 3) := by
          rw [hSplit]; ring
        _ = (1 / 2 : ℝ) ^ (j + 3) := by rw [hCancel]; ring
    calc
      (counterexMu j)⁻¹ * ((1 + rj) * (1 + rj - w 0)) ≤ (counterexMu j)⁻¹ * (2 * Δj) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (inv_nonneg.mpr hμPos.le)
      _ ≤ 2 ^ (j + 1) * (2 * Δj) := mul_le_mul_of_nonneg_right hInvLe (by positivity)
      _ = (1 / 2 : ℝ) ^ (j + 3) := hEqProd
      _ ≤ (1 / 2 : ℝ) ^ (j + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  z_eq _ := rfl
  v_eq _ := rfl
  y_eq _ := rfl
  μ_one_eq := by norm_num [counterexMu]
  μ_succ_succ j := by
    have hvNorm : ∀ k : ℕ, ‖counterexThm34.constr (counterexX k) -
        counterexThm34.augSlack (counterexMu k) (counterexX k) 0‖ =
        1 + (1 / 2 : ℝ) ^ (2 * k + 4) := fun k ↦ by
      have hSl0 : counterexThm34.augSlack (counterexMu k) (counterexX k) 0 = 0 := by
        rw [MixedIntegerNLP.augSlack_apply]
        exact metricProj_zero_singleton (counterexThm34.constr (counterexX k) + counterexMu k • 0)
      rw [hSl0, sub_zero]
      change ‖(WithLp.toLp 2 ![1 + (1 / 2 : ℝ) ^ (2 * k + 4)] : EuclideanSpace ℝ (Fin 1))‖ = _
      rw [norm_fin1_toLp, abs_of_pos (by positivity)]
    have hGt : ¬ ‖counterexThm34.constr (counterexX (j + 1)) -
        counterexThm34.augSlack (counterexMu (j + 1)) (counterexX (j + 1)) 0‖ ≤
        max ((1 / 2 : ℝ) ^ (j + 1 + 1))
          ((1 / 2 : ℝ) * ‖counterexThm34.constr (counterexX j) -
            counterexThm34.augSlack (counterexMu j) (counterexX j) 0‖) := by
      rw [hvNorm (j + 1), hvNorm j, not_le]
      have hηLe : (1 / 2 : ℝ) ^ (j + 1 + 1) ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hrLe : (1 / 2 : ℝ) ^ (2 * j + 4) ≤ (1 / 2 : ℝ) ^ 4 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hPosNext : (0 : ℝ) < (1 / 2 : ℝ) ^ (2 * (j + 1) + 4) := by positivity
      linarith [max_lt (by linarith : (1 / 2 : ℝ) ^ (j + 1 + 1) < 1)
        (by linarith : (1 / 2 : ℝ) * (1 + (1 / 2 : ℝ) ^ (2 * j + 4)) < 1)]
    refine ⟨fun hLe ↦ False.elim (hGt hLe), fun _ ↦ ⟨counterexMu_pos (j + 2), ?_⟩⟩
    change (1 / 2 : ℝ) ^ (j + 2) ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (j + 1)
    ring_nf; exact le_rfl
  ε_nonneg _ := by positivity
  η_nonneg _ := by positivity
  tendsto_η := tendsto_half_pow_succ

/-- Counterexample showing that under all standing MINLP and prox-boundedness assumptions and
$\varepsilon_j \to 0$, an `ALMTrace` with shrinking criticality radii can converge to an infeasible
point $(1, 1)$ that is not critical for `feasibilityObj`. -/
theorem thm_minimalInfeasibility_counterexample :
    counterexThm34.IsStandardMINLP ∧
    counterexThm34.IsProxBounded {0} ∧
    Filter.Tendsto counterexThm34Trace.ε Filter.atTop (𝓝 0) ∧
    (∃ E, ∀ j, counterexThm34Trace.ε j ≤ E) ∧
    Filter.Tendsto counterexThm34Trace.x Filter.atTop (𝓝 (WithLp.toLp 2 ![1, 1])) ∧
    ¬ IsCriticalPoint (plNormSup 2 counterexThm34.intVars)
        counterexThm34.feasibilityObj counterexThm34.mixedIntSet (WithLp.toLp 2 ![1, 1]) := by
  have hStd : counterexThm34.IsStandardMINLP := by
    rw [MixedIntegerNLP.isStandardMINLP_iff]
    refine ⟨?_, counterexThm34_isSmooth, counterexThm34_isIntegerBounded⟩
    rw [MixedIntegerNLP.isWellPosed_iff]
    refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩⟩
    · rw [MixedIntegerNLP.mem_feasibleSet_iff, MixedIntegerNLP.isFeasible_iff,
        MixedIntegerNLP.mem_mixedIntSet_iff]
      refine ⟨⟨⟨by simp, by simp, by simp, by simp⟩,
        mem_mixedIntPoints_iff.mpr fun _ _ ↦ ⟨0, by simp⟩⟩, ?_⟩
      change WithLp.toLp 2 ![(0 : EuclideanSpace ℝ (Fin 2)) 0] ∈ ({0} : Set _)
      ext i; fin_cases i; simp
    · rintro _ ⟨_, _, rfl⟩; exact le_rfl
  have hxLim : Filter.Tendsto counterexThm34Trace.x Filter.atTop
      (𝓝 (WithLp.toLp 2 ![1, 1])) := by
    refine tendsto_euclidean_of_forall_coord fun i ↦ ?_
    fin_cases i
    · change Filter.Tendsto (fun j : ℕ ↦ 1 + (1 / 2 : ℝ) ^ (2 * j + 4)) Filter.atTop (𝓝 1)
      have hSub : StrictMono (fun j : ℕ ↦ 2 * j + 4) := fun _ _ hab ↦ by dsimp only; omega
      have hPow := (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).comp hSub.tendsto_atTop
      simpa using tendsto_const_nhds.add hPow
    · change Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (𝓝 1)
      exact tendsto_const_nhds
  refine ⟨hStd, counterexThm34Trace.isProxBounded, tendsto_half_pow_succ,
    ⟨1, fun _ ↦ pow_le_one₀ (by norm_num) (by norm_num)⟩, hxLim, fun hCrit ↦ ?_⟩
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  obtain ⟨_, Δ, hΔPos, hPsiLe⟩ := (isCriticalPoint_iff _ _ _ _).mp hCrit
  let δ := min Δ 1
  have hδPos : 0 < δ := lt_min hΔPos zero_lt_one
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 - δ, 0]
  have hwMem : w ∈ counterexThm34.mixedIntSet ∩
      plBall (plNormSup 2 counterexThm34.intVars) xStar Δ := by
    refine ⟨?_, mem_plBall_iff.mpr ?_⟩
    · rw [counterexThm34.mem_mixedIntSet_iff]
      refine ⟨?_, mem_mixedIntPoints_iff.mpr fun i hi ↦ ?_⟩
      · change 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 - δ ∧ 1 - δ ≤ 1 + 0
        exact ⟨le_rfl, zero_le_one, by linarith [min_le_right Δ 1], by linarith⟩
      · rw [Set.mem_singleton_iff.mp hi]; exact ⟨0, by simp [w]⟩
    · rw [counterexThm34_plNormSup_apply, PiLp.sub_apply]
      have hSub : w 0 - xStar 0 = -δ := by simp [w, xStar]
      rw [hSub, abs_neg, abs_of_pos hδPos]
      exact min_le_left Δ 1
  have hInnerLe := (le_psiMeas_of_mem _ _
    (counterexThm34.isCompact_mixedIntSet_inter_plBall counterexThm34_isIntegerBounded _ xStar Δ)
    hwMem).trans hPsiLe
  rw [counterexThm34.gradient_feasibilityObj counterexThm34_isSmooth xStar] at hInnerLe
  have hFderiv : fderiv ℝ counterexThm34.constr xStar = projFirstToFin1 := by
    rw [counterexThm34_constr_eq]; exact projFirstToFin1.fderiv
  have hProj0 : Optimization.metricProj counterexThm34.constrSet (counterexThm34.constr xStar) =
      0 := metricProj_zero_singleton _
  rw [hFderiv, hProj0, sub_zero, ContinuousLinearMap.adjoint_inner_left,
    projFirstToFin1_eq_toLp] at hInnerLe
  have hEval : ⟪counterexThm34.constr xStar, WithLp.toLp 2 ![(xStar - w) 0]⟫_ℝ = δ := by
    rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [counterexThm34, xStar, w]
  linarith [hEval]

end Papers.arxiv_2406_12436
