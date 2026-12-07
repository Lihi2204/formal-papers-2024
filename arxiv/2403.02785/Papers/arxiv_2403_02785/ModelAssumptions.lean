module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Ashrafyan, Diogo Gomes, "A
   Fully-discrete Semi-Lagrangian scheme for a price formation MFG model", arXiv:2403.02785 (v2),
   https://arxiv.org/abs/2403.02785. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous Price-Formation Mean-Field Game Model, Assumptions, and Legendre Duality

This module formalizes the continuous optimal-control formulation, classical PDE-balance system,
standing structural assumptions, Legendre-Fenchel convex duality, envelope calculus, and a joint
non-degenerate witness for the deterministic price-formation mean-field game studied in
`arXiv:2403.02785v2`, proved in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2403_02785.stateTrajectory`, `Papers.arxiv_2403_02785.IsAdmissibleControlOn`,
  `Papers.arxiv_2403_02785.piecewiseControl`, `Papers.arxiv_2403_02785.runningCost`,
  `Papers.arxiv_2403_02785.costFunctional`, `Papers.arxiv_2403_02785.valueFunction`:
  agent trajectories, bounded measurable controls, running and total costs, terminal identity
  `valueFunction_self`, and Dynamic Programming Principle `valueFunction_dpp`.
* `Papers.arxiv_2403_02785.legendreHamiltonian`, `Papers.arxiv_2403_02785.feedbackControl`,
  `Papers.arxiv_2403_02785.IsClassicalMFGSolution`: Legendre-Fenchel Hamiltonian, optimal
  feedback control, Borel pushforward identities (`integral_map_pushforward`,
  `measure_map_comp_pushforward`, `measure_map_stateTrajectory_comp`), classical MFG PDE-balance
  solution predicate, and feedback-balance equivalence (`balance_feedbackControl_iff`).
* `Papers.arxiv_2403_02785.IsUniformlyConvexCost`,
  `Papers.arxiv_2403_02785.IsLegendreMFGHamiltonian`,
  `Papers.arxiv_2403_02785.HasHamiltonianDerivBounds`,
  `Papers.arxiv_2403_02785.HasBoundedSecondDerivatives`,
  `Papers.arxiv_2403_02785.HasLipschitzConvexData`,
  `Papers.arxiv_2403_02785.IsC1SupplyOn`,
  `Papers.arxiv_2403_02785.IsCompactlySupportedProbDensity`: standing structural assumptions.
* `Papers.arxiv_2403_02785.marginalCostInv`: canonical inverse $(l_0')^{-1}$ of marginal cost,
  exact Legendre attainment (`IsLegendreMFGHamiltonian.apply_eq`), Fenchel-Young inequality and
  maximizer characterization, envelope derivatives $D_p H(x, p) = -(l_0')^{-1}(-p)$ and
  $D^2_{pp} H(x, p) = (l_0''((l_0')^{-1}(-p)))^{-1} \in (0, \kappa^{-1}]$, $C^2$ smoothness,
  convexity, and Bregman divergence nonnegativity.
* `Papers.arxiv_2403_02785.quadCost`, `Papers.arxiv_2403_02785.hypPotential`,
  `Papers.arxiv_2403_02785.bumpDensity`, `Papers.arxiv_2403_02785.sinSupply`,
  `Papers.arxiv_2403_02785.exists_joint_nondegenerate_assumptions`: explicit smooth non-constant
  intended-domain data simultaneously satisfying all six structural assumptions.

## Source correspondence

* Problem `\label{pro1}`, `\eqref{eq:MFG}`, `\eqref{eq:initial_terminal}`:
  `IsClassicalMFGSolution`.
* Section `\label{sec:background}`, `\eqref{eq:dynamics}`, `\eqref{eq:functional}`,
  `\eqref{eq:u_inf}`, `\eqref{eq:dpp}`: `stateTrajectory`, `stateTrajectory_self`,
  `stateTrajectory_const`, `stateTrajectory_trans`, `hasDerivAt_stateTrajectory`,
  `IsAdmissibleControlOn`, `runningCost`, `costFunctional`, `valueFunction`, `valueFunction_self`,
  `valueFunction_dpp`, `costFunctional_bddBelow`.
* Section `\label{sec:background}`, `\eqref{eq:Legendre_transform}`, `\eqref{eq:feedback}`,
  `\eqref{eq:push_forward}`, `\eqref{eq:balance_alpha}`, `\eqref{eq:balance_DpH}`:
  `legendreHamiltonian`, `feedbackControl`, `integral_map_pushforward`,
  `measure_map_comp_pushforward`, `measure_map_stateTrajectory_comp`,
  `balance_feedbackControl_iff`.
* Section `\label{sec:Assumptions}`, `\label{hyp:H_l_0}`–`\label{hyp:compactness}`:
  `IsUniformlyConvexCost`, `IsLegendreMFGHamiltonian`, `HasHamiltonianDerivBounds`,
  `HasBoundedSecondDerivatives`, `HasLipschitzConvexData`, `IsC1SupplyOn`,
  `IsCompactlySupportedProbDensity`, and `exists_joint_nondegenerate_assumptions`.

## Formalization Notes

* In `arXiv:2403.02785v2`, `\eqref{eq:dpp}` (line 230) writes the dynamic programming formula with
  infimum index $\alpha \in \mathcal{A}_t$ and frozen integrand $L(X(t - h), t - h, \alpha(s))$;
  the exact continuous identity optimizes over $\alpha \in \mathcal{A}_{t - h}$ with running
  integrand $L(X(s), s, \alpha(s))$ (`valueFunction_dpp`).
* In `arXiv:2403.02785v2`, Section 3 (line 317) remarks that `\ref{hyp:H_bound}` implies
  $|D^2_{pp} H(x, p)| < C$; the upper bound actually follows from `\ref{hyp:H_l_0}` as
  $0 < D^2_{pp} H(x, p) \le \kappa^{-1}$ (`IsLegendreMFGHamiltonian.iteratedDeriv_two_pos`,
  `IsLegendreMFGHamiltonian.iteratedDeriv_two_le_inv`), whereas $C$ in `\ref{hyp:H_bound}` bounds
  $|D^3_{ppp} H|$ and can be smaller than $\kappa^{-1}$.
* In `arXiv:2403.02785v2`, `\ref{hyp:V_uT_m0_2nd_derivative}` writes $\|V\|_{C^2} \le C$ and
  $\|\bar{u}\|_{C^2} \le C$ alongside global convexity on $\mathbb{R}$ in
  `\ref{hyp:V_uT_Lipschitz_convex}`. Since any convex function on $\mathbb{R}$ bounded above is
  constant (`convexOn_univ_const_of_bddAbove`), `HasBoundedSecondDerivatives` bounds derivatives of
  order $1$ and $2$ rather than zeroth-order suprema of $V$ and $\bar{u}$.
-/

@[expose] public section

namespace Papers.arxiv_2403_02785

/-! ### Section 1: State Trajectories, Admissible Controls, and Dynamic Programming -/

/-- Agent asset trajectory $s \mapsto x + \int_t^s \alpha(r)\,dr$ starting at `x` at time `t`. -/
noncomputable def stateTrajectory (x t : ℝ) (α : ℝ → ℝ) (s : ℝ) : ℝ :=
  x + ∫ r in t..s, α r
theorem stateTrajectory_def (x t : ℝ) (α : ℝ → ℝ) :
    stateTrajectory x t α = fun s ↦ x + ∫ r in t..s, α r := rfl
theorem stateTrajectory_apply (x t : ℝ) (α : ℝ → ℝ) (s : ℝ) :
    stateTrajectory x t α s = x + ∫ r in t..s, α r := rfl

/-- At the initial time `t`, `stateTrajectory x t α t` equals the initial state `x`. -/
@[simp, grind =] theorem stateTrajectory_self (x t : ℝ) (α : ℝ → ℝ) :
    stateTrajectory x t α t = x := by simp [stateTrajectory_apply]

/-- Under a constant control `c`, `stateTrajectory` evolves linearly as `x + (s - t) * c`. -/
@[simp] theorem stateTrajectory_const (x t c s : ℝ) :
    stateTrajectory x t (fun _ ↦ c) s = x + (s - t) * c := by simp [stateTrajectory_apply]

/-- Semigroup flow additivity of `stateTrajectory` across an intermediate time `t₁`. -/
theorem stateTrajectory_trans {x t t₁ s : ℝ} {α : ℝ → ℝ}
    (h₁ : IntervalIntegrable α MeasureTheory.volume t t₁)
    (h₂ : IntervalIntegrable α MeasureTheory.volume t₁ s) :
    stateTrajectory (stateTrajectory x t α t₁) t₁ α s = stateTrajectory x t α s := by
  simp only [stateTrajectory_apply]
  rw [add_assoc, intervalIntegral.integral_add_adjacent_intervals h₁ h₂]

/-- Time derivative of `stateTrajectory x t α` under a continuous control `α`. -/
theorem hasDerivAt_stateTrajectory {x t s : ℝ} {α : ℝ → ℝ} (hcont : Continuous α) :
    HasDerivAt (stateTrajectory x t α) (α s) s := by
  simpa [stateTrajectory_def] using
    (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable t s)
      (hcont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds s))
      hcont.continuousAt).const_add x

/-- Admissible trading controls on `[t, T]`: measurable functions uniformly bounded on `[t, T]`. -/
def IsAdmissibleControlOn (t T : ℝ) (α : ℝ → ℝ) : Prop :=
  Measurable α ∧ ∃ M ≥ 0, ∀ s ∈ Set.Icc t T, |α s| ≤ M
theorem isAdmissibleControlOn_def (t T : ℝ) (α : ℝ → ℝ) :
    IsAdmissibleControlOn t T α = (Measurable α ∧ ∃ M ≥ 0, ∀ s ∈ Set.Icc t T, |α s| ≤ M) := rfl
@[simp, grind =] theorem isAdmissibleControlOn_iff {t T : ℝ} {α : ℝ → ℝ} :
    IsAdmissibleControlOn t T α ↔ Measurable α ∧ ∃ M ≥ 0, ∀ s ∈ Set.Icc t T, |α s| ≤ M := Iff.rfl

/-- Constant controls are admissible on every time interval `[t, T]`. -/
theorem isAdmissibleControlOn_const (t T c : ℝ) : IsAdmissibleControlOn t T (fun _ ↦ c) :=
  ⟨measurable_const, |c|, abs_nonneg c, fun _ _ ↦ le_rfl⟩

/-- Admissibility on `[t₁, T₁]` restricts to every subinterval `[t₂, T₂] ⊆ [t₁, T₁]`. -/
theorem IsAdmissibleControlOn.mono {t₁ T₁ t₂ T₂ : ℝ} {α : ℝ → ℝ}
    (h : IsAdmissibleControlOn t₁ T₁ α) (ht : t₁ ≤ t₂) (hT : T₂ ≤ T₁) :
    IsAdmissibleControlOn t₂ T₂ α := by
  rcases h with ⟨hmeas, M, hM₀, hM⟩
  exact ⟨hmeas, M, hM₀, fun s hs ↦ hM s (Set.Icc_subset_Icc ht hT hs)⟩
private lemma intervalIntegrable_of_measurable_bound {a b M : ℝ} {f : ℝ → ℝ}
    (hf : Measurable f) (hbnd : ∀ s ∈ Set.uIoc a b, ‖f s‖ ≤ M) :
    IntervalIntegrable f MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff]
  refine (intervalIntegrable_iff.mp (intervalIntegrable_const (c := M))).mono'
    hf.aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with s hs
  exact hbnd s hs

/-- Every admissible control on `[t, T]` is interval-integrable between endpoints in `[t, T]`. -/
theorem IsAdmissibleControlOn.intervalIntegrable {t T a b : ℝ} {α : ℝ → ℝ}
    (h : IsAdmissibleControlOn t T α) (ha : a ∈ Set.Icc t T) (hb : b ∈ Set.Icc t T) :
    IntervalIntegrable α MeasureTheory.volume a b := by
  rcases h with ⟨hmeas, M, _, hM⟩
  have hsub : Set.uIoc a b ⊆ Set.Icc t T :=
    Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ha hb)
  exact intervalIntegrable_of_measurable_bound hmeas fun s hs ↦ by
    simpa [Real.norm_eq_abs] using hM s (hsub hs)

/-- Increment bound on `stateTrajectory` driven by a control bounded by `M` on `[t, T]`. -/
theorem stateTrajectory_sub_le_of_bound {x t T a b M : ℝ} {α : ℝ → ℝ}
    (hmeas : Measurable α) (hM₀ : 0 ≤ M) (hM : ∀ s ∈ Set.Icc t T, |α s| ≤ M)
    (ha : a ∈ Set.Icc t T) (hb : b ∈ Set.Icc t T) :
    |stateTrajectory x t α b - stateTrajectory x t α a| ≤ M * |b - a| := by
  have hadm : IsAdmissibleControlOn t T α := ⟨hmeas, M, hM₀, hM⟩
  have hsub : stateTrajectory x t α b - stateTrajectory x t α a = ∫ r in a..b, α r := by
    simp only [stateTrajectory_apply]
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hadm.intervalIntegrable ⟨le_rfl, ha.1.trans ha.2⟩ ha) (hadm.intervalIntegrable ha hb)]
  rw [hsub]
  have huIoc : ∀ r ∈ Set.uIoc a b, ‖α r‖ ≤ M := fun r hr ↦ by
    simpa [Real.norm_eq_abs] using
      hM r (Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ha hb) hr)
  simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const huIoc

/-- Continuity on `[t, T]` of `stateTrajectory x t α` for any admissible control `α`. -/
theorem IsAdmissibleControlOn.continuousOn_stateTrajectory {x t T : ℝ} {α : ℝ → ℝ}
    (h : IsAdmissibleControlOn t T α) :
    ContinuousOn (stateTrajectory x t α) (Set.Icc t T) := by
  rcases h with ⟨hmeas, M, hM₀, hM⟩
  rw [Metric.continuousOn_iff]
  intro a ha ε hε
  refine ⟨ε / (M + 1), div_pos hε (by linarith), fun b hb hab ↦ ?_⟩
  have hbound := stateTrajectory_sub_le_of_bound (x := x) hmeas hM₀ hM ha hb
  rw [Real.dist_eq] at hab ⊢
  have h1 : M * |b - a| ≤ (M + 1) * |b - a| := by nlinarith [abs_nonneg (b - a)]
  have h2 : (M + 1) * |b - a| < (M + 1) * (ε / (M + 1)) :=
    mul_lt_mul_of_pos_left hab (by linarith)
  linarith [mul_div_cancel₀ ε (by linarith : M + 1 ≠ 0)]

/-- Piecewise concatenation of two controls `α₁` and `α₂` at switching time `t₁`. -/
noncomputable def piecewiseControl (t₁ : ℝ) (α₁ α₂ : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s ≤ t₁ then α₁ s else α₂ s
theorem piecewiseControl_def (t₁ : ℝ) (α₁ α₂ : ℝ → ℝ) :
    piecewiseControl t₁ α₁ α₂ = fun s ↦ if s ≤ t₁ then α₁ s else α₂ s := rfl
@[simp, grind =] theorem piecewiseControl_apply (t₁ : ℝ) (α₁ α₂ : ℝ → ℝ) (s : ℝ) :
    piecewiseControl t₁ α₁ α₂ s = if s ≤ t₁ then α₁ s else α₂ s := rfl

/-- Piecewise glueing of admissible controls at `t₁ ∈ [t, T]` preserves admissibility. -/
theorem IsAdmissibleControlOn.piecewise {t t₁ T : ℝ} {α₁ α₂ : ℝ → ℝ}
    (h₁ : IsAdmissibleControlOn t t₁ α₁) (h₂ : IsAdmissibleControlOn t₁ T α₂) :
    IsAdmissibleControlOn t T (piecewiseControl t₁ α₁ α₂) := by
  rcases h₁ with ⟨hm₁, M₁, hM₁₀, hM₁⟩
  rcases h₂ with ⟨hm₂, M₂, _, hM₂⟩
  refine ⟨Measurable.ite measurableSet_Iic hm₁ hm₂, max M₁ M₂, le_max_of_le_left hM₁₀,
    fun s hs ↦ ?_⟩
  simp only [piecewiseControl_apply]
  split_ifs with hle
  · exact (hM₁ s ⟨hs.1, hle⟩).trans (le_max_left M₁ M₂)
  · push Not at hle; exact (hM₂ s ⟨hle.le, hs.2⟩).trans (le_max_right M₁ M₂)

/-- Instantaneous running cost $L(x, t, a) = l_0(a) + V(x) + \varpi(t) a$. -/
def runningCost (l₀ V ϖ : ℝ → ℝ) (x t a : ℝ) : ℝ := l₀ a + V x + ϖ t * a
theorem runningCost_def (l₀ V ϖ : ℝ → ℝ) :
    runningCost l₀ V ϖ = fun x t a ↦ l₀ a + V x + ϖ t * a := rfl
@[simp, grind =] theorem runningCost_apply (l₀ V ϖ : ℝ → ℝ) (x t a : ℝ) :
    runningCost l₀ V ϖ x t a = l₀ a + V x + ϖ t * a := rfl

/-- Total agent cost functional $J(x, t, \alpha) = \int_t^T L(X(s), s, \alpha(s))\,ds +
\bar{u}(X(T))$. -/
noncomputable def costFunctional (l₀ V ϖ uBar : ℝ → ℝ) (T x t : ℝ) (α : ℝ → ℝ) : ℝ :=
  (∫ s in t..T, runningCost l₀ V ϖ (stateTrajectory x t α s) s (α s)) +
    uBar (stateTrajectory x t α T)
theorem costFunctional_def (l₀ V ϖ uBar : ℝ → ℝ) (T x t : ℝ) :
    costFunctional l₀ V ϖ uBar T x t =
      fun α ↦ (∫ s in t..T, runningCost l₀ V ϖ (stateTrajectory x t α s) s (α s)) +
        uBar (stateTrajectory x t α T) := rfl
@[simp, grind =] theorem costFunctional_apply (l₀ V ϖ uBar : ℝ → ℝ) (T x t : ℝ) (α : ℝ → ℝ) :
    costFunctional l₀ V ϖ uBar T x t α =
      (∫ s in t..T, runningCost l₀ V ϖ (stateTrajectory x t α s) s (α s)) +
        uBar (stateTrajectory x t α T) := rfl

/-- Interval integrability of the running cost along an admissible trajectory under continuous
model data `l₀`, `V`, and `ϖ`. -/
theorem IsAdmissibleControlOn.intervalIntegrable_runningCost {l₀ V ϖ : ℝ → ℝ}
    {t T x a b : ℝ} {α : ℝ → ℝ} (hadm : IsAdmissibleControlOn t T α)
    (hl₀ : Continuous l₀) (hV : Continuous V) (hϖ : Continuous ϖ)
    (ha : a ∈ Set.Icc t T) (hb : b ∈ Set.Icc t T) :
    IntervalIntegrable (fun s ↦ runningCost l₀ V ϖ (stateTrajectory x t α s) s (α s))
      MeasureTheory.volume a b := by
  have hsub_uIcc : Set.uIcc a b ⊆ Set.Icc t T := Set.uIcc_subset_Icc ha hb
  have hV_int : IntervalIntegrable (fun s ↦ V (stateTrajectory x t α s))
      MeasureTheory.volume a b :=
    (hV.comp_continuousOn (hadm.continuousOn_stateTrajectory.mono hsub_uIcc)).intervalIntegrable
  rcases hadm with ⟨hmeas, M, _, hM⟩
  obtain ⟨Cl, hCl⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-M) M)
    hl₀.continuousOn
  obtain ⟨Cw, hCw⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc t T)
    hϖ.continuousOn
  have hl_int : IntervalIntegrable (fun s ↦ l₀ (α s)) MeasureTheory.volume a b :=
    intervalIntegrable_of_measurable_bound (hl₀.measurable.comp hmeas) fun s hs ↦
      hCl (α s) (abs_le.mp (hM s (Set.uIoc_subset_uIcc.trans hsub_uIcc hs)))
  have hw_int : IntervalIntegrable (fun s ↦ ϖ s * α s) MeasureTheory.volume a b :=
    intervalIntegrable_of_measurable_bound (hϖ.measurable.mul hmeas) fun s hs ↦ by
      have hs' : s ∈ Set.Icc t T := Set.uIoc_subset_uIcc.trans hsub_uIcc hs
      rw [norm_mul]
      exact mul_le_mul ((hCw s hs').trans (le_max_left Cw 0))
        (by simpa [Real.norm_eq_abs] using hM s hs') (norm_nonneg _) (le_max_right Cw 0)
  simpa [runningCost_apply] using (hl_int.add hV_int).add hw_int

/-- Optimal control value function $u(x, t) = \inf_{\alpha \in \mathcal{A}_t} J(x, t, \alpha)$. -/
noncomputable def valueFunction (l₀ V ϖ uBar : ℝ → ℝ) (T x t : ℝ) : ℝ :=
  sInf {costFunctional l₀ V ϖ uBar T x t α | α ∈ {β | IsAdmissibleControlOn t T β}}
theorem valueFunction_def (l₀ V ϖ uBar : ℝ → ℝ) (T : ℝ) :
    valueFunction l₀ V ϖ uBar T =
      fun x t ↦ sInf {costFunctional l₀ V ϖ uBar T x t α | α ∈ {β | IsAdmissibleControlOn t T β}} :=
  rfl
theorem valueFunction_apply (l₀ V ϖ uBar : ℝ → ℝ) (T x t : ℝ) :
    valueFunction l₀ V ϖ uBar T x t =
      sInf {costFunctional l₀ V ϖ uBar T x t α | α ∈ {β | IsAdmissibleControlOn t T β}} := rfl

/-- Terminal boundary condition $u(x, T) = \bar{u}(x)$ for `valueFunction`. -/
@[simp, grind =] theorem valueFunction_self (l₀ V ϖ uBar : ℝ → ℝ) (T x : ℝ) :
    valueFunction l₀ V ϖ uBar T x T = uBar x := by
  rw [valueFunction_apply]
  have hset :
      {costFunctional l₀ V ϖ uBar T x T α | α ∈ {β | IsAdmissibleControlOn T T β}} = {uBar x} := by
    ext y
    simp only [Set.mem_ofPred, Set.mem_singleton_iff, costFunctional_apply,
      intervalIntegral.integral_same, stateTrajectory_self, zero_add]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun hy ↦ ⟨fun _ ↦ 0, isAdmissibleControlOn_const T T 0, hy.symm⟩⟩
  rw [hset, csInf_singleton]
private lemma stateTrajectory_piecewise_left {x t₀ t₁ s : ℝ} {α₁ α₂ : ℝ → ℝ}
    (ht₀s : t₀ ≤ s) (hst₁ : s ≤ t₁) :
    stateTrajectory x t₀ (piecewiseControl t₁ α₁ α₂) s = stateTrajectory x t₀ α₁ s := by
  simp only [stateTrajectory_apply, intervalIntegral.integral_of_le ht₀s]
  congr 1
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
  simp [piecewiseControl_apply, hr.2.trans hst₁]
private lemma stateTrajectory_piecewise_right {x t₀ t₁ T s : ℝ} {α₁ α₂ : ℝ → ℝ}
    (h₁ : IsAdmissibleControlOn t₀ t₁ α₁) (h₂ : IsAdmissibleControlOn t₁ T α₂)
    (ht₀t₁ : t₀ ≤ t₁) (ht₁s : t₁ ≤ s) (hsT : s ≤ T) :
    stateTrajectory x t₀ (piecewiseControl t₁ α₁ α₂) s =
      stateTrajectory (stateTrajectory x t₀ α₁ t₁) t₁ α₂ s := by
  have hp : IsAdmissibleControlOn t₀ T (piecewiseControl t₁ α₁ α₂) := h₁.piecewise h₂
  have htr := stateTrajectory_trans (x := x)
    (hp.intervalIntegrable ⟨le_rfl, ht₀t₁.trans (ht₁s.trans hsT)⟩ ⟨ht₀t₁, ht₁s.trans hsT⟩)
    (hp.intervalIntegrable ⟨ht₀t₁, ht₁s.trans hsT⟩ ⟨ht₀t₁.trans ht₁s, hsT⟩)
  rw [← htr, stateTrajectory_piecewise_left (t₁ := t₁) ht₀t₁ le_rfl]
  simp only [stateTrajectory_apply, intervalIntegral.integral_of_le ht₁s]
  congr 1
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
  simp [piecewiseControl_apply, not_le.mpr hr.1]
private lemma costFunctional_piecewise {l₀ V ϖ uBar : ℝ → ℝ} {t₀ t₁ T x : ℝ} {α₁ α₂ : ℝ → ℝ}
    (hl₀ : Continuous l₀) (hV : Continuous V) (hϖ : Continuous ϖ)
    (ht₀t₁ : t₀ ≤ t₁) (ht₁T : t₁ ≤ T)
    (h₁ : IsAdmissibleControlOn t₀ t₁ α₁) (h₂ : IsAdmissibleControlOn t₁ T α₂) :
    costFunctional l₀ V ϖ uBar T x t₀ (piecewiseControl t₁ α₁ α₂) =
      (∫ s in t₀..t₁, runningCost l₀ V ϖ (stateTrajectory x t₀ α₁ s) s (α₁ s)) +
        costFunctional l₀ V ϖ uBar T (stateTrajectory x t₀ α₁ t₁) t₁ α₂ := by
  have hp : IsAdmissibleControlOn t₀ T (piecewiseControl t₁ α₁ α₂) := h₁.piecewise h₂
  have ht₀T : t₀ ≤ T := ht₀t₁.trans ht₁T
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hp.intervalIntegrable_runningCost (x := x) hl₀ hV hϖ ⟨le_rfl, ht₀T⟩ ⟨ht₀t₁, ht₁T⟩)
    (hp.intervalIntegrable_runningCost (x := x) hl₀ hV hϖ ⟨ht₀t₁, ht₁T⟩ ⟨ht₀T, le_rfl⟩)
  have hleft :
      (∫ s in t₀..t₁, runningCost l₀ V ϖ (stateTrajectory x t₀ (piecewiseControl t₁ α₁ α₂) s) s
          (piecewiseControl t₁ α₁ α₂ s)) =
        ∫ s in t₀..t₁, runningCost l₀ V ϖ (stateTrajectory x t₀ α₁ s) s (α₁ s) := by
    simp only [intervalIntegral.integral_of_le ht₀t₁]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [stateTrajectory_piecewise_left (s := s) hs.1.le hs.2]
    simp [piecewiseControl_apply, hs.2]
  have hright :
      (∫ s in t₁..T, runningCost l₀ V ϖ (stateTrajectory x t₀ (piecewiseControl t₁ α₁ α₂) s) s
          (piecewiseControl t₁ α₁ α₂ s)) =
        ∫ s in t₁..T, runningCost l₀ V ϖ
          (stateTrajectory (stateTrajectory x t₀ α₁ t₁) t₁ α₂ s) s (α₂ s) := by
    simp only [intervalIntegral.integral_of_le ht₁T]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [stateTrajectory_piecewise_right h₁ h₂ ht₀t₁ hs.1.le hs.2]
    simp [piecewiseControl_apply, not_le.mpr hs.1]
  simp only [costFunctional_apply]
  rw [← hadj, hleft, hright, stateTrajectory_piecewise_right h₁ h₂ ht₀t₁ ht₁T le_rfl, add_assoc]

/-- Dynamic Programming Principle for `valueFunction`: for `0 ≤ h` and `t ≤ T`, the value function
at `(x, t - h)` equals the infimum of the running cost over `[t - h, t]` plus continuation value
`valueFunction l₀ V ϖ uBar T (stateTrajectory x (t - h) α t) t`. -/
theorem valueFunction_dpp {l₀ V ϖ uBar : ℝ → ℝ} {T x t h : ℝ}
    (hl₀ : Continuous l₀) (hV : Continuous V) (hϖ : Continuous ϖ)
    (hh : 0 ≤ h) (htT : t ≤ T)
    (hbdd : BddBelow
      {costFunctional l₀ V ϖ uBar T x (t - h) α | α ∈ {β | IsAdmissibleControlOn (t - h) T β}}) :
    valueFunction l₀ V ϖ uBar T x (t - h) =
      sInf {(∫ s in (t - h)..t, runningCost l₀ V ϖ (stateTrajectory x (t - h) α s) s (α s)) +
        valueFunction l₀ V ϖ uBar T (stateTrajectory x (t - h) α t) t |
        α ∈ {β | IsAdmissibleControlOn (t - h) T β}} := by
  have ht₀t : t - h ≤ t := by linarith
  let S₁ := {costFunctional l₀ V ϖ uBar T x (t - h) α | α ∈ {β | IsAdmissibleControlOn (t - h) T β}}
  let S₂ := {(∫ s in (t - h)..t, runningCost l₀ V ϖ (stateTrajectory x (t - h) α s) s (α s)) +
    valueFunction l₀ V ϖ uBar T (stateTrajectory x (t - h) α t) t |
    α ∈ {β | IsAdmissibleControlOn (t - h) T β}}
  have hS₁_ne : S₁.Nonempty := ⟨_, fun _ ↦ 0, isAdmissibleControlOn_const (t - h) T 0, rfl⟩
  have hS₂_ne : S₂.Nonempty := ⟨_, fun _ ↦ 0, isAdmissibleControlOn_const (t - h) T 0, rfl⟩
  have hglue_lb : ∀ α₁, IsAdmissibleControlOn (t - h) T α₁ →
      BddBelow {costFunctional l₀ V ϖ uBar T (stateTrajectory x (t - h) α₁ t) t α₂ |
        α₂ ∈ {β | IsAdmissibleControlOn t T β}} ∧
      sInf S₁ ≤ (∫ s in (t - h)..t, runningCost l₀ V ϖ (stateTrajectory x (t - h) α₁ s) s (α₁ s)) +
        valueFunction l₀ V ϖ uBar T (stateTrajectory x (t - h) α₁ t) t := by
    intro α₁ hα₁
    let I₁ := ∫ s in (t - h)..t, runningCost l₀ V ϖ (stateTrajectory x (t - h) α₁ s) s (α₁ s)
    let Sy := {costFunctional l₀ V ϖ uBar T (stateTrajectory x (t - h) α₁ t) t α₂ |
      α₂ ∈ {β | IsAdmissibleControlOn t T β}}
    have hSy_ne : Sy.Nonempty := ⟨_, fun _ ↦ 0, isAdmissibleControlOn_const t T 0, rfl⟩
    have hpw : ∀ z ∈ Sy, sInf S₁ - I₁ ≤ z := by
      rintro z ⟨α₂, hα₂, rfl⟩
      have hα₁' : IsAdmissibleControlOn (t - h) t α₁ := hα₁.mono le_rfl htT
      have hle := csInf_le hbdd ⟨piecewiseControl t α₁ α₂, hα₁'.piecewise hα₂, rfl⟩
      rw [costFunctional_piecewise hl₀ hV hϖ ht₀t htT hα₁' hα₂] at hle; linarith
    refine ⟨⟨sInf S₁ - I₁, hpw⟩, ?_⟩
    rw [valueFunction_apply]; linarith [le_csInf hSy_ne hpw]
  have hS₂_bdd : BddBelow S₂ := ⟨sInf S₁, by rintro z ⟨α₁, hα₁, rfl⟩; exact (hglue_lb α₁ hα₁).2⟩
  rw [valueFunction_apply]
  refine le_antisymm (le_csInf hS₂_ne <| by rintro z ⟨α₁, hα₁, rfl⟩; exact (hglue_lb α₁ hα₁).2) ?_
  refine le_csInf hS₁_ne ?_
  rintro z ⟨α, hα, rfl⟩
  have hval_le : valueFunction l₀ V ϖ uBar T (stateTrajectory x (t - h) α t) t ≤
      costFunctional l₀ V ϖ uBar T (stateTrajectory x (t - h) α t) t α := by
    rw [valueFunction_apply]; exact csInf_le (hglue_lb α hα).1 ⟨α, hα.mono ht₀t le_rfl, rfl⟩
  have ht₀T : t - h ≤ T := ht₀t.trans htT
  have hsplit : costFunctional l₀ V ϖ uBar T x (t - h) α =
      (∫ s in (t - h)..t, runningCost l₀ V ϖ (stateTrajectory x (t - h) α s) s (α s)) +
        costFunctional l₀ V ϖ uBar T (stateTrajectory x (t - h) α t) t α := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hα.intervalIntegrable_runningCost (x := x) hl₀ hV hϖ ⟨le_rfl, ht₀T⟩ ⟨ht₀t, htT⟩)
      (hα.intervalIntegrable_runningCost (x := x) hl₀ hV hϖ ⟨ht₀t, htT⟩ ⟨ht₀T, le_rfl⟩)
    have hright :
        (∫ s in t..T, runningCost l₀ V ϖ (stateTrajectory x (t - h) α s) s (α s)) =
          ∫ s in t..T, runningCost l₀ V ϖ
            (stateTrajectory (stateTrajectory x (t - h) α t) t α s) s (α s) := by
      simp only [intervalIntegral.integral_of_le htT]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [stateTrajectory_trans (hα.intervalIntegrable ⟨le_rfl, ht₀T⟩ ⟨ht₀t, htT⟩)
        (hα.intervalIntegrable ⟨ht₀t, htT⟩ ⟨ht₀t.trans hs.1.le, hs.2⟩)]
    simp only [costFunctional_apply]
    rw [← hadj, hright, stateTrajectory_trans (hα.intervalIntegrable ⟨le_rfl, ht₀T⟩ ⟨ht₀t, htT⟩)
      (hα.intervalIntegrable ⟨ht₀t, htT⟩ ⟨ht₀T, le_rfl⟩), add_assoc]
  linarith [csInf_le hS₂_bdd ⟨α, hα, rfl⟩]

/-! ### Section 2: Legendre Hamiltonian, Feedback, Pushforward, and Classical MFG System -/

/-- Legendre-Fenchel Hamiltonian $H(x, p) = \sup_{\alpha \in \mathbb{R}} (-p \alpha - l_0(\alpha)
- V(x))$. -/
noncomputable def legendreHamiltonian (l₀ V : ℝ → ℝ) (x p : ℝ) : ℝ :=
  sSup (Set.range fun α : ℝ ↦ -p * α - l₀ α - V x)
theorem legendreHamiltonian_def (l₀ V : ℝ → ℝ) :
    legendreHamiltonian l₀ V = fun x p ↦ sSup (Set.range fun α : ℝ ↦ -p * α - l₀ α - V x) := rfl
@[simp, grind =] theorem legendreHamiltonian_apply (l₀ V : ℝ → ℝ) (x p : ℝ) :
    legendreHamiltonian l₀ V x p = sSup (Set.range fun α : ℝ ↦ -p * α - l₀ α - V x) := rfl

/-- Optimal feedback control $\alpha^*(x, t) = -D_p H(x, \varpi(t) + u_x(x, t))$. -/
noncomputable def feedbackControl (H : ℝ → ℝ → ℝ) (ϖ : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  -deriv (H x) (ϖ t + deriv (fun y ↦ u (y, t)) x)
theorem feedbackControl_def (H : ℝ → ℝ → ℝ) (ϖ : ℝ → ℝ) (u : ℝ × ℝ → ℝ) :
    feedbackControl H ϖ u = fun x t ↦ -deriv (H x) (ϖ t + deriv (fun y ↦ u (y, t)) x) := rfl
@[simp, grind =] theorem feedbackControl_apply (H : ℝ → ℝ → ℝ) (ϖ : ℝ → ℝ) (u : ℝ × ℝ → ℝ)
    (x t : ℝ) : feedbackControl H ϖ u x t = -deriv (H x) (ϖ t + deriv (fun y ↦ u (y, t)) x) := rfl

/-- Change-of-variables formula for the pushforward of a Borel measure `μ` on `ℝ` under `ψ`. -/
theorem integral_map_pushforward {μ : MeasureTheory.Measure ℝ} {ψ φ : ℝ → ℝ}
    (hψ : Measurable ψ) (hφ : Measurable φ) :
    ∫ y, φ y ∂(MeasureTheory.Measure.map ψ μ) = ∫ x, φ (ψ x) ∂μ :=
  MeasureTheory.integral_map hψ.aemeasurable hφ.aestronglyMeasurable

/-- Functoriality of Borel measure pushforward under composition of measurable flow maps on `ℝ`. -/
theorem measure_map_comp_pushforward {μ : MeasureTheory.Measure ℝ} {Φ₁ Φ₂ : ℝ → ℝ}
    (hΦ₁ : Measurable Φ₁) (hΦ₂ : Measurable Φ₂) :
    MeasureTheory.Measure.map Φ₂ (MeasureTheory.Measure.map Φ₁ μ) =
      MeasureTheory.Measure.map (Φ₂ ∘ Φ₁) μ :=
  MeasureTheory.Measure.map_map hΦ₂ hΦ₁

/-- Semigroup pushforward identity for `stateTrajectory` across `0`, `t`, and `t + h`. -/
theorem measure_map_stateTrajectory_comp {μ : MeasureTheory.Measure ℝ} {α : ℝ → ℝ} {t h : ℝ}
    (h₁ : IntervalIntegrable α MeasureTheory.volume 0 t)
    (h₂ : IntervalIntegrable α MeasureTheory.volume t (t + h)) :
    MeasureTheory.Measure.map (fun x ↦ stateTrajectory x t α (t + h))
        (MeasureTheory.Measure.map (fun x ↦ stateTrajectory x 0 α t) μ) =
      MeasureTheory.Measure.map (fun x ↦ stateTrajectory x 0 α (t + h)) μ := by
  have hm₁ : Measurable (fun x ↦ stateTrajectory x 0 α t) := by
    simp only [stateTrajectory_apply]; exact measurable_id.add measurable_const
  have hm₂ : Measurable (fun x ↦ stateTrajectory x t α (t + h)) := by
    simp only [stateTrajectory_apply]; exact measurable_id.add measurable_const
  rw [MeasureTheory.Measure.map_map hm₂ hm₁]; congr 1; ext x; exact stateTrajectory_trans h₁ h₂

/-- Pushforward integration formula along `stateTrajectory` for a Borel measure `μ` on `ℝ`. -/
theorem integral_pushforward_stateTrajectory {μ : MeasureTheory.Measure ℝ} {α φ : ℝ → ℝ}
    {t h : ℝ} (hφ : Measurable φ) :
    ∫ y, φ y ∂(MeasureTheory.Measure.map (fun x ↦ stateTrajectory x t α (t + h)) μ) =
      ∫ x, φ (stateTrajectory x t α (t + h)) ∂μ := by
  have hm : Measurable (fun x ↦ stateTrajectory x t α (t + h)) := by
    simp only [stateTrajectory_apply]; exact measurable_id.add measurable_const
  exact integral_map_pushforward hm hφ

/-- Classical solution predicate for the deterministic price-formation mean-field game system on
`ℝ × [0, T]` with terminal cost `uBar`, initial density `mBar`, and exogenous supply `Q`. -/
def IsClassicalMFGSolution (H : ℝ → ℝ → ℝ) (uBar mBar Q : ℝ → ℝ) (T : ℝ)
    (m u : ℝ × ℝ → ℝ) (ϖ : ℝ → ℝ) : Prop :=
  0 < T ∧ (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, 0 ≤ m (x, t)) ∧
  (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
    -deriv (fun s ↦ u (x, s)) t + H x (ϖ t + deriv (fun y ↦ u (y, t)) x) = 0) ∧
  (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
    deriv (fun s ↦ m (x, s)) t -
      deriv (fun y ↦ deriv (H y) (ϖ t + deriv (fun z ↦ u (z, t)) y) * m (y, t)) x = 0) ∧
  (∀ t ∈ Set.Icc 0 T,
    MeasureTheory.Integrable
      (fun x ↦ deriv (H x) (ϖ t + deriv (fun y ↦ u (y, t)) x) * m (x, t)) ∧
    -∫ x, deriv (H x) (ϖ t + deriv (fun y ↦ u (y, t)) x) * m (x, t) = Q t) ∧
  (∀ x : ℝ, u (x, T) = uBar x) ∧ (∀ x : ℝ, m (x, 0) = mBar x) ∧
  (∀ t ∈ Set.Icc 0 T, MeasureTheory.Integrable (fun x ↦ m (x, t)) ∧ ∫ x, m (x, t) = 1) ∧
  (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
    DifferentiableAt ℝ (fun s ↦ u (x, s)) t ∧ DifferentiableAt ℝ (fun y ↦ u (y, t)) x ∧
    DifferentiableAt ℝ (H x) (ϖ t + deriv (fun y ↦ u (y, t)) x) ∧
    DifferentiableAt ℝ (fun s ↦ m (x, s)) t ∧
    DifferentiableAt ℝ (fun y ↦ deriv (H y) (ϖ t + deriv (fun z ↦ u (z, t)) y) * m (y, t)) x)
theorem isClassicalMFGSolution_def (H : ℝ → ℝ → ℝ) (uBar mBar Q : ℝ → ℝ) (T : ℝ)
    (m u : ℝ × ℝ → ℝ) (ϖ : ℝ → ℝ) :
    IsClassicalMFGSolution H uBar mBar Q T m u ϖ =
      (0 < T ∧ (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, 0 ≤ m (x, t)) ∧
      (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
        -deriv (fun s ↦ u (x, s)) t + H x (ϖ t + deriv (fun y ↦ u (y, t)) x) = 0) ∧
      (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
        deriv (fun s ↦ m (x, s)) t -
          deriv (fun y ↦ deriv (H y) (ϖ t + deriv (fun z ↦ u (z, t)) y) * m (y, t)) x = 0) ∧
      (∀ t ∈ Set.Icc 0 T,
        MeasureTheory.Integrable
          (fun x ↦ deriv (H x) (ϖ t + deriv (fun y ↦ u (y, t)) x) * m (x, t)) ∧
        -∫ x, deriv (H x) (ϖ t + deriv (fun y ↦ u (y, t)) x) * m (x, t) = Q t) ∧
      (∀ x : ℝ, u (x, T) = uBar x) ∧ (∀ x : ℝ, m (x, 0) = mBar x) ∧
      (∀ t ∈ Set.Icc 0 T, MeasureTheory.Integrable (fun x ↦ m (x, t)) ∧ ∫ x, m (x, t) = 1) ∧
      (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
        DifferentiableAt ℝ (fun s ↦ u (x, s)) t ∧ DifferentiableAt ℝ (fun y ↦ u (y, t)) x ∧
        DifferentiableAt ℝ (H x) (ϖ t + deriv (fun y ↦ u (y, t)) x) ∧
        DifferentiableAt ℝ (fun s ↦ m (x, s)) t ∧
        DifferentiableAt ℝ
          (fun y ↦ deriv (H y) (ϖ t + deriv (fun z ↦ u (z, t)) y) * m (y, t)) x)) :=
  rfl
@[simp, grind =] theorem isClassicalMFGSolution_iff {H : ℝ → ℝ → ℝ} {uBar mBar Q : ℝ → ℝ} {T : ℝ}
    {m u : ℝ × ℝ → ℝ} {ϖ : ℝ → ℝ} :
    IsClassicalMFGSolution H uBar mBar Q T m u ϖ ↔
      0 < T ∧ (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, 0 ≤ m (x, t)) ∧
      (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
        -deriv (fun s ↦ u (x, s)) t + H x (ϖ t + deriv (fun y ↦ u (y, t)) x) = 0) ∧
      (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
        deriv (fun s ↦ m (x, s)) t -
          deriv (fun y ↦ deriv (H y) (ϖ t + deriv (fun z ↦ u (z, t)) y) * m (y, t)) x = 0) ∧
      (∀ t ∈ Set.Icc 0 T,
        MeasureTheory.Integrable
          (fun x ↦ deriv (H x) (ϖ t + deriv (fun y ↦ u (y, t)) x) * m (x, t)) ∧
        -∫ x, deriv (H x) (ϖ t + deriv (fun y ↦ u (y, t)) x) * m (x, t) = Q t) ∧
      (∀ x : ℝ, u (x, T) = uBar x) ∧ (∀ x : ℝ, m (x, 0) = mBar x) ∧
      (∀ t ∈ Set.Icc 0 T, MeasureTheory.Integrable (fun x ↦ m (x, t)) ∧ ∫ x, m (x, t) = 1) ∧
      (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
        DifferentiableAt ℝ (fun s ↦ u (x, s)) t ∧ DifferentiableAt ℝ (fun y ↦ u (y, t)) x ∧
        DifferentiableAt ℝ (H x) (ϖ t + deriv (fun y ↦ u (y, t)) x) ∧
        DifferentiableAt ℝ (fun s ↦ m (x, s)) t ∧
        DifferentiableAt ℝ
          (fun y ↦ deriv (H y) (ϖ t + deriv (fun z ↦ u (z, t)) y) * m (y, t)) x) :=
  Iff.rfl

/-- Integrability equivalence between feedback demand and Hamiltonian flux. -/
theorem integrable_feedbackControl_mul_iff (H : ℝ → ℝ → ℝ) (ϖ : ℝ → ℝ)
    (m u : ℝ × ℝ → ℝ) (t : ℝ) :
    MeasureTheory.Integrable (fun x ↦ feedbackControl H ϖ u x t * m (x, t)) ↔
      MeasureTheory.Integrable
        (fun x ↦ deriv (H x) (ϖ t + deriv (fun y ↦ u (y, t)) x) * m (x, t)) := by
  have heq : (fun x ↦ feedbackControl H ϖ u x t * m (x, t)) =
      -(fun x ↦ deriv (H x) (ϖ t + deriv (fun y ↦ u (y, t)) x) * m (x, t)) := by
    ext x; simp [feedbackControl_apply]
  rw [heq, MeasureTheory.integrable_neg_iff]

/-- Equivalence between feedback market clearing $\int \alpha^*(x, t) m(x, t)\,dx = Q(t)$ and
Hamiltonian balance $-\int D_p H(x, \varpi(t) + u_x(x, t)) m(x, t)\,dx = Q(t)$. -/
theorem balance_feedbackControl_iff (H : ℝ → ℝ → ℝ) (ϖ Q : ℝ → ℝ)
    (m u : ℝ × ℝ → ℝ) (t : ℝ) :
    (∫ x, feedbackControl H ϖ u x t * m (x, t) = Q t) ↔
      (-∫ x, deriv (H x) (ϖ t + deriv (fun y ↦ u (y, t)) x) * m (x, t) = Q t) := by
  have heq : (fun x ↦ feedbackControl H ϖ u x t * m (x, t)) =
      fun x ↦ -(deriv (H x) (ϖ t + deriv (fun y ↦ u (y, t)) x) * m (x, t)) := by
    ext x; simp [feedbackControl_apply]
  rw [heq, MeasureTheory.integral_neg]

/-- Every classical MFG solution satisfies the feedback market-clearing equation on `[0, T]`. -/
theorem IsClassicalMFGSolution.balance_feedbackControl {H : ℝ → ℝ → ℝ} {uBar mBar Q : ℝ → ℝ}
    {T : ℝ} {m u : ℝ × ℝ → ℝ} {ϖ : ℝ → ℝ}
    (h : IsClassicalMFGSolution H uBar mBar Q T m u ϖ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    MeasureTheory.Integrable (fun x ↦ feedbackControl H ϖ u x t * m (x, t)) ∧
      ∫ x, feedbackControl H ϖ u x t * m (x, t) = Q t := by
  rcases h.2.2.2.2.1 t ht with ⟨hint, hbal⟩
  exact ⟨(integrable_feedbackControl_mul_iff H ϖ m u t).mpr hint,
    (balance_feedbackControl_iff H ϖ Q m u t).mpr hbal⟩

/-! ### Section 3: Standing Structural Assumptions -/

/-- Uniformly convex $C^2$ trading cost $l_0 : \mathbb{R} \to \mathbb{R}$ with $l_0'' \ge \kappa >
0$. -/
def IsUniformlyConvexCost (l₀ : ℝ → ℝ) (κ : ℝ) : Prop :=
  ContDiff ℝ 2 l₀ ∧ 0 < κ ∧ ∀ α : ℝ, κ ≤ iteratedDeriv 2 l₀ α
theorem isUniformlyConvexCost_def (l₀ : ℝ → ℝ) (κ : ℝ) :
    IsUniformlyConvexCost l₀ κ =
      (ContDiff ℝ 2 l₀ ∧ 0 < κ ∧ ∀ α : ℝ, κ ≤ iteratedDeriv 2 l₀ α) := rfl
@[simp, grind =] theorem isUniformlyConvexCost_iff {l₀ : ℝ → ℝ} {κ : ℝ} :
    IsUniformlyConvexCost l₀ κ ↔
      ContDiff ℝ 2 l₀ ∧ 0 < κ ∧ ∀ α : ℝ, κ ≤ iteratedDeriv 2 l₀ α := Iff.rfl

/-- Separable Legendre-Fenchel Hamiltonian assumption: `l₀` is $\kappa$-uniformly convex of class
$C^2$, `V` is bounded from below, and `H` is the Legendre-Fenchel transform of `l₀ + V`. -/
def IsLegendreMFGHamiltonian (l₀ V : ℝ → ℝ) (H : ℝ → ℝ → ℝ) (κ : ℝ) : Prop :=
  IsUniformlyConvexCost l₀ κ ∧ BddBelow (Set.range V) ∧
    ∀ x p : ℝ, H x p = legendreHamiltonian l₀ V x p
theorem isLegendreMFGHamiltonian_def (l₀ V : ℝ → ℝ) (H : ℝ → ℝ → ℝ) (κ : ℝ) :
    IsLegendreMFGHamiltonian l₀ V H κ =
      (IsUniformlyConvexCost l₀ κ ∧ BddBelow (Set.range V) ∧
        ∀ x p : ℝ, H x p = legendreHamiltonian l₀ V x p) := rfl
@[simp, grind =] theorem isLegendreMFGHamiltonian_iff {l₀ V : ℝ → ℝ} {H : ℝ → ℝ → ℝ} {κ : ℝ} :
    IsLegendreMFGHamiltonian l₀ V H κ ↔
      IsUniformlyConvexCost l₀ κ ∧ BddBelow (Set.range V) ∧
        ∀ x p : ℝ, H x p = legendreHamiltonian l₀ V x p := Iff.rfl

/-- Uniform strict convexity and third-derivative bound on `H(x, ·)`: $D^2_{pp} H(x, p) > \theta$
and $|D^3_{ppp} H(x, p)| < C$ with $H(x, \cdot) \in C^3(\mathbb{R})$. -/
def HasHamiltonianDerivBounds (H : ℝ → ℝ → ℝ) (θ C : ℝ) : Prop :=
  0 < θ ∧ 0 < C ∧ (∀ x : ℝ, ContDiff ℝ 3 (H x)) ∧
    ∀ x p : ℝ, θ < iteratedDeriv 2 (H x) p ∧ |iteratedDeriv 3 (H x) p| < C
theorem hasHamiltonianDerivBounds_def (H : ℝ → ℝ → ℝ) (θ C : ℝ) :
    HasHamiltonianDerivBounds H θ C =
      (0 < θ ∧ 0 < C ∧ (∀ x : ℝ, ContDiff ℝ 3 (H x)) ∧
        ∀ x p : ℝ, θ < iteratedDeriv 2 (H x) p ∧ |iteratedDeriv 3 (H x) p| < C) := rfl
@[simp, grind =] theorem hasHamiltonianDerivBounds_iff {H : ℝ → ℝ → ℝ} {θ C : ℝ} :
    HasHamiltonianDerivBounds H θ C ↔
      0 < θ ∧ 0 < C ∧ (∀ x : ℝ, ContDiff ℝ 3 (H x)) ∧
        ∀ x p : ℝ, θ < iteratedDeriv 2 (H x) p ∧ |iteratedDeriv 3 (H x) p| < C := Iff.rfl

/-- $C^2$ regularity and uniform derivative bounds for `V`, `uBar`, and `mBar`. -/
def HasBoundedSecondDerivatives (V uBar mBar : ℝ → ℝ) (C : ℝ) : Prop :=
  ContDiff ℝ 2 V ∧ ContDiff ℝ 2 uBar ∧ ContDiff ℝ 2 mBar ∧ 0 < C ∧
    ∀ x : ℝ, |deriv V x| ≤ C ∧ |iteratedDeriv 2 V x| ≤ C ∧
      |deriv uBar x| ≤ C ∧ |iteratedDeriv 2 uBar x| ≤ C ∧ |iteratedDeriv 2 mBar x| ≤ C
theorem hasBoundedSecondDerivatives_def (V uBar mBar : ℝ → ℝ) (C : ℝ) :
    HasBoundedSecondDerivatives V uBar mBar C =
      (ContDiff ℝ 2 V ∧ ContDiff ℝ 2 uBar ∧ ContDiff ℝ 2 mBar ∧ 0 < C ∧
        ∀ x : ℝ, |deriv V x| ≤ C ∧ |iteratedDeriv 2 V x| ≤ C ∧
          |deriv uBar x| ≤ C ∧ |iteratedDeriv 2 uBar x| ≤ C ∧ |iteratedDeriv 2 mBar x| ≤ C) := rfl
@[simp, grind =] theorem hasBoundedSecondDerivatives_iff {V uBar mBar : ℝ → ℝ} {C : ℝ} :
    HasBoundedSecondDerivatives V uBar mBar C ↔
      ContDiff ℝ 2 V ∧ ContDiff ℝ 2 uBar ∧ ContDiff ℝ 2 mBar ∧ 0 < C ∧
        ∀ x : ℝ, |deriv V x| ≤ C ∧ |iteratedDeriv 2 V x| ≤ C ∧
          |deriv uBar x| ≤ C ∧ |iteratedDeriv 2 uBar x| ≤ C ∧ |iteratedDeriv 2 mBar x| ≤ C :=
  Iff.rfl

/-- Global Lipschitz continuity and convexity on `ℝ` of `V` and `uBar`. -/
def HasLipschitzConvexData (V uBar : ℝ → ℝ) (Lv Lu : NNReal) : Prop :=
  LipschitzWith Lv V ∧ ConvexOn ℝ Set.univ V ∧ LipschitzWith Lu uBar ∧ ConvexOn ℝ Set.univ uBar
theorem hasLipschitzConvexData_def (V uBar : ℝ → ℝ) (Lv Lu : NNReal) :
    HasLipschitzConvexData V uBar Lv Lu =
      (LipschitzWith Lv V ∧ ConvexOn ℝ Set.univ V ∧
        LipschitzWith Lu uBar ∧ ConvexOn ℝ Set.univ uBar) := rfl
@[simp, grind =] theorem hasLipschitzConvexData_iff {V uBar : ℝ → ℝ} {Lv Lu : NNReal} :
    HasLipschitzConvexData V uBar Lv Lu ↔
      LipschitzWith Lv V ∧ ConvexOn ℝ Set.univ V ∧
        LipschitzWith Lu uBar ∧ ConvexOn ℝ Set.univ uBar := Iff.rfl

/-- Every convex function on all of `ℝ` that is bounded from above is constant. -/
theorem convexOn_univ_const_of_bddAbove {f : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hbdd : BddAbove (Set.range f)) :
    ∀ x y : ℝ, f x = f y := by
  obtain ⟨M, hM⟩ := hbdd
  have haux : ∀ u v : ℝ, f u ≤ f v := by
    intro u v
    by_contra hlt; push Not at hlt
    let t : ℝ := max 2 ((M - f v) / (f u - f v) + 1)
    have ht_gt_one : 1 < t := lt_of_lt_of_le one_lt_two (le_max_left _ _)
    have ht_pos : 0 < t := zero_lt_one.trans ht_gt_one
    have ha : 0 ≤ 1 - 1 / t := sub_nonneg.mpr ((div_le_one ht_pos).mpr ht_gt_one.le)
    have hb : 0 ≤ 1 / t := div_nonneg zero_le_one ht_pos.le
    have hab : (1 - 1 / t) + 1 / t = 1 := sub_add_cancel 1 (1 / t)
    have hcomb : (1 - 1 / t) • v + (1 / t) • (v + t * (u - v)) = u := by
      simp only [smul_eq_mul]; field_simp [ht_pos.ne']; ring
    have hineq := hconv.2 (x := v) trivial (y := v + t * (u - v)) trivial ha hb hab
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hineq
    have hstep : f u ≤ (1 - 1 / t) * f v + (1 / t) * f (v + t * (u - v)) := hineq
    have hmul : (1 / t) * f (v + t * (u - v)) ≤ (1 / t) * M :=
      mul_le_mul_of_nonneg_left (hM ⟨v + t * (u - v), rfl⟩) hb
    have hstep2 : f u - f v ≤ (M - f v) / t := by
      have : f u ≤ (1 - 1 / t) * f v + (1 / t) * M := hstep.trans (by linarith)
      linarith [show (1 - 1 / t) * f v + (1 / t) * M - f v = (M - f v) / t by ring]
    have hstep3 : t * (f u - f v) ≤ M - f v := by
      have := mul_le_mul_of_nonneg_left hstep2 ht_pos.le
      linarith [mul_div_cancel₀ (M - f v) ht_pos.ne']
    have hdiff_pos : 0 < f u - f v := sub_pos.mpr hlt
    have hgt : M - f v + (f u - f v) ≤ t * (f u - f v) := by
      have := mul_le_mul_of_nonneg_right (le_max_right 2 ((M - f v) / (f u - f v) + 1))
        hdiff_pos.le
      linarith [div_mul_cancel₀ (M - f v) hdiff_pos.ne']
    linarith
  exact fun x y ↦ le_antisymm (haux x y) (haux y x)

/-- $C^1$ regularity of the supply schedule `Q` on `[0, T]` with `0 < T`. -/
def IsC1SupplyOn (Q : ℝ → ℝ) (T : ℝ) : Prop := 0 < T ∧ ContDiffOn ℝ 1 Q (Set.Icc 0 T)
theorem isC1SupplyOn_def (Q : ℝ → ℝ) (T : ℝ) :
    IsC1SupplyOn Q T = (0 < T ∧ ContDiffOn ℝ 1 Q (Set.Icc 0 T)) := rfl
@[simp, grind =] theorem isC1SupplyOn_iff {Q : ℝ → ℝ} {T : ℝ} :
    IsC1SupplyOn Q T ↔ 0 < T ∧ ContDiffOn ℝ 1 Q (Set.Icc 0 T) := Iff.rfl

/-- Every supply function satisfying `IsC1SupplyOn Q T` is continuous on `[0, T]`. -/
theorem IsC1SupplyOn.continuousOn {Q : ℝ → ℝ} {T : ℝ} (h : IsC1SupplyOn Q T) :
    ContinuousOn Q (Set.Icc 0 T) := h.2.continuousOn

/-- Every supply function satisfying `IsC1SupplyOn Q T` is uniformly bounded on `[0, T]`. -/
theorem IsC1SupplyOn.exists_bound {Q : ℝ → ℝ} {T : ℝ} (h : IsC1SupplyOn Q T) :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc 0 T, |Q t| ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h.continuousOn
  refine ⟨max C 0, le_max_right C 0, fun t ht ↦ ?_⟩
  have hCt : |Q t| ≤ C := by simpa [Real.norm_eq_abs] using hC t ht
  exact hCt.trans (le_max_left C 0)

/-- Nonnegative integrable probability density `mBar` compactly supported in `[-RBar, RBar]`. -/
def IsCompactlySupportedProbDensity (mBar : ℝ → ℝ) (RBar : ℝ) : Prop :=
  0 < RBar ∧ (∀ x : ℝ, 0 ≤ mBar x) ∧ Function.support mBar ⊆ Set.Icc (-RBar) RBar ∧
    MeasureTheory.Integrable mBar ∧ ∫ x, mBar x = 1
theorem isCompactlySupportedProbDensity_def (mBar : ℝ → ℝ) (RBar : ℝ) :
    IsCompactlySupportedProbDensity mBar RBar =
      (0 < RBar ∧ (∀ x : ℝ, 0 ≤ mBar x) ∧ Function.support mBar ⊆ Set.Icc (-RBar) RBar ∧
        MeasureTheory.Integrable mBar ∧ ∫ x, mBar x = 1) := rfl
@[simp, grind =] theorem isCompactlySupportedProbDensity_iff {mBar : ℝ → ℝ} {RBar : ℝ} :
    IsCompactlySupportedProbDensity mBar RBar ↔
      0 < RBar ∧ (∀ x : ℝ, 0 ≤ mBar x) ∧ Function.support mBar ⊆ Set.Icc (-RBar) RBar ∧
        MeasureTheory.Integrable mBar ∧ ∫ x, mBar x = 1 := Iff.rfl

/-- Outside `[-RBar, RBar]`, `mBar` vanishes identically under `IsCompactlySupportedProbDensity`. -/
theorem IsCompactlySupportedProbDensity.eq_zero_of_abs_gt {mBar : ℝ → ℝ} {RBar x : ℝ}
    (h : IsCompactlySupportedProbDensity mBar RBar) (hx : RBar < |x|) : mBar x = 0 := by
  by_contra hne
  linarith [abs_le.mpr (h.2.2.1 (Function.mem_support.mpr hne))]

/-! ### Section 4: Convex Duality and Envelope Calculus -/
private lemma bregman_nonneg_of_hasDerivAt_mono {f f' : ℝ → ℝ}
    (hf : ∀ r, HasDerivAt f (f' r) r) (hmono : Monotone f') (p q : ℝ) :
    0 ≤ f q - f p - f' p * (q - p) := by
  let B : ℝ → ℝ := fun r ↦ f r - f p - f' p * (r - p)
  have hB_deriv : ∀ r : ℝ, HasDerivAt B (f' r - f' p) r := fun r ↦ by
    convert ((hf r).sub_const (f p)).sub (((hasDerivAt_id r).sub_const p).const_mul (f' p)) using 1
    · ext s; simp [B]
    · ring
  have hB_diff : Differentiable ℝ B := fun r ↦ (hB_deriv r).differentiableAt
  have hB_p : B p = 0 := by simp [B]
  rcases le_total p q with hle | hle
  · have hm : MonotoneOn B (Set.Ici p) :=
      monotoneOn_of_deriv_nonneg (convex_Ici p) hB_diff.continuous.continuousOn
        hB_diff.differentiableOn fun r hr ↦ by
          rw [interior_Ici] at hr; rw [(hB_deriv r).deriv]; linarith [hmono hr.le]
    simpa [B, hB_p] using hm (Set.mem_Ici.mpr le_rfl) hle hle
  · have ha : AntitoneOn B (Set.Iic p) :=
      antitoneOn_of_deriv_nonpos (convex_Iic p) hB_diff.continuous.continuousOn
        hB_diff.differentiableOn fun r hr ↦ by
          rw [interior_Iic] at hr; rw [(hB_deriv r).deriv]; linarith [hmono hr.le]
    simpa [B, hB_p] using ha hle (Set.mem_Iic.mpr le_rfl) hle
private lemma convexOn_univ_of_bregman {f g : ℝ → ℝ}
    (hb : ∀ z w : ℝ, 0 ≤ f w - f z - g z * (w - z)) : ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb_nn hab ↦ ?_⟩
  simp only [smul_eq_mul]
  let z : ℝ := a * p + b * q
  have hm₁ := mul_nonneg ha (hb z p)
  have hm₂ := mul_nonneg hb_nn (hb z q)
  have hlin : a * (p - z) + b * (q - z) = 0 := by
    dsimp only [z]
    calc a * (p - (a * p + b * q)) + b * (q - (a * p + b * q))
        = (1 - (a + b)) * (a * p + b * q) := by ring
      _ = 0 := by rw [hab, sub_self, zero_mul]
  have hcomb :
      a * (f p - f z - g z * (p - z)) + b * (f q - f z - g z * (q - z)) =
        a * f p + b * f q - (a + b) * f z - g z * (a * (p - z) + b * (q - z)) := by ring
  rw [hlin, hab] at hcomb; linarith
private lemma surjective_of_continuous_linear_growth {f : ℝ → ℝ} {c : ℝ}
    (hcont : Continuous f) (hc : 0 < c) (hsub : ∀ a b, a ≤ b → c * (b - a) ≤ f b - f a) :
    Function.Surjective f := by
  intro y
  let R : ℝ := |y - f 0| / c + 1
  have hR_pos : 0 < R := by linarith [div_nonneg (abs_nonneg (y - f 0)) hc.le]
  have hmul : |y - f 0| < c * R := by
    have hcalc : c * R = |y - f 0| + c := by dsimp only [R]; field_simp [hc.ne']
    linarith
  have htop : y ≤ f R := by linarith [hsub 0 R hR_pos.le, le_abs_self (y - f 0)]
  have hbot : f (-R) ≤ y := by
    have h2 : f 0 - y ≤ |y - f 0| := (le_abs_self (f 0 - y)).trans_eq (abs_sub_comm (f 0) y)
    linarith [hsub (-R) 0 (neg_nonpos.mpr hR_pos.le)]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hcont.continuousOn ⟨hbot, htop⟩
  exact ⟨x, hx⟩

/-- Canonical inverse $(l_0')^{-1}(q) = \inf \{\alpha \in \mathbb{R} : q \le l_0'(\alpha)\}$. -/
noncomputable def marginalCostInv (l₀ : ℝ → ℝ) (q : ℝ) : ℝ :=
  sInf {α : ℝ | q ≤ deriv l₀ α}
theorem marginalCostInv_def (l₀ : ℝ → ℝ) :
    marginalCostInv l₀ = fun q ↦ sInf {α : ℝ | q ≤ deriv l₀ α} := rfl
theorem marginalCostInv_apply (l₀ : ℝ → ℝ) (q : ℝ) :
    marginalCostInv l₀ q = sInf {α : ℝ | q ≤ deriv l₀ α} := rfl

/-- Differentiability of `l₀` under `IsUniformlyConvexCost l₀ κ`. -/
theorem IsUniformlyConvexCost.differentiable {l₀ : ℝ → ℝ} {κ : ℝ}
    (h : IsUniformlyConvexCost l₀ κ) : Differentiable ℝ l₀ := by
  simpa using h.1.differentiable_iteratedDeriv 0 (by decide)

/-- Continuity of `l₀` under `IsUniformlyConvexCost l₀ κ`. -/
theorem IsUniformlyConvexCost.continuous {l₀ : ℝ → ℝ} {κ : ℝ}
    (h : IsUniformlyConvexCost l₀ κ) : Continuous l₀ := h.differentiable.continuous

/-- Differentiability of `deriv l₀` under `IsUniformlyConvexCost l₀ κ`. -/
theorem IsUniformlyConvexCost.differentiable_deriv {l₀ : ℝ → ℝ} {κ : ℝ}
    (h : IsUniformlyConvexCost l₀ κ) : Differentiable ℝ (deriv l₀) := by
  simpa [iteratedDeriv_one] using h.1.differentiable_iteratedDeriv 1 (by decide)

/-- Continuity of `deriv l₀` under `IsUniformlyConvexCost l₀ κ`. -/
theorem IsUniformlyConvexCost.continuous_deriv {l₀ : ℝ → ℝ} {κ : ℝ}
    (h : IsUniformlyConvexCost l₀ κ) : Continuous (deriv l₀) := h.differentiable_deriv.continuous

/-- Pointwise derivative `HasDerivAt (deriv l₀) (iteratedDeriv 2 l₀ α) α`. -/
theorem IsUniformlyConvexCost.hasDerivAt_deriv {l₀ : ℝ → ℝ} {κ : ℝ}
    (h : IsUniformlyConvexCost l₀ κ) (α : ℝ) :
    HasDerivAt (deriv l₀) (iteratedDeriv 2 l₀ α) α := by
  have hd := (h.differentiable_deriv α).hasDerivAt
  rwa [← show iteratedDeriv 2 l₀ α = deriv (deriv l₀) α by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]] at hd

/-- Continuity of `iteratedDeriv 2 l₀` under `IsUniformlyConvexCost l₀ κ`. -/
theorem IsUniformlyConvexCost.continuous_iteratedDeriv_two {l₀ : ℝ → ℝ} {κ : ℝ}
    (h : IsUniformlyConvexCost l₀ κ) : Continuous (iteratedDeriv 2 l₀) :=
  h.1.continuous_iteratedDeriv' 2

/-- Linear growth lower bound on `deriv l₀ α - deriv l₀ β` for `β ≤ α`. -/
theorem IsUniformlyConvexCost.deriv_sub_ge_of_le {l₀ : ℝ → ℝ} {κ α β : ℝ}
    (h : IsUniformlyConvexCost l₀ κ) (hβα : β ≤ α) :
    κ * (α - β) ≤ deriv l₀ α - deriv l₀ β := by
  rcases eq_or_lt_of_le hβα with rfl | hlt
  · simp
  · obtain ⟨c, _, hc_eq⟩ := exists_hasDerivAt_eq_slope (deriv l₀) (iteratedDeriv 2 l₀) hlt
      h.continuous_deriv.continuousOn fun x _ ↦ h.hasDerivAt_deriv x
    have hc_ge : κ ≤ iteratedDeriv 2 l₀ c := h.2.2 c
    rwa [hc_eq, le_div_iff₀ (sub_pos.mpr hlt)] at hc_ge

/-- Strong monotonicity $(l_0'(\alpha) - l_0'(\beta))(\alpha - \beta) \ge \kappa(\alpha - \beta)^2$.
-/
theorem IsUniformlyConvexCost.deriv_mono_quad {l₀ : ℝ → ℝ} {κ : ℝ}
    (h : IsUniformlyConvexCost l₀ κ) (α β : ℝ) :
    κ * (α - β) ^ 2 ≤ (deriv l₀ α - deriv l₀ β) * (α - β) := by
  rcases le_total β α with hle | hle
  · linarith [mul_le_mul_of_nonneg_right (h.deriv_sub_ge_of_le hle) (sub_nonneg.mpr hle),
      show κ * (α - β) * (α - β) = κ * (α - β) ^ 2 by ring]
  · linarith [mul_le_mul_of_nonneg_right (h.deriv_sub_ge_of_le hle) (sub_nonneg.mpr hle),
      show κ * (β - α) * (β - α) = κ * (α - β) ^ 2 by ring,
      show (deriv l₀ β - deriv l₀ α) * (β - α) = (deriv l₀ α - deriv l₀ β) * (α - β) by ring]

/-- Strong convexity $l_0'(\beta)(\alpha - \beta) + \frac{\kappa}{2}(\alpha - \beta)^2 \le
l_0(\alpha) - l_0(\beta)$. -/
theorem IsUniformlyConvexCost.strong_convex_bound {l₀ : ℝ → ℝ} {κ : ℝ}
    (h : IsUniformlyConvexCost l₀ κ) (α β : ℝ) :
    deriv l₀ β * (α - β) + (κ / 2) * (α - β) ^ 2 ≤ l₀ α - l₀ β := by
  let f : ℝ → ℝ := fun t ↦ l₀ t - (κ / 2) * t ^ 2
  let f' : ℝ → ℝ := fun t ↦ deriv l₀ t - κ * t
  have hf : ∀ t, HasDerivAt f (f' t) t := fun t ↦ by
    have hd := ((h.differentiable t).hasDerivAt).sub ((hasDerivAt_pow 2 t).const_mul (κ / 2))
    have heq : deriv l₀ t - κ / 2 * ((2 : ℝ) * t ^ (2 - 1)) = f' t := by dsimp only [f']; ring
    rw [Nat.cast_ofNat, heq] at hd
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hb := bregman_nonneg_of_hasDerivAt_mono hf
    (fun a b hab ↦ by dsimp only [f']; linarith [h.deriv_sub_ge_of_le hab]) β α
  dsimp only [f, f'] at hb
  linarith [show (l₀ α - κ / 2 * α ^ 2) - (l₀ β - κ / 2 * β ^ 2) -
      (deriv l₀ β - κ * β) * (α - β) =
      l₀ α - l₀ β - deriv l₀ β * (α - β) - κ / 2 * (α - β) ^ 2 by ring]

/-- Quadratic coercivity $l_0(0) + l_0'(0)\alpha + \frac{\kappa}{2}\alpha^2 \le l_0(\alpha)$. -/
theorem IsUniformlyConvexCost.quadratic_lower_bound {l₀ : ℝ → ℝ} {κ : ℝ}
    (h : IsUniformlyConvexCost l₀ κ) (α : ℝ) :
    l₀ 0 + deriv l₀ 0 * α + (κ / 2) * α ^ 2 ≤ l₀ α := by
  linarith [h.strong_convex_bound α 0]

/-- Admissible cost values on `[t, T]` are bounded below under `IsUniformlyConvexCost l₀ κ`,
bounded-below continuous `V`, continuous `ϖ`, and Lipschitz `uBar`. -/
theorem costFunctional_bddBelow {l₀ V ϖ uBar : ℝ → ℝ} {κ T x t : ℝ} {Lu : NNReal}
    (hl₀ : IsUniformlyConvexCost l₀ κ) (hV : BddBelow (Set.range V))
    (hVcont : Continuous V) (hϖ : Continuous ϖ) (huBar : LipschitzWith Lu uBar) (htT : t ≤ T) :
    BddBelow
      {costFunctional l₀ V ϖ uBar T x t α | α ∈ {β | IsAdmissibleControlOn t T β}} := by
  obtain ⟨cV, hcV⟩ := hV
  obtain ⟨Cw, hCw⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc t T)
    hϖ.continuousOn
  let M₀ : ℝ := |deriv l₀ 0| + max Cw 0 + (Lu : ℝ)
  have hκ : 0 < κ := hl₀.2.1
  refine ⟨(T - t) * (l₀ 0 + cV - M₀ ^ 2 / (2 * κ)) + uBar x, ?_⟩
  rintro y ⟨α, hadm, rfl⟩
  have hint_rc := hadm.intervalIntegrable_runningCost (x := x) hl₀.continuous hVcont hϖ
    ⟨le_rfl, htT⟩ ⟨htT, le_rfl⟩
  have hint_abs : IntervalIntegrable (fun s ↦ |α s|) MeasureTheory.volume t T :=
    (hadm.intervalIntegrable ⟨le_rfl, htT⟩ ⟨htT, le_rfl⟩).norm
  have hu_lip : uBar x - (Lu : ℝ) * (∫ s in t..T, |α s|) ≤ uBar (stateTrajectory x t α T) := by
    have hd := huBar.dist_le_mul (stateTrajectory x t α T) x
    rw [Real.dist_eq, Real.dist_eq] at hd
    have hdiff : |stateTrajectory x t α T - x| ≤ ∫ s in t..T, |α s| := by
      rw [show stateTrajectory x t α T - x = ∫ s in t..T, α s by simp [stateTrajectory_apply]]
      simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f := α) htT
    linarith [(abs_le.mp hd).1, mul_le_mul_of_nonneg_left hdiff (NNReal.coe_nonneg Lu)]
  have hpt : ∀ s ∈ Set.Icc t T,
      l₀ 0 + cV - M₀ ^ 2 / (2 * κ) ≤
        runningCost l₀ V ϖ (stateTrajectory x t α s) s (α s) - (Lu : ℝ) * |α s| := by
    intro s hs
    have hq := hl₀.quadratic_lower_bound (α s)
    have hv : cV ≤ V (stateTrajectory x t α s) := hcV ⟨_, rfl⟩
    have hws : |ϖ s| ≤ max Cw 0 :=
      (by simpa [Real.norm_eq_abs] using hCw s hs : |ϖ s| ≤ Cw).trans (le_max_left Cw 0)
    have hw : -(max Cw 0 * |α s|) ≤ ϖ s * α s := by
      have h1 : |ϖ s * α s| ≤ max Cw 0 * |α s| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hws (abs_nonneg _)
      linarith [(abs_le.mp h1).1]
    have hd0 : -(|deriv l₀ 0| * |α s|) ≤ deriv l₀ 0 * α s := by
      linarith [(abs_le.mp (abs_mul (deriv l₀ 0) (α s)).le).1]
    have hsq : -M₀ * |α s| + (κ / 2) * (α s) ^ 2 ≥ -(M₀ ^ 2 / (2 * κ)) := by
      have hnonneg : 0 ≤ (κ * |α s| - M₀) ^ 2 / (2 * κ) :=
        div_nonneg (sq_nonneg _) (by positivity)
      have hid : (κ * |α s| - M₀) ^ 2 / (2 * κ) - M₀ ^ 2 / (2 * κ) =
          -M₀ * |α s| + (κ / 2) * |α s| ^ 2 := by field_simp [hκ.ne']; ring
      rw [sq_abs] at hid; linarith
    simp only [runningCost_apply]; dsimp only [M₀] at hsq; linarith
  have hint_le := intervalIntegral.integral_mono_on htT intervalIntegrable_const
    (hint_rc.sub (hint_abs.const_mul (Lu : ℝ))) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_sub hint_rc (hint_abs.const_mul (Lu : ℝ)),
    intervalIntegral.integral_const_mul] at hint_le
  simp only [costFunctional_apply]; linarith

/-- Strict monotonicity of `deriv l₀` under `IsUniformlyConvexCost l₀ κ`. -/
theorem IsUniformlyConvexCost.strictMono_deriv {l₀ : ℝ → ℝ} {κ : ℝ}
    (h : IsUniformlyConvexCost l₀ κ) : StrictMono (deriv l₀) := fun β α hlt ↦ by
  linarith [h.deriv_sub_ge_of_le hlt.le, mul_pos h.2.1 (sub_pos.mpr hlt)]

/-- Surjectivity of `deriv l₀ : ℝ → ℝ` under `IsUniformlyConvexCost l₀ κ`. -/
theorem IsUniformlyConvexCost.surjective_deriv {l₀ : ℝ → ℝ} {κ : ℝ}
    (h : IsUniformlyConvexCost l₀ κ) : Function.Surjective (deriv l₀) :=
  surjective_of_continuous_linear_growth h.continuous_deriv h.2.1 fun _ _ hab ↦
    h.deriv_sub_ge_of_le hab

/-- Left-inverse identity `(l_0')^{-1}(l_0'(\alpha)) = \alpha`. -/
theorem IsUniformlyConvexCost.marginalCostInv_deriv {l₀ : ℝ → ℝ} {κ : ℝ}
    (h : IsUniformlyConvexCost l₀ κ) (α : ℝ) :
    marginalCostInv l₀ (deriv l₀ α) = α := by
  rw [marginalCostInv_apply]
  have hset : {β : ℝ | deriv l₀ α ≤ deriv l₀ β} = Set.Ici α := by
    ext β; exact h.strictMono_deriv.le_iff_le
  rw [hset, csInf_Ici]

/-- Right-inverse identity `l_0'((l_0')^{-1}(q)) = q`. -/
theorem IsUniformlyConvexCost.deriv_marginalCostInv {l₀ : ℝ → ℝ} {κ : ℝ}
    (h : IsUniformlyConvexCost l₀ κ) (q : ℝ) :
    deriv l₀ (marginalCostInv l₀ q) = q := by
  obtain ⟨α, rfl⟩ := h.surjective_deriv q; rw [h.marginalCostInv_deriv α]

/-- Strict monotonicity of `marginalCostInv l₀` under `IsUniformlyConvexCost l₀ κ`. -/
theorem IsUniformlyConvexCost.strictMono_marginalCostInv {l₀ : ℝ → ℝ} {κ : ℝ}
    (h : IsUniformlyConvexCost l₀ κ) : StrictMono (marginalCostInv l₀) := by
  intro q₁ q₂ hlt; by_contra hnot; push Not at hnot
  have hle := h.strictMono_deriv.monotone hnot
  rw [h.deriv_marginalCostInv q₁, h.deriv_marginalCostInv q₂] at hle; linarith

/-- Global $\kappa^{-1}$-Lipschitz continuity of `marginalCostInv l₀`. -/
theorem IsUniformlyConvexCost.lipschitzWith_marginalCostInv {l₀ : ℝ → ℝ} {κ : ℝ}
    (h : IsUniformlyConvexCost l₀ κ) :
    LipschitzWith (Real.toNNReal κ⁻¹) (marginalCostInv l₀) := by
  have hκ : 0 < κ := h.2.1
  refine LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hκ.le), Real.dist_eq, Real.dist_eq]
  set α₁ := marginalCostInv l₀ q₁; set α₂ := marginalCostInv l₀ q₂
  rcases eq_or_ne α₁ α₂ with heq | hne
  · rw [heq, sub_self, abs_zero]; positivity
  · have hpos : 0 < |α₁ - α₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hquad := h.deriv_mono_quad α₁ α₂
    rw [h.deriv_marginalCostInv q₁, h.deriv_marginalCostInv q₂, ← sq_abs] at hquad
    have habs : (q₁ - q₂) * (α₁ - α₂) ≤ |q₁ - q₂| * |α₁ - α₂| := by
      rw [← abs_mul]; exact le_abs_self _
    have hmul : κ * |α₁ - α₂| * |α₁ - α₂| ≤ |q₁ - q₂| * |α₁ - α₂| := by
      linarith [show κ * |α₁ - α₂| ^ 2 = κ * |α₁ - α₂| * |α₁ - α₂| by ring]
    exact (le_inv_mul_iff₀ hκ).mpr (le_of_mul_le_mul_right hmul hpos)

/-- Continuity of `marginalCostInv l₀` under `IsUniformlyConvexCost l₀ κ`. -/
theorem IsUniformlyConvexCost.continuous_marginalCostInv {l₀ : ℝ → ℝ} {κ : ℝ}
    (h : IsUniformlyConvexCost l₀ κ) : Continuous (marginalCostInv l₀) :=
  h.lipschitzWith_marginalCostInv.continuous

/-- Inverse-function derivative $\frac{d}{dq}(l_0')^{-1}(q) = (l_0''((l_0')^{-1}(q)))^{-1}$. -/
theorem IsUniformlyConvexCost.hasDerivAt_marginalCostInv {l₀ : ℝ → ℝ} {κ : ℝ}
    (h : IsUniformlyConvexCost l₀ κ) (q : ℝ) :
    HasDerivAt (marginalCostInv l₀) (iteratedDeriv 2 l₀ (marginalCostInv l₀ q))⁻¹ q :=
  HasDerivAt.of_local_left_inverse h.continuous_marginalCostInv.continuousAt
    (h.hasDerivAt_deriv (marginalCostInv l₀ q))
    (lt_of_lt_of_le h.2.1 (h.2.2 (marginalCostInv l₀ q))).ne'
    (Filter.Eventually.of_forall h.deriv_marginalCostInv)

/-- $C^1$ smoothness of `marginalCostInv l₀` under `IsUniformlyConvexCost l₀ κ`. -/
theorem IsUniformlyConvexCost.contDiff_one_marginalCostInv {l₀ : ℝ → ℝ} {κ : ℝ}
    (h : IsUniformlyConvexCost l₀ κ) : ContDiff ℝ 1 (marginalCostInv l₀) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun q ↦ (h.hasDerivAt_marginalCostInv q).differentiableAt, ?_⟩
  rw [show deriv (marginalCostInv l₀) = fun q ↦ (iteratedDeriv 2 l₀ (marginalCostInv l₀ q))⁻¹ by
    ext q; exact (h.hasDerivAt_marginalCostInv q).deriv]
  exact Continuous.inv₀ (h.continuous_iteratedDeriv_two.comp h.continuous_marginalCostInv)
    fun q ↦ by linarith [h.2.1, h.2.2 (marginalCostInv l₀ q)]

/-- Quadratic maximization gap for the Legendre-Fenchel objective at $(l_0')^{-1}(-p)$. -/
theorem IsUniformlyConvexCost.legendre_objective_gap {l₀ : ℝ → ℝ} {κ : ℝ}
    (h : IsUniformlyConvexCost l₀ κ) (V : ℝ → ℝ) (x p α : ℝ) :
    (κ / 2) * (α - marginalCostInv l₀ (-p)) ^ 2 ≤
      (-p * marginalCostInv l₀ (-p) - l₀ (marginalCostInv l₀ (-p)) - V x) -
        (-p * α - l₀ α - V x) := by
  have hsc := h.strong_convex_bound α (marginalCostInv l₀ (-p))
  rw [h.deriv_marginalCostInv (-p)] at hsc; linarith

/-- Closed-form attainment of `legendreHamiltonian` at $\alpha^* = (l_0')^{-1}(-p)$. -/
theorem IsUniformlyConvexCost.legendreHamiltonian_eq {l₀ : ℝ → ℝ} {κ : ℝ}
    (h : IsUniformlyConvexCost l₀ κ) (V : ℝ → ℝ) (x p : ℝ) :
    legendreHamiltonian l₀ V x p =
      -p * marginalCostInv l₀ (-p) - l₀ (marginalCostInv l₀ (-p)) - V x := by
  rw [legendreHamiltonian_apply]
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt (Set.range_nonempty _) ?_ fun w hw ↦
    ⟨_, ⟨marginalCostInv l₀ (-p), rfl⟩, hw⟩
  rintro _ ⟨α, rfl⟩
  linarith [h.legendre_objective_gap V x p α,
    mul_nonneg (div_nonneg h.2.1.le zero_le_two) (sq_nonneg (α - marginalCostInv l₀ (-p)))]

/-- Closed-form attainment of $H(x, p)$ at $\alpha^* = (l_0')^{-1}(-p)$. -/
theorem IsLegendreMFGHamiltonian.apply_eq {l₀ V : ℝ → ℝ} {H : ℝ → ℝ → ℝ} {κ : ℝ}
    (h : IsLegendreMFGHamiltonian l₀ V H κ) (x p : ℝ) :
    H x p = -p * marginalCostInv l₀ (-p) - l₀ (marginalCostInv l₀ (-p)) - V x := by
  rw [h.2.2 x p, h.1.legendreHamiltonian_eq V x p]

/-- Fenchel-Young inequality $-p \alpha - l_0(\alpha) - V(x) \le H(x, p)$. -/
theorem IsLegendreMFGHamiltonian.fenchel_young_le {l₀ V : ℝ → ℝ} {H : ℝ → ℝ → ℝ} {κ : ℝ}
    (h : IsLegendreMFGHamiltonian l₀ V H κ) (x p α : ℝ) :
    -p * α - l₀ α - V x ≤ H x p := by
  rw [h.apply_eq x p]
  linarith [h.1.legendre_objective_gap V x p α,
    mul_nonneg (div_nonneg h.1.2.1.le zero_le_two) (sq_nonneg (α - marginalCostInv l₀ (-p)))]

/-- Equality case of Fenchel-Young: $-p \alpha - l_0(\alpha) - V(x) = H(x, p)$ iff $\alpha =
(l_0')^{-1}(-p)$. -/
theorem IsLegendreMFGHamiltonian.fenchel_young_eq_iff {l₀ V : ℝ → ℝ} {H : ℝ → ℝ → ℝ} {κ : ℝ}
    (h : IsLegendreMFGHamiltonian l₀ V H κ) (x p α : ℝ) :
    -p * α - l₀ α - V x = H x p ↔ α = marginalCostInv l₀ (-p) := by
  refine ⟨fun heq ↦ ?_, fun hα ↦ hα ▸ (h.apply_eq x p).symm⟩
  rw [h.apply_eq x p] at heq
  have hgap := h.1.legendre_objective_gap V x p α
  have hκ : 0 < κ / 2 := div_pos h.1.2.1 zero_lt_two
  have hsq : (α - marginalCostInv l₀ (-p)) ^ 2 ≤ 0 := by nlinarith
  linarith [sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))]

/-- First-order characterization: $-p \alpha - l_0(\alpha) - V(x) = H(x, p) \iff l_0'(\alpha) =
-p$. -/
theorem IsLegendreMFGHamiltonian.fenchel_young_eq_iff_deriv {l₀ V : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    {κ : ℝ} (h : IsLegendreMFGHamiltonian l₀ V H κ) (x p α : ℝ) :
    -p * α - l₀ α - V x = H x p ↔ deriv l₀ α = -p := by
  rw [h.fenchel_young_eq_iff x p α]
  exact ⟨fun hα ↦ by rw [hα, h.1.deriv_marginalCostInv (-p)],
    fun hd ↦ by rw [← hd, h.1.marginalCostInv_deriv α]⟩

/-- Envelope theorem: $\frac{\partial}{\partial p} H(x, p) = -(l_0')^{-1}(-p)$. -/
theorem IsLegendreMFGHamiltonian.hasDerivAt_p {l₀ V : ℝ → ℝ} {H : ℝ → ℝ → ℝ} {κ : ℝ}
    (h : IsLegendreMFGHamiltonian l₀ V H κ) (x p : ℝ) :
    HasDerivAt (H x) (-marginalCostInv l₀ (-p)) p := by
  let g' : ℝ := (iteratedDeriv 2 l₀ (marginalCostInv l₀ (-p)))⁻¹
  have hg : HasDerivAt (fun q ↦ marginalCostInv l₀ (-q)) (g' * (-1)) p :=
    (h.1.hasDerivAt_marginalCostInv (-p)).comp p (hasDerivAt_id p).neg
  have hl₀_at : HasDerivAt l₀ (-p) (marginalCostInv l₀ (-p)) := by
    have hd := (h.1.differentiable (marginalCostInv l₀ (-p))).hasDerivAt
    rwa [h.1.deriv_marginalCostInv (-p)] at hd
  have h1 : HasDerivAt (fun q ↦ -q * marginalCostInv l₀ (-q))
      ((-1) * marginalCostInv l₀ (-p) + (-p) * (g' * (-1))) p :=
    HasDerivAt.mul (hasDerivAt_id p).neg hg
  have h2 : HasDerivAt (fun q ↦ l₀ (marginalCostInv l₀ (-q))) ((-p) * (g' * (-1))) p :=
    hl₀_at.comp p hg
  have h3 := (h1.sub h2).sub_const (V x)
  have heq : (-1) * marginalCostInv l₀ (-p) + (-p) * (g' * (-1)) - (-p) * (g' * (-1)) =
      -marginalCostInv l₀ (-p) := by ring
  rw [heq] at h3
  exact h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ h.apply_eq x q)

/-- Pointwise formula $D_p H(x, p) = -(l_0')^{-1}(-p)$ under `IsLegendreMFGHamiltonian`. -/
theorem IsLegendreMFGHamiltonian.deriv_p {l₀ V : ℝ → ℝ} {H : ℝ → ℝ → ℝ} {κ : ℝ}
    (h : IsLegendreMFGHamiltonian l₀ V H κ) (x p : ℝ) :
    deriv (H x) p = -marginalCostInv l₀ (-p) := (h.hasDerivAt_p x p).deriv

/-- Spatial separability of $D_p H$: `deriv (H x) p = deriv (H y) p`. -/
theorem IsLegendreMFGHamiltonian.deriv_p_indep_x {l₀ V : ℝ → ℝ} {H : ℝ → ℝ → ℝ} {κ : ℝ}
    (h : IsLegendreMFGHamiltonian l₀ V H κ) (x y p : ℝ) :
    deriv (H x) p = deriv (H y) p := by rw [h.deriv_p x p, h.deriv_p y p]

/-- Duality inversion identity $D_p H(x, -l_0'(\alpha)) = -\alpha$. -/
theorem IsLegendreMFGHamiltonian.deriv_p_neg_deriv {l₀ V : ℝ → ℝ} {H : ℝ → ℝ → ℝ} {κ : ℝ}
    (h : IsLegendreMFGHamiltonian l₀ V H κ) (x α : ℝ) :
    deriv (H x) (-deriv l₀ α) = -α := by
  rw [h.deriv_p x (-deriv l₀ α), neg_neg, h.1.marginalCostInv_deriv α]

/-- Equivalence $D_p H(x, p) = -\alpha \iff p = -l_0'(\alpha)$ inverting the feedback formula. -/
theorem IsLegendreMFGHamiltonian.deriv_p_eq_neg_iff {l₀ V : ℝ → ℝ} {H : ℝ → ℝ → ℝ} {κ : ℝ}
    (h : IsLegendreMFGHamiltonian l₀ V H κ) (x p α : ℝ) :
    deriv (H x) p = -α ↔ p = -deriv l₀ α := by
  rw [h.deriv_p x p, neg_inj]
  exact ⟨fun hm ↦ by rw [← hm, h.1.deriv_marginalCostInv (-p), neg_neg],
    fun hp ↦ by rw [hp, neg_neg, h.1.marginalCostInv_deriv α]⟩

/-- Second derivative of $H(x, \cdot)$ via `HasDerivAt (deriv (H x))`. -/
theorem IsLegendreMFGHamiltonian.hasDerivAt_deriv_p {l₀ V : ℝ → ℝ} {H : ℝ → ℝ → ℝ} {κ : ℝ}
    (h : IsLegendreMFGHamiltonian l₀ V H κ) (x p : ℝ) :
    HasDerivAt (deriv (H x)) (iteratedDeriv 2 l₀ (marginalCostInv l₀ (-p)))⁻¹ p := by
  rw [show deriv (H x) = fun q ↦ -marginalCostInv l₀ (-q) by ext q; exact h.deriv_p x q]
  convert (((h.1.hasDerivAt_marginalCostInv (-p)).comp p (hasDerivAt_id p).neg).neg) using 1
  · ext q; rfl
  · ring

/-- Exact second-derivative identity $D^2_{pp} H(x, p) = (l_0''((l_0')^{-1}(-p)))^{-1}$. -/
theorem IsLegendreMFGHamiltonian.iteratedDeriv_two_p {l₀ V : ℝ → ℝ} {H : ℝ → ℝ → ℝ} {κ : ℝ}
    (h : IsLegendreMFGHamiltonian l₀ V H κ) (x p : ℝ) :
    iteratedDeriv 2 (H x) p = (iteratedDeriv 2 l₀ (marginalCostInv l₀ (-p)))⁻¹ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact (h.hasDerivAt_deriv_p x p).deriv

/-- Strict positivity $0 < D^2_{pp} H(x, p)$ under `IsLegendreMFGHamiltonian`. -/
theorem IsLegendreMFGHamiltonian.iteratedDeriv_two_pos {l₀ V : ℝ → ℝ} {H : ℝ → ℝ → ℝ} {κ : ℝ}
    (h : IsLegendreMFGHamiltonian l₀ V H κ) (x p : ℝ) : 0 < iteratedDeriv 2 (H x) p := by
  rw [h.iteratedDeriv_two_p x p]
  exact inv_pos.mpr (lt_of_lt_of_le h.1.2.1 (h.1.2.2 (marginalCostInv l₀ (-p))))

/-- Uniform upper bound $D^2_{pp} H(x, p) \le \kappa^{-1}$ induced by $\kappa$-uniform convexity. -/
theorem IsLegendreMFGHamiltonian.iteratedDeriv_two_le_inv {l₀ V : ℝ → ℝ} {H : ℝ → ℝ → ℝ} {κ : ℝ}
    (h : IsLegendreMFGHamiltonian l₀ V H κ) (x p : ℝ) : iteratedDeriv 2 (H x) p ≤ κ⁻¹ := by
  rw [h.iteratedDeriv_two_p x p]
  exact inv_anti₀ h.1.2.1 (h.1.2.2 (marginalCostInv l₀ (-p)))

/-- $C^2$ smoothness of $p \mapsto H(x, p)$ under `IsLegendreMFGHamiltonian`. -/
theorem IsLegendreMFGHamiltonian.contDiff_two_p {l₀ V : ℝ → ℝ} {H : ℝ → ℝ → ℝ} {κ : ℝ}
    (h : IsLegendreMFGHamiltonian l₀ V H κ) (x : ℝ) : ContDiff ℝ 2 (H x) := by
  have hd_c1 : ContDiff ℝ 1 (deriv (H x)) := by
    rw [show deriv (H x) = fun p ↦ -marginalCostInv l₀ (-p) by ext p; exact h.deriv_p x p]
    exact (h.1.contDiff_one_marginalCostInv.comp contDiff_id.neg).neg
  have hH_c1 : ContDiff ℝ 1 (H x) :=
    contDiff_one_iff_deriv.mpr ⟨fun p ↦ (h.hasDerivAt_p x p).differentiableAt, hd_c1.continuous⟩
  rw [show (2 : WithTop ℕ∞) = ((1 + 1 : ℕ) : WithTop ℕ∞) from rfl,
    contDiff_nat_succ_iff_contDiff_one_iteratedDeriv, iteratedDeriv_one]
  exact ⟨hH_c1, hd_c1⟩

/-- Strict monotonicity of $p \mapsto D_p H(x, p)$ under `IsLegendreMFGHamiltonian`. -/
theorem IsLegendreMFGHamiltonian.strictMono_deriv_p {l₀ V : ℝ → ℝ} {H : ℝ → ℝ → ℝ} {κ : ℝ}
    (h : IsLegendreMFGHamiltonian l₀ V H κ) (x : ℝ) : StrictMono (deriv (H x)) :=
  fun p₁ p₂ hlt ↦ by
    rw [h.deriv_p x p₁, h.deriv_p x p₂, neg_lt_neg_iff]
    exact h.1.strictMono_marginalCostInv (neg_lt_neg hlt)

/-- Nonnegativity of the Hamiltonian Bregman divergence $0 \le H(x, q) - H(x, p) -
D_p H(x, p)(q - p)$. -/
theorem IsLegendreMFGHamiltonian.bregman_nonneg {l₀ V : ℝ → ℝ} {H : ℝ → ℝ → ℝ} {κ : ℝ}
    (h : IsLegendreMFGHamiltonian l₀ V H κ) (x p q : ℝ) :
    0 ≤ H x q - H x p - deriv (H x) p * (q - p) :=
  bregman_nonneg_of_hasDerivAt_mono
    (fun r ↦ by rw [h.deriv_p x r]; exact h.hasDerivAt_p x r)
    (h.strictMono_deriv_p x).monotone p q

/-- Global convexity of $p \mapsto H(x, p)$ on $\mathbb{R}$ under `IsLegendreMFGHamiltonian`. -/
theorem IsLegendreMFGHamiltonian.convexOn_p {l₀ V : ℝ → ℝ} {H : ℝ → ℝ → ℝ} {κ : ℝ}
    (h : IsLegendreMFGHamiltonian l₀ V H κ) (x : ℝ) : ConvexOn ℝ Set.univ (H x) :=
  convexOn_univ_of_bregman (h.bregman_nonneg x)

/-- Uniform linear lower bound $(q - p) \theta \le D_p H(x, q) - D_p H(x, p)$ for $p \le q$ under
`HasHamiltonianDerivBounds H θ C`. -/
theorem HasHamiltonianDerivBounds.deriv_sub_ge_of_le {H : ℝ → ℝ → ℝ} {θ C : ℝ}
    (h : HasHamiltonianDerivBounds H θ C) (x : ℝ) {p q : ℝ} (hpq : p ≤ q) :
    (q - p) * θ ≤ deriv (H x) q - deriv (H x) p := by
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · simp
  · have hd_diff : Differentiable ℝ (deriv (H x)) := by
      simpa [iteratedDeriv_one] using (h.2.2.1 x).differentiable_iteratedDeriv 1 (by decide)
    have hd_at : ∀ r : ℝ, HasDerivAt (deriv (H x)) (iteratedDeriv 2 (H x) r) r := fun r ↦ by
      have hd := (hd_diff r).hasDerivAt
      rwa [← show iteratedDeriv 2 (H x) r = deriv (deriv (H x)) r by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]] at hd
    obtain ⟨c, _, hc_eq⟩ := exists_hasDerivAt_eq_slope (deriv (H x)) (iteratedDeriv 2 (H x)) hlt
      hd_diff.continuous.continuousOn fun r _ ↦ hd_at r
    have hc_gt : θ ≤ iteratedDeriv 2 (H x) c := (h.2.2.2 x c).1.le
    rw [hc_eq, le_div_iff₀ (sub_pos.mpr hlt)] at hc_gt; linarith

/-- Strict monotonicity of $p \mapsto D_p H(x, p)$ under `HasHamiltonianDerivBounds H θ C`. -/
theorem HasHamiltonianDerivBounds.strictMono_deriv {H : ℝ → ℝ → ℝ} {θ C : ℝ}
    (h : HasHamiltonianDerivBounds H θ C) (x : ℝ) : StrictMono (deriv (H x)) := fun p q hlt ↦ by
  linarith [h.deriv_sub_ge_of_le x hlt.le, mul_pos (sub_pos.mpr hlt) h.1]

/-- Surjectivity of $p \mapsto D_p H(x, p)$ on $\mathbb{R}$ under `HasHamiltonianDerivBounds`. -/
theorem HasHamiltonianDerivBounds.surjective_deriv {H : ℝ → ℝ → ℝ} {θ C : ℝ}
    (h : HasHamiltonianDerivBounds H θ C) (x : ℝ) : Function.Surjective (deriv (H x)) := by
  have hd_cont : Continuous (deriv (H x)) := by
    simpa [iteratedDeriv_one] using (h.2.2.1 x).continuous_iteratedDeriv 1 (by decide)
  exact surjective_of_continuous_linear_growth hd_cont h.1 fun a b hab ↦ by
    linarith [h.deriv_sub_ge_of_le x hab]

/-! ### Section 5: Explicit Non-Degenerate Intended-Domain Witness -/

/-- Canonical quadratic market-impact cost $l_0(\alpha) = \frac{1}{2}\alpha^2$. -/
noncomputable def quadCost (α : ℝ) : ℝ := (1 / 2 : ℝ) * α ^ 2
theorem quadCost_def : quadCost = fun α : ℝ ↦ (1 / 2 : ℝ) * α ^ 2 := rfl
@[simp, grind =] theorem quadCost_apply (α : ℝ) : quadCost α = (1 / 2 : ℝ) * α ^ 2 := rfl
private lemma deriv_quadCost : deriv quadCost = fun α : ℝ ↦ α := by
  ext α
  have h1 : HasDerivAt quadCost ((1 / 2 : ℝ) * (2 * α ^ 1)) α := by
    rw [quadCost_def]; exact (hasDerivAt_pow 2 α).const_mul (1 / 2 : ℝ)
  rw [h1.deriv]; ring

/-- `quadCost` is $1$-uniformly convex of class $C^2(\mathbb{R})$. -/
theorem isUniformlyConvexCost_quadCost : IsUniformlyConvexCost quadCost 1 := by
  refine ⟨by rw [quadCost_def]; fun_prop, zero_lt_one, fun α ↦ ?_⟩
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, deriv_quadCost,
    deriv_id'']
private lemma hasHamiltonianDerivBounds_quadCost (V : ℝ → ℝ) :
    HasHamiltonianDerivBounds (legendreHamiltonian quadCost V) (1 / 2) 1 := by
  have hfun : ∀ x, legendreHamiltonian quadCost V x = fun p ↦ (1 / 2 : ℝ) * p ^ 2 - V x := by
    intro x; ext p; rw [isUniformlyConvexCost_quadCost.legendreHamiltonian_eq V x p]
    have hinv : marginalCostInv quadCost (-p) = -p := by
      have hd : deriv quadCost (-p) = -p := congrFun deriv_quadCost (-p)
      simpa [hd] using isUniformlyConvexCost_quadCost.marginalCostInv_deriv (-p)
    rw [hinv, quadCost_apply]; ring
  refine ⟨by norm_num, zero_lt_one, fun x ↦ by rw [hfun x]; fun_prop, fun x p ↦ ?_⟩
  rw [hfun x]
  have hd1 : deriv (fun q : ℝ ↦ (1 / 2 : ℝ) * q ^ 2 - V x) = fun q : ℝ ↦ q := by
    ext q
    have hq := (((hasDerivAt_pow 2 q).const_mul (1 / 2 : ℝ)).sub_const (V x)).deriv
    rw [hq]; ring
  have hd2 : iteratedDeriv 2 (fun q : ℝ ↦ (1 / 2 : ℝ) * q ^ 2 - V x) = fun _ : ℝ ↦ (1 : ℝ) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1]
    ext q; exact deriv_id q
  have hd3 : iteratedDeriv 3 (fun q : ℝ ↦ (1 / 2 : ℝ) * q ^ 2 - V x) p = 0 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hd2, deriv_const]
  rw [hd2, hd3]; norm_num

/-- Smooth non-constant globally Lipschitz strictly convex potential $V(x) = \sqrt{1 + x^2}$. -/
noncomputable def hypPotential (x : ℝ) : ℝ := Real.sqrt (1 + x ^ 2)
theorem hypPotential_def : hypPotential = fun x : ℝ ↦ Real.sqrt (1 + x ^ 2) := rfl
@[simp, grind =] theorem hypPotential_apply (x : ℝ) : hypPotential x = Real.sqrt (1 + x ^ 2) := rfl

/-- `hypPotential` is strictly non-constant (`hypPotential 0 ≠ hypPotential 1`). -/
theorem hypPotential_nonconstant : hypPotential 0 ≠ hypPotential 1 := by
  simp only [hypPotential_apply]; intro h; have hsq := congrArg (· ^ 2) h; norm_num at hsq
private lemma one_le_hypPotential (x : ℝ) : 1 ≤ hypPotential x :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg x])
private lemma hasDerivAt_hypPotential (x : ℝ) :
    HasDerivAt hypPotential (x / Real.sqrt (1 + x ^ 2)) x := by
  rw [hypPotential_def]
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (0 + 2 * x ^ 1) x :=
    HasDerivAt.add (hasDerivAt_const x (1 : ℝ)) (hasDerivAt_pow 2 x)
  have hne : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
  have hs := h1.sqrt hne
  have heq : (0 + 2 * x ^ 1) / (2 * Real.sqrt (1 + x ^ 2)) = x / Real.sqrt (1 + x ^ 2) := by ring
  simpa only [heq] using hs
private lemma hasDerivAt_deriv_hypPotential (x : ℝ) :
    HasDerivAt (deriv hypPotential) (1 / ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2))) x := by
  have hs_pos : 0 < Real.sqrt (1 + x ^ 2) := lt_of_lt_of_le zero_lt_one (one_le_hypPotential x)
  have hden : HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 + y ^ 2)) (x / Real.sqrt (1 + x ^ 2)) x := by
    simpa [hypPotential_def] using hasDerivAt_hypPotential x
  have hquot := HasDerivAt.div (hasDerivAt_id x) hden hs_pos.ne'
  have hsq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have heq : (1 * Real.sqrt (1 + x ^ 2) - x * (x / Real.sqrt (1 + x ^ 2))) /
      Real.sqrt (1 + x ^ 2) ^ 2 = 1 / ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2)) := by
    field_simp [hs_pos.ne', show (1 : ℝ) + x ^ 2 ≠ 0 by positivity]
    nlinarith [hsq]
  rw [id_eq, heq] at hquot
  exact hquot.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ (hasDerivAt_hypPotential y).deriv)
private lemma abs_deriv_hypPotential_le_one (x : ℝ) : |deriv hypPotential x| ≤ 1 := by
  rw [(hasDerivAt_hypPotential x).deriv, abs_div]
  have hs_pos : 0 < Real.sqrt (1 + x ^ 2) := lt_of_lt_of_le zero_lt_one (one_le_hypPotential x)
  rw [abs_of_pos hs_pos, div_le_one hs_pos, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)
private lemma abs_iteratedDeriv_two_hypPotential_le_one (x : ℝ) :
    |iteratedDeriv 2 hypPotential x| ≤ 1 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    (hasDerivAt_deriv_hypPotential x).deriv]
  have h2 : 1 ≤ Real.sqrt (1 + x ^ 2) := by simpa [hypPotential_apply] using one_le_hypPotential x
  have hd_ge_one : 1 ≤ (1 + x ^ 2) * Real.sqrt (1 + x ^ 2) := by nlinarith [sq_nonneg x]
  have hd_pos : 0 < (1 + x ^ 2) * Real.sqrt (1 + x ^ 2) := lt_of_lt_of_le zero_lt_one hd_ge_one
  rw [abs_of_pos (div_pos zero_lt_one hd_pos), div_le_one hd_pos]; exact hd_ge_one
private lemma contDiff_two_hypPotential : ContDiff ℝ 2 hypPotential := by
  rw [hypPotential_def]; exact ContDiff.sqrt (by fun_prop) fun x ↦ by positivity
private lemma lipschitzWith_hypPotential : LipschitzWith 1 hypPotential := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hasDerivAt_hypPotential x).differentiableAt)
    fun x ↦ ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_nnNorm, Real.norm_eq_abs]
  exact abs_deriv_hypPotential_le_one x
private lemma convexOn_hypPotential : ConvexOn ℝ Set.univ hypPotential := by
  have hd_mono : Monotone (deriv hypPotential) :=
    monotone_of_deriv_nonneg (fun x ↦ (hasDerivAt_deriv_hypPotential x).differentiableAt) fun x ↦ by
      rw [(hasDerivAt_deriv_hypPotential x).deriv]
      have hs_pos : 0 < Real.sqrt (1 + x ^ 2) := lt_of_lt_of_le zero_lt_one (one_le_hypPotential x)
      positivity
  exact convexOn_univ_of_bregman <| bregman_nonneg_of_hasDerivAt_mono
    (fun r ↦ by rw [(hasDerivAt_hypPotential r).deriv]; exact hasDerivAt_hypPotential r) hd_mono

/-- Compactly supported $C^2$ probability density
$\bar{m}(x) = \frac{35}{32}(1 - x^2)^3 \mathbf{1}_{(-1, 1)}(x)$. -/
noncomputable def bumpDensity (x : ℝ) : ℝ :=
  if |x| < 1 then (35 / 32 : ℝ) * (1 - x ^ 2) ^ 3 else 0
theorem bumpDensity_def :
    bumpDensity = fun x : ℝ ↦ if |x| < 1 then (35 / 32 : ℝ) * (1 - x ^ 2) ^ 3 else 0 := rfl
@[simp, grind =] theorem bumpDensity_apply (x : ℝ) :
    bumpDensity x = if |x| < 1 then (35 / 32 : ℝ) * (1 - x ^ 2) ^ 3 else 0 := rfl
private noncomputable def bumpPoly (x : ℝ) : ℝ := (35 / 32 : ℝ) * (1 - x ^ 2) ^ 3
private noncomputable def bumpPoly1 (x : ℝ) : ℝ := -(105 / 16 : ℝ) * x * (1 - x ^ 2) ^ 2
private noncomputable def bumpPoly2 (x : ℝ) : ℝ := -(105 / 16 : ℝ) * (1 - x ^ 2) * (1 - 5 * x ^ 2)
private noncomputable def bumpDeriv1 (x : ℝ) : ℝ := if |x| < 1 then bumpPoly1 x else 0
private noncomputable def bumpDeriv2 (x : ℝ) : ℝ := if |x| < 1 then bumpPoly2 x else 0
private lemma hasDerivAt_bumpPoly (x : ℝ) : HasDerivAt bumpPoly (bumpPoly1 x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (0 - 2 * x ^ 1) x :=
    HasDerivAt.sub (hasDerivAt_const x (1 : ℝ)) (hasDerivAt_pow 2 x)
  have h2 := (h1.pow 3).const_mul (35 / 32 : ℝ)
  have heq : (35 / 32 : ℝ) * ((3 : ℝ) * (1 - x ^ 2) ^ (3 - 1) * (0 - 2 * x ^ 1)) =
      bumpPoly1 x := by dsimp only [bumpPoly1]; ring
  rw [Nat.cast_ofNat, heq] at h2
  exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
private lemma hasDerivAt_bumpPoly1 (x : ℝ) : HasDerivAt bumpPoly1 (bumpPoly2 x) x := by
  have hd := (((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).const_mul 2)).add
    (hasDerivAt_pow 5 x)).const_mul (-(105 / 16 : ℝ))
  have heq : -(105 / 16 : ℝ) * (1 - 2 * ((3 : ℝ) * x ^ (3 - 1)) + (5 : ℝ) * x ^ (5 - 1)) =
      bumpPoly2 x := by dsimp only [bumpPoly2]; ring
  simp only [Nat.cast_ofNat] at hd
  rw [heq] at hd
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
    dsimp only [bumpPoly1, id_eq, Pi.add_apply, Pi.sub_apply]; ring)
private lemma cutoff_eq_on_Icc {P : ℝ → ℝ} (hP_one : P 1 = 0) (hP_neg : P (-1) = 0)
    {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) : (if |y| < 1 then P y else 0) = P y := by
  split_ifs with hlt
  · rfl
  · rcases (abs_eq (zero_le_one' ℝ)).mp (le_antisymm (abs_le.mpr hy) (not_lt.mp hlt)) with
      rfl | rfl
    · exact hP_one.symm
    · exact hP_neg.symm
private lemma hasDerivAt_cutoff {P P' : ℝ → ℝ} (hP : ∀ x, HasDerivAt P (P' x) x)
    (hP_one : P 1 = 0) (hP_neg : P (-1) = 0) (hP'_one : P' 1 = 0) (hP'_neg : P' (-1) = 0)
    (x : ℝ) : HasDerivAt (fun y ↦ if |y| < 1 then P y else 0) (if |x| < 1 then P' x else 0) x := by
  rcases lt_trichotomy |x| 1 with hlt | heq | hgt
  · simp only [hlt, ite_true]
    refine (hP x).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hlt] with y hy
    simp only [hy, ite_true]
  · have hnotx : ¬ |x| < 1 := not_lt.mpr heq.ge
    simp only [hnotx, ite_false, hasDerivAt_iff_isLittleO]
    have hP0 : HasDerivAt P 0 x := by
      rcases (abs_eq (zero_le_one' ℝ)).mp heq with rfl | rfl
      · simpa [hP'_one] using hP 1
      · simpa [hP'_neg] using hP (-1)
    have hPx : P x = 0 := by
      rcases (abs_eq (zero_le_one' ℝ)).mp heq with rfl | rfl <;> simp [hP_one, hP_neg]
    refine Asymptotics.IsBigO.trans_isLittleO ?_ hP0.isLittleO
    refine Asymptotics.isBigO_of_le (nhds x) fun y ↦ ?_
    simp only [hPx, sub_zero, smul_zero, Real.norm_eq_abs]
    split_ifs <;> simp
  · have hnotx : ¬ |x| < 1 := not_lt.mpr hgt.le
    simp only [hnotx, ite_false]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with y hy
    have hnoty : ¬ |y| < 1 := not_lt.mpr hy.le
    simp only [hnoty, ite_false]
private lemma hasDerivAt_bumpDensity (x : ℝ) : HasDerivAt bumpDensity (bumpDeriv1 x) x :=
  hasDerivAt_cutoff hasDerivAt_bumpPoly (by norm_num [bumpPoly]) (by norm_num [bumpPoly])
    (by norm_num [bumpPoly1]) (by norm_num [bumpPoly1]) x
private lemma hasDerivAt_bumpDeriv1 (x : ℝ) : HasDerivAt bumpDeriv1 (bumpDeriv2 x) x :=
  hasDerivAt_cutoff hasDerivAt_bumpPoly1 (by norm_num [bumpPoly1]) (by norm_num [bumpPoly1])
    (by norm_num [bumpPoly2]) (by norm_num [bumpPoly2]) x

/-- `bumpDensity` belongs to $C^2(\mathbb{R})$. -/
theorem contDiff_two_bumpDensity : ContDiff ℝ 2 bumpDensity := by
  have hd1 : deriv bumpDensity = bumpDeriv1 := by ext x; exact (hasDerivAt_bumpDensity x).deriv
  have hd2 : deriv bumpDeriv1 = bumpDeriv2 := by ext x; exact (hasDerivAt_bumpDeriv1 x).deriv
  have hc2 : Continuous bumpDeriv2 := by
    have heq : bumpDeriv2 = fun x ↦ if |x| ≤ 1 then bumpPoly2 x else 0 := by
      ext x; dsimp only [bumpDeriv2]
      by_cases h1 : |x| < 1
      · have h1' : |x| ≤ 1 := h1.le
        simp only [h1, h1', ite_true]
      · simp only [h1, ite_false]
        by_cases h2 : |x| ≤ 1
        · simp only [h2, ite_true]
          rcases (abs_eq (zero_le_one' ℝ)).mp (le_antisymm h2 (not_lt.mp h1)) with rfl | rfl <;>
            norm_num [bumpPoly2]
        · simp only [h2, ite_false]
    rw [heq]
    have hc_poly : Continuous bumpPoly2 := by unfold bumpPoly2; fun_prop
    refine Continuous.if_le hc_poly continuous_const continuous_abs continuous_const fun x hx ↦ ?_
    rcases (abs_eq (zero_le_one' ℝ)).mp hx with rfl | rfl <;> norm_num [bumpPoly2]
  have hc1_d1 : ContDiff ℝ 1 bumpDeriv1 :=
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_bumpDeriv1 x).differentiableAt, hd2 ▸ hc2⟩
  have hc1 : ContDiff ℝ 1 bumpDensity :=
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_bumpDensity x).differentiableAt,
      hd1 ▸ hc1_d1.continuous⟩
  rw [show (2 : WithTop ℕ∞) = ((1 + 1 : ℕ) : WithTop ℕ∞) from rfl,
    contDiff_nat_succ_iff_contDiff_one_iteratedDeriv, iteratedDeriv_one, hd1]
  exact ⟨hc1, hc1_d1⟩

/-- Uniform bound $|\bar{m}_{xx}(x)| \le \frac{105}{8}$ for `bumpDensity`. -/
theorem abs_iteratedDeriv_two_bumpDensity_le (x : ℝ) :
    |iteratedDeriv 2 bumpDensity x| ≤ 105 / 8 := by
  have hd1 : deriv bumpDensity = bumpDeriv1 := by ext y; exact (hasDerivAt_bumpDensity y).deriv
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1,
    (hasDerivAt_bumpDeriv1 x).deriv]
  dsimp only [bumpDeriv2, bumpPoly2]
  split_ifs with hlt
  · have hx2_nn : 0 ≤ x ^ 2 := sq_nonneg x
    have hx2_le : x ^ 2 ≤ 1 := by nlinarith [abs_lt.mp hlt]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x ^ 2 - 3 / 5)]
  · norm_num

/-- `bumpDensity` is a compactly supported $C^2$ probability density on `[-1, 1]`. -/
theorem isCompactlySupportedProbDensity_bumpDensity :
    IsCompactlySupportedProbDensity bumpDensity 1 := by
  have hnonneg : ∀ x : ℝ, 0 ≤ bumpDensity x := fun x ↦ by
    rw [bumpDensity_apply]; split_ifs with hlt
    · exact mul_nonneg (by norm_num) (pow_nonneg (by nlinarith [abs_lt.mp hlt]) 3)
    · exact le_rfl
  have hsupp_Ioo : Function.support bumpDensity ⊆ Set.Ioo (-1 : ℝ) 1 := fun x hx ↦ by
    rw [Function.mem_support, bumpDensity_apply] at hx
    by_contra hnot
    have habs : ¬ |x| < 1 := fun hlt ↦ hnot (abs_lt.mp hlt)
    simp only [habs, ite_false, ne_eq, not_true_eq_false] at hx
  have hsupp_Icc : Function.support bumpDensity ⊆ Set.Icc (-1 : ℝ) 1 :=
    hsupp_Ioo.trans Set.Ioo_subset_Icc_self
  have hint : MeasureTheory.Integrable bumpDensity :=
    contDiff_two_bumpDensity.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp_Icc)
  have hmass : ∫ x, bumpDensity x = 1 := by
    rw [← intervalIntegral.integral_eq_integral_of_support_subset
      (hsupp_Ioo.trans Set.Ioo_subset_Ioc_self)]
    have hcongr : ∫ x in (-1 : ℝ)..1, bumpDensity x = ∫ x in (-1 : ℝ)..1, bumpPoly x :=
      intervalIntegral.integral_congr fun x hx ↦ cutoff_eq_on_Icc (P := bumpPoly)
        (by norm_num [bumpPoly]) (by norm_num [bumpPoly])
        (by rwa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx)
    rw [hcongr]
    let F : ℝ → ℝ :=
      fun x ↦ (35 / 32 : ℝ) * (x - x ^ 3 + (3 / 5 : ℝ) * x ^ 5 - (1 / 7 : ℝ) * x ^ 7)
    have hF : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F (bumpPoly x) x := fun x _ ↦ by
      have hd := ((((hasDerivAt_id x).sub (hasDerivAt_pow 3 x)).add
        ((hasDerivAt_pow 5 x).const_mul (3 / 5 : ℝ))).sub
        ((hasDerivAt_pow 7 x).const_mul (1 / 7 : ℝ))).const_mul (35 / 32 : ℝ)
      have heq : (35 / 32 : ℝ) * (1 - (3 : ℝ) * x ^ (3 - 1) + 3 / 5 * ((5 : ℝ) * x ^ (5 - 1)) -
          1 / 7 * ((7 : ℝ) * x ^ (7 - 1))) = bumpPoly x := by dsimp only [bumpPoly]; ring
      simp only [Nat.cast_ofNat] at hd
      rw [heq] at hd
      exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hc_poly : Continuous bumpPoly := by unfold bumpPoly; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc_poly.intervalIntegrable (-1) 1)]
    norm_num [F]
  exact ⟨zero_lt_one, hnonneg, hsupp_Icc, hint, hmass⟩

/-- Smooth periodic supply schedule $Q(t) = \sin t$. -/
noncomputable def sinSupply (t : ℝ) : ℝ := Real.sin t
theorem sinSupply_def : sinSupply = Real.sin := rfl
@[simp, grind =] theorem sinSupply_apply (t : ℝ) : sinSupply t = Real.sin t := rfl

/-- `sinSupply` satisfies `IsC1SupplyOn sinSupply 1`. -/
theorem isC1SupplyOn_sinSupply : IsC1SupplyOn sinSupply 1 :=
  ⟨zero_lt_one, Real.contDiff_sin.contDiffOn⟩

/-- Joint intended-domain satisfiability: explicit smooth non-constant data (`quadCost`,
`hypPotential`, `bumpDensity`, `sinSupply`) simultaneously satisfy all six structural assumptions
of the price-formation mean-field game model. -/
theorem exists_joint_nondegenerate_assumptions :
    ∃ (l₀ V uBar mBar Q : ℝ → ℝ) (H : ℝ → ℝ → ℝ) (κ θ C_H C_data RBar T : ℝ) (Lv Lu : NNReal),
      V 0 ≠ V 1 ∧ uBar 0 ≠ uBar 1 ∧ mBar 0 ≠ mBar 1 ∧ Q 0 ≠ Q 1 ∧
      IsLegendreMFGHamiltonian l₀ V H κ ∧ HasHamiltonianDerivBounds H θ C_H ∧
      HasBoundedSecondDerivatives V uBar mBar C_data ∧ HasLipschitzConvexData V uBar Lv Lu ∧
      IsC1SupplyOn Q T ∧ IsCompactlySupportedProbDensity mBar RBar := by
  refine ⟨quadCost, hypPotential, hypPotential, bumpDensity, sinSupply,
    legendreHamiltonian quadCost hypPotential, 1, 1 / 2, 1, 105 / 8, 1, 1, 1, 1,
    hypPotential_nonconstant, hypPotential_nonconstant,
    by simp only [bumpDensity_apply]; norm_num, ?_,
    ⟨isUniformlyConvexCost_quadCost, ⟨1, by rintro _ ⟨x, rfl⟩; exact one_le_hypPotential x⟩,
      fun _ _ ↦ rfl⟩,
    hasHamiltonianDerivBounds_quadCost hypPotential, ?_,
    ⟨lipschitzWith_hypPotential, convexOn_hypPotential,
      lipschitzWith_hypPotential, convexOn_hypPotential⟩,
    isC1SupplyOn_sinSupply, isCompactlySupportedProbDensity_bumpDensity⟩
  · simp only [sinSupply_apply, Real.sin_zero]
    exact (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])).ne
  · refine ⟨contDiff_two_hypPotential, contDiff_two_hypPotential, contDiff_two_bumpDensity,
      by norm_num, fun x ↦ ?_⟩
    have hv1 : |deriv hypPotential x| ≤ 105 / 8 :=
      (abs_deriv_hypPotential_le_one x).trans (by norm_num)
    have hv2 : |iteratedDeriv 2 hypPotential x| ≤ 105 / 8 :=
      (abs_iteratedDeriv_two_hypPotential_le_one x).trans (by norm_num)
    exact ⟨hv1, hv2, hv1, hv2, abs_iteratedDeriv_two_bumpDensity_le x⟩

end Papers.arxiv_2403_02785
