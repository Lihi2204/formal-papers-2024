module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Eduarda Pinheiro, Geovani Nunes
   Grapiglia, "Universal nonmonotone line search method for nonconvex multiobjective
   optimization problems with convex constraints", arXiv:2411.09466,
   https://arxiv.org/abs/2411.09466. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Hypervolume
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2411_09466.Algorithm
public import Papers.arxiv_2411_09466.ConstrainedCriticality

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Metropolis-Based Nonmonotone Line Search Method and Performance Metrics

Formalization under standard Lean axioms of the Metropolis-based nonmonotone line search method,
its Cesàro vanishing criterion, global convergence, worst-case complexity bounds, and Section 6
performance/purity metrics from Maria Eduarda Pinheiro and Geovani Nunes Grapiglia, *"Universal
nonmonotone line search method for nonconvex multiobjective optimization problems with convex
constraints"*, `arXiv:2411.09466` (2024-11-14).

## Main declarations

- **Cesàro vanishing criterion**: `vanishingThresh`, `cesaro_avg_le_of_vanishingThresh`,
  `assumptionA3_of_tendsto_zero`, `UniversalNonmonotoneState.steps_bound_of_tendsto_zero`,
  `UniversalNonmonotoneState.steps_ceil_bound_of_tendsto_zero`.
- **Metropolis-based nonmonotone line search**: `metropolisNu`,
  `exists_metropolis_armijo_step_index`, `MetropolisNonmonotoneState`,
  `MetropolisNonmonotoneState.toUniversalNonmonotoneState`, `MetropolisNonmonotoneState.alpha`,
  `MetropolisNonmonotoneState.nu`, `MetropolisNonmonotoneState.iter_mem_Ω`,
  `MetropolisNonmonotoneState.nu_nonneg_and_le_exp`, `MetropolisNonmonotoneState.tendsto_nu_zero`,
  `MetropolisNonmonotoneState.dir_eq_zero_iff_steepest_eq_zero`,
  `MetropolisNonmonotoneState.liminf_or_dir_eq_zero`,
  `MetropolisNonmonotoneState.exists_ge_norm_steepestDir_le`.
- **Schedule repair and complexity bounds**: `tau_log_add_one_not_pos`,
  `not_exists_tau_mul_log_add_one`, `tauLogAddTwo`, `tauLogAddTwo_pos`,
  `tendsto_tauLogAddTwo_zero`, `MetropolisNonmonotoneState.nu_le_inv_rpow`,
  `metropolisTailThresh`, `MetropolisNonmonotoneState.nu_le_half_of_ceil_le`,
  `metropolisGammaPosConst`, `MetropolisNonmonotoneState.steps_bound_gamma_pos`,
  `MetropolisNonmonotoneState.exists_eps_critical_gamma_pos`, `tsum_inv_add_one_rpow_le`,
  `MetropolisNonmonotoneState.summable_nu_of_one_lt_gamma`,
  `MetropolisNonmonotoneState.tsum_nu_le_of_one_lt_gamma`,
  `MetropolisNonmonotoneState.steps_bound_of_one_lt_gamma`,
  `MetropolisNonmonotoneState.exists_eps_critical_of_one_lt_gamma`.
- **Evaluation metrics and witnesses**: `dolanMoreProfile`, `puritySolverFront`,
  `purityParetoFront`, `purityRatio`, `purityMetric`,
  `metropolis_nonmonotone_trajectory_witness`, `metrics_purity_dolanMore_witness`.

## Source correspondence

Anchored to `preprint.tex`:

- Section 5 (`\label{sec4}`, lines 713–846): Lemma 5.1 (`\label{lem:5.1}`, eqs. (43)–(45),
  `\label{eq:5.1}`–`\label{eq:5.3}`), Algorithm 2 (`\label{algo2}`, eq. (46) `\label{eq:5.4}`),
  Theorem 5.2, eq. (47) (`\label{eq:bound}`, line 817), eqs. (48)–(50)
  (`\label{eq:decay}`–`\label{eq:cond2}`, lines 825–838), and the `γ > 1` summable-series
  complexity bound (lines 841–845).
- Section 6 (`\label{sec5}`, lines 847–907): stopping criterion (51),
  Dolan–Moré performance profile (lines 878–882), and Purity metric (Section 6.2, lines 894–907).

## Formalization Notes

In `arXiv:2411.09466` (2024-11-14), Step 0 of Algorithm 2 (line 757) requires
`\{\tau_k\}_{k \ge 0} \subset \mathbb{R}_{++}` (strictly positive for all `k \ge 0`), whereas
line 824 (and solver N2 on line 863) instantiates `\tau_k = 1 / \ln(k + 1)`. At `k = 0`,
`\ln(0 + 1) = 0`, so `1 / \ln(k + 1)` is undefined over `ℝ` and fails `\tau_0 > 0`
(`tau_log_add_one_not_pos`, `not_exists_tau_mul_log_add_one`). Replacing
`\tau_k = 1 / \ln(k + 1)` by the shifted schedule `tauLogAddTwo k = 1 / Real.log ((k : ℝ) + 2)`
ensures `\tau_k > 0` for all `k \ge 0` (`tauLogAddTwo_pos`) and `\tau_k \to 0`
(`tendsto_tauLogAddTwo_zero`), while preserving the decay estimate `\sigma_i / (k + 2)^\gamma \le
\sigma_i / (k + 1)^\gamma` and both complexity bounds (`steps_bound_gamma_pos` for `\gamma > 0`
and `steps_bound_of_one_lt_gamma` for `\gamma > 1`).
-/

@[expose] public section

namespace Papers.arxiv_2411_09466

open Filter Set Topology
open scoped InnerProductSpace

/-! ### Vanishing nonmonotonicity and Cesàro convergence -/

section VanishingCesaro

/-- Explicit Cesàro horizon threshold `max (2 * ξ * M / δ) (1 + ξ)` guaranteeing that the time
average of a bounded nonnegative sequence with tail `≤ δ / 2` from `ξ` onward is at most `δ`. -/
noncomputable def vanishingThresh (ξ : ℕ) (M δ : ℝ) : ℝ :=
  max (2 * (ξ : ℝ) * M / δ) (1 + (ξ : ℝ))

/-- Definitional equality for `vanishingThresh`. -/
theorem vanishingThresh_def (ξ : ℕ) (M δ : ℝ) :
    vanishingThresh ξ M δ = max (2 * (ξ : ℝ) * M / δ) (1 + (ξ : ℝ)) := rfl

/-- Evaluation lemma for `vanishingThresh`. -/
@[simp, grind =]
theorem vanishingThresh_apply (ξ : ℕ) (M δ : ℝ) :
    vanishingThresh ξ M δ = max (2 * (ξ : ℝ) * M / δ) (1 + (ξ : ℝ)) := rfl

/-- If `ν : ℕ → ℝ` satisfies `0 ≤ ν k ≤ M` for all `k` and `ν k ≤ δ / 2` for all `k ≥ ξ`
(`δ > 0`), then for any horizon `T ≥ vanishingThresh ξ M δ`, the Cesàro average satisfies
`(1 / T) * ∑ k ∈ Finset.range T, ν k ≤ δ`. -/
theorem cesaro_avg_le_of_vanishingThresh {ν : ℕ → ℝ} {ξ : ℕ} {M δ : ℝ} {T : ℕ}
    (hν_bdd : ∀ k, 0 ≤ ν k ∧ ν k ≤ M) (hν_tail : ∀ k ≥ ξ, ν k ≤ δ / 2)
    (hδ : 0 < δ) (hT : vanishingThresh ξ M δ ≤ (T : ℝ)) :
    (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ν k ≤ δ := by
  have h1ξ : 1 + (ξ : ℝ) ≤ (T : ℝ) := (le_max_right _ _).trans hT
  have hξ_le_T : ξ ≤ T := Nat.cast_le (α := ℝ).mp (by linarith)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) ξ]
  have hhead_bound : (ξ : ℝ) * M / (T : ℝ) ≤ δ / 2 := by
    have hmul : 2 * (ξ : ℝ) * M ≤ (T : ℝ) * δ := (div_le_iff₀ hδ).mp ((le_max_left _ _).trans hT)
    rw [div_le_iff₀ hT_pos]; linarith
  have hhead_le : ∑ k ∈ Finset.range ξ, ν k ≤ (ξ : ℝ) * M :=
    (Finset.sum_le_sum fun k _ ↦ (hν_bdd k).2).trans_eq (by simp)
  have htail_le : ∑ k ∈ Finset.Ico ξ T, ν k ≤ (T : ℝ) * (δ / 2) := by
    calc ∑ k ∈ Finset.Ico ξ T, ν k
        ≤ ∑ _k ∈ Finset.Ico ξ T, (δ / 2) :=
          Finset.sum_le_sum fun k hk ↦ hν_tail k (Finset.mem_Ico.mp hk).1
      _ = ((T - ξ : ℕ) : ℝ) * (δ / 2) := by simp [Nat.card_Ico]
      _ ≤ (T : ℝ) * (δ / 2) := by gcongr; exact Nat.cast_le.mpr (Nat.sub_le T ξ)
  have htot : ∑ k ∈ Finset.range T, ν k ≤ (ξ : ℝ) * M + (T : ℝ) * (δ / 2) := by
    rw [← Finset.sum_range_add_sum_Ico ν hξ_le_T]; linarith
  calc (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ν k
      ≤ (1 / (T : ℝ)) * ((ξ : ℝ) * M + (T : ℝ) * (δ / 2)) :=
        mul_le_mul_of_nonneg_left htot (by positivity)
    _ = (ξ : ℝ) * M / (T : ℝ) + δ / 2 := by field_simp [hT_pos.ne']
    _ ≤ δ / 2 + δ / 2 := add_le_add hhead_bound le_rfl
    _ = δ := by ring

/-- Any nonnegative sequence `ν : ℕ → Fin m → ℝ` converging componentwise to `0` satisfies
Assumption A3. -/
theorem assumptionA3_of_tendsto_zero {m : ℕ} {ν : ℕ → Fin m → ℝ}
    (hν_nn : ∀ k i, 0 ≤ ν k i) (hν_tend : ∀ i, Tendsto (fun k ↦ ν k i) atTop (𝓝 0)) :
    AssumptionA3 ν := fun i ↦ ⟨fun k ↦ hν_nn k i, by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨ξ, hξ⟩ := (Metric.tendsto_atTop.mp (hν_tend i)) (δ / 2) (half_pos hδ)
  have htail : ∀ k ≥ ξ, ν k i ≤ δ / 2 := fun k hk ↦ by
    have hk' := hξ k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hν_nn k i)] at hk'
    exact hk'.le
  let M : ℝ := max (δ / 2)
    ((Finset.range (ξ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos ξ)⟩ fun k ↦ ν k i)
  have hbdd : ∀ k, 0 ≤ ν k i ∧ ν k i ≤ M := fun k ↦ ⟨hν_nn k i, by
    by_cases hk : k ≤ ξ
    · exact (Finset.le_sup' (fun j ↦ ν j i)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_right _ _)
    · exact (htail k (Nat.le_of_not_ge hk)).trans (le_max_left _ _)⟩
  obtain ⟨T₀, hT₀⟩ := exists_nat_ge (vanishingThresh ξ M δ)
  refine ⟨T₀, fun T hT ↦ ?_⟩
  have hces := cesaro_avg_le_of_vanishingThresh hbdd htail hδ (hT₀.trans (Nat.cast_le.mpr hT))
  have hnn : 0 ≤ (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ν k i :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hν_nn k i)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact hces.trans_lt (half_lt_self hε)⟩

/-- Explicit iteration bound for a trajectory of the universal nonmonotone line search method
whose nonmonotonicity parameters have uniform upper bounds `M i` and tail thresholds `ξ i η`. -/
theorem UniversalNonmonotoneState.steps_bound_of_tendsto_zero {n m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c₁ c₂ β ρ : ℝ} (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ)
    {θ H fStar : Fin m → ℝ} (hA1 : AssumptionA1 Ω f g θ H)
    (hA2 : AssumptionA2 Ω f fStar) (M : Fin m → ℝ) (hM : ∀ k i, S.nu k i ≤ M i)
    (ξ : Fin m → ℝ → ℕ) (hξ : ∀ i, ∀ η > 0, ∀ k ≥ ξ i η, S.nu k i ≤ η)
    {T : ℕ} {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hgrad : ∀ k < T, ε < ‖constrainedSteepestDir Ω g (S.x k)‖) :
    (T : ℝ) ≤ Finset.univ.inf' Finset.univ_nonempty fun i ↦
      max
        (4 * (ξ i (kappa2 θ H c₁ c₂ β ρ / 4 * ε ^ (1 + 1 / thetaMin θ)) : ℝ) * M i /
          (kappa2 θ H c₁ c₂ β ρ * ε ^ (1 + 1 / thetaMin θ)))
        (max (1 + (ξ i (kappa2 θ H c₁ c₂ β ρ / 4 * ε ^ (1 + 1 / thetaMin θ)) : ℝ))
          (2 * (f i (S.x 0) - fStar i) /
            (kappa2 θ H c₁ c₂ β ρ * ε ^ (1 + 1 / thetaMin θ)))) := by
  let C_thresh : Fin m → ℝ → ℝ := fun i δ ↦ vanishingThresh (ξ i (δ / 2)) (M i) δ
  have hC : ∀ i, ∀ δ > 0, ∀ T' : ℕ, C_thresh i δ ≤ (T' : ℝ) →
      (1 / (T' : ℝ)) * ∑ k ∈ Finset.range T', S.nu k i ≤ δ := fun i δ hδ T' hT' ↦
    cesaro_avg_le_of_vanishingThresh (fun k ↦ ⟨S.nu_nonneg k i, hM k i⟩)
      (fun k hk ↦ hξ i (δ / 2) (half_pos hδ) k hk) hδ hT'
  refine (S.steps_bound hA1 hA2 C_thresh hC hε₀ hε₁ hgrad).trans
    (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦
      (Finset.inf'_le _ (Finset.mem_univ i)).trans ?_)
  have hκ₂_pos : 0 < kappa2 θ H c₁ c₂ β ρ :=
    kappa2_pos hA1.hθ_pos hA1.hH_pos S.hdir.hc₁ S.hdir.hc₂ S.hβ_pos S.hρ_pos S.hρ_lt
  have hε_pos : 0 < ε ^ (1 + 1 / thetaMin θ) := Real.rpow_pos_of_pos hε₀ _
  have hdiv2 : (kappa2 θ H c₁ c₂ β ρ / 2 * ε ^ (1 + 1 / thetaMin θ)) / 2 =
      kappa2 θ H c₁ c₂ β ρ / 4 * ε ^ (1 + 1 / thetaMin θ) := by ring
  have hterm1 : 2 * (ξ i (kappa2 θ H c₁ c₂ β ρ / 4 * ε ^ (1 + 1 / thetaMin θ)) : ℝ) * M i /
      (kappa2 θ H c₁ c₂ β ρ / 2 * ε ^ (1 + 1 / thetaMin θ)) =
      4 * (ξ i (kappa2 θ H c₁ c₂ β ρ / 4 * ε ^ (1 + 1 / thetaMin θ)) : ℝ) * M i /
        (kappa2 θ H c₁ c₂ β ρ * ε ^ (1 + 1 / thetaMin θ)) := by
    field_simp [hκ₂_pos.ne', hε_pos.ne']; ring
  have hterm3 : 2 * (f i (S.x 0) - fStar i) / kappa2 θ H c₁ c₂ β ρ *
      ε ^ (-(1 + 1 / thetaMin θ)) =
      2 * (f i (S.x 0) - fStar i) / (kappa2 θ H c₁ c₂ β ρ * ε ^ (1 + 1 / thetaMin θ)) := by
    rw [Real.rpow_neg hε₀.le]; field_simp [hκ₂_pos.ne', hε_pos.ne']
  dsimp only [C_thresh, vanishingThresh_apply]
  rw [hdiv2, hterm1, hterm3, max_assoc]

/-- Ceiling integer iteration bound corresponding to `steps_bound_of_tendsto_zero`. -/
theorem UniversalNonmonotoneState.steps_ceil_bound_of_tendsto_zero {n m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c₁ c₂ β ρ : ℝ} (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ)
    {θ H fStar : Fin m → ℝ} (hA1 : AssumptionA1 Ω f g θ H)
    (hA2 : AssumptionA2 Ω f fStar) (M : Fin m → ℝ) (hM : ∀ k i, S.nu k i ≤ M i)
    (ξ : Fin m → ℝ → ℕ) (hξ : ∀ i, ∀ η > 0, ∀ k ≥ ξ i η, S.nu k i ≤ η)
    {T : ℕ} {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hgrad : ∀ k < T, ε < ‖constrainedSteepestDir Ω g (S.x k)‖) :
    T ≤ Nat.ceil (Finset.univ.inf' Finset.univ_nonempty fun i ↦
      max
        (4 * (ξ i (kappa2 θ H c₁ c₂ β ρ / 4 * ε ^ (1 + 1 / thetaMin θ)) : ℝ) * M i /
          (kappa2 θ H c₁ c₂ β ρ * ε ^ (1 + 1 / thetaMin θ)))
        (max (1 + (ξ i (kappa2 θ H c₁ c₂ β ρ / 4 * ε ^ (1 + 1 / thetaMin θ)) : ℝ))
          (2 * (f i (S.x 0) - fStar i) /
            (kappa2 θ H c₁ c₂ β ρ * ε ^ (1 + 1 / thetaMin θ))))) :=
  Nat.cast_le.mp ((S.steps_bound_of_tendsto_zero hA1 hA2 M hM ξ hξ hε₀ hε₁ hgrad).trans
    (Nat.le_ceil _))

end VanishingCesaro

/-! ### Metropolis-based nonmonotone line search method and global convergence -/

section MetropolisAlgorithm

variable {n m : ℕ}

/-- Metropolis-type nonmonotonicity parameter at iteration `k`, trial index `ℓ`, and objective `i`:
`σ i * Real.exp (-max γ (f i (x k + β ^ ℓ • d (x k)) - f i (x k)) / τ k)`. -/
noncomputable def metropolisNu (σ : Fin m → ℝ) (γ : ℝ) (τ : ℕ → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (β : ℝ) (k ℓ : ℕ) (i : Fin m) : ℝ :=
  σ i * Real.exp (-max γ (f i (x k + β ^ ℓ • d (x k)) - f i (x k)) / τ k)

/-- Definitional equality for `metropolisNu`. -/
theorem metropolisNu_def (σ : Fin m → ℝ) (γ : ℝ) (τ : ℕ → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (β : ℝ) (k ℓ : ℕ) (i : Fin m) :
    metropolisNu σ γ τ f x d β k ℓ i =
      σ i * Real.exp (-max γ (f i (x k + β ^ ℓ • d (x k)) - f i (x k)) / τ k) := rfl

/-- Evaluation lemma for `metropolisNu`. -/
@[simp, grind =]
theorem metropolisNu_apply (σ : Fin m → ℝ) (γ : ℝ) (τ : ℕ → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (β : ℝ) (k ℓ : ℕ) (i : Fin m) :
    metropolisNu σ γ τ f x d β k ℓ i =
      σ i * Real.exp (-max γ (f i (x k + β ^ ℓ • d (x k)) - f i (x k)) / τ k) := rfl

/-- Well-definedness of the Metropolis line search step: under `AssumptionA1` and
`SearchDirectionConds`, at any non-critical point `x ∈ Ω` there exists a trial index `ℓ : ℕ`
satisfying the Metropolis-relaxed Armijo inequality for all objectives `i : Fin m`. -/
theorem exists_metropolis_armijo_step_index [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {θ H σ : Fin m → ℝ} {c₁ c₂ β ρ γ τ₀ : ℝ}
    (hA1 : AssumptionA1 Ω f g θ H) (hdir : SearchDirectionConds Ω g d c₁ c₂)
    (hβ_pos : 0 < β) (hβ_lt : β < 1) (hρ_lt : ρ < 1) (hσ : ∀ i, 0 ≤ σ i)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hs : constrainedSteepestDir Ω g x ≠ 0) :
    ∃ ℓ : ℕ, ∀ i : Fin m,
      f i (x + β ^ ℓ • d x) ≤ f i x + ρ * β ^ ℓ * ⟪g i x, d x⟫_ℝ +
        σ i * Real.exp (-max γ (f i (x + β ^ ℓ • d x) - f i x) / τ₀) := by
  obtain ⟨ℓ, hℓ⟩ := exists_armijo_step_index hA1 hdir hβ_pos hβ_lt hρ_lt hx hs
  exact ⟨ℓ, fun i ↦ (hℓ i).trans (le_add_of_nonneg_right
    (mul_nonneg (hσ i) (Real.exp_nonneg _)))⟩

/-- A trajectory generated by the Metropolis-based nonmonotone line search method: carries the
domain `Ω`, objectives `f`, gradients `g`, search direction `d`, constants `c₁, c₂, β, ρ`,
amplitude vector `σ ≥ 0`, threshold `γ > 0`, strictly positive temperature schedule `τ k → 0`,
iterates `x k`, and minimal accepted trial counts `ℓ_step k`. -/
structure MetropolisNonmonotoneState [NeZero m]
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c₁ c₂ β ρ : ℝ) (σ : Fin m → ℝ) (γ : ℝ) (τ : ℕ → ℝ) where
  hΩ_ne : Ω.Nonempty
  hΩ_closed : IsClosed Ω
  hΩ_conv : Convex ℝ Ω
  hdir : SearchDirectionConds Ω g d c₁ c₂
  hβ_pos : 0 < β
  hβ_lt : β < 1
  hρ_pos : 0 < ρ
  hρ_lt : ρ < 1
  hσ : ∀ i, 0 ≤ σ i
  hγ : 0 < γ
  hτ_pos : ∀ k, 0 < τ k
  hτ_tendsto : Tendsto τ atTop (𝓝 0)
  /-- Sequence of generated iterates `x k ∈ Ω`. -/
  x : ℕ → EuclideanSpace ℝ (Fin n)
  hx₀ : x 0 ∈ Ω
  /-- Accepted backtracking trial index `ℓ_k` at iteration `k`. -/
  ℓ_step : ℕ → ℕ
  h_armijo : ∀ k i,
    f i (x k + β ^ (ℓ_step k) • d (x k)) ≤
      f i (x k) + ρ * β ^ (ℓ_step k) * ⟪g i (x k), d (x k)⟫_ℝ +
        metropolisNu σ γ τ f x d β k (ℓ_step k) i
  h_minimal_ℓ : ∀ k, ∀ ℓ < ℓ_step k,
    ¬ (∀ i, f i (x k + β ^ ℓ • d (x k)) ≤
      f i (x k) + ρ * β ^ ℓ * ⟪g i (x k), d (x k)⟫_ℝ +
        metropolisNu σ γ τ f x d β k ℓ i)
  hx_succ : ∀ k, x (k + 1) = x k + β ^ (ℓ_step k) • d (x k)

namespace MetropolisNonmonotoneState

variable [NeZero m]
  {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {c₁ c₂ β ρ : ℝ} {σ : Fin m → ℝ} {γ : ℝ} {τ : ℕ → ℝ}

/-- Embedding of a `MetropolisNonmonotoneState` into `UniversalNonmonotoneState` with `m_k ≡ 0`
and `ν_cand := metropolisNu σ γ τ f S.x d β`. -/
noncomputable def toUniversalNonmonotoneState
    (S : MetropolisNonmonotoneState Ω f g d c₁ c₂ β ρ σ γ τ) :
    UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ :=
  { hΩ_ne := S.hΩ_ne, hΩ_closed := S.hΩ_closed, hΩ_conv := S.hΩ_conv, hdir := S.hdir,
    hβ_pos := S.hβ_pos, hβ_lt := S.hβ_lt, hρ_pos := S.hρ_pos, hρ_lt := S.hρ_lt,
    x := S.x, hx₀ := S.hx₀, m_k := fun _ ↦ 0, hm_k := fun _ ↦ Nat.zero_le m,
    ν_cand := metropolisNu σ γ τ f S.x d β,
    hν_cand_nonneg := fun _ _ i ↦ mul_nonneg (S.hσ i) (Real.exp_nonneg _),
    ℓ_step := S.ℓ_step, hcard := fun _ ↦ Nat.zero_le _, h_armijo := S.h_armijo,
    h_minimal_ℓ := fun k ℓ hℓ ⟨_, hall⟩ ↦ S.h_minimal_ℓ k ℓ hℓ hall, hx_succ := S.hx_succ }

/-- Accepted step size `α_k = β ^ (ℓ_step k)` at iteration `k`. -/
noncomputable def alpha (S : MetropolisNonmonotoneState Ω f g d c₁ c₂ β ρ σ γ τ) (k : ℕ) : ℝ :=
  S.toUniversalNonmonotoneState.alpha k

/-- Accepted Metropolis nonmonotonicity parameter at iteration `k`. -/
noncomputable def nu (S : MetropolisNonmonotoneState Ω f g d c₁ c₂ β ρ σ γ τ) (k : ℕ) :
    Fin m → ℝ := S.toUniversalNonmonotoneState.nu k

/-- Definitional formula for `S.nu k i` in terms of consecutive iterates `x k` and `x (k + 1)`. -/
theorem nu_eq_exp (S : MetropolisNonmonotoneState Ω f g d c₁ c₂ β ρ σ γ τ)
    (k : ℕ) (i : Fin m) :
    S.nu k i = σ i * Real.exp (-max γ (f i (S.x (k + 1)) - f i (S.x k)) / τ k) := by
  calc S.nu k i = metropolisNu σ γ τ f S.x d β k (S.ℓ_step k) i := rfl
    _ = σ i * Real.exp (-max γ (f i (S.x (k + 1)) - f i (S.x k)) / τ k) := by
        rw [metropolisNu_apply, S.hx_succ k]

/-- Every iterate `S.x k` belongs to the convex constraint set `Ω`. -/
theorem iter_mem_Ω (S : MetropolisNonmonotoneState Ω f g d c₁ c₂ β ρ σ γ τ) (k : ℕ) :
    S.x k ∈ Ω := S.toUniversalNonmonotoneState.iter_mem_Ω k

/-- Every accepted Metropolis parameter satisfies `0 ≤ S.nu k i ≤ σ i * exp (-γ / τ k)`. -/
theorem nu_nonneg_and_le_exp (S : MetropolisNonmonotoneState Ω f g d c₁ c₂ β ρ σ γ τ)
    (k : ℕ) (i : Fin m) : 0 ≤ S.nu k i ∧ S.nu k i ≤ σ i * Real.exp (-γ / τ k) := by
  refine ⟨S.toUniversalNonmonotoneState.nu_nonneg k i, ?_⟩
  rw [S.nu_eq_exp k i]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg (le_max_left _ _)) (S.hτ_pos k).le)) (S.hσ i)

/-- For each objective `i`, the accepted Metropolis parameters `S.nu k i` converge to `0`. -/
theorem tendsto_nu_zero (S : MetropolisNonmonotoneState Ω f g d c₁ c₂ β ρ σ γ τ)
    (i : Fin m) : Tendsto (fun k ↦ S.nu k i) atTop (𝓝 0) := by
  have hτ_within : Tendsto τ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within τ S.hτ_tendsto
      (Eventually.of_forall S.hτ_pos)
  have hneg_atBot : Tendsto (fun k ↦ -γ / τ k) atTop atBot := by
    have heq : (fun k ↦ -γ / τ k) = fun k ↦ -(γ * (τ k)⁻¹) := by ext k; ring
    rw [heq]
    exact tendsto_neg_atTop_atBot.comp
      ((tendsto_inv_nhdsGT_zero.comp hτ_within).const_mul_atTop S.hγ)
  have hexp_zero : Tendsto (fun k ↦ σ i * Real.exp (-γ / τ k)) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun k ↦ Real.exp (-γ / τ k)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg_atBot
    simpa only [mul_zero] using hcomp.const_mul (σ i)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
    (Eventually.of_forall fun k ↦ (S.nu_nonneg_and_le_exp k i).1)
    (Eventually.of_forall fun k ↦ (S.nu_nonneg_and_le_exp k i).2)

/-- At any iterate `S.x k`, the search direction `d (S.x k)` vanishes if and only if the
constrained steepest-descent direction `constrainedSteepestDir Ω g (S.x k)` vanishes. -/
theorem dir_eq_zero_iff_steepest_eq_zero
    (S : MetropolisNonmonotoneState Ω f g d c₁ c₂ β ρ σ γ τ) (k : ℕ) :
    d (S.x k) = 0 ↔ constrainedSteepestDir Ω g (S.x k) = 0 := by
  refine ⟨fun hd0 ↦ ?_, fun hs0 ↦ ?_⟩
  · have hdesc := S.hdir.desc (S.x k) (S.iter_mem_Ω k)
    simp only [hd0, inner_zero_right, Finset.sup'_const] at hdesc
    have hc1 : 0 < c₁ := S.hdir.hc₁
    have hsq : ‖constrainedSteepestDir Ω g (S.x k)‖ ^ 2 ≤ 0 := by nlinarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  · have hle := S.hdir.norm_le (S.x k) (S.iter_mem_Ω k)
    rw [hs0, norm_zero, mul_zero] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

/-- Global convergence of the Metropolis-based nonmonotone line search method: under
Assumptions A1 and A2, either some iterate satisfies `d (S.x kBar) = 0` (equivalently is
Pareto critical), or the norm sequence `k ↦ ‖constrainedSteepestDir Ω g (S.x k)‖` is cobounded
from below and satisfies `liminf_{k → ∞} ‖constrainedSteepestDir Ω g (S.x k)‖ = 0`. -/
theorem liminf_or_dir_eq_zero
    (S : MetropolisNonmonotoneState Ω f g d c₁ c₂ β ρ σ γ τ)
    {θ H fStar : Fin m → ℝ} (hA1 : AssumptionA1 Ω f g θ H) (hA2 : AssumptionA2 Ω f fStar) :
    (∃ kBar : ℕ, d (S.x kBar) = 0) ∨
      (Filter.IsCoboundedUnder (· ≥ ·) atTop
          (fun k : ℕ ↦ ‖constrainedSteepestDir Ω g (S.x k)‖) ∧
        Filter.liminf (fun k : ℕ ↦ ‖constrainedSteepestDir Ω g (S.x k)‖) atTop = 0) := by
  have hA3 : AssumptionA3 S.toUniversalNonmonotoneState.nu :=
    assumptionA3_of_tendsto_zero S.toUniversalNonmonotoneState.nu_nonneg S.tendsto_nu_zero
  rcases S.toUniversalNonmonotoneState.liminf_or_critical hA1 hA2 hA3 with
    ⟨kBar, hkBar⟩ | ⟨hcobdd, hlim⟩
  · exact Or.inl ⟨kBar, (S.dir_eq_zero_iff_steepest_eq_zero kBar).mpr hkBar⟩
  · exact Or.inr ⟨hcobdd, hlim⟩

/-- Tail criticality corollary for the Metropolis method: for every `ε > 0` and every `N : ℕ`,
there exists `k ≥ N` with `‖constrainedSteepestDir Ω g (S.x k)‖ ≤ ε`. -/
theorem exists_ge_norm_steepestDir_le
    (S : MetropolisNonmonotoneState Ω f g d c₁ c₂ β ρ σ γ τ)
    {θ H fStar : Fin m → ℝ} (hA1 : AssumptionA1 Ω f g θ H) (hA2 : AssumptionA2 Ω f fStar)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ k ≥ N, ‖constrainedSteepestDir Ω g (S.x k)‖ ≤ ε :=
  S.toUniversalNonmonotoneState.exists_ge_norm_steepestDir_le hA1 hA2
    (assumptionA3_of_tendsto_zero S.toUniversalNonmonotoneState.nu_nonneg S.tendsto_nu_zero) hε N

end MetropolisNonmonotoneState

end MetropolisAlgorithm

/-! ### Temperature schedule counterexample and repaired complexity bounds -/

section ScheduleAndComplexity

/-- Counterexample showing that `τ k = 1 / Real.log ((k : ℝ) + 1)` fails strict positivity for
all `k : ℕ`: at `k = 0`, `1 / Real.log ((0 : ℝ) + 1) = 0`. -/
theorem tau_log_add_one_not_pos : ¬ (∀ k : ℕ, 0 < (1 : ℝ) / Real.log ((k : ℝ) + 1)) :=
  fun h ↦ by have h0 := h 0; simp at h0

/-- Division-free counterexample over `ℝ`: no strictly positive sequence `τ : ℕ → ℝ` satisfies
`τ k * Real.log ((k : ℝ) + 1) = 1` for all `k : ℕ`, because `Real.log ((0 : ℝ) + 1) = 0`. -/
theorem not_exists_tau_mul_log_add_one :
    ¬ ∃ τ : ℕ → ℝ, (∀ k : ℕ, 0 < τ k) ∧ ∀ k : ℕ, τ k * Real.log ((k : ℝ) + 1) = 1 := by
  rintro ⟨τ, _, hτ⟩
  have h0 := hτ 0
  simp at h0

/-- Repaired logarithmic cooling schedule `τ k = 1 / Real.log ((k : ℝ) + 2)`, strictly positive
for every `k : ℕ` and converging to `0`. -/
noncomputable def tauLogAddTwo (k : ℕ) : ℝ := 1 / Real.log ((k : ℝ) + 2)

/-- Definitional equality for `tauLogAddTwo`. -/
theorem tauLogAddTwo_def (k : ℕ) : tauLogAddTwo k = 1 / Real.log ((k : ℝ) + 2) := rfl

/-- Evaluation lemma for `tauLogAddTwo`. -/
@[simp, grind =]
theorem tauLogAddTwo_apply (k : ℕ) :
    tauLogAddTwo k = 1 / Real.log ((k : ℝ) + 2) := rfl

/-- Strict positivity of `tauLogAddTwo k` for all `k : ℕ`. -/
theorem tauLogAddTwo_pos (k : ℕ) : 0 < tauLogAddTwo k := by
  rw [tauLogAddTwo_apply]
  have hk1 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact div_pos one_pos (Real.log_pos hk1)

/-- `tauLogAddTwo` converges to `0` as `k → +∞`. -/
theorem tendsto_tauLogAddTwo_zero : Tendsto tauLogAddTwo atTop (𝓝 0) := by
  have hadd : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hlog : Tendsto (fun k : ℕ ↦ Real.log ((k : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp hadd
  change Tendsto (fun k : ℕ ↦ 1 / Real.log ((k : ℝ) + 2)) atTop (𝓝 0)
  exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlog

/-- Explicit tail index threshold `⌈(2 * σ_i / δ) ^ (1 / γ)⌉` at tolerance `δ`. -/
noncomputable def metropolisTailThresh (σ_i γ δ : ℝ) : ℕ :=
  Nat.ceil ((2 * σ_i / δ) ^ (1 / γ))

/-- Definitional equality for `metropolisTailThresh`. -/
theorem metropolisTailThresh_def (σ_i γ δ : ℝ) :
    metropolisTailThresh σ_i γ δ = Nat.ceil ((2 * σ_i / δ) ^ (1 / γ)) := rfl

namespace MetropolisNonmonotoneState

variable {n m : ℕ} [NeZero m]
  {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {c₁ c₂ β ρ : ℝ} {σ : Fin m → ℝ} {γ : ℝ} {τ : ℕ → ℝ}

/-- For any positive temperature schedule `τ` bounded above by `tauLogAddTwo`, the accepted
Metropolis parameter satisfies `S.nu k i ≤ σ i / ((k : ℝ) + 2) ^ γ`. -/
theorem nu_le_inv_rpow (S : MetropolisNonmonotoneState Ω f g d c₁ c₂ β ρ σ γ τ)
    (hτ : ∀ k, τ k ≤ tauLogAddTwo k) (k : ℕ) (i : Fin m) :
    S.nu k i ≤ σ i / ((k : ℝ) + 2) ^ γ := by
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hlog_pos : 0 < Real.log ((k : ℝ) + 2) :=
    Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hinv_le : Real.log ((k : ℝ) + 2) ≤ (τ k)⁻¹ := by
    rw [← one_div, le_div_iff₀ (S.hτ_pos k)]
    linarith [(le_div_iff₀ hlog_pos).mp (hτ k)]
  have hexp_le : -γ / τ k ≤ Real.log (((k : ℝ) + 2) ^ (-γ)) := by
    rw [Real.log_rpow hk2_pos (-γ), div_eq_mul_inv]
    linarith [mul_le_mul_of_nonneg_left hinv_le S.hγ.le]
  have hexp_rpow : Real.exp (-γ / τ k) ≤ 1 / ((k : ℝ) + 2) ^ γ := by
    calc Real.exp (-γ / τ k)
        ≤ Real.exp (Real.log (((k : ℝ) + 2) ^ (-γ))) := Real.exp_le_exp.mpr hexp_le
      _ = 1 / ((k : ℝ) + 2) ^ γ := by
        rw [Real.exp_log (Real.rpow_pos_of_pos hk2_pos _), Real.rpow_neg hk2_pos.le, inv_eq_one_div]
  calc S.nu k i ≤ σ i * Real.exp (-γ / τ k) := (S.nu_nonneg_and_le_exp k i).2
    _ ≤ σ i * (1 / ((k : ℝ) + 2) ^ γ) := mul_le_mul_of_nonneg_left hexp_rpow (S.hσ i)
    _ = σ i / ((k : ℝ) + 2) ^ γ := by ring

/-- Weakened decay estimate `S.nu k i ≤ σ i / ((k : ℝ) + 1) ^ γ` under `τ ≤ tauLogAddTwo`. -/
theorem nu_le_inv_add_one_rpow (S : MetropolisNonmonotoneState Ω f g d c₁ c₂ β ρ σ γ τ)
    (hτ : ∀ k, τ k ≤ tauLogAddTwo k) (k : ℕ) (i : Fin m) :
    S.nu k i ≤ σ i / ((k : ℝ) + 1) ^ γ := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  exact (S.nu_le_inv_rpow hτ k i).trans (div_le_div_of_nonneg_left (S.hσ i)
    (Real.rpow_pos_of_pos hk1_pos _) (Real.rpow_le_rpow hk1_pos.le (by linarith) S.hγ.le))

/-- Uniform upper bound `S.nu k i ≤ σ i` under `τ ≤ tauLogAddTwo`. -/
theorem nu_le_sigma (S : MetropolisNonmonotoneState Ω f g d c₁ c₂ β ρ σ γ τ)
    (hτ : ∀ k, τ k ≤ tauLogAddTwo k) (k : ℕ) (i : Fin m) :
    S.nu k i ≤ σ i := by
  have hpow : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ γ :=
    Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) S.hγ.le
  exact (S.nu_le_inv_add_one_rpow hτ k i).trans
    ((div_le_div_of_nonneg_left (S.hσ i) one_pos hpow).trans_eq (div_one _))

/-- Tail estimate: for `δ > 0` and `k ≥ metropolisTailThresh (σ i) γ δ`, `S.nu k i ≤ δ / 2`. -/
theorem nu_le_half_of_ceil_le (S : MetropolisNonmonotoneState Ω f g d c₁ c₂ β ρ σ γ τ)
    (hτ : ∀ k, τ k ≤ tauLogAddTwo k) {δ : ℝ} (hδ : 0 < δ) (i : Fin m) {k : ℕ}
    (hk : metropolisTailThresh (σ i) γ δ ≤ k) : S.nu k i ≤ δ / 2 := by
  rcases eq_or_lt_of_le (S.hσ i) with hσ0 | hσ_pos
  · have hle := S.nu_le_inv_rpow hτ k i; rw [← hσ0, zero_div] at hle; linarith
  · have hbase_pos : 0 < 2 * σ i / δ := by positivity
    have hk2_ge : (2 * σ i / δ) ^ (1 / γ) ≤ (k : ℝ) + 2 :=
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hk)).trans (by linarith)
    have hrpow_ge : 2 * σ i / δ ≤ ((k : ℝ) + 2) ^ γ := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hbase_pos.le _) hk2_ge S.hγ.le
      rwa [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel S.hγ.ne', Real.rpow_one] at hpow
    have hdiv : σ i / ((k : ℝ) + 2) ^ γ ≤ δ / 2 :=
      (div_le_div_of_nonneg_left hσ_pos.le hbase_pos hrpow_ge).trans_eq
        (by field_simp [hσ_pos.ne', hδ.ne'])
    exact (S.nu_le_inv_rpow hτ k i).trans hdiv

/-- Tail estimate parameterized directly by `η > 0`: for `k ≥ ⌈(σ_i / η) ^ (1 / γ)⌉`,
`S.nu k i ≤ η`. -/
theorem nu_le_of_ceil_le (S : MetropolisNonmonotoneState Ω f g d c₁ c₂ β ρ σ γ τ)
    (hτ : ∀ k, τ k ≤ tauLogAddTwo k) {η : ℝ} (hη : 0 < η) (i : Fin m) {k : ℕ}
    (hk : Nat.ceil ((σ i / η) ^ (1 / γ)) ≤ k) : S.nu k i ≤ η := by
  rw [show σ i / η = 2 * σ i / (2 * η) by ring] at hk
  simpa using S.nu_le_half_of_ceil_le hτ (mul_pos two_pos hη) i hk

end MetropolisNonmonotoneState

/-- Explicit problem-dependent constant in the general `γ > 0` complexity bound. -/
noncomputable def metropolisGammaPosConst {m : ℕ} [NeZero m]
    (κ₂ γ : ℝ) (σ f0 fStar : Fin m → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦
    max ((4 * σ i / κ₂) * ((4 * σ i / κ₂) ^ (1 / γ) + 1))
      (max (2 + (4 * σ i / κ₂) ^ (1 / γ)) (2 * (f0 i - fStar i) / κ₂))

/-- Definitional equality for `metropolisGammaPosConst`. -/
theorem metropolisGammaPosConst_def {m : ℕ} [NeZero m]
    (κ₂ γ : ℝ) (σ f0 fStar : Fin m → ℝ) :
    metropolisGammaPosConst κ₂ γ σ f0 fStar =
      Finset.univ.inf' Finset.univ_nonempty fun i ↦
        max ((4 * σ i / κ₂) * ((4 * σ i / κ₂) ^ (1 / γ) + 1))
          (max (2 + (4 * σ i / κ₂) ^ (1 / γ)) (2 * (f0 i - fStar i) / κ₂)) := rfl

/-- Complexity bound for `γ > 0`: under `AssumptionA1`, `AssumptionA2`, and `τ ≤ tauLogAddTwo`,
any trajectory satisfying `‖s(x_k)‖ > ε` for `k < T` (`ε ∈ (0, 1)`) obeys
`(T : ℝ) ≤ K * ε ^ (-(1 + 1 / thetaMin θ) * (1 + 1 / γ))` for
`K = metropolisGammaPosConst (kappa2 θ H c₁ c₂ β ρ) γ σ (fun i ↦ f i (S.x 0)) fStar`. -/
theorem MetropolisNonmonotoneState.steps_bound_gamma_pos {n m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c₁ c₂ β ρ : ℝ} {σ : Fin m → ℝ} {γ : ℝ} {τ : ℕ → ℝ}
    (S : MetropolisNonmonotoneState Ω f g d c₁ c₂ β ρ σ γ τ)
    {θ H fStar : Fin m → ℝ} (hA1 : AssumptionA1 Ω f g θ H)
    (hA2 : AssumptionA2 Ω f fStar) (hτ : ∀ k, τ k ≤ tauLogAddTwo k)
    {T : ℕ} {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hgrad : ∀ k < T, ε < ‖constrainedSteepestDir Ω g (S.x k)‖) :
    (T : ℝ) ≤
      metropolisGammaPosConst (kappa2 θ H c₁ c₂ β ρ) γ σ (fun i ↦ f i (S.x 0)) fStar *
        ε ^ (-(1 + 1 / thetaMin θ) * (1 + 1 / γ)) := by
  let κ₂ := kappa2 θ H c₁ c₂ β ρ
  let p := 1 + 1 / thetaMin θ
  let q := (1 + 1 / thetaMin θ) * (1 + 1 / γ)
  have hκ₂_pos : 0 < κ₂ :=
    kappa2_pos hA1.hθ_pos hA1.hH_pos S.hdir.hc₁ S.hdir.hc₂ S.hβ_pos S.hρ_pos S.hρ_lt
  have hp_pos : 0 < p := by have := thetaMin_pos hA1.hθ_pos; dsimp [p]; positivity
  have hq_ge_p : p ≤ q :=
    le_mul_of_one_le_right hp_pos.le (by have := S.hγ; linarith [div_pos one_pos S.hγ])
  have hq_ge_pg : p / γ ≤ q := by
    dsimp [q]; rw [div_eq_mul_inv, ← one_div]
    exact mul_le_mul_of_nonneg_left (by linarith) hp_pos.le
  have h1_le_eq : 1 ≤ ε ^ (-q) := by
    simpa using
      Real.rpow_le_rpow_of_exponent_ge hε₀ hε₁.le (neg_nonpos.mpr (hp_pos.le.trans hq_ge_p))
  have hep_le_eq : ε ^ (-p) ≤ ε ^ (-q) :=
    Real.rpow_le_rpow_of_exponent_ge hε₀ hε₁.le (neg_le_neg hq_ge_p)
  have hepg_le_eq : ε ^ (-(p / γ)) ≤ ε ^ (-q) :=
    Real.rpow_le_rpow_of_exponent_ge hε₀ hε₁.le (neg_le_neg hq_ge_pg)
  have hepg_mul_ep : ε ^ (-(p / γ)) * ε ^ (-p) = ε ^ (-q) := by
    rw [← Real.rpow_add hε₀]; congr 1; dsimp [q]; ring
  let ξ : Fin m → ℝ → ℕ := fun i η ↦ Nat.ceil ((σ i / η) ^ (1 / γ))
  have hbase := S.toUniversalNonmonotoneState.steps_bound_of_tendsto_zero hA1 hA2 σ
    (fun k i ↦ S.nu_le_sigma hτ k i) ξ (fun i η hη k hk ↦ S.nu_le_of_ceil_le hτ hη i hk)
    hε₀ hε₁ hgrad
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i ↦ max ((4 * σ i / κ₂) * ((4 * σ i / κ₂) ^ (1 / γ) + 1))
      (max (2 + (4 * σ i / κ₂) ^ (1 / γ)) (2 * (f i (S.x 0) - fStar i) / κ₂)))
  have hT_le_i := hbase.trans (Finset.inf'_le _ (Finset.mem_univ i))
  dsimp only [metropolisGammaPosConst_def]; rw [hi]; refine hT_le_i.trans ?_
  have hεp_pos : 0 < ε ^ p := Real.rpow_pos_of_pos hε₀ p
  have hR_nn : 0 ≤ 4 * σ i / κ₂ := div_nonneg (mul_nonneg (by norm_num) (S.hσ i)) hκ₂_pos.le
  have hξ_le : (ξ i (κ₂ / 4 * ε ^ p) : ℝ) ≤ (4 * σ i / κ₂) ^ (1 / γ) * ε ^ (-(p / γ)) + 1 := by
    have hsplit : σ i / (κ₂ / 4 * ε ^ p) = (4 * σ i / κ₂) * ε ^ (-p) := by
      rw [Real.rpow_neg hε₀.le]; field_simp [hκ₂_pos.ne', hεp_pos.ne']
    have hceil : (ξ i (κ₂ / 4 * ε ^ p) : ℝ) ≤ (σ i / (κ₂ / 4 * ε ^ p)) ^ (1 / γ) + 1 :=
      (Nat.ceil_lt_add_one (Real.rpow_nonneg
        (div_nonneg (S.hσ i) (mul_pos (by positivity) hεp_pos).le) _)).le
    rwa [hsplit, Real.mul_rpow hR_nn (Real.rpow_nonneg hε₀.le _),
      ← Real.rpow_mul hε₀.le, show (-p) * (1 / γ) = -(p / γ) by ring] at hceil
  have hterm1 : 4 * (ξ i (κ₂ / 4 * ε ^ p) : ℝ) * σ i / (κ₂ * ε ^ p) ≤
      ((4 * σ i / κ₂) * ((4 * σ i / κ₂) ^ (1 / γ) + 1)) * ε ^ (-q) := by
    rw [show 4 * (ξ i (κ₂ / 4 * ε ^ p) : ℝ) * σ i / (κ₂ * ε ^ p) =
        (4 * σ i / κ₂) * (ξ i (κ₂ / 4 * ε ^ p) : ℝ) * ε ^ (-p) by
      rw [Real.rpow_neg hε₀.le]; field_simp [hκ₂_pos.ne', hεp_pos.ne']]
    calc (4 * σ i / κ₂) * (ξ i (κ₂ / 4 * ε ^ p) : ℝ) * ε ^ (-p)
        ≤ (4 * σ i / κ₂) * ((4 * σ i / κ₂) ^ (1 / γ) * ε ^ (-(p / γ)) + 1) * ε ^ (-p) := by
          gcongr
      _ = (4 * σ i / κ₂) * (4 * σ i / κ₂) ^ (1 / γ) * ε ^ (-q) + (4 * σ i / κ₂) * ε ^ (-p) := by
          rw [← hepg_mul_ep]; ring
      _ ≤ (4 * σ i / κ₂) * (4 * σ i / κ₂) ^ (1 / γ) * ε ^ (-q) + (4 * σ i / κ₂) * ε ^ (-q) := by
          gcongr
      _ = ((4 * σ i / κ₂) * ((4 * σ i / κ₂) ^ (1 / γ) + 1)) * ε ^ (-q) := by ring
  have hterm2 : 1 + (ξ i (κ₂ / 4 * ε ^ p) : ℝ) ≤ (2 + (4 * σ i / κ₂) ^ (1 / γ)) * ε ^ (-q) := by
    have hRpow_nn : 0 ≤ (4 * σ i / κ₂) ^ (1 / γ) := Real.rpow_nonneg hR_nn _
    calc 1 + (ξ i (κ₂ / 4 * ε ^ p) : ℝ)
        ≤ 2 + (4 * σ i / κ₂) ^ (1 / γ) * ε ^ (-(p / γ)) := by linarith
      _ ≤ 2 * ε ^ (-q) + (4 * σ i / κ₂) ^ (1 / γ) * ε ^ (-q) := by gcongr; linarith
      _ = (2 + (4 * σ i / κ₂) ^ (1 / γ)) * ε ^ (-q) := by ring
  have hterm3 : 2 * (f i (S.x 0) - fStar i) / (κ₂ * ε ^ p) ≤
      (2 * (f i (S.x 0) - fStar i) / κ₂) * ε ^ (-q) := by
    have hf0 : 0 ≤ f i (S.x 0) - fStar i := sub_nonneg.mpr (hA2 i (S.x 0) S.hx₀)
    rw [show 2 * (f i (S.x 0) - fStar i) / (κ₂ * ε ^ p) =
        (2 * (f i (S.x 0) - fStar i) / κ₂) * ε ^ (-p) by
      rw [Real.rpow_neg hε₀.le]; field_simp [hκ₂_pos.ne', hεp_pos.ne']]
    exact mul_le_mul_of_nonneg_left hep_le_eq (div_nonneg (mul_nonneg (by norm_num) hf0) hκ₂_pos.le)
  have heq_pos : 0 ≤ ε ^ (-q) := Real.rpow_nonneg hε₀.le _
  rw [show -(1 + 1 / thetaMin θ) * (1 + 1 / γ) = -q by dsimp [q]; ring]
  rw [max_mul_of_nonneg _ _ heq_pos, max_mul_of_nonneg _ _ heq_pos]
  exact max_le_max hterm1 (max_le_max hterm2 hterm3)

private lemma exists_eps_critical_of_metropolis_bound {n m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c₁ c₂ β ρ : ℝ} {σ : Fin m → ℝ} {γ : ℝ} {τ : ℕ → ℝ}
    (S : MetropolisNonmonotoneState Ω f g d c₁ c₂ β ρ σ γ τ)
    {B : ℝ} (hB_nn : 0 ≤ B) {ε : ℝ}
    (hsteps : ∀ T : ℕ, (∀ k < T, ε < ‖constrainedSteepestDir Ω g (S.x k)‖) → (T : ℝ) ≤ B) :
    ∃ k : ℕ, (k : ℝ) ≤ B ∧ IsEpsParetoCritical Ω g ε (S.x k) := by
  have hB_lt : B < ((Nat.floor B + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one B
  have hnot : ¬ ∀ k < Nat.floor B + 1, ε < ‖constrainedSteepestDir Ω g (S.x k)‖ :=
    fun hall ↦ by linarith [hsteps (Nat.floor B + 1) hall]
  push Not at hnot
  obtain ⟨k, hk_lt, hk_le⟩ := hnot
  exact ⟨k, (Nat.cast_le (α := ℝ).mpr (Nat.lt_succ_iff.mp hk_lt)).trans (Nat.floor_le hB_nn),
    S.iter_mem_Ω k, hk_le⟩

/-- Existence of an `ε`-approximate Pareto critical iterate within the `γ > 0`
Metropolis complexity budget under `AssumptionA1`, `AssumptionA2`, and `τ ≤ tauLogAddTwo`. -/
theorem MetropolisNonmonotoneState.exists_eps_critical_gamma_pos {n m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c₁ c₂ β ρ : ℝ} {σ : Fin m → ℝ} {γ : ℝ} {τ : ℕ → ℝ}
    (S : MetropolisNonmonotoneState Ω f g d c₁ c₂ β ρ σ γ τ)
    {θ H fStar : Fin m → ℝ} (hA1 : AssumptionA1 Ω f g θ H)
    (hA2 : AssumptionA2 Ω f fStar) (hτ : ∀ k, τ k ≤ tauLogAddTwo k)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ k : ℕ, (k : ℝ) ≤
      metropolisGammaPosConst (kappa2 θ H c₁ c₂ β ρ) γ σ (fun i ↦ f i (S.x 0)) fStar *
        ε ^ (-(1 + 1 / thetaMin θ) * (1 + 1 / γ)) ∧
      IsEpsParetoCritical Ω g ε (S.x k) := by
  let κ₂ := kappa2 θ H c₁ c₂ β ρ
  have hκ₂_pos : 0 < κ₂ :=
    kappa2_pos hA1.hθ_pos hA1.hH_pos S.hdir.hc₁ S.hdir.hc₂ S.hβ_pos S.hρ_pos S.hρ_lt
  have hK_nn : 0 ≤ metropolisGammaPosConst κ₂ γ σ (fun i ↦ f i (S.x 0)) fStar :=
    Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ le_trans (by
      have : 0 ≤ (4 * σ i / κ₂) ^ (1 / γ) :=
        Real.rpow_nonneg (div_nonneg (mul_nonneg (by norm_num) (S.hσ i)) hκ₂_pos.le) _
      linarith) ((le_max_left _ _).trans (le_max_right _ _))
  exact exists_eps_critical_of_metropolis_bound S
    (mul_nonneg hK_nn (Real.rpow_nonneg hε₀.le _))
    fun _ hall ↦ S.steps_bound_gamma_pos hA1 hA2 hτ hε₀ hε₁ hall

private lemma summable_inv_add_one_rpow {γ : ℝ} (hγ : 1 < γ) :
    Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ γ) := by
  have hshift := (summable_nat_add_iff (f := fun k : ℕ ↦ 1 / (k : ℝ) ^ γ) 1).mpr
    (Real.summable_one_div_nat_rpow.mpr hγ)
  simpa [Nat.cast_add, Nat.cast_one] using hshift

/-- Integral-test bound for the shifted `p`-series: for `1 < γ`,
`∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ γ ≤ γ / (γ - 1)`. -/
theorem tsum_inv_add_one_rpow_le {γ : ℝ} (hγ : 1 < γ) :
    ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ γ ≤ γ / (γ - 1) := by
  have hs := summable_inv_add_one_rpow hγ
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), 1 / ((k : ℝ) + 1) ^ γ ≤ γ / (γ - 1) := by
    intro N
    let g : ℝ → ℝ := fun x ↦ x ^ (-γ)
    have hanti : AntitoneOn g (Set.Icc (1 : ℝ) (1 + (N : ℝ))) := fun x hx y hy hxy ↦ by
      have hx_pos : 0 < x := lt_of_lt_of_le one_pos hx.1
      dsimp [g]
      rw [Real.rpow_neg hx_pos.le, Real.rpow_neg (hx_pos.trans_le hxy).le,
        inv_le_inv₀ (Real.rpow_pos_of_pos (hx_pos.trans_le hxy) γ)
          (Real.rpow_pos_of_pos hx_pos γ)]
      exact Real.rpow_le_rpow hx_pos.le hxy (by linarith)
    have hint_le : ∑ k ∈ Finset.range N, g (1 + ((k + 1 : ℕ) : ℝ)) ≤
        ∫ x in (1 : ℝ)..(1 + (N : ℝ)), g x := hanti.sum_le_integral
    have h0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (1 + (N : ℝ)) :=
      Set.notMem_uIcc_of_lt one_pos (by positivity)
    have hint_val : ∫ x in (1 : ℝ)..(1 + (N : ℝ)), g x =
        (1 - (1 + (N : ℝ)) ^ (-γ + 1)) / (γ - 1) := by
      rw [integral_rpow (Or.inr ⟨by linarith, h0⟩), Real.one_rpow,
        show -γ + 1 = -(γ - 1) by ring, div_neg, ← neg_div, neg_sub]
    have hint_bound : ∫ x in (1 : ℝ)..(1 + (N : ℝ)), g x ≤ 1 / (γ - 1) := by
      rw [hint_val]
      refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hγ).le
      linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + (N : ℝ)) (-γ + 1)]
    have hsum_split : ∑ k ∈ Finset.range (N + 1), 1 / ((k : ℝ) + 1) ^ γ =
        1 + ∑ k ∈ Finset.range N, g (1 + ((k + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_range_succ', Nat.cast_zero, show 1 / ((0 : ℝ) + 1) ^ γ = 1 by simp, add_comm]
      refine congrArg (1 + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      have hk_pos : (0 : ℝ) < 1 + ((k + 1 : ℕ) : ℝ) := by positivity
      dsimp [g]; rw [Real.rpow_neg hk_pos.le, one_div, add_comm]
    have h1_add : 1 + 1 / (γ - 1) = γ / (γ - 1) := by
      have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'; field_simp [hγ1]; ring
    linarith [hsum_split, hint_le, hint_bound, h1_add]
  refine le_of_tendsto hs.tendsto_sum_tsum_nat (Eventually.of_forall fun M ↦ ?_)
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ M))
    fun _ _ _ ↦ by positivity).trans (hpart M)

namespace MetropolisNonmonotoneState

variable {n m : ℕ} [NeZero m]
  {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {c₁ c₂ β ρ : ℝ} {σ : Fin m → ℝ} {γ : ℝ} {τ : ℕ → ℝ}

/-- Summability of `{S.nu k i}_{k ≥ 0}` when `1 < γ` and `τ ≤ tauLogAddTwo`. -/
theorem summable_nu_of_one_lt_gamma
    (S : MetropolisNonmonotoneState Ω f g d c₁ c₂ β ρ σ γ τ)
    (hγ1 : 1 < γ) (hτ : ∀ k, τ k ≤ tauLogAddTwo k) (i : Fin m) :
    Summable (fun k ↦ S.nu k i) :=
  Summable.of_nonneg_of_le (fun k ↦ (S.nu_nonneg_and_le_exp k i).1)
    (fun k ↦ by simpa only [mul_one_div] using S.nu_le_inv_add_one_rpow hτ k i)
    ((summable_inv_add_one_rpow hγ1).mul_left (σ i))

/-- Total nonmonotonicity budget bound `∑' k, S.nu k i ≤ σ i * γ / (γ - 1)` when `1 < γ` and
`τ ≤ tauLogAddTwo`. -/
theorem tsum_nu_le_of_one_lt_gamma
    (S : MetropolisNonmonotoneState Ω f g d c₁ c₂ β ρ σ γ τ)
    (hγ1 : 1 < γ) (hτ : ∀ k, τ k ≤ tauLogAddTwo k) (i : Fin m) :
    ∑' k : ℕ, S.nu k i ≤ σ i * γ / (γ - 1) := by
  have hsσ := (summable_inv_add_one_rpow hγ1).mul_left (σ i)
  have hle := (S.summable_nu_of_one_lt_gamma hγ1 hτ i).tsum_le_tsum
    (fun k ↦ by simpa only [mul_one_div] using S.nu_le_inv_add_one_rpow hτ k i) hsσ
  rw [tsum_mul_left] at hle
  calc ∑' k : ℕ, S.nu k i ≤ σ i * ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ γ := hle
    _ ≤ σ i * (γ / (γ - 1)) := mul_le_mul_of_nonneg_left (tsum_inv_add_one_rpow_le hγ1) (S.hσ i)
    _ = σ i * γ / (γ - 1) := by ring

/-- Improved iteration complexity bound `O(ε ^ (-(1 + 1 / thetaMin θ)))` when `1 < γ` and
`τ ≤ tauLogAddTwo`. -/
theorem steps_bound_of_one_lt_gamma
    (S : MetropolisNonmonotoneState Ω f g d c₁ c₂ β ρ σ γ τ)
    {θ H fStar : Fin m → ℝ} (hA1 : AssumptionA1 Ω f g θ H)
    (hA2 : AssumptionA2 Ω f fStar) (hγ1 : 1 < γ) (hτ : ∀ k, τ k ≤ tauLogAddTwo k)
    {T : ℕ} {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hgrad : ∀ k < T, ε < ‖constrainedSteepestDir Ω g (S.x k)‖) :
    (T : ℝ) ≤ Finset.univ.inf' Finset.univ_nonempty fun i ↦
      max ((σ i * γ / (γ - 1)) / ((kappa2 θ H c₁ c₂ β ρ / 2) * ε ^ (1 + 1 / thetaMin θ)))
        (2 * (f i (S.x 0) - fStar i) / (kappa2 θ H c₁ c₂ β ρ * ε ^ (1 + 1 / thetaMin θ))) := by
  let C_thresh : Fin m → ℝ → ℝ := fun i δ ↦ (σ i * γ / (γ - 1)) / δ
  have hC : ∀ i, ∀ δ > 0, ∀ T' : ℕ, C_thresh i δ ≤ (T' : ℝ) →
      (1 / (T' : ℝ)) * ∑ k ∈ Finset.range T', S.nu k i ≤ δ := fun i δ hδ T' hT' ↦ by
    by_cases hT0 : T' = 0
    · subst hT0; simp [hδ.le]
    · have hT_pos : (0 : ℝ) < (T' : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT0)
      have hsum_le : ∑ k ∈ Finset.range T', S.nu k i ≤ σ i * γ / (γ - 1) :=
        ((S.summable_nu_of_one_lt_gamma hγ1 hτ i).sum_le_tsum (Finset.range T')
          fun k _ ↦ (S.nu_nonneg_and_le_exp k i).1).trans (S.tsum_nu_le_of_one_lt_gamma hγ1 hτ i)
      have hbound : (σ i * γ / (γ - 1)) / (T' : ℝ) ≤ δ := by
        rw [div_le_iff₀ hT_pos]; exact (div_le_iff₀ hδ).mp hT' |>.trans_eq (mul_comm _ _)
      rw [one_div, inv_mul_eq_div]
      exact (div_le_div_of_nonneg_right hsum_le hT_pos.le).trans hbound
  refine (S.toUniversalNonmonotoneState.steps_bound hA1 hA2 C_thresh hC hε₀ hε₁ hgrad).trans
    (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦
      (Finset.inf'_le _ (Finset.mem_univ i)).trans ?_)
  have hκ₂_pos : 0 < kappa2 θ H c₁ c₂ β ρ :=
    kappa2_pos hA1.hθ_pos hA1.hH_pos S.hdir.hc₁ S.hdir.hc₂ S.hβ_pos S.hρ_pos S.hρ_lt
  have hε_pos : 0 < ε ^ (1 + 1 / thetaMin θ) := Real.rpow_pos_of_pos hε₀ _
  have hterm2 : 2 * (f i (S.x 0) - fStar i) / kappa2 θ H c₁ c₂ β ρ *
      ε ^ (-(1 + 1 / thetaMin θ)) =
      2 * (f i (S.x 0) - fStar i) / (kappa2 θ H c₁ c₂ β ρ * ε ^ (1 + 1 / thetaMin θ)) := by
    rw [Real.rpow_neg hε₀.le]; field_simp [hκ₂_pos.ne', hε_pos.ne']
  dsimp only [C_thresh, toUniversalNonmonotoneState]; rw [hterm2]

/-- Factored `O(ε ^ (-(1 + 1 / thetaMin θ)))` form of `steps_bound_of_one_lt_gamma`. -/
theorem steps_bound_of_one_lt_gamma_mul
    (S : MetropolisNonmonotoneState Ω f g d c₁ c₂ β ρ σ γ τ)
    {θ H fStar : Fin m → ℝ} (hA1 : AssumptionA1 Ω f g θ H)
    (hA2 : AssumptionA2 Ω f fStar) (hγ1 : 1 < γ) (hτ : ∀ k, τ k ≤ tauLogAddTwo k)
    {T : ℕ} {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hgrad : ∀ k < T, ε < ‖constrainedSteepestDir Ω g (S.x k)‖) :
    (T : ℝ) ≤ (Finset.univ.inf' Finset.univ_nonempty fun i ↦
      max (2 * σ i * γ / (kappa2 θ H c₁ c₂ β ρ * (γ - 1)))
        (2 * (f i (S.x 0) - fStar i) / kappa2 θ H c₁ c₂ β ρ)) *
        ε ^ (-(1 + 1 / thetaMin θ)) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i ↦ max (2 * σ i * γ / (kappa2 θ H c₁ c₂ β ρ * (γ - 1)))
      (2 * (f i (S.x 0) - fStar i) / kappa2 θ H c₁ c₂ β ρ))
  rw [hi]
  have hT_le := (S.steps_bound_of_one_lt_gamma hA1 hA2 hγ1 hτ hε₀ hε₁ hgrad).trans
    (Finset.inf'_le _ (Finset.mem_univ i))
  have hκ₂_pos : 0 < kappa2 θ H c₁ c₂ β ρ :=
    kappa2_pos hA1.hθ_pos hA1.hH_pos S.hdir.hc₁ S.hdir.hc₂ S.hβ_pos S.hρ_pos S.hρ_lt
  have hγ1_ne : γ - 1 ≠ 0 := (sub_pos.mpr hγ1).ne'
  have hεp_pos : 0 < ε ^ (1 + 1 / thetaMin θ) := Real.rpow_pos_of_pos hε₀ _
  have h1 : (σ i * γ / (γ - 1)) / ((kappa2 θ H c₁ c₂ β ρ / 2) * ε ^ (1 + 1 / thetaMin θ)) =
      (2 * σ i * γ / (kappa2 θ H c₁ c₂ β ρ * (γ - 1))) * ε ^ (-(1 + 1 / thetaMin θ)) := by
    rw [Real.rpow_neg hε₀.le]; field_simp [hκ₂_pos.ne', hγ1_ne, hεp_pos.ne']
  have h2 : 2 * (f i (S.x 0) - fStar i) / (kappa2 θ H c₁ c₂ β ρ * ε ^ (1 + 1 / thetaMin θ)) =
      (2 * (f i (S.x 0) - fStar i) / kappa2 θ H c₁ c₂ β ρ) * ε ^ (-(1 + 1 / thetaMin θ)) := by
    rw [Real.rpow_neg hε₀.le]; field_simp [hκ₂_pos.ne', hεp_pos.ne']
  rwa [h1, h2, ← max_mul_of_nonneg _ _ (Real.rpow_nonneg hε₀.le _)] at hT_le

/-- Existence of an `ε`-approximate Pareto critical iterate within the `γ > 1`
Metropolis complexity budget `O(ε ^ (-(1 + 1 / thetaMin θ)))`. -/
theorem exists_eps_critical_of_one_lt_gamma
    (S : MetropolisNonmonotoneState Ω f g d c₁ c₂ β ρ σ γ τ)
    {θ H fStar : Fin m → ℝ} (hA1 : AssumptionA1 Ω f g θ H)
    (hA2 : AssumptionA2 Ω f fStar) (hγ1 : 1 < γ) (hτ : ∀ k, τ k ≤ tauLogAddTwo k)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ k : ℕ, (k : ℝ) ≤ (Finset.univ.inf' Finset.univ_nonempty fun i ↦
      max (2 * σ i * γ / (kappa2 θ H c₁ c₂ β ρ * (γ - 1)))
        (2 * (f i (S.x 0) - fStar i) / kappa2 θ H c₁ c₂ β ρ)) *
        ε ^ (-(1 + 1 / thetaMin θ)) ∧
      IsEpsParetoCritical Ω g ε (S.x k) := by
  let κ₂ := kappa2 θ H c₁ c₂ β ρ
  have hκ₂_pos : 0 < κ₂ :=
    kappa2_pos hA1.hθ_pos hA1.hH_pos S.hdir.hc₁ S.hdir.hc₂ S.hβ_pos S.hρ_pos S.hρ_lt
  have hγ1_pos : 0 < γ - 1 := sub_pos.mpr hγ1
  have hK_nn : 0 ≤ Finset.univ.inf' Finset.univ_nonempty fun i ↦
      max (2 * σ i * γ / (κ₂ * (γ - 1))) (2 * (f i (S.x 0) - fStar i) / κ₂) :=
    Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦
      le_trans (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (S.hσ i)) S.hγ.le)
        (mul_pos hκ₂_pos hγ1_pos).le) (le_max_left _ _)
  exact exists_eps_critical_of_metropolis_bound S
    (mul_nonneg hK_nn (Real.rpow_nonneg hε₀.le _))
    fun _ hall ↦ S.steps_bound_of_one_lt_gamma_mul hA1 hA2 hγ1 hτ hε₀ hε₁ hall

end MetropolisNonmonotoneState

end ScheduleAndComplexity

/-! ### Performance profile and purity metric -/

section Metrics

/-- Dolan–Moré performance profile of solver `s` over finite problem set `Pset`, solver set
`Sset`, and performance metric `t : P → S → WithTop ℝ` (`⊤` encodes solver failure / `+∞`) at
performance ratio threshold `τ`. -/
noncomputable def dolanMoreProfile {P S : Type*} (Pset : Finset P) (Sset : Finset S)
    (t : P → S → WithTop ℝ) (s : S) (τ : ℝ) : ℝ :=
  if hS : Sset.Nonempty then
    let := Classical.decPred fun p ↦
      ∃ r : ℝ, t p s = (r : WithTop ℝ) ∧
        ∃ b : ℝ, Sset.inf' hS (t p) = (b : WithTop ℝ) ∧ 0 < b ∧ r / b ≤ τ
    (1 / (Pset.card : ℝ)) * (Pset.filter fun p ↦
      ∃ r : ℝ, t p s = (r : WithTop ℝ) ∧
        ∃ b : ℝ, Sset.inf' hS (t p) = (b : WithTop ℝ) ∧ 0 < b ∧ r / b ≤ τ).card
  else 0

/-- Definitional equality for `dolanMoreProfile`. -/
theorem dolanMoreProfile_def {P S : Type*} (Pset : Finset P) (Sset : Finset S)
    (t : P → S → WithTop ℝ) (s : S) (τ : ℝ) :
    dolanMoreProfile Pset Sset t s τ =
      (if hS : Sset.Nonempty then
        let := Classical.decPred fun p ↦
          ∃ r : ℝ, t p s = (r : WithTop ℝ) ∧
            ∃ b : ℝ, Sset.inf' hS (t p) = (b : WithTop ℝ) ∧ 0 < b ∧ r / b ≤ τ
        (1 / (Pset.card : ℝ)) * (Pset.filter fun p ↦
          ∃ r : ℝ, t p s = (r : WithTop ℝ) ∧
            ∃ b : ℝ, Sset.inf' hS (t p) = (b : WithTop ℝ) ∧ 0 < b ∧ r / b ≤ τ).card
      else 0) := rfl

/-- `dolanMoreProfile` takes values in `[0, 1]`. -/
theorem dolanMoreProfile_nonneg_and_le_one {P S : Type*} (Pset : Finset P) (Sset : Finset S)
    (t : P → S → WithTop ℝ) (s : S) (τ : ℝ) :
    0 ≤ dolanMoreProfile Pset Sset t s τ ∧ dolanMoreProfile Pset Sset t s τ ≤ 1 := by
  classical
  dsimp only [dolanMoreProfile]
  split_ifs with hS
  · refine ⟨by positivity, ?_⟩
    by_cases hP : Pset.card = 0
    · simp [hP]
    · have hP_pos : (0 : ℝ) < (Pset.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hP)
      rw [one_div, inv_mul_eq_div, div_le_one hP_pos]
      exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
  · exact ⟨le_rfl, zero_le_one⟩

/-- `dolanMoreProfile` is monotone nondecreasing in the threshold `τ`. -/
theorem dolanMoreProfile_monotone {P S : Type*} (Pset : Finset P) (Sset : Finset S)
    (t : P → S → WithTop ℝ) (s : S) : Monotone (dolanMoreProfile Pset Sset t s) := by
  intro τ₁ τ₂ hτ
  classical
  dsimp only [dolanMoreProfile]
  split_ifs with hS
  · refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card fun p hp ↦ ?_))
      (by positivity)
    rw [Finset.mem_filter] at hp ⊢
    rcases hp with ⟨hpP, r, hr, b, hb, hb_pos, hdiv⟩
    exact ⟨hpP, r, hr, b, hb, hb_pos, hdiv.trans hτ⟩
  · exact le_rfl

/-- Real-valued specialization of `dolanMoreProfile` for strictly positive finite metrics
`t₀ : P → S → ℝ`. -/
theorem dolanMoreProfile_coe {P S : Type*} (Pset : Finset P) {Sset : Finset S}
    (hS : Sset.Nonempty) (t₀ : P → S → ℝ) (ht₀ : ∀ p ∈ Pset, ∀ s' ∈ Sset, 0 < t₀ p s')
    (s : S) (τ : ℝ) :
    dolanMoreProfile Pset Sset (fun p s' ↦ (t₀ p s' : WithTop ℝ)) s τ =
      (1 / (Pset.card : ℝ)) *
        (let := Classical.decPred fun p ↦ t₀ p s / Sset.inf' hS (t₀ p) ≤ τ
        (Pset.filter fun p ↦ t₀ p s / Sset.inf' hS (t₀ p) ≤ τ).card) := by
  classical
  dsimp only [dolanMoreProfile]
  simp only [hS, ↓reduceDIte]
  congr 2
  refine congrArg Finset.card ?_
  ext p
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro hpP
  have hinf_eq : ∀ (T : Finset S) (hT : T.Nonempty),
      T.inf' hT (fun s' ↦ (t₀ p s' : WithTop ℝ)) = ((T.inf' hT (t₀ p) : ℝ) : WithTop ℝ) := by
    intro T hT
    induction hT using Finset.Nonempty.cons_induction with
    | singleton a => simp
    | cons a s' ha hs' ih => rw [Finset.inf'_cons hs', Finset.inf'_cons hs', ih, WithTop.coe_min]
  have hb_pos : 0 < Sset.inf' hS (t₀ p) :=
    (Finset.lt_inf'_iff hS).mpr fun s' hs' ↦ ht₀ p hpP s' hs'
  rw [hinf_eq Sset hS]
  refine ⟨fun ⟨r, hr, b, hb, _, hdiv⟩ ↦ ?_,
    fun hdiv ↦ ⟨t₀ p s, rfl, Sset.inf' hS (t₀ p), rfl, hb_pos, hdiv⟩⟩
  rw [WithTop.coe_inj] at hr hb
  rwa [hr, hb]

/-- The solver-specific approximate Pareto front obtained by removing all dominated points from a
finite set of candidate points `C : Finset U` with respect to `f : Fin m → U → ℝ`. -/
noncomputable def puritySolverFront {U : Type*} {m : ℕ} (C : Finset U) (f : Fin m → U → ℝ) :
    Finset U := Multiobjective.paretoFinset C (fun x i ↦ f i x)

/-- Definitional equality for `puritySolverFront`. -/
theorem puritySolverFront_def {U : Type*} {m : ℕ} (C : Finset U) (f : Fin m → U → ℝ) :
    puritySolverFront C f = Multiobjective.paretoFinset C (fun x i ↦ f i x) := rfl

/-- The pooled approximate Pareto front `PF_p` formed by removing all dominated points from the
union of solver fronts `⋃_{s ∈ Sset} PF_{p,s}`. -/
noncomputable def purityParetoFront {U S : Type*} {m : ℕ} [DecidableEq U]
    (Sset : Finset S) (C : S → Finset U) (f : Fin m → U → ℝ) : Finset U :=
  Multiobjective.paretoFinset (Sset.biUnion fun s ↦ puritySolverFront (C s) f) (fun x i ↦ f i x)

/-- Definitional equality for `purityParetoFront`. -/
theorem purityParetoFront_def {U S : Type*} {m : ℕ} [DecidableEq U]
    (Sset : Finset S) (C : S → Finset U) (f : Fin m → U → ℝ) :
    purityParetoFront Sset C f =
      Multiobjective.paretoFinset (Sset.biUnion fun s ↦ puritySolverFront (C s) f)
        (fun x i ↦ f i x) := rfl

/-- Filtering each solver's candidate set before pooling preserves `purityParetoFront`. -/
theorem purityParetoFront_eq_paretoFinset_biUnion {U S : Type*} {m : ℕ} [DecidableEq U]
    (Sset : Finset S) (C : S → Finset U) (f : Fin m → U → ℝ) :
    purityParetoFront Sset C f =
      Multiobjective.paretoFinset (Sset.biUnion C) (fun x i ↦ f i x) :=
  Multiobjective.paretoFinset_biUnion_paretoFinset Sset C (fun x i ↦ f i x)

/-- Purity ratio `\bar{t}_{p,s} = |PF_{p,s} ∩ PF_p| / |PF_p|`. -/
noncomputable def purityRatio {U S : Type*} {m : ℕ} [DecidableEq U]
    (Sset : Finset S) (C : S → Finset U) (f : Fin m → U → ℝ) (s : S) : ℝ :=
  ((puritySolverFront (C s) f ∩ purityParetoFront Sset C f).card : ℝ) /
    ((purityParetoFront Sset C f).card : ℝ)

/-- Definitional equality for `purityRatio`. -/
theorem purityRatio_def {U S : Type*} {m : ℕ} [DecidableEq U]
    (Sset : Finset S) (C : S → Finset U) (f : Fin m → U → ℝ) (s : S) :
    purityRatio Sset C f s =
      ((puritySolverFront (C s) f ∩ purityParetoFront Sset C f).card : ℝ) /
        ((purityParetoFront Sset C f).card : ℝ) := rfl

/-- Purity metric `t_{p,s}` taking value `1 / \bar{t}_{p,s}` when `\bar{t}_{p,s} ≠ 0` and
`⊤` (`+∞`) otherwise. -/
noncomputable def purityMetric {U S : Type*} {m : ℕ} [DecidableEq U]
    (Sset : Finset S) (C : S → Finset U) (f : Fin m → U → ℝ) (s : S) : WithTop ℝ :=
  let r := purityRatio Sset C f s
  if r = 0 then ⊤ else ((1 / r : ℝ) : WithTop ℝ)

/-- Definitional equality for `purityMetric`. -/
theorem purityMetric_def {U S : Type*} {m : ℕ} [DecidableEq U]
    (Sset : Finset S) (C : S → Finset U) (f : Fin m → U → ℝ) (s : S) :
    purityMetric Sset C f s =
      (let r := purityRatio Sset C f s
      if r = 0 then ⊤ else ((1 / r : ℝ) : WithTop ℝ)) := rfl

/-- `purityRatio` takes values in `[0, 1]`. -/
theorem purityRatio_nonneg_and_le_one {U S : Type*} {m : ℕ} [DecidableEq U]
    (Sset : Finset S) (C : S → Finset U) (f : Fin m → U → ℝ) (s : S) :
    0 ≤ purityRatio Sset C f s ∧ purityRatio Sset C f s ≤ 1 := by
  dsimp only [purityRatio]
  refine ⟨by positivity, ?_⟩
  by_cases h0 : (purityParetoFront Sset C f).card = 0
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
    exact Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)

/-- Whenever `purityRatio Sset C f s ≠ 0`, `purityMetric Sset C f s` is finite and at least `1`. -/
theorem one_le_purityMetric_of_ne_zero {U S : Type*} {m : ℕ} [DecidableEq U]
    (Sset : Finset S) (C : S → Finset U) (f : Fin m → U → ℝ) (s : S)
    (hne : purityRatio Sset C f s ≠ 0) : (1 : WithTop ℝ) ≤ purityMetric Sset C f s := by
  dsimp only [purityMetric]; simp only [hne, ↓reduceIte]
  have hbounds := purityRatio_nonneg_and_le_one Sset C f s
  exact WithTop.coe_le_coe.mpr
    ((one_le_div (lt_of_le_of_ne hbounds.1 hne.symm)).mpr hbounds.2)

end Metrics

/-! ### Non-degenerate `n = 2, m = 2` Metropolis trajectory witness -/

section Witnesses

private lemma inner_eucl2_met (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, mul_comm]

private lemma norm_sq_eucl2_met (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eucl2_met]; ring

/-- Non-degenerate `n = 2, m = 2` trajectory witness on the closed convex quadrant
`Ω = {x | 0 ≤ x 0 ∧ 0 ≤ x 1}` using `τ = tauLogAddTwo`, `γ = 2`, `σ = ![1, 1]`, and
`x₀ = ![2, 2]`, instantiating `MetropolisNonmonotoneState` and verifying `AssumptionA1`,
`AssumptionA2`, strict nonmonotonicity `0 < S.nu k i`, `Tendsto S.nu atTop (𝓝 0)`,
the decay rate `S.nu k i ≤ ((k : ℝ) + 2) ^ (-2 : ℝ)`, and global convergence. -/
theorem metropolis_nonmonotone_trajectory_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦
      if i = 0 then (x 0 - 1) ^ 2 + x 1 ^ 2 else x 0 ^ 2 + (x 1 - 1) ^ 2
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun i x ↦
      if i = 0 then WithLp.toLp 2 ![2 * (x 0 - 1), 2 * x 1]
      else WithLp.toLp 2 ![2 * x 0, 2 * (x 1 - 1)]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
    Ω.Nonempty ∧ IsClosed Ω ∧ Convex ℝ Ω ∧
    AssumptionA1 Ω f g (fun _ ↦ 1) (fun _ ↦ 2) ∧
    AssumptionA2 Ω f (fun _ ↦ 0) ∧
    constrainedSteepestDir Ω g x₀ ≠ 0 ∧
    ∃ S : MetropolisNonmonotoneState Ω f g (constrainedSteepestDir Ω g)
        1 1 (1 / 2) (1 / 2) ![1, 1] 2 tauLogAddTwo,
      S.x 0 = x₀ ∧
      (∀ k i, 0 < S.nu k i) ∧
      (∀ i, Tendsto (fun k ↦ S.nu k i) atTop (𝓝 0)) ∧
      (∀ k i, S.nu k i ≤ ((k : ℝ) + 2) ^ (-2 : ℝ)) ∧
      ((∃ kBar : ℕ, constrainedSteepestDir Ω g (S.x kBar) = 0) ∨
        (Filter.IsCoboundedUnder (· ≥ ·) atTop
            (fun k : ℕ ↦ ‖constrainedSteepestDir Ω g (S.x k)‖) ∧
          Filter.liminf (fun k : ℕ ↦ ‖constrainedSteepestDir Ω g (S.x k)‖) atTop = 0)) := by
  intro Ω f g x₀
  have hΩ_ne : Ω.Nonempty := ⟨x₀, by simp [Ω, x₀]⟩
  have hΩ_closed : IsClosed Ω :=
    (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)).inter
      (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1))
  have hΩ_conv : Convex ℝ Ω := fun _ hx _ hy _ _ ha hb _ ↦
    ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)⟩
  have hA1 : AssumptionA1 Ω f g (fun _ ↦ 1) (fun _ ↦ 2) := by
    refine ⟨fun _ ↦ one_pos, fun _ ↦ le_rfl, fun _ ↦ two_pos, ?_, ?_⟩
    · intro i x _
      rw [hasFDerivAt_iff_tendsto]
      have hsub : ∀ y : EuclideanSpace ℝ (Fin 2),
          f i y - f i x - ⟪g i x, y - x⟫_ℝ = ‖y - x‖ ^ 2 := fun y ↦ by
        rw [inner_eucl2_met, norm_sq_eucl2_met]
        fin_cases i <;> simp [f, g, PiLp.sub_apply] <;> ring
      have htend : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - x‖) (𝓝 x) (𝓝 0) := by
        have hc : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - x‖ :=
          (continuous_id.sub continuous_const).norm
        simpa [sub_self, norm_zero] using hc.tendsto x
      refine Tendsto.congr' (Eventually.of_forall fun y ↦ ?_) htend
      by_cases hy : y = x
      · subst hy; simp [sub_self]
      · have hnorm_ne : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)
        have hsub' : ‖f i y - f i x - (innerSL ℝ (g i x)) (y - x)‖ = ‖y - x‖ ^ 2 := by
          rw [innerSL_apply_apply, hsub y, Real.norm_of_nonneg (sq_nonneg _)]
        change ‖y - x‖ = ‖y - x‖⁻¹ * ‖f i y - f i x - (innerSL ℝ (g i x)) (y - x)‖
        rw [hsub', sq, ← mul_assoc, inv_mul_cancel₀ hnorm_ne, one_mul]
    · intro i x _ y _
      rw [Real.rpow_one, norm_sub_rev y x]
      have hsq : ‖g i x - g i y‖ ^ 2 ≤ (2 * ‖x - y‖) ^ 2 := by
        rw [norm_sq_eucl2_met (g i x - g i y), mul_pow, norm_sq_eucl2_met (x - y)]
        fin_cases i
        · change (2 * (x 0 - 1) - 2 * (y 0 - 1)) ^ 2 + (2 * x 1 - 2 * y 1) ^ 2 ≤
            2 ^ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)
          exact le_of_eq (by ring)
        · change (2 * x 0 - 2 * y 0) ^ 2 + (2 * (x 1 - 1) - 2 * (y 1 - 1)) ^ 2 ≤
            2 ^ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)
          exact le_of_eq (by ring)
      exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by norm_num) (norm_nonneg _)) hsq
  have hA2 : AssumptionA2 Ω f (fun _ ↦ 0) := fun i x _ ↦ by
    fin_cases i <;> simp only [f] <;> positivity
  have hs0_ne : constrainedSteepestDir Ω g x₀ ≠ 0 := by
    refine constrainedSteepestDir_ne_zero_of_not_paretoCriticalOn hΩ_closed hΩ_conv g
      (by simp [Ω, x₀]) fun hcrit ↦ ?_
    obtain ⟨i, hi⟩ := hcrit.2 (WithLp.toLp 2 ![(1 : ℝ), 1]) (by simp [Ω])
    rw [inner_eucl2_met] at hi
    fin_cases i <;> simp [g, x₀, PiLp.sub_apply] at hi <;> linarith
  have hdir := SearchDirectionConds.steepest hΩ_ne hΩ_closed hΩ_conv g
  let d := constrainedSteepestDir Ω g
  let σ : Fin 2 → ℝ := ![1, 1]
  have hσ : ∀ i : Fin 2, 0 ≤ σ i := fun i ↦ by fin_cases i <;> norm_num [σ]
  classical
  have hex_step : ∀ k : ℕ, ∀ x ∈ Ω, ∃ ℓ : ℕ, ∀ i : Fin 2,
      f i (x + (1 / 2 : ℝ) ^ ℓ • d x) ≤
        f i x + (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ ℓ * ⟪g i x, d x⟫_ℝ +
          σ i * Real.exp (-max 2 (f i (x + (1 / 2 : ℝ) ^ ℓ • d x) - f i x) /
            tauLogAddTwo k) := fun k x hx ↦ by
    by_cases hs : constrainedSteepestDir Ω g x = 0
    · refine ⟨0, fun i ↦ ?_⟩
      simp only [d, hs, smul_zero, add_zero, inner_zero_right, mul_zero, sub_self]
      exact le_add_of_nonneg_right (mul_nonneg (hσ i) (Real.exp_nonneg _))
    · exact exists_metropolis_armijo_step_index hA1 hdir (by norm_num) (by norm_num)
        (by norm_num) hσ hx hs
  let stepFn : ℕ → EuclideanSpace ℝ (Fin 2) → ℕ := fun k x ↦
    if hx : x ∈ Ω then Nat.find (hex_step k x hx) else 0
  let xSeq : ℕ → EuclideanSpace ℝ (Fin 2) := Nat.rec x₀ fun k xk ↦
    xk + (1 / 2 : ℝ) ^ (stepFn k xk) • d xk
  have hxSeq_mem : ∀ k : ℕ, xSeq k ∈ Ω := fun k ↦ by
    induction k with
    | zero => simp [xSeq, Ω, x₀]
    | succ k ih =>
      change xSeq k + (1 / 2 : ℝ) ^ (stepFn k (xSeq k)) • d (xSeq k) ∈ Ω
      have h01 : 0 ≤ (1 / 2 : ℝ) ^ (stepFn k (xSeq k)) ∧
          (1 / 2 : ℝ) ^ (stepFn k (xSeq k)) ≤ 1 :=
        ⟨by positivity, pow_le_one₀ (by positivity) (by norm_num)⟩
      have hconv := hΩ_conv ih (hdir.mem (xSeq k) ih) (sub_nonneg.mpr h01.2) h01.1
        (sub_add_cancel _ _)
      rwa [show (1 - (1 / 2 : ℝ) ^ stepFn k (xSeq k)) • xSeq k +
          (1 / 2 : ℝ) ^ stepFn k (xSeq k) • (xSeq k + d (xSeq k)) =
          xSeq k + (1 / 2 : ℝ) ^ stepFn k (xSeq k) • d (xSeq k) by
        rw [smul_add, sub_smul, one_smul]; abel] at hconv
  have hstep_eq : ∀ k, stepFn k (xSeq k) = Nat.find (hex_step k (xSeq k) (hxSeq_mem k)) :=
    fun k ↦ by dsimp only [stepFn]; split_ifs with h <;> [rfl; exact False.elim (h (hxSeq_mem k))]
  let S : MetropolisNonmonotoneState Ω f g d 1 1 (1 / 2) (1 / 2) σ 2 tauLogAddTwo :=
    { hΩ_ne, hΩ_closed, hΩ_conv, hdir, hβ_pos := by norm_num, hβ_lt := by norm_num,
      hρ_pos := by norm_num, hρ_lt := by norm_num, hσ, hγ := by norm_num,
      hτ_pos := tauLogAddTwo_pos, hτ_tendsto := tendsto_tauLogAddTwo_zero,
      x := xSeq, hx₀ := by simp [xSeq, Ω, x₀], ℓ_step := fun k ↦ stepFn k (xSeq k),
      h_armijo := fun k i ↦ by
        simpa only [metropolisNu_apply, hstep_eq k] using
          Nat.find_spec (hex_step k (xSeq k) (hxSeq_mem k)) i,
      h_minimal_ℓ := fun k ℓ hℓ hall ↦ by
        rw [hstep_eq k] at hℓ
        exact Nat.find_min (hex_step k (xSeq k) (hxSeq_mem k)) hℓ fun i ↦
          by simpa only [metropolisNu_apply] using hall i,
      hx_succ := fun _ ↦ rfl }
  have hnu_pos : ∀ k i, 0 < S.nu k i := fun k i ↦ by
    rw [S.nu_eq_exp k i]; exact mul_pos (by fin_cases i <;> norm_num [σ]) (Real.exp_pos _)
  have hnu_decay : ∀ k i, S.nu k i ≤ ((k : ℝ) + 2) ^ (-2 : ℝ) := fun k i ↦ by
    have hσ1 : σ i = 1 := by fin_cases i <;> norm_num [σ]
    calc S.nu k i ≤ σ i / ((k : ℝ) + 2) ^ (2 : ℝ) := S.nu_le_inv_rpow (fun _ ↦ le_rfl) k i
      _ = ((k : ℝ) + 2) ^ (-2 : ℝ) := by
          rw [hσ1, one_div, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2)]
  exact ⟨hΩ_ne, hΩ_closed, hΩ_conv, hA1, hA2, hs0_ne, S, rfl, hnu_pos, S.tendsto_nu_zero,
    hnu_decay, S.liminf_or_dir_eq_zero hA1 hA2⟩

private lemma not_vec2_lt {a b c d : ℝ} (h : c < a ∨ d < b) : ![a, b] < ![c, d] → False := by
  intro hlt
  have hle := (Pi.lt_def.mp hlt).1
  rcases h with h0 | h1
  · exact not_le_of_gt h0 (hle 0)
  · exact not_le_of_gt h1 (hle 1)

/-- Explicit two-solver, two-problem evaluation witness for `puritySolverFront`,
`purityParetoFront`, `purityRatio`, `purityMetric`, and `dolanMoreProfile`: solver `0` supplies
two of the three pooled nondominated points (`purityRatio = 2 / 3`, `purityMetric = 3 / 2`),
solver `1` supplies one (`purityRatio = 1 / 3`, `purityMetric = 3`), yielding Dolan–Moré profile
`dolanMoreProfile ... 0 1 = 1 / 2` and `dolanMoreProfile ... 0 2 = 1`. -/
theorem metrics_purity_dolanMore_witness :
    let f : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x ↦ x i
    let C : Fin 2 → Fin 2 → Finset (Fin 2 → ℝ) := fun p s ↦
      if p = 0 then (if s = 0 then {![0, 2], ![1, 1]} else {![2, 0], ![2, 2]})
      else (if s = 0 then {![2, 0], ![3, 3]} else {![0, 2], ![1, 1]})
    let Sset : Finset (Fin 2) := Finset.univ
    let Pset : Finset (Fin 2) := Finset.univ
    let t : Fin 2 → Fin 2 → WithTop ℝ := fun p s ↦ purityMetric Sset (C p) f s
    purityRatio Sset (C 0) f 0 = 2 / 3 ∧
      purityMetric Sset (C 0) f 0 = ((3 / 2 : ℝ) : WithTop ℝ) ∧
      purityRatio Sset (C 0) f 1 = 1 / 3 ∧
      purityMetric Sset (C 0) f 1 = ((3 : ℝ) : WithTop ℝ) ∧
      dolanMoreProfile Pset Sset t 0 1 = 1 / 2 ∧
      dolanMoreProfile Pset Sset t 0 2 = 1 := by
  intro f C Sset Pset t
  have hfront_00 : puritySolverFront (C 0 0) f = {![0, 2], ![1, 1]} := by
    ext x
    simp only [puritySolverFront_def, Multiobjective.mem_paretoFinset_iff,
      Multiobjective.isEfficient_iff, Finset.mem_coe, show C 0 0 = {![0, 2], ![1, 1]} by simp [C],
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun v hv hlt ↦ ?_⟩⟩
    change v < x at hlt
    rcases hx with rfl | rfl <;> rcases hv with rfl | rfl <;>
      first | exact lt_irrefl _ hlt | exact not_vec2_lt (by norm_num) hlt
  have hfront_01 : puritySolverFront (C 0 1) f = {![2, 0]} := by
    ext x
    simp only [puritySolverFront_def, Multiobjective.mem_paretoFinset_iff,
      Multiobjective.isEfficient_iff, Finset.mem_coe, show C 0 1 = {![2, 0], ![2, 2]} by simp [C],
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl, hndom⟩
      · rfl
      · exact False.elim (hndom ![2, 0] (Or.inl rfl)
          (Pi.lt_def.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [f], ⟨1, by norm_num [f]⟩⟩))
    · rintro rfl
      refine ⟨Or.inl rfl, fun v hv hlt ↦ ?_⟩
      change v < ![2, 0] at hlt
      rcases hv with rfl | rfl <;>
        first | exact lt_irrefl _ hlt | exact not_vec2_lt (by norm_num) hlt
  have hpool_0 : purityParetoFront Sset (C 0) f = {![0, 2], ![1, 1], ![2, 0]} := by
    rw [purityParetoFront_eq_paretoFinset_biUnion]
    have hbiU : Sset.biUnion (C 0) =
        ({![0, 2], ![1, 1], ![2, 0], ![2, 2]} : Finset (Fin 2 → ℝ)) := by
      ext x
      simp only [Finset.mem_biUnion, Fin.exists_fin_two, C, Fin.isValue, ↓reduceIte,
        Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [hbiU]; ext x
    simp only [Multiobjective.mem_paretoFinset_iff, Multiobjective.isEfficient_iff, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun hx ↦ ⟨by rcases hx with rfl | rfl | rfl <;> tauto, fun v hv hlt ↦ ?_⟩⟩
    · rintro ⟨rfl | rfl | rfl | rfl, hndom⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact False.elim (hndom ![1, 1] (Or.inr (Or.inl rfl))
          (Pi.lt_def.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [f], ⟨0, by norm_num [f]⟩⟩))
    · change v < x at hlt
      rcases hx with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
        first | exact lt_irrefl _ hlt | exact not_vec2_lt (by norm_num) hlt
  have hfront_10 : puritySolverFront (C 1 0) f = {![2, 0]} := by
    ext x
    simp only [puritySolverFront_def, Multiobjective.mem_paretoFinset_iff,
      Multiobjective.isEfficient_iff, Finset.mem_coe, show C 1 0 = {![2, 0], ![3, 3]} by simp [C],
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl, hndom⟩
      · rfl
      · exact False.elim (hndom ![2, 0] (Or.inl rfl)
          (Pi.lt_def.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [f], ⟨0, by norm_num [f]⟩⟩))
    · rintro rfl
      refine ⟨Or.inl rfl, fun v hv hlt ↦ ?_⟩
      change v < ![2, 0] at hlt
      rcases hv with rfl | rfl <;>
        first | exact lt_irrefl _ hlt | exact not_vec2_lt (by norm_num) hlt
  have hfront_11 : puritySolverFront (C 1 1) f = {![0, 2], ![1, 1]} := by
    have hC11 : C 1 1 = C 0 0 := by simp [C]
    rw [hC11, hfront_00]
  have hpool_1 : purityParetoFront Sset (C 1) f = {![0, 2], ![1, 1], ![2, 0]} := by
    rw [purityParetoFront_eq_paretoFinset_biUnion]
    have hbiU : Sset.biUnion (C 1) =
        ({![2, 0], ![3, 3], ![0, 2], ![1, 1]} : Finset (Fin 2 → ℝ)) := by
      ext x
      simp only [Finset.mem_biUnion, Fin.exists_fin_two, C, Fin.isValue, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [hbiU]; ext x
    simp only [Multiobjective.mem_paretoFinset_iff, Multiobjective.isEfficient_iff, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun hx ↦ ⟨by rcases hx with rfl | rfl | rfl <;> tauto, fun v hv hlt ↦ ?_⟩⟩
    · rintro ⟨rfl | rfl | rfl | rfl, hndom⟩
      · exact Or.inr (Or.inr rfl)
      · exact False.elim (hndom ![2, 0] (Or.inl rfl)
          (Pi.lt_def.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [f], ⟨0, by norm_num [f]⟩⟩))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · change v < x at hlt
      rcases hx with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
        first | exact lt_irrefl _ hlt | exact not_vec2_lt (by norm_num) hlt
  have hne01 : (![0, 2] : Fin 2 → ℝ) ≠ ![1, 1] := fun h ↦ by have := congrFun h 0; norm_num at this
  have hne02 : (![0, 2] : Fin 2 → ℝ) ≠ ![2, 0] := fun h ↦ by have := congrFun h 0; norm_num at this
  have hne12 : (![1, 1] : Fin 2 → ℝ) ≠ ![2, 0] := fun h ↦ by have := congrFun h 0; norm_num at this
  have hcard_pool0 : (purityParetoFront Sset (C 0) f).card = 3 := by
    rw [hpool_0, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton] <;> simp [hne01, hne02, hne12]
  have hcard_pool1 : (purityParetoFront Sset (C 1) f).card = 3 := by
    rw [hpool_1, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton] <;> simp [hne01, hne02, hne12]
  have hinter_00 : puritySolverFront (C 0 0) f ∩ purityParetoFront Sset (C 0) f =
      {![0, 2], ![1, 1]} := by rw [hfront_00, hpool_0]; ext x; simp
  have hinter_01 : puritySolverFront (C 0 1) f ∩ purityParetoFront Sset (C 0) f = {![2, 0]} := by
    rw [hfront_01, hpool_0]; ext x; simp
  have hinter_10 : puritySolverFront (C 1 0) f ∩ purityParetoFront Sset (C 1) f = {![2, 0]} := by
    rw [hfront_10, hpool_1]; ext x; simp
  have hinter_11 : puritySolverFront (C 1 1) f ∩ purityParetoFront Sset (C 1) f =
      {![0, 2], ![1, 1]} := by rw [hfront_11, hpool_1]; ext x; simp
  have hr00 : purityRatio Sset (C 0) f 0 = 2 / 3 := by
    rw [purityRatio_def, hinter_00, hcard_pool0, Finset.card_insert_of_notMem (by simp [hne01]),
      Finset.card_singleton]; norm_num
  have hr01 : purityRatio Sset (C 0) f 1 = 1 / 3 := by
    rw [purityRatio_def, hinter_01, hcard_pool0, Finset.card_singleton]; norm_num
  have hr10 : purityRatio Sset (C 1) f 0 = 1 / 3 := by
    rw [purityRatio_def, hinter_10, hcard_pool1, Finset.card_singleton]; norm_num
  have hr11 : purityRatio Sset (C 1) f 1 = 2 / 3 := by
    rw [purityRatio_def, hinter_11, hcard_pool1, Finset.card_insert_of_notMem (by simp [hne01]),
      Finset.card_singleton]; norm_num
  have hm00 : t 0 0 = ((3 / 2 : ℝ) : WithTop ℝ) := by
    dsimp [t]; rw [purityMetric_def, hr00]; norm_num
  have hm01 : t 0 1 = ((3 : ℝ) : WithTop ℝ) := by
    dsimp [t]; rw [purityMetric_def, hr01]; norm_num
  have hm10 : t 1 0 = ((3 : ℝ) : WithTop ℝ) := by
    dsimp [t]; rw [purityMetric_def, hr10]; norm_num
  have hm11 : t 1 1 = ((3 / 2 : ℝ) : WithTop ℝ) := by
    dsimp [t]; rw [purityMetric_def, hr11]; norm_num
  let t₀ : Fin 2 → Fin 2 → ℝ := fun p s ↦ if p = s then 3 / 2 else 3
  have ht_eq : t = fun p s ↦ (t₀ p s : WithTop ℝ) := by
    ext p s; fin_cases p <;> fin_cases s <;> simp [t₀, hm00, hm01, hm10, hm11]
  have hS_ne : Sset.Nonempty := Finset.univ_nonempty
  have ht₀_pos : ∀ p ∈ Pset, ∀ s' ∈ Sset, 0 < t₀ p s' := fun p _ s' _ ↦ by
    dsimp [t₀]; split_ifs <;> norm_num
  have hinf0 : Sset.inf' hS_ne (t₀ 0) = 3 / 2 := le_antisymm
    ((Finset.inf'_le (t₀ 0) (Finset.mem_univ 0)).trans (by norm_num [t₀]))
    (Finset.le_inf' hS_ne _ fun s' _ ↦ by fin_cases s' <;> norm_num [t₀])
  have hinf1 : Sset.inf' hS_ne (t₀ 1) = 3 / 2 := le_antisymm
    ((Finset.inf'_le (t₀ 1) (Finset.mem_univ 1)).trans (by norm_num [t₀]))
    (Finset.le_inf' hS_ne _ fun s' _ ↦ by fin_cases s' <;> norm_num [t₀])
  have hprof1 : dolanMoreProfile Pset Sset t 0 1 = 1 / 2 := by
    rw [ht_eq, dolanMoreProfile_coe Pset hS_ne t₀ ht₀_pos 0 1]
    have hfilt : (let := Classical.decPred fun p ↦ t₀ p 0 / Sset.inf' hS_ne (t₀ p) ≤ 1;
        Pset.filter fun p ↦ t₀ p 0 / Sset.inf' hS_ne (t₀ p) ≤ 1) = {0} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨_, hp⟩ ↦ ?_, fun hp ↦ ⟨Finset.mem_univ p, ?_⟩⟩
      · fin_cases p
        · rfl
        · have hinf' : Sset.inf' hS_ne (t₀ ((fun j ↦ j) ⟨1, by decide⟩)) = 3 / 2 := hinf1
          rw [hinf'] at hp; simp [t₀] at hp
      · subst hp; rw [hinf0]; norm_num [t₀]
    rw [show (1 / (Pset.card : ℝ)) *
        ((let := Classical.decPred fun p ↦ t₀ p 0 / Sset.inf' hS_ne (t₀ p) ≤ 1;
          Pset.filter fun p ↦ t₀ p 0 / Sset.inf' hS_ne (t₀ p) ≤ 1).card : ℝ) =
        (1 / (Pset.card : ℝ)) * (({0} : Finset (Fin 2)).card : ℝ) by
      congr 2; convert congrArg Finset.card hfilt]
    rw [Finset.card_singleton, show (Pset.card : ℝ) = 2 by norm_num [Pset]]; norm_num
  have hprof2 : dolanMoreProfile Pset Sset t 0 2 = 1 := by
    rw [ht_eq, dolanMoreProfile_coe Pset hS_ne t₀ ht₀_pos 0 2]
    have hfilt : (let := Classical.decPred fun p ↦ t₀ p 0 / Sset.inf' hS_ne (t₀ p) ≤ 2;
        Pset.filter fun p ↦ t₀ p 0 / Sset.inf' hS_ne (t₀ p) ≤ 2) = Pset := by
      ext p; simp only [Finset.mem_filter]
      refine ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, ?_⟩⟩
      fin_cases p
      · change t₀ 0 0 / Sset.inf' hS_ne (t₀ 0) ≤ 2; rw [hinf0]; norm_num [t₀]
      · change t₀ 1 0 / Sset.inf' hS_ne (t₀ 1) ≤ 2; rw [hinf1]; norm_num [t₀]
    rw [show (1 / (Pset.card : ℝ)) *
        ((let := Classical.decPred fun p ↦ t₀ p 0 / Sset.inf' hS_ne (t₀ p) ≤ 2;
          Pset.filter fun p ↦ t₀ p 0 / Sset.inf' hS_ne (t₀ p) ≤ 2).card : ℝ) =
        (1 / (Pset.card : ℝ)) * (Pset.card : ℝ) by
      congr 2; convert congrArg Finset.card hfilt]
    rw [show (Pset.card : ℝ) = 2 by norm_num [Pset]]; norm_num
  exact ⟨hr00, hm00, hr01, hm01, hprof1, hprof2⟩

end Witnesses

end Papers.arxiv_2411_09466
