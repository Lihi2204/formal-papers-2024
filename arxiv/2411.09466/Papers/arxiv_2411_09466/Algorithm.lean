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

public import PaperLib.Optimization.FirstOrder.HolderSmoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2411_09466.ConstrainedCriticality

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Universal Nonmonotone Line Search Method and Worst-Case Complexity (Section 3)

Formalization under standard Lean axioms of Section 3 ("Universal Nonmonotone Line Search
Methods") of Maria Eduarda Pinheiro and Geovani Nunes Grapiglia, *"Universal nonmonotone line
search method for nonconvex multiobjective optimization problems with convex constraints"*,
`arXiv:2411.09466` (2024-11-14).

## Main declarations

- **Algorithm 1 & Search-Direction Hypotheses**: `SearchDirectionConds`,
  `SearchDirectionConds.steepest`, `UniversalNonmonotoneState`,
  `UniversalNonmonotoneState.iter_mem_Ω`, `UniversalNonmonotoneState.iter_add_smul_mem_Ω`.
- **Assumptions A1–A3**: `AssumptionA1`, `AssumptionA1.of_hasHolderGradOn`,
  `AssumptionA1.descent_lemma`, `AssumptionA2`, `AssumptionA3`,
  `AssumptionA3.exists_threshold`.
- **Line-Search Well-Definedness & Stepsize Lower Bound**: `exists_armijo_step_index`,
  `thetaMin`, `kappa1`, `stepsize_lower_bound`, `backtracking_count_le_log` (Lemma 3.3, Lemma 3.4,
  Remark 3.5).
- **Iteration Complexity & Global Convergence**: `kappa2`, `UniversalNonmonotoneState.steps_bound`,
  `UniversalNonmonotoneState.exists_threshold_and_steps_bound`,
  `UniversalNonmonotoneState.exists_eps_critical`,
  `UniversalNonmonotoneState.exists_eps_critical_lt`,
  `UniversalNonmonotoneState.tendsto_inf'_norm_steepestDir_zero`,
  `UniversalNonmonotoneState.liminf_or_critical`,
  `UniversalNonmonotoneState.exists_ge_norm_steepestDir_le` (Theorem 3.6, Corollary 3.7).
- **Witness**: `algorithm1_nonmonotone_trajectory_witness` (explicit `n = 2, m = 2` convex-box
  `UniversalNonmonotoneState` trajectory satisfying A1–A3 and Theorem 3.6).

## Source correspondence

Anchored to `preprint.tex`, Section 3 (`\label{sec2}`, lines
309–584): Algorithm 1 (`\label{algo1}`, eqs. (9)–(12)), Assumptions A1–A3, Lemma 3.3
(`\label{lem:3.1}`, eqs. (14)–(17)), Lemma 3.4 (`\label{lem:lower}`, eqs. (18)–(26)),
Remark 3.5 (eq. (27) `\label{eq:3.14}`), Theorem 3.6 (`\label{thm:3.1}`, eqs. (28)–(33)),
and Corollary 3.7 (`\label{cor:3.1}`, eq. (34)).

## Formalization Notes

None. Note on the proof of Lemma 3.4 in the preprint: eq. (23) writes `[\nu_{k,\ell}]_i` where
`[\nu_{k,\hat{\ell}_k - 1}]_i` is dropped using `\nu \ge 0` in the next line, and eq. (24) prints
a minor typographical exponent `(\beta^{\hat{\ell}_k}-1)` for `(\beta^{\hat{\ell}_k-1})` (which is
corrected immediately in the display following (24)). In `stepsize_lower_bound`, we use the
exact exponent `(\beta^{\hat{\ell}_k-1})^{1+\theta_i}` and handle all `H_i > 0` cleanly.
-/

@[expose] public section

namespace Papers.arxiv_2411_09466

open Filter Set Topology
open scoped InnerProductSpace

/-! ### Standing assumptions A1, A2, A3 and search-direction conditions -/

section Assumptions

variable {n m : ℕ}

/-- Search-direction descent and norm-ratio hypotheses for a direction `d : E → E` on `Ω` with
constants `c₁, c₂ > 0`: `x + d x ∈ Ω`, `max_i ⟪g i x, d x⟫_ℝ ≤ -c₁ * ‖s x‖^2`, and
`‖d x‖ ≤ c₂ * ‖s x‖`, where `s x = constrainedSteepestDir Ω g x`. -/
structure SearchDirectionConds [NeZero m] (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (c₁ c₂ : ℝ) : Prop where
  hc₁ : 0 < c₁
  hc₂ : 0 < c₂
  mem : ∀ x ∈ Ω, x + d x ∈ Ω
  desc : ∀ x ∈ Ω,
    (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i x, d x⟫_ℝ) ≤
      -c₁ * ‖constrainedSteepestDir Ω g x‖ ^ 2
  norm_le : ∀ x ∈ Ω, ‖d x‖ ≤ c₂ * ‖constrainedSteepestDir Ω g x‖

/-- `constrainedSteepestDir Ω g` satisfies `SearchDirectionConds` with `c₁ = c₂ = 1` whenever
`Ω` is nonempty, closed, and convex. -/
theorem SearchDirectionConds.steepest [NeZero m] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_ne : Ω.Nonempty) (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    SearchDirectionConds Ω g (constrainedSteepestDir Ω g) 1 1 where
  hc₁ := one_pos
  hc₂ := one_pos
  mem _ _ := constrainedSteepestDir_add_mem hΩ_ne hΩ_closed hΩ_conv g _
  desc x hx := by
    simpa only [neg_mul, one_mul] using
      sup'_inner_constrainedSteepestDir_le_neg_norm_sq hΩ_closed hΩ_conv g hx
  norm_le x _ := by rw [one_mul]

/-- Assumption A1: each `f i` belongs to `C^{1, θ_i}_{H_i}(Ω)` with `θ i ∈ (0, 1]` and
`0 < H i`. (Strict positivity `0 < H i` keeps the stepsize denominator positive.) -/
structure AssumptionA1 (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θ H : Fin m → ℝ) : Prop where
  hθ_pos : ∀ i, 0 < θ i
  hθ_le : ∀ i, θ i ≤ 1
  hH_pos : ∀ i, 0 < H i
  hasFDeriv : ∀ i, ∀ x ∈ Ω, HasFDerivAt (f i) (innerSL ℝ (g i x)) x
  holder : ∀ i, ∀ x ∈ Ω, ∀ y ∈ Ω, ‖g i x - g i y‖ ≤ H i * ‖y - x‖ ^ θ i

/-- Bridge from `Optimization.HasHolderGradOn` to `AssumptionA1`. -/
theorem AssumptionA1.of_hasHolderGradOn {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {θ H : Fin m → ℝ} (hθ_pos : ∀ i, 0 < θ i) (hH_pos : ∀ i, 0 < H i)
    (h : ∀ i, Optimization.HasHolderGradOn (θ i) (H i) (f i) (g i) Ω) :
    AssumptionA1 Ω f g θ H where
  hθ_pos := hθ_pos
  hθ_le i := (h i).nu_le_one
  hH_pos := hH_pos
  hasFDeriv i _ hx := (h i).hasFDerivAt hx
  holder i x hx y hy := by
    rw [norm_sub_rev y x]
    exact (h i).norm_sub_le hy hx

/-- Helper converting `AssumptionA1` to `Optimization.HasHolderGradOn`. -/
theorem AssumptionA1.to_hasHolderGradOn {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {θ H : Fin m → ℝ} (hA1 : AssumptionA1 Ω f g θ H) (i : Fin m) :
    Optimization.HasHolderGradOn (θ i) (H i) (f i) (g i) Ω where
  1 := (hA1.hθ_pos i).le
  2.1 := hA1.hθ_le i
  2.2.1 := (hA1.hH_pos i).le
  2.2.2.1 _ hx := hA1.hasFDeriv i _ hx
  2.2.2.2 x hx y hy := by
    simpa only [norm_sub_rev] using hA1.holder i x hx y hy

/-- Hölder descent inequality on convex `Ω`:
`f i y ≤ f i x + ⟪g i x, y - x⟫_ℝ + (H i / (1 + θ i)) * ‖y - x‖ ^ (1 + θ i)`. -/
theorem AssumptionA1.descent_lemma {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Convex ℝ Ω)
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {θ H : Fin m → ℝ} (hA1 : AssumptionA1 Ω f g θ H) (i : Fin m)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    f i y ≤ f i x + ⟪g i x, y - x⟫_ℝ + (H i / (1 + θ i)) * ‖y - x‖ ^ (1 + θ i) := by
  have hcurv := (hA1.to_hasHolderGradOn i).hasHolderCurvatureOn hΩ
  simpa only [norm_sub_rev x y] using hcurv.apply_le hx hy

/-- Assumption A2: each objective `f i` is bounded below on `Ω` by `fStar i`. -/
def AssumptionA2 (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (fStar : Fin m → ℝ) : Prop :=
  ∀ i, ∀ x ∈ Ω, fStar i ≤ f i x

/-- Definitional equality for `AssumptionA2`. -/
theorem assumptionA2_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (fStar : Fin m → ℝ) :
    AssumptionA2 Ω f fStar = (∀ i, ∀ x ∈ Ω, fStar i ≤ f i x) := rfl

/-- Characterization of `AssumptionA2`. -/
@[simp, grind =]
theorem assumptionA2_iff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {fStar : Fin m → ℝ} :
    AssumptionA2 Ω f fStar ↔ ∀ i, ∀ x ∈ Ω, fStar i ≤ f i x := Iff.rfl

/-- Assumption A3: the time-averaged nonmonotonicity parameters vanish as `T → +∞`:
`∀ i, Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ν k i) atTop (𝓝 0)`. -/
def AssumptionA3 (ν : ℕ → Fin m → ℝ) : Prop :=
  ∀ i : Fin m, (∀ k, 0 ≤ ν k i) ∧
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ν k i) atTop (𝓝 0)

/-- Definitional equality for `AssumptionA3`. -/
theorem assumptionA3_def (ν : ℕ → Fin m → ℝ) :
    AssumptionA3 ν = (∀ i : Fin m, (∀ k, 0 ≤ ν k i) ∧
      Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ν k i) atTop (𝓝 0)) := rfl

/-- Given Assumption A3, for each objective `i` and `δ > 0` there exists `N : ℕ` with `0 < N`
such that `(1 / T) * ∑ k ∈ Finset.range T, ν k i ≤ δ` for all `T ≥ N`. -/
theorem AssumptionA3.exists_threshold {ν : ℕ → Fin m → ℝ} (hA3 : AssumptionA3 ν)
    (i : Fin m) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ ∀ T : ℕ, N ≤ T →
      (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ν k i ≤ δ := by
  have htend := (hA3 i).2
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N₀, hN₀⟩ := htend δ hδ
  refine ⟨max N₀ 1, lt_of_lt_of_le Nat.one_pos (le_max_right _ _), fun T hT ↦ ?_⟩
  have h1 := hN₀ T ((le_max_left N₀ 1).trans hT)
  rw [Real.dist_eq, sub_zero] at h1
  exact (le_abs_self _).trans h1.le

end Assumptions

/-! ### Algorithm 1 trajectory and line-search well-definedness (Lemma 3.3) -/

section AlgorithmAndWellDefinedness

variable {n m : ℕ} [NeZero m]

/-- A trajectory generated by the universal nonmonotone line search method:
carries the domain `Ω`, objectives `f`, gradients `g`, search direction `d`, constants
`c₁, c₂, β, ρ`, iterates `x k`, step counts `ℓ_step k`, cardinality thresholds `m_k k`, and
nonmonotonicity parameters `ν_cand k ℓ`, satisfying the relaxed Armijo and minimal-backtracking
conditions at every step. -/
structure UniversalNonmonotoneState
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c₁ c₂ β ρ : ℝ) where
  hΩ_ne : Ω.Nonempty
  hΩ_closed : IsClosed Ω
  hΩ_conv : Convex ℝ Ω
  hdir : SearchDirectionConds Ω g d c₁ c₂
  hβ_pos : 0 < β
  hβ_lt : β < 1
  hρ_pos : 0 < ρ
  hρ_lt : ρ < 1
  /-- Sequence of generated iterates `x k ∈ Ω`. -/
  x : ℕ → EuclideanSpace ℝ (Fin n)
  hx₀ : x 0 ∈ Ω
  /-- Minimum number of objectives satisfying monotone decrease at iteration `k`. -/
  m_k : ℕ → ℕ
  hm_k : ∀ k, m_k k ≤ m
  /-- Candidate nonnegative nonmonotonicity vector at iteration `k` and trial `ℓ`. -/
  ν_cand : ℕ → ℕ → Fin m → ℝ
  hν_cand_nonneg : ∀ k ℓ i, 0 ≤ ν_cand k ℓ i
  /-- Accepted backtracking trial index `ℓ_k` at iteration `k`. -/
  ℓ_step : ℕ → ℕ
  hcard : ∀ k, m_k k ≤ (Finset.univ.filter fun i : Fin m ↦
    f i (x k + β ^ (ℓ_step k) • d (x k)) ≤
      f i (x k) + ρ * β ^ (ℓ_step k) * ⟪g i (x k), d (x k)⟫_ℝ).card
  h_armijo : ∀ k i,
    f i (x k + β ^ (ℓ_step k) • d (x k)) ≤
      f i (x k) + ρ * β ^ (ℓ_step k) * ⟪g i (x k), d (x k)⟫_ℝ + ν_cand k (ℓ_step k) i
  h_minimal_ℓ : ∀ k, ∀ ℓ < ℓ_step k,
    ¬ (m_k k ≤ (Finset.univ.filter fun i : Fin m ↦
        f i (x k + β ^ ℓ • d (x k)) ≤
          f i (x k) + ρ * β ^ ℓ * ⟪g i (x k), d (x k)⟫_ℝ).card ∧
      ∀ i, f i (x k + β ^ ℓ • d (x k)) ≤
        f i (x k) + ρ * β ^ ℓ * ⟪g i (x k), d (x k)⟫_ℝ + ν_cand k ℓ i)
  hx_succ : ∀ k, x (k + 1) = x k + β ^ (ℓ_step k) • d (x k)

namespace UniversalNonmonotoneState

variable {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {c₁ c₂ β ρ : ℝ}

/-- Step size `α_k = β ^ (ℓ_step k)` at iteration `k`. -/
noncomputable def alpha (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ) (k : ℕ) : ℝ :=
  β ^ (S.ℓ_step k)

/-- Accepted nonmonotonicity parameter `ν_k = ν_cand k (ℓ_step k)` at iteration `k`. -/
def nu (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ) (k : ℕ) : Fin m → ℝ :=
  S.ν_cand k (S.ℓ_step k)

theorem alpha_pos (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ) (k : ℕ) :
    0 < S.alpha k :=
  pow_pos S.hβ_pos (S.ℓ_step k)

theorem alpha_le_one (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ) (k : ℕ) :
    S.alpha k ≤ 1 :=
  pow_le_one₀ S.hβ_pos.le S.hβ_lt.le

theorem nu_nonneg (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ) (k : ℕ) (i : Fin m) :
    0 ≤ S.nu k i :=
  S.hν_cand_nonneg k (S.ℓ_step k) i

/-- Every iterate `x k` of the universal nonmonotone trajectory remains feasible in `Ω` (by
convexity of `Ω`, since `x k + d (x k) ∈ Ω` and `α_k ∈ (0, 1]`). -/
theorem iter_mem_Ω (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ) (k : ℕ) :
    S.x k ∈ Ω := by
  induction k with
  | zero => exact S.hx₀
  | succ k ih =>
    rw [S.hx_succ k]
    have hmem_d : S.x k + d (S.x k) ∈ Ω := S.hdir.mem (S.x k) ih
    have hα_pos : 0 ≤ β ^ (S.ℓ_step k) := (pow_pos S.hβ_pos _).le
    have hα_le1 : β ^ (S.ℓ_step k) ≤ 1 := pow_le_one₀ S.hβ_pos.le S.hβ_lt.le
    have heq : (1 - β ^ (S.ℓ_step k)) • S.x k + β ^ (S.ℓ_step k) • (S.x k + d (S.x k)) =
        S.x k + β ^ (S.ℓ_step k) • d (S.x k) := by
      module
    exact heq ▸ S.hΩ_conv ih hmem_d (sub_nonneg.mpr hα_le1) hα_pos (sub_add_cancel 1 _)

/-- Any scaled step `x k + α • d (x k)` with `α ∈ [0, 1]` lies in `Ω` when `x k ∈ Ω`. -/
theorem iter_add_smul_mem_Ω (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ) (k : ℕ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) : S.x k + α • d (S.x k) ∈ Ω := by
  have hx := S.iter_mem_Ω k
  have hmem_d := S.hdir.mem (S.x k) hx
  have heq : (1 - α) • S.x k + α • (S.x k + d (S.x k)) = S.x k + α • d (S.x k) := by module
  exact heq ▸ S.hΩ_conv hx hmem_d (sub_nonneg.mpr hα₁) hα₀ (sub_add_cancel 1 α)

end UniversalNonmonotoneState

/-- Well-definedness of the universal nonmonotone line search step:
under `AssumptionA1`, if `x ∈ Ω` satisfies `constrainedSteepestDir Ω g x ≠ 0`, `d` satisfies
`SearchDirectionConds`, and `β, ρ ∈ (0, 1)`, then there exists `ℓ : ℕ` such that the monotone
Armijo inequality holds simultaneously for all `i : Fin m`:
`f i (x + β^ℓ • d x) ≤ f i x + ρ * β^ℓ * ⟪g i x, d x⟫_ℝ` (hence backtracking terminates in
finitely many trials for every `ν_{k,ℓ} ≥ 0` and every `m_k ≤ m`). -/
theorem exists_armijo_step_index {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {θ H : Fin m → ℝ} {c₁ c₂ β ρ : ℝ}
    (hA1 : AssumptionA1 Ω f g θ H) (hdir : SearchDirectionConds Ω g d c₁ c₂)
    (hβ_pos : 0 < β) (hβ_lt : β < 1) (hρ_lt : ρ < 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hs : constrainedSteepestDir Ω g x ≠ 0) :
    ∃ ℓ : ℕ, ∀ i : Fin m,
      f i (x + β ^ ℓ • d x) ≤ f i x + ρ * β ^ ℓ * ⟪g i x, d x⟫_ℝ := by
  have hs_sq : 0 < ‖constrainedSteepestDir Ω g x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs)
  have hdesc_neg : ∀ i : Fin m, ⟪g i x, d x⟫_ℝ < 0 := fun i ↦ by
    have hle1 : ⟪g i x, d x⟫_ℝ ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦ ⟪g j x, d x⟫_ℝ :=
      Finset.le_sup' (fun j ↦ ⟪g j x, d x⟫_ℝ) (Finset.mem_univ i)
    have hle2 := hdir.desc x hx
    have hneg : -c₁ * ‖constrainedSteepestDir Ω g x‖ ^ 2 < 0 := by nlinarith [hdir.hc₁]
    linarith
  have hev_i : ∀ i : Fin m, ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ),
      f i (x + α • d x) ≤ f i x + ρ * α * ⟪g i x, d x⟫_ℝ := fun i ↦ by
    have hpath : HasDerivAt (fun α : ℝ ↦ x + α • d x) (d x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (d x)).const_add x
    have hf0 : HasFDerivAt (f i) (innerSL ℝ (g i x)) (x + (0 : ℝ) • d x) := by
      simpa only [zero_smul, add_zero] using hA1.hasFDeriv i x hx
    have hderiv : HasDerivAt (fun α : ℝ ↦ f i (x + α • d x)) ⟪g i x, d x⟫_ℝ 0 := by
      simpa only [Function.comp_def, innerSL_apply_apply] using hf0.comp_hasDerivAt 0 hpath
    have hlt : ⟪g i x, d x⟫_ℝ < ρ * ⟪g i x, d x⟫_ℝ := by nlinarith [hdesc_neg i]
    have hmem : ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ),
        α⁻¹ * (f i (x + α • d x) - f i x) < ρ * ⟪g i x, d x⟫_ℝ := by
      have h1 := hderiv.tendsto_slope_zero_right.eventually (Iio_mem_nhds hlt)
      simpa only [zero_add, zero_smul, add_zero, smul_eq_mul] using h1
    filter_upwards [hmem, self_mem_nhdsWithin] with α hα hα_pos
    have hmul : f i (x + α • d x) - f i x < α * (ρ * ⟪g i x, d x⟫_ℝ) := by
      have := mul_lt_mul_of_pos_left hα hα_pos
      rwa [← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul] at this
    linarith
  have hev_all : ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ),
      ∀ i : Fin m, f i (x + α • d x) ≤ f i x + ρ * α * ⟪g i x, d x⟫_ℝ :=
    Filter.eventually_all.mpr hev_i
  obtain ⟨δ, hδ_pos, hδ⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hev_all
  have htend : Tendsto (fun ℓ : ℕ ↦ β ^ ℓ) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hβ_pos.le hβ_lt
  obtain ⟨ℓ, hℓ_mem⟩ := (htend.eventually (Iio_mem_nhds hδ_pos)).exists
  exact ⟨ℓ, hδ ⟨pow_pos hβ_pos ℓ, hℓ_mem⟩⟩

end AlgorithmAndWellDefinedness

/-! ### Stepsize lower bound and iteration complexity (Lemma 3.4, Remark 3.5, Theorem 3.6) -/

section ComplexityAndConvergence

variable {n m : ℕ} [NeZero m]

/-- Minimum smoothness exponent `θ_min = min_{i ∈ Fin m} θ i`. -/
def thetaMin (θ : Fin m → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty θ

/-- Definitional equality for `thetaMin`. -/
theorem thetaMin_def (θ : Fin m → ℝ) :
    thetaMin θ = Finset.univ.inf' Finset.univ_nonempty θ := rfl

theorem thetaMin_le (θ : Fin m → ℝ) (i : Fin m) : thetaMin θ ≤ θ i :=
  Finset.inf'_le θ (Finset.mem_univ i)

theorem thetaMin_pos {θ : Fin m → ℝ} (hθ : ∀ i, 0 < θ i) : 0 < thetaMin θ :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hθ i

theorem thetaMin_le_one {θ : Fin m → ℝ} (hθ : ∀ i, θ i ≤ 1) : thetaMin θ ≤ 1 :=
  (thetaMin_le θ 0).trans (hθ 0)

/-- Stepsize lower-bound constant
`κ₁ = min(1, min_{i ∈ Fin m} (β * ((1 + θ_i) * c₁ * (1 - ρ) / (c₂^(1 + θ_i) * H_i))^(1 / θ_i)))`.
-/
noncomputable def kappa1 (θ H : Fin m → ℝ) (c₁ c₂ β ρ : ℝ) : ℝ :=
  min 1 (Finset.univ.inf' Finset.univ_nonempty fun i ↦
    β * (((1 + θ i) * c₁ * (1 - ρ)) / (c₂ ^ (1 + θ i) * H i)) ^ (1 / θ i))

/-- Definitional equality for `kappa1`. -/
theorem kappa1_def (θ H : Fin m → ℝ) (c₁ c₂ β ρ : ℝ) :
    kappa1 θ H c₁ c₂ β ρ =
      min 1 (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        β * (((1 + θ i) * c₁ * (1 - ρ)) / (c₂ ^ (1 + θ i) * H i)) ^ (1 / θ i)) := rfl

/-- Positivity of `kappa1` when `0 < c₁, c₂, β`, `ρ < 1`, `0 < θ i`, `0 < H i`. -/
theorem kappa1_pos {θ H : Fin m → ℝ} {c₁ c₂ β ρ : ℝ}
    (hθ : ∀ i, 0 < θ i) (hH : ∀ i, 0 < H i)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hβ : 0 < β) (hρ : ρ < 1) :
    0 < kappa1 θ H c₁ c₂ β ρ := by
  refine lt_min one_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ ?_)
  have h1θ : 0 < 1 + θ i := by linarith [hθ i]
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ
  have hc2p : 0 < c₂ ^ (1 + θ i) := Real.rpow_pos_of_pos hc₂ _
  have hHi : 0 < H i := hH i
  have hbase : 0 < ((1 + θ i) * c₁ * (1 - ρ)) / (c₂ ^ (1 + θ i) * H i) := by positivity
  exact mul_pos hβ (Real.rpow_pos_of_pos hbase _)

theorem kappa1_le_one (θ H : Fin m → ℝ) (c₁ c₂ β ρ : ℝ) :
    kappa1 θ H c₁ c₂ β ρ ≤ 1 := min_le_left _ _

/-- Complexity constant `κ₂ = c₁ * ρ * κ₁`. -/
noncomputable def kappa2 (θ H : Fin m → ℝ) (c₁ c₂ β ρ : ℝ) : ℝ :=
  c₁ * ρ * kappa1 θ H c₁ c₂ β ρ

/-- Definitional equality for `kappa2`. -/
theorem kappa2_def (θ H : Fin m → ℝ) (c₁ c₂ β ρ : ℝ) :
    kappa2 θ H c₁ c₂ β ρ = c₁ * ρ * kappa1 θ H c₁ c₂ β ρ := rfl

theorem kappa2_pos {θ H : Fin m → ℝ} {c₁ c₂ β ρ : ℝ}
    (hθ : ∀ i, 0 < θ i) (hH : ∀ i, 0 < H i)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hβ : 0 < β) (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1) :
    0 < kappa2 θ H c₁ c₂ β ρ :=
  mul_pos (mul_pos hc₁ hρ_pos) (kappa1_pos hθ hH hc₁ hc₂ hβ hρ_lt)

/-- Uniform lower bound on accepted step sizes:
under `AssumptionA1`, for any `T` with `‖s(x_k)‖ > ε` for `k = 0, …, T - 1` (`ε ∈ (0, 1)`),
every accepted step size satisfies `α_k ≥ κ₁ * ε ^ ((1 - θ_min) / θ_min)`. -/
theorem UniversalNonmonotoneState.stepsize_lower_bound
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c₁ c₂ β ρ : ℝ} (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ)
    {θ H : Fin m → ℝ} (hA1 : AssumptionA1 Ω f g θ H)
    {T : ℕ} {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hgrad : ∀ k < T, ε < ‖constrainedSteepestDir Ω g (S.x k)‖) :
    ∀ k < T,
      kappa1 θ H c₁ c₂ β ρ * ε ^ ((1 - thetaMin θ) / thetaMin θ) ≤ S.alpha k := by
  intro k hk
  have hx_mem : S.x k ∈ Ω := S.iter_mem_Ω k
  have hs_gt : ε < ‖constrainedSteepestDir Ω g (S.x k)‖ := hgrad k hk
  have hs_pos : 0 < ‖constrainedSteepestDir Ω g (S.x k)‖ := hε₀.trans hs_gt
  have hs_ne : constrainedSteepestDir Ω g (S.x k) ≠ 0 := norm_ne_zero_iff.mp hs_pos.ne'
  classical
  have hex_armijo : ∃ ℓ : ℕ, ∀ i : Fin m,
      f i (S.x k + β ^ ℓ • d (S.x k)) ≤
        f i (S.x k) + ρ * β ^ ℓ * ⟪g i (S.x k), d (S.x k)⟫_ℝ :=
    exists_armijo_step_index hA1 S.hdir S.hβ_pos S.hβ_lt S.hρ_lt hx_mem hs_ne
  let ℓhat : ℕ := Nat.find hex_armijo
  have hℓhat_spec : ∀ i : Fin m,
      f i (S.x k + β ^ ℓhat • d (S.x k)) ≤
        f i (S.x k) + ρ * β ^ ℓhat * ⟪g i (S.x k), d (S.x k)⟫_ℝ :=
    Nat.find_spec hex_armijo
  have hℓ_le : S.ℓ_step k ≤ ℓhat := by
    by_contra hlt
    push Not at hlt
    refine S.h_minimal_ℓ k ℓhat hlt ⟨?_, fun i ↦ ?_⟩
    · have hfilt : (Finset.univ.filter fun i : Fin m ↦
          f i (S.x k + β ^ ℓhat • d (S.x k)) ≤
            f i (S.x k) + ρ * β ^ ℓhat * ⟪g i (S.x k), d (S.x k)⟫_ℝ) = Finset.univ :=
        Finset.filter_eq_self.mpr fun i _ ↦ hℓhat_spec i
      rw [hfilt, Finset.card_univ, Fintype.card_fin]
      exact S.hm_k k
    · exact (hℓhat_spec i).trans (le_add_of_nonneg_right (S.hν_cand_nonneg k ℓhat i))
  have hpow_le : β ^ ℓhat ≤ S.alpha k :=
    pow_le_pow_of_le_one S.hβ_pos.le S.hβ_lt.le hℓ_le
  suffices hbeta_hat : kappa1 θ H c₁ c₂ β ρ * ε ^ ((1 - thetaMin θ) / thetaMin θ) ≤ β ^ ℓhat from
    hbeta_hat.trans hpow_le
  have hθmin_pos : 0 < thetaMin θ := thetaMin_pos hA1.hθ_pos
  have hθmin_le1 : thetaMin θ ≤ 1 := thetaMin_le_one hA1.hθ_le
  by_cases h0 : ℓhat = 0
  · rw [h0, pow_zero]
    have hexp_nn : 0 ≤ (1 - thetaMin θ) / thetaMin θ :=
      div_nonneg (sub_nonneg.mpr hθmin_le1) hθmin_pos.le
    have heps_le1 : ε ^ ((1 - thetaMin θ) / thetaMin θ) ≤ 1 :=
      Real.rpow_le_one hε₀.le hε₁.le hexp_nn
    have hκ_pos : 0 ≤ kappa1 θ H c₁ c₂ β ρ :=
      (kappa1_pos hA1.hθ_pos hA1.hH_pos S.hdir.hc₁ S.hdir.hc₂ S.hβ_pos S.hρ_lt).le
    calc kappa1 θ H c₁ c₂ β ρ * ε ^ ((1 - thetaMin θ) / thetaMin θ)
        ≤ kappa1 θ H c₁ c₂ β ρ * 1 := mul_le_mul_of_nonneg_left heps_le1 hκ_pos
      _ = kappa1 θ H c₁ c₂ β ρ := mul_one _
      _ ≤ 1 := kappa1_le_one θ H c₁ c₂ β ρ
  · obtain ⟨ℓprev, hℓprev⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hnot_prev : ¬ ∀ i : Fin m,
        f i (S.x k + β ^ ℓprev • d (S.x k)) ≤
          f i (S.x k) + ρ * β ^ ℓprev * ⟪g i (S.x k), d (S.x k)⟫_ℝ :=
      Nat.find_min hex_armijo (by omega)
    push Not at hnot_prev
    obtain ⟨i, hi_gt⟩ := hnot_prev
    have hβprev_pos : 0 < β ^ ℓprev := pow_pos S.hβ_pos ℓprev
    have hβprev_le1 : β ^ ℓprev ≤ 1 := pow_le_one₀ S.hβ_pos.le S.hβ_lt.le
    have hmem_prev : S.x k + β ^ ℓprev • d (S.x k) ∈ Ω :=
      S.iter_add_smul_mem_Ω k hβprev_pos.le hβprev_le1
    have hdesc := hA1.descent_lemma S.hΩ_conv i hx_mem hmem_prev
    rw [add_sub_cancel_left] at hdesc
    have hd_ne : d (S.x k) ≠ 0 := by
      intro hd0
      rw [hd0, smul_zero, add_zero, inner_zero_right, mul_zero, add_zero] at hi_gt
      exact lt_irrefl _ hi_gt
    have hd_pos : 0 < ‖d (S.x k)‖ := norm_pos_iff.mpr hd_ne
    have h1θ_pos : 0 < 1 + θ i := by linarith [hA1.hθ_pos i]
    have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr S.hρ_lt
    have hHi_pos : 0 < H i := hA1.hH_pos i
    have hc1_pos : 0 < c₁ := S.hdir.hc₁
    have hc2_pos : 0 < c₂ := S.hdir.hc₂
    have hnorm_smul : ‖β ^ ℓprev • d (S.x k)‖ ^ (1 + θ i) =
        (β ^ ℓprev) ^ (1 + θ i) * ‖d (S.x k)‖ ^ (1 + θ i) := by
      rw [norm_smul, Real.norm_of_nonneg hβprev_pos.le,
        Real.mul_rpow hβprev_pos.le (norm_nonneg _)]
    have hinner_smul : ⟪g i (S.x k), β ^ ℓprev • d (S.x k)⟫_ℝ =
        β ^ ℓprev * ⟪g i (S.x k), d (S.x k)⟫_ℝ := real_inner_smul_right _ _ _
    rw [hinner_smul, hnorm_smul] at hdesc
    have hdiff_lt : 0 < (1 - ρ) * β ^ ℓprev * (-⟪g i (S.x k), d (S.x k)⟫_ℝ) +
        (H i / (1 + θ i)) * ((β ^ ℓprev) ^ (1 + θ i) * ‖d (S.x k)‖ ^ (1 + θ i)) := by
      have hsub1 : (1 - ρ) * β ^ ℓprev * (-⟪g i (S.x k), d (S.x k)⟫_ℝ) =
          ρ * β ^ ℓprev * ⟪g i (S.x k), d (S.x k)⟫_ℝ -
            β ^ ℓprev * ⟪g i (S.x k), d (S.x k)⟫_ℝ := by ring
      have hneg_desc : ⟪g i (S.x k), d (S.x k)⟫_ℝ ≤
          -c₁ * ‖constrainedSteepestDir Ω g (S.x k)‖ ^ 2 :=
        (Finset.le_sup' (fun j ↦ ⟪g j (S.x k), d (S.x k)⟫_ℝ) (Finset.mem_univ i)).trans
          (S.hdir.desc (S.x k) hx_mem)
      have hterm1_pos : 0 < (1 - ρ) * β ^ ℓprev * (-⟪g i (S.x k), d (S.x k)⟫_ℝ) :=
        mul_pos (mul_pos h1ρ_pos hβprev_pos) (by nlinarith [sq_pos_of_pos hs_pos])
      have hterm2_nn : 0 ≤ (H i / (1 + θ i)) *
          ((β ^ ℓprev) ^ (1 + θ i) * ‖d (S.x k)‖ ^ (1 + θ i)) := by positivity
      linarith
    have hcancel : (1 - ρ) * (-⟪g i (S.x k), d (S.x k)⟫_ℝ) <
        (H i / (1 + θ i)) * ((β ^ ℓprev) ^ (θ i) * ‖d (S.x k)‖ ^ (1 + θ i)) := by
      have hpow_split : (β ^ ℓprev) ^ (1 + θ i) = β ^ ℓprev * (β ^ ℓprev) ^ (θ i) := by
        rw [Real.rpow_add hβprev_pos 1 (θ i), Real.rpow_one]
      have hsub_lt : (1 - ρ) * β ^ ℓprev * (-⟪g i (S.x k), d (S.x k)⟫_ℝ) <
          (H i / (1 + θ i)) * ((β ^ ℓprev) ^ (1 + θ i) * ‖d (S.x k)‖ ^ (1 + θ i)) := by
        have h1 : (1 - ρ) * β ^ ℓprev * (-⟪g i (S.x k), d (S.x k)⟫_ℝ) =
            ρ * β ^ ℓprev * ⟪g i (S.x k), d (S.x k)⟫_ℝ -
              β ^ ℓprev * ⟪g i (S.x k), d (S.x k)⟫_ℝ := by ring
        linarith
      rw [hpow_split] at hsub_lt
      have hmul_lhs : β ^ ℓprev * ((1 - ρ) * (-⟪g i (S.x k), d (S.x k)⟫_ℝ)) =
          (1 - ρ) * β ^ ℓprev * (-⟪g i (S.x k), d (S.x k)⟫_ℝ) := by ring
      have hmul_rhs : β ^ ℓprev * ((H i / (1 + θ i)) *
          ((β ^ ℓprev) ^ (θ i) * ‖d (S.x k)‖ ^ (1 + θ i))) =
          (H i / (1 + θ i)) * (β ^ ℓprev * (β ^ ℓprev) ^ (θ i) * ‖d (S.x k)‖ ^ (1 + θ i)) := by
        ring
      exact (mul_lt_mul_iff_right₀ hβprev_pos).mp (by linarith)
    have hnorm_pow_pos : 0 < ‖d (S.x k)‖ ^ (1 + θ i) := Real.rpow_pos_of_pos hd_pos _
    have hratio : ((1 + θ i) * (1 - ρ) / H i) *
        ((-⟪g i (S.x k), d (S.x k)⟫_ℝ) / ‖d (S.x k)‖ ^ (1 + θ i)) < (β ^ ℓprev) ^ (θ i) := by
      have h1 : (1 - ρ) * (-⟪g i (S.x k), d (S.x k)⟫_ℝ) * (1 + θ i) <
          H i * ((β ^ ℓprev) ^ (θ i) * ‖d (S.x k)‖ ^ (1 + θ i)) := by
        have := mul_lt_mul_of_pos_right hcancel h1θ_pos
        rw [mul_assoc, mul_comm (H i / (1 + θ i)) _, mul_assoc,
          div_mul_cancel₀ (H i) h1θ_pos.ne'] at this
        linarith
      have hdiv_eq : ((1 + θ i) * (1 - ρ) / H i) *
          ((-⟪g i (S.x k), d (S.x k)⟫_ℝ) / ‖d (S.x k)‖ ^ (1 + θ i)) =
          ((1 + θ i) * (1 - ρ) * (-⟪g i (S.x k), d (S.x k)⟫_ℝ)) /
            (H i * ‖d (S.x k)‖ ^ (1 + θ i)) := by
        field_simp [hHi_pos.ne', hnorm_pow_pos.ne']
      rw [hdiv_eq, div_lt_iff₀ (mul_pos hHi_pos hnorm_pow_pos)]
      linarith
    have hdesc_i : c₁ * ‖constrainedSteepestDir Ω g (S.x k)‖ ^ 2 ≤ -⟪g i (S.x k), d (S.x k)⟫_ℝ := by
      have hsup := Finset.le_sup' (fun j ↦ ⟪g j (S.x k), d (S.x k)⟫_ℝ) (Finset.mem_univ i)
      linarith [S.hdir.desc (S.x k) hx_mem]
    have hneg_inner_nn : 0 ≤ -⟪g i (S.x k), d (S.x k)⟫_ℝ :=
      (mul_nonneg hc1_pos.le (sq_nonneg _)).trans hdesc_i
    have hnorm_d_le : ‖d (S.x k)‖ ^ (1 + θ i) ≤
        c₂ ^ (1 + θ i) * ‖constrainedSteepestDir Ω g (S.x k)‖ ^ (1 + θ i) := by
      rw [← Real.mul_rpow hc2_pos.le (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (S.hdir.norm_le (S.x k) hx_mem) h1θ_pos.le
    have hs_rpow : 0 < ‖constrainedSteepestDir Ω g (S.x k)‖ ^ (1 + θ i) :=
      Real.rpow_pos_of_pos hs_pos _
    have hs_quot : ‖constrainedSteepestDir Ω g (S.x k)‖ ^ 2 /
        ‖constrainedSteepestDir Ω g (S.x k)‖ ^ (1 + θ i) =
        ‖constrainedSteepestDir Ω g (S.x k)‖ ^ (1 - θ i) := by
      rw [← Real.rpow_two ‖constrainedSteepestDir Ω g (S.x k)‖,
        ← Real.rpow_sub hs_pos]
      ring_nf
    have hbound1 : (c₁ / c₂ ^ (1 + θ i)) * ‖constrainedSteepestDir Ω g (S.x k)‖ ^ (1 - θ i) ≤
        (-⟪g i (S.x k), d (S.x k)⟫_ℝ) / ‖d (S.x k)‖ ^ (1 + θ i) := by
      have hc2p : 0 < c₂ ^ (1 + θ i) := Real.rpow_pos_of_pos hc2_pos _
      calc (c₁ / c₂ ^ (1 + θ i)) * ‖constrainedSteepestDir Ω g (S.x k)‖ ^ (1 - θ i)
          = (c₁ * ‖constrainedSteepestDir Ω g (S.x k)‖ ^ 2) /
              (c₂ ^ (1 + θ i) * ‖constrainedSteepestDir Ω g (S.x k)‖ ^ (1 + θ i)) := by
            rw [← hs_quot]; field_simp [hc2p.ne', hs_rpow.ne']
        _ ≤ (-⟪g i (S.x k), d (S.x k)⟫_ℝ) /
              (c₂ ^ (1 + θ i) * ‖constrainedSteepestDir Ω g (S.x k)‖ ^ (1 + θ i)) :=
            div_le_div_of_nonneg_right hdesc_i (by positivity)
        _ ≤ (-⟪g i (S.x k), d (S.x k)⟫_ℝ) / ‖d (S.x k)‖ ^ (1 + θ i) :=
            div_le_div_of_nonneg_left hneg_inner_nn hnorm_pow_pos hnorm_d_le
    have hcoeff_pos : 0 < (1 + θ i) * (1 - ρ) / H i := by positivity
    have hcoeff_eq : ((1 + θ i) * (1 - ρ) / H i) * (c₁ / c₂ ^ (1 + θ i)) =
        ((1 + θ i) * c₁ * (1 - ρ)) / (c₂ ^ (1 + θ i) * H i) := by ring
    have hpow_θ : (((1 + θ i) * c₁ * (1 - ρ)) / (c₂ ^ (1 + θ i) * H i)) *
        ‖constrainedSteepestDir Ω g (S.x k)‖ ^ (1 - θ i) < (β ^ ℓprev) ^ (θ i) := by
      calc (((1 + θ i) * c₁ * (1 - ρ)) / (c₂ ^ (1 + θ i) * H i)) *
            ‖constrainedSteepestDir Ω g (S.x k)‖ ^ (1 - θ i)
          = ((1 + θ i) * (1 - ρ) / H i) *
              ((c₁ / c₂ ^ (1 + θ i)) * ‖constrainedSteepestDir Ω g (S.x k)‖ ^ (1 - θ i)) := by
            rw [← hcoeff_eq, mul_assoc]
        _ ≤ ((1 + θ i) * (1 - ρ) / H i) *
              ((-⟪g i (S.x k), d (S.x k)⟫_ℝ) / ‖d (S.x k)‖ ^ (1 + θ i)) :=
            mul_le_mul_of_nonneg_left hbound1 hcoeff_pos.le
        _ < (β ^ ℓprev) ^ (θ i) := hratio
    have hinvθ : 0 < 1 / θ i := div_pos one_pos (hA1.hθ_pos i)
    have hbase_nn : 0 ≤ ((1 + θ i) * c₁ * (1 - ρ)) / (c₂ ^ (1 + θ i) * H i) := by positivity
    have hs1θ_nn : 0 ≤ ‖constrainedSteepestDir Ω g (S.x k)‖ ^ (1 - θ i) :=
      Real.rpow_nonneg (norm_nonneg _) _
    have hrpow_lt := Real.rpow_lt_rpow (mul_nonneg hbase_nn hs1θ_nn) hpow_θ hinvθ
    rw [Real.mul_rpow hbase_nn hs1θ_nn, ← Real.rpow_mul hβprev_pos.le,
      mul_one_div_cancel (hA1.hθ_pos i).ne', Real.rpow_one,
      ← Real.rpow_mul (norm_nonneg _)] at hrpow_lt
    have hexp_i : (1 - θ i) * (1 / θ i) = (1 - θ i) / θ i := by ring
    rw [hexp_i] at hrpow_lt
    have hmul_β : β * ((((1 + θ i) * c₁ * (1 - ρ)) / (c₂ ^ (1 + θ i) * H i)) ^ (1 / θ i) *
        ‖constrainedSteepestDir Ω g (S.x k)‖ ^ ((1 - θ i) / θ i)) < β ^ ℓhat := by
      rw [hℓprev, pow_succ']
      exact mul_lt_mul_of_pos_left hrpow_lt S.hβ_pos
    have hε_rpow_le : ε ^ ((1 - thetaMin θ) / thetaMin θ) ≤
        ε ^ ((1 - θ i) / θ i) := by
      apply Real.rpow_le_rpow_of_exponent_ge hε₀ hε₁.le
      have hθmin_le_i : thetaMin θ ≤ θ i := thetaMin_le θ i
      rw [div_le_div_iff₀ (hA1.hθ_pos i) hθmin_pos]
      nlinarith
    have hε_rpow_i_le : ε ^ ((1 - θ i) / θ i) ≤
        ‖constrainedSteepestDir Ω g (S.x k)‖ ^ ((1 - θ i) / θ i) := by
      have hexp_i_nn : 0 ≤ (1 - θ i) / θ i :=
        div_nonneg (sub_nonneg.mpr (hA1.hθ_le i)) (hA1.hθ_pos i).le
      exact Real.rpow_le_rpow hε₀.le hs_gt.le hexp_i_nn
    have hκ_le_i : kappa1 θ H c₁ c₂ β ρ ≤
        β * (((1 + θ i) * c₁ * (1 - ρ)) / (c₂ ^ (1 + θ i) * H i)) ^ (1 / θ i) :=
      (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
    have hterm_nn : 0 ≤ β * (((1 + θ i) * c₁ * (1 - ρ)) / (c₂ ^ (1 + θ i) * H i)) ^ (1 / θ i) :=
      mul_nonneg S.hβ_pos.le (Real.rpow_nonneg hbase_nn _)
    have hlt_β : kappa1 θ H c₁ c₂ β ρ * ε ^ ((1 - thetaMin θ) / thetaMin θ) < β ^ ℓhat :=
      calc kappa1 θ H c₁ c₂ β ρ * ε ^ ((1 - thetaMin θ) / thetaMin θ)
          ≤ (β * (((1 + θ i) * c₁ * (1 - ρ)) / (c₂ ^ (1 + θ i) * H i)) ^ (1 / θ i)) *
              ε ^ ((1 - θ i) / θ i) :=
            mul_le_mul hκ_le_i hε_rpow_le (Real.rpow_nonneg hε₀.le _) hterm_nn
        _ ≤ (β * (((1 + θ i) * c₁ * (1 - ρ)) / (c₂ ^ (1 + θ i) * H i)) ^ (1 / θ i)) *
              ‖constrainedSteepestDir Ω g (S.x k)‖ ^ ((1 - θ i) / θ i) :=
            mul_le_mul_of_nonneg_left hε_rpow_i_le hterm_nn
        _ = β * ((((1 + θ i) * c₁ * (1 - ρ)) / (c₂ ^ (1 + θ i) * H i)) ^ (1 / θ i) *
              ‖constrainedSteepestDir Ω g (S.x k)‖ ^ ((1 - θ i) / θ i)) := by ring
        _ < β ^ ℓhat := hmul_β
    exact hlt_β.le

/-- Logarithmic upper bound on accepted backtracking counts: each iteration `k < T` with
`‖s(x_k)‖ > ε` (`ε ∈ (0, 1)`) satisfies
`ℓ_step k ≤ Real.log ((kappa1 θ H c₁ c₂ β ρ)⁻¹ * ε ^ (-((1 - thetaMin θ) / thetaMin θ)))`
divided by `|Real.log β|`. -/
theorem UniversalNonmonotoneState.backtracking_count_le_log
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c₁ c₂ β ρ : ℝ} (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ)
    {θ H : Fin m → ℝ} (hA1 : AssumptionA1 Ω f g θ H)
    {T : ℕ} {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hgrad : ∀ k < T, ε < ‖constrainedSteepestDir Ω g (S.x k)‖) :
    ∀ k < T, (S.ℓ_step k : ℝ) ≤
      Real.log ((kappa1 θ H c₁ c₂ β ρ)⁻¹ * ε ^ (-((1 - thetaMin θ) / thetaMin θ))) /
        |Real.log β| := by
  intro k hk
  have hlb := S.stepsize_lower_bound hA1 hε₀ hε₁ hgrad k hk
  have hκ_pos : 0 < kappa1 θ H c₁ c₂ β ρ :=
    kappa1_pos hA1.hθ_pos hA1.hH_pos S.hdir.hc₁ S.hdir.hc₂ S.hβ_pos S.hρ_lt
  have hα_pos : 0 < S.alpha k := S.alpha_pos k
  have hrhs_pos : 0 < kappa1 θ H c₁ c₂ β ρ * ε ^ ((1 - thetaMin θ) / thetaMin θ) :=
    mul_pos hκ_pos (Real.rpow_pos_of_pos hε₀ _)
  have hlog_β_neg : Real.log β < 0 := Real.log_neg S.hβ_pos S.hβ_lt
  have hlog_le : Real.log (kappa1 θ H c₁ c₂ β ρ * ε ^ ((1 - thetaMin θ) / thetaMin θ)) ≤
      Real.log (S.alpha k) :=
    Real.log_le_log hrhs_pos hlb
  have hlog_eq : Real.log (S.alpha k) = (S.ℓ_step k : ℝ) * Real.log β := by
    simp [UniversalNonmonotoneState.alpha, Real.log_pow]
  have hneg_log : -Real.log (S.alpha k) ≤
      -Real.log (kappa1 θ H c₁ c₂ β ρ * ε ^ ((1 - thetaMin θ) / thetaMin θ)) := by
    linarith
  have hinv_eq : -Real.log (kappa1 θ H c₁ c₂ β ρ * ε ^ ((1 - thetaMin θ) / thetaMin θ)) =
      Real.log ((kappa1 θ H c₁ c₂ β ρ)⁻¹ * ε ^ (-((1 - thetaMin θ) / thetaMin θ))) := by
    rw [← Real.log_inv, mul_inv, Real.rpow_neg hε₀.le]
  have habs_eq : |Real.log β| = -Real.log β := abs_of_neg hlog_β_neg
  rw [habs_eq, le_div_iff₀ (neg_pos.mpr hlog_β_neg)]
  have hprod : (S.ℓ_step k : ℝ) * (-Real.log β) = -Real.log (S.alpha k) := by
    rw [hlog_eq]; ring
  linarith

/-- Per-step objective decrease inequality for `UniversalNonmonotoneState`:
for every `k < T` and every `i : Fin m`,
`ν_k i + f i (x k) - f i (x (k + 1)) ≥ κ₂ * ε ^ (1 + 1 / θ_min)`. -/
private lemma step_decrease_bound
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c₁ c₂ β ρ : ℝ} (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ)
    {θ H : Fin m → ℝ} (hA1 : AssumptionA1 Ω f g θ H)
    {T : ℕ} {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hgrad : ∀ k < T, ε < ‖constrainedSteepestDir Ω g (S.x k)‖)
    (k : ℕ) (hk : k < T) (i : Fin m) :
    kappa2 θ H c₁ c₂ β ρ * ε ^ (1 + 1 / thetaMin θ) ≤
      S.nu k i + f i (S.x k) - f i (S.x (k + 1)) := by
  have h_arm := S.h_armijo k i
  rw [← S.hx_succ k] at h_arm
  have hα_pos : 0 < S.alpha k := S.alpha_pos k
  have hdesc_i : c₁ * ‖constrainedSteepestDir Ω g (S.x k)‖ ^ 2 ≤ -⟪g i (S.x k), d (S.x k)⟫_ℝ := by
    have hsup := Finset.le_sup' (fun j ↦ ⟪g j (S.x k), d (S.x k)⟫_ℝ) (Finset.mem_univ i)
    linarith [S.hdir.desc (S.x k) (S.iter_mem_Ω k)]
  have hs_sq : ε ^ 2 ≤ ‖constrainedSteepestDir Ω g (S.x k)‖ ^ 2 := by
    have hgt := (hgrad k hk).le
    nlinarith [hε₀]
  have hdesc_ε : c₁ * ε ^ 2 ≤ -⟪g i (S.x k), d (S.x k)⟫_ℝ :=
    (mul_le_mul_of_nonneg_left hs_sq S.hdir.hc₁.le).trans hdesc_i
  have hstep1 : ρ * S.alpha k * (c₁ * ε ^ 2) ≤ S.nu k i + f i (S.x k) - f i (S.x (k + 1)) := by
    have hmul := mul_le_mul_of_nonneg_left hdesc_ε (mul_pos S.hρ_pos hα_pos).le
    have harm_re : ρ * S.alpha k * (-⟪g i (S.x k), d (S.x k)⟫_ℝ) ≤
        S.nu k i + f i (S.x k) - f i (S.x (k + 1)) := by
      dsimp only [UniversalNonmonotoneState.alpha, UniversalNonmonotoneState.nu]
      linarith
    linarith
  have hlb := S.stepsize_lower_bound hA1 hε₀ hε₁ hgrad k hk
  have hc1ρ_pos : 0 < c₁ * ρ := mul_pos S.hdir.hc₁ S.hρ_pos
  have hθmin_pos : 0 < thetaMin θ := thetaMin_pos hA1.hθ_pos
  have hexp_eq : (1 - thetaMin θ) / thetaMin θ + 2 = 1 + 1 / thetaMin θ := by
    field_simp [hθmin_pos.ne']
    ring
  have hrpow_mul : ε ^ ((1 - thetaMin θ) / thetaMin θ) * ε ^ 2 = ε ^ (1 + 1 / thetaMin θ) := by
    rw [← Real.rpow_two ε, ← Real.rpow_add hε₀, hexp_eq]
  have hstep2 : kappa2 θ H c₁ c₂ β ρ * ε ^ (1 + 1 / thetaMin θ) ≤
      ρ * S.alpha k * (c₁ * ε ^ 2) := by
    calc kappa2 θ H c₁ c₂ β ρ * ε ^ (1 + 1 / thetaMin θ)
        = (c₁ * ρ) * (kappa1 θ H c₁ c₂ β ρ * ε ^ ((1 - thetaMin θ) / thetaMin θ)) * ε ^ 2 := by
          rw [kappa2_def, ← hrpow_mul]; ring
      _ ≤ (c₁ * ρ) * S.alpha k * ε ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlb hc1ρ_pos.le) (sq_nonneg _)
      _ = ρ * S.alpha k * (c₁ * ε ^ 2) := by ring
  exact hstep2.trans hstep1

/-- Finite-time iteration complexity bound:
suppose Assumptions A1 and A2 hold, together with a threshold function `C_thresh i δ : ℝ`
satisfying `(1 / T) * ∑ k ∈ Finset.range T, S.nu k i ≤ δ` for all `T ≥ C_thresh i δ`.
If the trajectory runs for `T` steps with `‖s(x_k)‖ > ε` for `k = 0, …, T - 1` (`ε ∈ (0, 1)`),
then `(T : ℝ)` is at most the minimum over `i : Fin m` of
`max (C_thresh i ((κ₂ / 2) * ε^(1 + 1 / θ_min)))` and
`(2 * (f_i(x_0) - f_i^*) / κ₂) * ε^(-(1 + 1 / θ_min))`. -/
theorem UniversalNonmonotoneState.steps_bound
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c₁ c₂ β ρ : ℝ} (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ)
    {θ H fStar : Fin m → ℝ} (hA1 : AssumptionA1 Ω f g θ H)
    (hA2 : AssumptionA2 Ω f fStar)
    (C_thresh : Fin m → ℝ → ℝ)
    (hC : ∀ i, ∀ δ > 0, ∀ T : ℕ, C_thresh i δ ≤ (T : ℝ) →
      (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, S.nu k i ≤ δ)
    {T : ℕ} {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hgrad : ∀ k < T, ε < ‖constrainedSteepestDir Ω g (S.x k)‖) :
    (T : ℝ) ≤ Finset.univ.inf' Finset.univ_nonempty fun i ↦
      max (C_thresh i ((kappa2 θ H c₁ c₂ β ρ / 2) * ε ^ (1 + 1 / thetaMin θ)))
        ((2 * (f i (S.x 0) - fStar i) / kappa2 θ H c₁ c₂ β ρ) *
          ε ^ (-(1 + 1 / thetaMin θ))) := by
  refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
  by_cases hT0 : T = 0
  · subst hT0
    have hκ₂_pos : 0 < kappa2 θ H c₁ c₂ β ρ :=
      kappa2_pos hA1.hθ_pos hA1.hH_pos S.hdir.hc₁ S.hdir.hc₂ S.hβ_pos S.hρ_pos S.hρ_lt
    have hf0 : 0 ≤ f i (S.x 0) - fStar i := sub_nonneg.mpr (hA2 i (S.x 0) S.hx₀)
    have hrhs_nn : 0 ≤ (2 * (f i (S.x 0) - fStar i) / kappa2 θ H c₁ c₂ β ρ) *
        ε ^ (-(1 + 1 / thetaMin θ)) := by
      exact mul_nonneg (div_nonneg (by linarith) hκ₂_pos.le) (Real.rpow_nonneg hε₀.le _)
    simpa only [Nat.cast_zero] using hrhs_nn.trans (le_max_right _ _)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT0)
  have hκ₂_pos : 0 < kappa2 θ H c₁ c₂ β ρ :=
    kappa2_pos hA1.hθ_pos hA1.hH_pos S.hdir.hc₁ S.hdir.hc₂ S.hβ_pos S.hρ_pos S.hρ_lt
  have hsum : (T : ℝ) * (kappa2 θ H c₁ c₂ β ρ * ε ^ (1 + 1 / thetaMin θ)) ≤
      (∑ k ∈ Finset.range T, S.nu k i) + (f i (S.x 0) - f i (S.x T)) := by
    have hterm : ∀ k ∈ Finset.range T,
        kappa2 θ H c₁ c₂ β ρ * ε ^ (1 + 1 / thetaMin θ) ≤
          S.nu k i + (f i (S.x k) - f i (S.x (k + 1))) := fun k hk ↦ by
      have hk' := Finset.mem_range.mp hk
      linarith [step_decrease_bound S hA1 hε₀ hε₁ hgrad k hk' i]
    calc (T : ℝ) * (kappa2 θ H c₁ c₂ β ρ * ε ^ (1 + 1 / thetaMin θ))
        = ∑ _k ∈ Finset.range T, kappa2 θ H c₁ c₂ β ρ * ε ^ (1 + 1 / thetaMin θ) := by
          simp
      _ ≤ ∑ k ∈ Finset.range T, (S.nu k i + (f i (S.x k) - f i (S.x (k + 1)))) :=
          Finset.sum_le_sum hterm
      _ = (∑ k ∈ Finset.range T, S.nu k i) +
            ∑ k ∈ Finset.range T, (f i (S.x k) - f i (S.x (k + 1))) :=
          Finset.sum_add_distrib
      _ = (∑ k ∈ Finset.range T, S.nu k i) + (f i (S.x 0) - f i (S.x T)) := by
          rw [Finset.sum_range_sub' (fun k ↦ f i (S.x k)) T]
  have hfT : fStar i ≤ f i (S.x T) := hA2 i (S.x T) (S.iter_mem_Ω T)
  have hsum_A2 : (T : ℝ) * (kappa2 θ H c₁ c₂ β ρ * ε ^ (1 + 1 / thetaMin θ)) ≤
      (∑ k ∈ Finset.range T, S.nu k i) + (f i (S.x 0) - fStar i) := by
    linarith
  have hdiv : ε ^ (1 + 1 / thetaMin θ) ≤
      (1 / (kappa2 θ H c₁ c₂ β ρ * T)) * (∑ k ∈ Finset.range T, S.nu k i) +
        (f i (S.x 0) - fStar i) / (kappa2 θ H c₁ c₂ β ρ * T) := by
    have hden_pos : 0 < kappa2 θ H c₁ c₂ β ρ * T := mul_pos hκ₂_pos hT_pos
    have h1 : (1 / (kappa2 θ H c₁ c₂ β ρ * T)) * (∑ k ∈ Finset.range T, S.nu k i) +
        (f i (S.x 0) - fStar i) / (kappa2 θ H c₁ c₂ β ρ * T) =
        ((∑ k ∈ Finset.range T, S.nu k i) + (f i (S.x 0) - fStar i)) /
          (kappa2 θ H c₁ c₂ β ρ * T) := by
      field_simp [hden_pos.ne']
    rw [h1, le_div_iff₀ hden_pos]
    linarith
  by_cases hC_le : C_thresh i ((kappa2 θ H c₁ c₂ β ρ / 2) * ε ^ (1 + 1 / thetaMin θ)) ≤ (T : ℝ)
  · refine le_trans ?_ (le_max_right _ _)
    have hδ_pos : 0 < (kappa2 θ H c₁ c₂ β ρ / 2) * ε ^ (1 + 1 / thetaMin θ) :=
      mul_pos (half_pos hκ₂_pos) (Real.rpow_pos_of_pos hε₀ _)
    have havg := hC i _ hδ_pos T hC_le
    have hnu_term : (1 / (kappa2 θ H c₁ c₂ β ρ * T)) * (∑ k ∈ Finset.range T, S.nu k i) ≤
        (1 / 2 : ℝ) * ε ^ (1 + 1 / thetaMin θ) := by
      have heq : (1 / (kappa2 θ H c₁ c₂ β ρ * T)) * (∑ k ∈ Finset.range T, S.nu k i) =
          (kappa2 θ H c₁ c₂ β ρ)⁻¹ * ((1 / (T : ℝ)) * ∑ k ∈ Finset.range T, S.nu k i) := by
        field_simp [hκ₂_pos.ne', hT_pos.ne']
      rw [heq]
      have hmul := mul_le_mul_of_nonneg_left havg (inv_nonneg.mpr hκ₂_pos.le)
      have hrhs : (kappa2 θ H c₁ c₂ β ρ)⁻¹ *
          ((kappa2 θ H c₁ c₂ β ρ / 2) * ε ^ (1 + 1 / thetaMin θ)) =
          (1 / 2 : ℝ) * ε ^ (1 + 1 / thetaMin θ) := by
        field_simp [hκ₂_pos.ne']
      linarith
    have hhalf : (1 / 2 : ℝ) * ε ^ (1 + 1 / thetaMin θ) ≤
        (f i (S.x 0) - fStar i) / (kappa2 θ H c₁ c₂ β ρ * T) := by linarith
    have hmul_T : (1 / 2 : ℝ) * (kappa2 θ H c₁ c₂ β ρ * T) * ε ^ (1 + 1 / thetaMin θ) ≤
        f i (S.x 0) - fStar i := by
      have := (le_div_iff₀ (mul_pos hκ₂_pos hT_pos)).mp hhalf
      linarith
    have hT_le : T * ((kappa2 θ H c₁ c₂ β ρ / 2) * ε ^ (1 + 1 / thetaMin θ)) ≤
        f i (S.x 0) - fStar i := by
      linarith
    have hden : 0 < (kappa2 θ H c₁ c₂ β ρ / 2) * ε ^ (1 + 1 / thetaMin θ) :=
      mul_pos (half_pos hκ₂_pos) (Real.rpow_pos_of_pos hε₀ _)
    have hT_div := (le_div_iff₀ hden).mpr hT_le
    have hrhs_eq : (f i (S.x 0) - fStar i) /
        ((kappa2 θ H c₁ c₂ β ρ / 2) * ε ^ (1 + 1 / thetaMin θ)) =
        (2 * (f i (S.x 0) - fStar i) / kappa2 θ H c₁ c₂ β ρ) *
          ε ^ (-(1 + 1 / thetaMin θ)) := by
      rw [Real.rpow_neg hε₀.le]
      field_simp [hκ₂_pos.ne', (Real.rpow_pos_of_pos hε₀ (1 + 1 / thetaMin θ)).ne']
    linarith
  · exact le_trans (le_of_not_ge hC_le) (le_max_left _ _)

/-- Finite-time iteration complexity bound derived from Assumptions A1–A3:
there exists a strictly positive threshold function `C_thresh i δ > 0` (`i : Fin m`, `δ > 0`)
such that `(1 / T) * ∑ k ∈ Finset.range T, S.nu k i ≤ δ` for all `T ≥ C_thresh i δ`, and for
every `ε ∈ (0, 1)` and `T : ℕ` with `‖s(x_k)‖ > ε` for all `k < T`, `(T : ℝ)` is bounded above
by the minimum over `i : Fin m` of
`max (C_thresh i ((κ₂ / 2) * ε^(1 + 1 / θ_min)))`
and `(2 * (f_i(x_0) - f_i^*) / κ₂) * ε^(-(1 + 1 / θ_min))`. -/
theorem UniversalNonmonotoneState.exists_threshold_and_steps_bound
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c₁ c₂ β ρ : ℝ} (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ)
    {θ H fStar : Fin m → ℝ} (hA1 : AssumptionA1 Ω f g θ H)
    (hA2 : AssumptionA2 Ω f fStar) (hA3 : AssumptionA3 S.nu) :
    ∃ C_thresh : Fin m → ℝ → ℝ,
      (∀ i, ∀ δ > 0, 0 < C_thresh i δ) ∧
      (∀ i, ∀ δ > 0, ∀ T : ℕ, C_thresh i δ ≤ (T : ℝ) →
        (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, S.nu k i ≤ δ) ∧
      ∀ {T : ℕ} {ε : ℝ}, 0 < ε → ε < 1 →
        (∀ k < T, ε < ‖constrainedSteepestDir Ω g (S.x k)‖) →
        (T : ℝ) ≤ Finset.univ.inf' Finset.univ_nonempty fun i ↦
          max (C_thresh i ((kappa2 θ H c₁ c₂ β ρ / 2) * ε ^ (1 + 1 / thetaMin θ)))
            ((2 * (f i (S.x 0) - fStar i) / kappa2 θ H c₁ c₂ β ρ) *
              ε ^ (-(1 + 1 / thetaMin θ))) := by
  classical
  let C_thresh : Fin m → ℝ → ℝ := fun i η ↦
    if hη : 0 < η then ((hA3.exists_threshold i hη).choose : ℝ) else 1
  have hpos : ∀ i, ∀ δ > 0, 0 < C_thresh i δ := fun i δ hδ ↦ by
    dsimp only [C_thresh]
    split_ifs with hpos
    · exact Nat.cast_pos.mpr (hA3.exists_threshold i hpos).choose_spec.1
    · exact False.elim (hpos hδ)
  have hC : ∀ i, ∀ δ > 0, ∀ T : ℕ, C_thresh i δ ≤ (T : ℝ) →
      (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, S.nu k i ≤ δ := fun i δ hδ T hT ↦ by
    have hT' : (hA3.exists_threshold i hδ).choose ≤ T := by
      dsimp only [C_thresh] at hT
      split_ifs at hT with hpos
      · exact Nat.cast_le.mp hT
      · exact False.elim (hpos hδ)
    exact (hA3.exists_threshold i hδ).choose_spec.2 T hT'
  exact ⟨C_thresh, hpos, hC, fun hε₀ hε₁ hgrad ↦ S.steps_bound hA1 hA2 C_thresh hC hε₀ hε₁ hgrad⟩

/-- Existence of an `ε`-approximate Pareto critical iterate:
under Assumptions A1, A2, and A3, for any `ε ∈ (0, 1)` there exists an iteration `T : ℕ`
with `‖constrainedSteepestDir Ω g (S.x T)‖ ≤ ε`. -/
theorem UniversalNonmonotoneState.exists_eps_critical
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c₁ c₂ β ρ : ℝ} (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ)
    {θ H fStar : Fin m → ℝ} (hA1 : AssumptionA1 Ω f g θ H)
    (hA2 : AssumptionA2 Ω f fStar) (hA3 : AssumptionA3 S.nu)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ T : ℕ, ‖constrainedSteepestDir Ω g (S.x T)‖ ≤ ε := by
  obtain ⟨C_thresh, _, _, hbound⟩ := S.exists_threshold_and_steps_bound hA1 hA2 hA3
  let T_bound : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦
    max (C_thresh i ((kappa2 θ H c₁ c₂ β ρ / 2) * ε ^ (1 + 1 / thetaMin θ)))
      ((2 * (f i (S.x 0) - fStar i) / kappa2 θ H c₁ c₂ β ρ) *
        ε ^ (-(1 + 1 / thetaMin θ)))
  obtain ⟨T_nat, hT_nat⟩ := exists_nat_gt T_bound
  by_contra hall
  push Not at hall
  have hle := hbound (T := T_nat) hε₀ hε₁ (fun k _ ↦ hall k)
  linarith

/-- Bounded-index `ε`-approximate Pareto criticality guarantee:
if `T_nat : ℕ` strictly exceeds the finite-time complexity bound for a valid threshold
function `C_thresh`, then `∃ k < T_nat, ‖constrainedSteepestDir Ω g (S.x k)‖ ≤ ε`. -/
theorem UniversalNonmonotoneState.exists_eps_critical_lt
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c₁ c₂ β ρ : ℝ} (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ)
    {θ H fStar : Fin m → ℝ} (hA1 : AssumptionA1 Ω f g θ H)
    (hA2 : AssumptionA2 Ω f fStar) (C_thresh : Fin m → ℝ → ℝ)
    (hC : ∀ i, ∀ δ > 0, ∀ T : ℕ, C_thresh i δ ≤ (T : ℝ) →
      (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, S.nu k i ≤ δ)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) {T_nat : ℕ}
    (hT : (Finset.univ.inf' Finset.univ_nonempty fun i ↦
      max (C_thresh i ((kappa2 θ H c₁ c₂ β ρ / 2) * ε ^ (1 + 1 / thetaMin θ)))
        ((2 * (f i (S.x 0) - fStar i) / kappa2 θ H c₁ c₂ β ρ) *
          ε ^ (-(1 + 1 / thetaMin θ)))) < (T_nat : ℝ)) :
    ∃ k < T_nat, ‖constrainedSteepestDir Ω g (S.x k)‖ ≤ ε := by
  by_contra hall
  push Not at hall
  have hle := S.steps_bound hA1 hA2 C_thresh hC hε₀ hε₁ hall (T := T_nat)
  linarith

/-- Prefix minimum convergence `lim_{T → ∞} min_{k < T} ‖s(x_k)‖ = 0`:
under Assumptions A1–A3, the running minimum of `‖constrainedSteepestDir Ω g (S.x k)‖` over
`k < T` converges to `0` as `T → +∞`. -/
theorem UniversalNonmonotoneState.tendsto_inf'_norm_steepestDir_zero
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c₁ c₂ β ρ : ℝ} (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ)
    {θ H fStar : Fin m → ℝ} (hA1 : AssumptionA1 Ω f g θ H)
    (hA2 : AssumptionA2 Ω f fStar) (hA3 : AssumptionA3 S.nu) :
    Tendsto (fun T : ℕ ↦ if hT : 0 < T then
      (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
        fun k ↦ ‖constrainedSteepestDir Ω g (S.x k)‖ else 0) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε' := min (ε / 2) (1 / 2 : ℝ)
  have hε'₀ : 0 < ε' := lt_min (half_pos hε) (by norm_num)
  have hε'₁ : ε' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨k₀, hk₀⟩ := S.exists_eps_critical hA1 hA2 hA3 hε'₀ hε'₁
  refine ⟨k₀ + 1, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le (Nat.succ_pos k₀) hT
  have hite : (if hT : 0 < T then (Finset.range T).inf'
      (Finset.nonempty_range_iff.mpr hT.ne')
        fun k ↦ ‖constrainedSteepestDir Ω g (S.x k)‖ else 0) =
      (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT_pos.ne')
        fun k ↦ ‖constrainedSteepestDir Ω g (S.x k)‖ := by
    split_ifs; rfl
  rw [hite, Real.dist_eq, sub_zero]
  have hmem : k₀ ∈ Finset.range T := Finset.mem_range.mpr hT
  have hinf_nn : 0 ≤ (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT_pos.ne')
      fun k ↦ ‖constrainedSteepestDir Ω g (S.x k)‖ :=
    Finset.le_inf' (Finset.nonempty_range_iff.mpr hT_pos.ne') _ fun k _ ↦ norm_nonneg _
  have hinf_le : (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT_pos.ne')
      (fun k ↦ ‖constrainedSteepestDir Ω g (S.x k)‖) ≤ ε' :=
    (Finset.inf'_le (fun k ↦ ‖constrainedSteepestDir Ω g (S.x k)‖) hmem).trans hk₀
  rw [abs_of_nonneg hinf_nn]
  exact hinf_le.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))

/-- Time-shifted trajectory starting at iteration `N : ℕ`. -/
def UniversalNonmonotoneState.shift
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c₁ c₂ β ρ : ℝ} (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ) (N : ℕ) :
    UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ where
  hΩ_ne := S.hΩ_ne
  hΩ_closed := S.hΩ_closed
  hΩ_conv := S.hΩ_conv
  hdir := S.hdir
  hβ_pos := S.hβ_pos
  hβ_lt := S.hβ_lt
  hρ_pos := S.hρ_pos
  hρ_lt := S.hρ_lt
  x k := S.x (N + k)
  hx₀ := S.iter_mem_Ω N
  m_k k := S.m_k (N + k)
  hm_k k := S.hm_k (N + k)
  ν_cand k ℓ := S.ν_cand (N + k) ℓ
  hν_cand_nonneg k ℓ i := S.hν_cand_nonneg (N + k) ℓ i
  ℓ_step k := S.ℓ_step (N + k)
  hcard k := S.hcard (N + k)
  h_armijo k i := S.h_armijo (N + k) i
  h_minimal_ℓ k ℓ hℓ := S.h_minimal_ℓ (N + k) ℓ hℓ
  hx_succ k := by simpa only [Nat.add_assoc] using S.hx_succ (N + k)

/-- Assumption A3 is preserved under finite index shifts `k ↦ N + k`. -/
theorem UniversalNonmonotoneState.assumptionA3_shift
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c₁ c₂ β ρ : ℝ} (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ)
    (hA3 : AssumptionA3 S.nu) (N : ℕ) :
    AssumptionA3 (S.shift N).nu := by
  intro i
  refine ⟨fun k ↦ (S.shift N).nu_nonneg k i, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htend := (hA3 i).2
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨M₀, hM₀⟩ := htend (ε / 2) (half_pos hε)
  let C₀ : ℝ := ∑ k ∈ Finset.range N, S.nu k i
  have hC₀_nn : 0 ≤ C₀ := Finset.sum_nonneg fun k _ ↦ (hA3 i).1 k
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt ((2 * (C₀ + (N : ℝ) * (ε / 2) + 1)) / ε)
  refine ⟨max M₀ M₁, fun T hT ↦ ?_⟩
  have hM₁_pos : 0 < M₁ := by
    have hpos : 0 < (2 * (C₀ + (N : ℝ) * (ε / 2) + 1)) / ε := by positivity
    exact Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, Nat.cast_zero] at hM₁; linarith
  have hT_pos : (0 : ℝ) < T :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hM₁_pos ((le_max_right M₀ M₁).trans hT))
  have hNT_pos : (0 : ℝ) < ((N + T : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.cast_pos.mp hT_pos) (Nat.le_add_left T N))
  have h1 := hM₀ (N + T) ((le_max_left M₀ M₁).trans (hT.trans (Nat.le_add_left T N)))
  rw [Real.dist_eq, sub_zero] at h1
  have hsum_split : ∑ k ∈ Finset.range (N + T), S.nu k i =
      C₀ + ∑ k ∈ Finset.range T, (S.shift N).nu k i := by
    rw [Finset.sum_range_add]
    rfl
  have hle_big : ∑ k ∈ Finset.range (N + T), S.nu k i ≤ ((N : ℝ) + T) * (ε / 2) := by
    have hle1 : (1 / ((N + T : ℕ) : ℝ)) * ∑ k ∈ Finset.range (N + T), S.nu k i ≤ ε / 2 :=
      (le_abs_self _).trans h1.le
    have hmul := mul_le_mul_of_nonneg_left hle1 hNT_pos.le
    rw [← mul_assoc, mul_one_div_cancel hNT_pos.ne', one_mul] at hmul
    simpa only [Nat.cast_add] using hmul
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range T, (S.shift N).nu k i :=
    Finset.sum_nonneg fun k _ ↦ (S.shift N).nu_nonneg k i
  have hT_big : ((2 * (C₀ + (N : ℝ) * (ε / 2) + 1)) / ε) < (T : ℝ) :=
    hM₁.trans_le (Nat.cast_le.mpr ((le_max_right M₀ M₁).trans hT))
  have hT_mul : 2 * (C₀ + (N : ℝ) * (ε / 2) + 1) < (T : ℝ) * ε :=
    (div_lt_iff₀ hε).mp hT_big
  have hrem_lt : ((N : ℝ) * (ε / 2) - C₀) / (T : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hT_pos]
    linarith
  have havg_lt : (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, (S.shift N).nu k i < ε := by
    have hle_sub : ∑ k ∈ Finset.range T, (S.shift N).nu k i ≤
        ((N : ℝ) + T) * (ε / 2) - C₀ := by linarith
    have hdiv_le : (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, (S.shift N).nu k i ≤
        (((N : ℝ) + T) * (ε / 2) - C₀) / (T : ℝ) := by
      rw [one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hle_sub hT_pos.le
    have heq_rhs : (((N : ℝ) + T) * (ε / 2) - C₀) / (T : ℝ) =
        ((N : ℝ) * (ε / 2) - C₀) / (T : ℝ) + ε / 2 := by
      field_simp [hT_pos.ne']
      ring
    linarith
  have havg_nn : 0 ≤ (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, (S.shift N).nu k i :=
    mul_nonneg (one_div_nonneg.mpr hT_pos.le) hsum_nn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg havg_nn]
  exact havg_lt

/-- Global convergence of the universal nonmonotone line search trajectory:
under Assumptions A1–A3, either there exists `kBar : ℕ` such that
`constrainedSteepestDir Ω g (S.x kBar) = 0` (i.e., `S.x kBar` is Pareto critical), or the norm
sequence `k ↦ ‖constrainedSteepestDir Ω g (S.x k)‖` is cobounded from below and satisfies
`liminf_{k → ∞} ‖constrainedSteepestDir Ω g (S.x k)‖ = 0`. -/
theorem UniversalNonmonotoneState.liminf_or_critical
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c₁ c₂ β ρ : ℝ} (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ)
    {θ H fStar : Fin m → ℝ} (hA1 : AssumptionA1 Ω f g θ H)
    (hA2 : AssumptionA2 Ω f fStar) (hA3 : AssumptionA3 S.nu) :
    (∃ kBar : ℕ, constrainedSteepestDir Ω g (S.x kBar) = 0) ∨
      (Filter.IsCoboundedUnder (· ≥ ·) atTop
          (fun k : ℕ ↦ ‖constrainedSteepestDir Ω g (S.x k)‖) ∧
        Filter.liminf (fun k : ℕ ↦ ‖constrainedSteepestDir Ω g (S.x k)‖) atTop = 0) := by
  by_cases hcrit : ∃ kBar : ℕ, constrainedSteepestDir Ω g (S.x kBar) = 0
  · exact Or.inl hcrit
  · right
    have hinf_le : ∀ ε > 0, ∀ N : ℕ, ∃ k ≥ N, ‖constrainedSteepestDir Ω g (S.x k)‖ ≤ ε := by
      intro ε hε N
      let ε' := min ε (1 / 2 : ℝ)
      have hε'₀ : 0 < ε' := lt_min hε (by norm_num)
      have hε'₁ : ε' < 1 := (min_le_right _ _).trans_lt (by norm_num)
      obtain ⟨k, hk⟩ := (S.shift N).exists_eps_critical hA1 hA2 (S.assumptionA3_shift hA3 N)
        hε'₀ hε'₁
      exact ⟨N + k, Nat.le_add_right N k, hk.trans (min_le_left _ _)⟩
    have hbdd_below : Filter.IsBoundedUnder (· ≥ ·) atTop
        (fun k : ℕ ↦ ‖constrainedSteepestDir Ω g (S.x k)‖) :=
      ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun k : ℕ ↦
        norm_nonneg (constrainedSteepestDir Ω g (S.x k)))⟩
    have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) atTop
        (fun k : ℕ ↦ ‖constrainedSteepestDir Ω g (S.x k)‖) := by
      refine ⟨1, ?_⟩
      rintro y hy
      rw [Filter.eventually_map, Filter.eventually_atTop] at hy
      obtain ⟨N, hN⟩ := hy
      obtain ⟨k, hkN, hk_le⟩ := hinf_le 1 one_pos N
      have hk_ge := hN k hkN
      linarith
    refine ⟨hcobdd, le_antisymm ?_ ?_⟩
    · refine Filter.liminf_le_of_le hbdd_below fun y hy ↦ ?_
      by_contra hlt
      push Not at hlt
      rw [Filter.eventually_atTop] at hy
      obtain ⟨N, hN⟩ := hy
      obtain ⟨k, hkN, hk_le⟩ := hinf_le (y / 2) (half_pos hlt) N
      have hk_ge := hN k hkN
      linarith
    · exact Filter.le_liminf_of_le hcobdd (Eventually.of_forall fun k : ℕ ↦
        norm_nonneg (constrainedSteepestDir Ω g (S.x k)))

/-- Tail criticality corollary derived from `UniversalNonmonotoneState.liminf_or_critical`:
for every `ε > 0` and every `N : ℕ`, there exists `k ≥ N` with
`‖constrainedSteepestDir Ω g (S.x k)‖ ≤ ε`. -/
theorem UniversalNonmonotoneState.exists_ge_norm_steepestDir_le
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c₁ c₂ β ρ : ℝ} (S : UniversalNonmonotoneState Ω f g d c₁ c₂ β ρ)
    {θ H fStar : Fin m → ℝ} (hA1 : AssumptionA1 Ω f g θ H)
    (hA2 : AssumptionA2 Ω f fStar) (hA3 : AssumptionA3 S.nu)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ k ≥ N, ‖constrainedSteepestDir Ω g (S.x k)‖ ≤ ε := by
  rcases S.liminf_or_critical hA1 hA2 hA3 with ⟨kBar, hkBar⟩ | ⟨hcobdd, hlim⟩
  · have hfix : ∀ j : ℕ, S.x (kBar + j) = S.x kBar := fun j ↦ by
      induction j with
      | zero => rfl
      | succ j ih =>
        have hdk : d (S.x (kBar + j)) = 0 := by
          have hle := S.hdir.norm_le (S.x (kBar + j)) (S.iter_mem_Ω (kBar + j))
          have h0 : constrainedSteepestDir Ω g (S.x (kBar + j)) = 0 := by rw [ih, hkBar]
          rw [h0, norm_zero, mul_zero] at hle
          exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
        rw [Nat.add_succ, S.hx_succ, hdk, smul_zero, add_zero, ih]
    refine ⟨max N kBar, le_max_left _ _, ?_⟩
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (le_max_right N kBar)
    rw [hj, hfix j, hkBar, norm_zero]
    exact hε.le
  · by_contra hno
    push Not at hno
    have hev : ∀ᶠ k : ℕ in atTop, ε ≤ ‖constrainedSteepestDir Ω g (S.x k)‖ :=
      Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ (hno k hk).le⟩
    have hle := Filter.le_liminf_of_le hcobdd hev
    linarith

end ComplexityAndConvergence

/-! ### Non-degenerate `n = 2, m = 2` Algorithm 1 trajectory witness -/

section Witnesses

private lemma inner_eucl2_alg (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, mul_comm]

private lemma norm_sq_eucl2_alg (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eucl2_alg]; ring

/-- Non-degenerate `n = 2, m = 2` trajectory witness on the closed convex box
`Ω = {x | 0 ≤ x 0 ∧ 0 ≤ x 1}` with coupled quadratic objectives `f₀(x) = (x₀ - 1)^2 + x₁^2`,
`f₁(x) = x₀^2 + (x₁ - 1)^2`, exact steepest descent `d = constrainedSteepestDir Ω g`,
`m_k ≡ 2`, nonmonotonicity `ν_cand ≡ 0`, and `β = ρ = 1 / 2` instantiating
`UniversalNonmonotoneState` and satisfying all standing assumptions A1–A3 (plus an explicit
decaying nonmonotonicity witness `ν(k, i) = (1 / 2)^k` satisfying A3). -/
theorem algorithm1_nonmonotone_trajectory_witness :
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
    AssumptionA3 (fun k (_ : Fin 2) ↦ (1 / 2 : ℝ) ^ k) ∧
    x₀ ∈ Ω ∧
    SearchDirectionConds Ω g (constrainedSteepestDir Ω g) 1 1 ∧
    ∃ S : UniversalNonmonotoneState Ω f g (constrainedSteepestDir Ω g) 1 1 (1 / 2) (1 / 2),
      S.x 0 = x₀ ∧ AssumptionA3 S.nu := by
  intro Ω f g x₀
  have hΩ_ne : Ω.Nonempty := ⟨x₀, by simp [Ω, x₀]⟩
  have hΩ_closed : IsClosed Ω := by
    have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)
    have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1)
    exact (isClosed_le continuous_const h0).inter (isClosed_le continuous_const h1)
  have hΩ_conv : Convex ℝ Ω := by
    intro x hx y hy a b ha hb _
    exact ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)⟩
  have hA1 : AssumptionA1 Ω f g (fun _ ↦ 1) (fun _ ↦ 2) := by
    refine ⟨fun _ ↦ one_pos, fun _ ↦ le_rfl, fun _ ↦ two_pos, ?_, ?_⟩
    · intro i x _
      rw [hasFDerivAt_iff_tendsto]
      have hsub : ∀ y : EuclideanSpace ℝ (Fin 2),
          f i y - f i x - ⟪g i x, y - x⟫_ℝ = ‖y - x‖ ^ 2 := fun y ↦ by
        rw [inner_eucl2_alg, norm_sq_eucl2_alg]
        fin_cases i
        · have hf0 : ∀ z : EuclideanSpace ℝ (Fin 2),
              f ((fun j ↦ j) ⟨0, by decide⟩) z = (z 0 - 1) ^ 2 + z 1 ^ 2 := fun _ ↦ rfl
          have hg00 : (g ((fun j ↦ j) ⟨0, by decide⟩) x) 0 = 2 * (x 0 - 1) := rfl
          have hg01 : (g ((fun j ↦ j) ⟨0, by decide⟩) x) 1 = 2 * x 1 := rfl
          rw [hf0 y, hf0 x, hg00, hg01]
          simp only [PiLp.sub_apply]; ring
        · have hf1 : ∀ z : EuclideanSpace ℝ (Fin 2),
              f ((fun j ↦ j) ⟨1, by decide⟩) z = z 0 ^ 2 + (z 1 - 1) ^ 2 := fun _ ↦ rfl
          have hg10 : (g ((fun j ↦ j) ⟨1, by decide⟩) x) 0 = 2 * x 0 := rfl
          have hg11 : (g ((fun j ↦ j) ⟨1, by decide⟩) x) 1 = 2 * (x 1 - 1) := rfl
          rw [hf1 y, hf1 x, hg10, hg11]
          simp only [PiLp.sub_apply]; ring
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
        have hlhs : ‖g i x - g i y‖ ^ 2 = (g i x - g i y) 0 ^ 2 + (g i x - g i y) 1 ^ 2 :=
          norm_sq_eucl2_alg (g i x - g i y)
        rw [hlhs]
        have hnorm_xy : (x - y) 0 ^ 2 + (x - y) 1 ^ 2 = ‖x - y‖ ^ 2 :=
          (norm_sq_eucl2_alg (x - y)).symm
        fin_cases i
        · have h0 : (g ((fun j ↦ j) ⟨0, by decide⟩) x -
              g ((fun j ↦ j) ⟨0, by decide⟩) y) 0 = 2 * (x - y) 0 := by
            change 2 * (x 0 - 1) - 2 * (y 0 - 1) = 2 * (x 0 - y 0); ring
          have h1 : (g ((fun j ↦ j) ⟨0, by decide⟩) x -
              g ((fun j ↦ j) ⟨0, by decide⟩) y) 1 = 2 * (x - y) 1 := by
            change 2 * x 1 - 2 * y 1 = 2 * (x 1 - y 1); ring
          rw [h0, h1]
          nlinarith [hnorm_xy]
        · have h0 : (g ((fun j ↦ j) ⟨1, by decide⟩) x -
              g ((fun j ↦ j) ⟨1, by decide⟩) y) 0 = 2 * (x - y) 0 := by
            change 2 * x 0 - 2 * y 0 = 2 * (x 0 - y 0); ring
          have h1 : (g ((fun j ↦ j) ⟨1, by decide⟩) x -
              g ((fun j ↦ j) ⟨1, by decide⟩) y) 1 = 2 * (x - y) 1 := by
            change 2 * (x 1 - 1) - 2 * (y 1 - 1) = 2 * (x 1 - y 1); ring
          rw [h0, h1]
          nlinarith [hnorm_xy]
      exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by norm_num) (norm_nonneg _)) hsq
  have hA2 : AssumptionA2 Ω f (fun _ ↦ 0) := fun i x _ ↦ by
    fin_cases i <;> simp only [f] <;> positivity
  have hA3 : AssumptionA3 (fun k (_ : Fin 2) ↦ (1 / 2 : ℝ) ^ k) := fun i ↦ by
    refine ⟨fun k ↦ by positivity, ?_⟩
    have hle_sum : ∀ T : ℕ, ∑ k ∈ Finset.range T, (1 / 2 : ℝ) ^ k ≤ 2 := fun T ↦ by
      have hg : (∑ k ∈ Finset.range T, (1 / 2 : ℝ) ^ k) * (1 - 1 / 2 : ℝ) =
          1 - (1 / 2 : ℝ) ^ T := by
        have := geom_sum_mul_neg (1 / 2 : ℝ) T
        linarith
      have hp : 0 ≤ (1 / 2 : ℝ) ^ T := by positivity
      linarith
    have h0 : Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * 2) atTop (𝓝 0) := by
      have ht := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
      have heq : (fun T : ℕ ↦ (1 / (T : ℝ)) * 2) = fun T : ℕ ↦ 2 / (T : ℝ) := by
        ext T; rw [one_div, inv_mul_eq_div]
      rw [heq]
      exact ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun T ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ by
        positivity))
      (Eventually.of_forall fun T ↦ mul_le_mul_of_nonneg_left (hle_sum T) (by positivity))
  have hdir := SearchDirectionConds.steepest hΩ_ne hΩ_closed hΩ_conv g
  let d := constrainedSteepestDir Ω g
  classical
  have hex_step : ∀ x ∈ Ω, ∃ ℓ : ℕ, ∀ i : Fin 2,
      f i (x + (1 / 2 : ℝ) ^ ℓ • d x) ≤
        f i x + (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ ℓ * ⟪g i x, d x⟫_ℝ := fun x hx ↦ by
    by_cases hs : constrainedSteepestDir Ω g x = 0
    · refine ⟨0, fun i ↦ ?_⟩
      have hd0 : d x = 0 := hs
      simp [hd0]
    · exact exists_armijo_step_index hA1 hdir (by norm_num) (by norm_num) (by norm_num) hx hs
  let stepFn : EuclideanSpace ℝ (Fin 2) → ℕ := fun x ↦
    if hx : x ∈ Ω then Nat.find (hex_step x hx) else 0
  let xSeq : ℕ → EuclideanSpace ℝ (Fin 2) := Nat.rec x₀ fun _ xk ↦
    xk + (1 / 2 : ℝ) ^ (stepFn xk) • d xk
  have hxSeq_mem : ∀ k : ℕ, xSeq k ∈ Ω := fun k ↦ by
    induction k with
    | zero => simp [xSeq, Ω, x₀]
    | succ k ih =>
      change xSeq k + (1 / 2 : ℝ) ^ (stepFn (xSeq k)) • d (xSeq k) ∈ Ω
      have h01 : 0 ≤ (1 / 2 : ℝ) ^ (stepFn (xSeq k)) ∧
          (1 / 2 : ℝ) ^ (stepFn (xSeq k)) ≤ 1 :=
        ⟨by positivity, pow_le_one₀ (by positivity) (by norm_num)⟩
      have hadd := hdir.mem (xSeq k) ih
      have hconv := hΩ_conv ih hadd (sub_nonneg.mpr h01.2) h01.1 (sub_add_cancel _ _)
      rwa [show (1 - (1 / 2 : ℝ) ^ stepFn (xSeq k)) • xSeq k +
          (1 / 2 : ℝ) ^ stepFn (xSeq k) • (xSeq k + d (xSeq k)) =
          xSeq k + (1 / 2 : ℝ) ^ stepFn (xSeq k) • d (xSeq k) by
        rw [smul_add, sub_smul, one_smul]; abel] at hconv
  let S : UniversalNonmonotoneState Ω f g d 1 1 (1 / 2) (1 / 2) :=
    { hΩ_ne := hΩ_ne
      hΩ_closed := hΩ_closed
      hΩ_conv := hΩ_conv
      hdir := hdir
      hβ_pos := by norm_num
      hβ_lt := by norm_num
      hρ_pos := by norm_num
      hρ_lt := by norm_num
      x := xSeq
      hx₀ := by simp [xSeq, Ω, x₀]
      m_k := fun _ ↦ 2
      hm_k := fun _ ↦ le_rfl
      ν_cand := fun _ _ _ ↦ 0
      hν_cand_nonneg := fun _ _ _ ↦ le_rfl
      ℓ_step := fun k ↦ stepFn (xSeq k)
      hcard := fun k ↦ by
        have hspec := Nat.find_spec (hex_step (xSeq k) (hxSeq_mem k))
        have hstep_eq : stepFn (xSeq k) = Nat.find (hex_step (xSeq k) (hxSeq_mem k)) := by
          dsimp only [stepFn]
          split_ifs with h
          · rfl
          · exact False.elim (h (hxSeq_mem k))
        rw [hstep_eq]
        have hfilt : (Finset.univ.filter fun i : Fin 2 ↦
            f i (xSeq k + (1 / 2 : ℝ) ^ (Nat.find (hex_step (xSeq k) (hxSeq_mem k))) •
              d (xSeq k)) ≤
              f i (xSeq k) + (1 / 2 : ℝ) *
                (1 / 2 : ℝ) ^ (Nat.find (hex_step (xSeq k) (hxSeq_mem k))) *
                ⟪g i (xSeq k), d (xSeq k)⟫_ℝ) = Finset.univ :=
          Finset.filter_eq_self.mpr fun i _ ↦ hspec i
        rw [hfilt, Finset.card_univ, Fintype.card_fin]
      h_armijo := fun k i ↦ by
        have hspec := Nat.find_spec (hex_step (xSeq k) (hxSeq_mem k))
        have hstep_eq : stepFn (xSeq k) = Nat.find (hex_step (xSeq k) (hxSeq_mem k)) := by
          dsimp only [stepFn]
          split_ifs with h
          · rfl
          · exact False.elim (h (hxSeq_mem k))
        rw [hstep_eq, add_zero]
        exact hspec i
      h_minimal_ℓ := fun k ℓ hℓ ⟨_, hall⟩ ↦ by
        have hstep_eq : stepFn (xSeq k) = Nat.find (hex_step (xSeq k) (hxSeq_mem k)) := by
          dsimp only [stepFn]
          split_ifs with h
          · rfl
          · exact False.elim (h (hxSeq_mem k))
        rw [hstep_eq] at hℓ
        have hall' : ∀ i : Fin 2, f i (xSeq k + (1 / 2 : ℝ) ^ ℓ • d (xSeq k)) ≤
            f i (xSeq k) + (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ ℓ * ⟪g i (xSeq k), d (xSeq k)⟫_ℝ :=
          fun i ↦ by simpa only [add_zero] using hall i
        exact Nat.find_min (hex_step (xSeq k) (hxSeq_mem k)) hℓ hall'
      hx_succ := fun _ ↦ rfl }
  have hS_nu : AssumptionA3 S.nu := fun i ↦ by
    refine ⟨fun _ ↦ le_rfl, ?_⟩
    have hzero : (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, S.nu k i) =
        fun _ ↦ 0 := by
      ext T
      simp [S, UniversalNonmonotoneState.nu]
    rw [hzero]
    exact tendsto_const_nhds
  exact ⟨hΩ_ne, hΩ_closed, hΩ_conv, hA1, hA2, hA3, by simp [Ω, x₀], hdir, S, rfl, hS_nu⟩

end Witnesses

end Papers.arxiv_2411_09466
