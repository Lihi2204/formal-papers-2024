module

/- Source paper attribution (adapted work):
   Adapted from: Bahman Abolhassani, Atilla Eryilmaz, Tom Hou,
   "SwiftCache: Model-Based Learning for Dynamic Content Caching in CDNs",
   arXiv:2402.17111 (v1), https://arxiv.org/abs/2402.17111.
   Copyright (c) 2024 Bahman Abolhassani, Atilla Eryilmaz, Tom Hou, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4
   formalization adapted from the preprint; no endorsement by the original
   authors is implied.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Optimal Eviction-Timer Caching Policy and KKT Analysis

This module formalizes the optimal eviction-timer caching optimization theory and its KKT and
unlimited-capacity characterizations for `arXiv:2402.17111v1` under standard Lean axioms.

For a catalog of `N` dynamic data items with sizes `b : Fin N → ℝ`, request probabilities
`p : Fin N → ℝ`, refresh rates `lam : Fin N → ℝ`, aggregate Poisson request arrival rate `β`,
fetching cost `cf`, and version-aging cost `ca`, an eviction-based policy assigns a constant
eviction timer `τ n ≥ 0` to each item `n` upon fetch. We formalize the long-term average cost,
size-weighted and unweighted cache occupancy functionals, strict convexity of per-item cost,
concavity of per-item occupancy, non-convexity of the occupancy-constrained feasible set, the
clamped square-root optimal eviction timer formula, exact global per-item Lagrangian minimality,
canonical dual-multiplier construction, global constrained optimality, the unlimited-capacity
closed-form benchmark cost, and concrete counterexamples documenting statement discrepancies.

## Main declarations

* `Papers.arxiv_2402_17111.evictionItemCost`, `Papers.arxiv_2402_17111.evictionAvgCost`:
  single-item and total long-term average fetching and aging cost under constant eviction timers
  `τ`, together with the factorized form `Papers.arxiv_2402_17111.evictionAvgCost_eq_mul_sum`.
* `Papers.arxiv_2402_17111.evictionItemOccupancy`, `Papers.arxiv_2402_17111.evictionAvgOccupancy`,
  `Papers.arxiv_2402_17111.unweightedEvictionOccupancy`: size-weighted and unweighted long-term
  average cache occupancy functionals.
* `Papers.arxiv_2402_17111.strictConvexOn_evictionItemCost`,
  `Papers.arxiv_2402_17111.concaveOn_evictionItemOccupancy`,
  `Papers.arxiv_2402_17111.not_convex_evictionFeasibleSet`: convexity of cost, concavity of
  occupancy, and concrete non-convexity of the occupancy-constrained feasible region.
* `Papers.arxiv_2402_17111.optimalEvictionTimerItem`,
  `Papers.arxiv_2402_17111.optimalEvictionTimer`: optimal eviction timers clamping the net marginal
  fetching gain `max (β * p_n * cf - α) 0`, together with
  `Papers.arxiv_2402_17111.optimalEvictionTimer_eq_max_sqrt_of_radicand_nonneg`.
* `Papers.arxiv_2402_17111.evictionItemLagrangian_ge_optimal`,
  `Papers.arxiv_2402_17111.evictionItemLagrangian_eq_optimal_iff`: strict global minimality of
  `optimalEvictionTimerItem` for the per-item Lagrangian on `[0, ∞)`.
* `Papers.arxiv_2402_17111.optimalDualMultiplier`: canonical dual occupancy multiplier satisfying
  nonnegativity, primal feasibility (`Papers.arxiv_2402_17111.evictionAvgOccupancy_optimal_le`),
  complementary slackness (`Papers.arxiv_2402_17111.optimalDualMultiplier_compl_slackness`),
  antitonicity in the budget (`Papers.arxiv_2402_17111.optimalDualMultiplier_antitone`),
  uniqueness for positive budgets (`Papers.arxiv_2402_17111.optimalDualMultiplier_unique_of_pos`),
  and global constrained optimality (`Papers.arxiv_2402_17111.evictionAvgCost_optimal_le`,
  `Papers.arxiv_2402_17111.evictionAvgCost_eq_optimal_iff`).
* `Papers.arxiv_2402_17111.unlimitedOptimalCost`,
  `Papers.arxiv_2402_17111.evictionAvgCost_optimal_zero_eq_unlimitedOptimalCost`,
  `Papers.arxiv_2402_17111.unlimitedOptimalCost_le_evictionAvgCost`,
  `evictionAvgCost_eq_unlimitedOptimalCost_iff`: closed-form optimal cost and
  global uniqueness under unlimited cache capacity.
* `Papers.arxiv_2402_17111.errata_negative_radicand_under_tight_cache`,
  `Papers.arxiv_2402_17111.errata_unweighted_occupancy_optimizer_ne`,
  `Papers.arxiv_2402_17111.intended_domain_kkt_witness`: compiling counterexamples for the two
  source statement discrepancies and a non-degenerate active-constraint KKT benchmark.

## Source correspondence

* Section II (`arXiv:2402.17111v1`): system parameters `(N, β, cf, ca, b, p, lam)`.
* Section III Theorem 1, Eq. (2), and Appendix (`arXiv:2402.17111v1`): `optimalEvictionTimerItem`,
  `optimalEvictionTimer`, `optimalDualMultiplier`, `optimalDualMultiplier_compl_slackness`,
  `evictionAvgCost_optimal_le`, `evictionAvgCost_eq_optimal_iff`.
* Section III Proposition 1, Eq. (4) (`arXiv:2402.17111v1`): `unlimitedOptimalCost`,
  `evictionAvgCost_optimal_zero_eq_unlimitedOptimalCost`, `unlimitedOptimalCost_le_evictionAvgCost`,
  `evictionAvgCost_eq_unlimitedOptimalCost_iff`.
* Section III and Appendix Eqs. (17)–(20) (`arXiv:2402.17111v1`): `evictionItemCost`,
  `evictionAvgCost`, `evictionAvgCost_eq_mul_sum`, `evictionItemOccupancy`,
  `evictionAvgOccupancy`, `unweightedEvictionOccupancy`, `not_convex_evictionFeasibleSet`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2402_17111

/-! ### Private arithmetic and continuity helpers -/

private lemma one_le_sqrt_of_one_le {x : ℝ} (h : 1 ≤ x) : 1 ≤ Real.sqrt x := by
  have hsq := Real.sq_sqrt (by linarith : 0 ≤ x)
  nlinarith [Real.sqrt_nonneg x]

private lemma lt_sqrt_of_sq_lt {a x : ℝ} (hx : 0 ≤ x) (h : a ^ 2 < x) : a < Real.sqrt x := by
  have hsq := Real.sq_sqrt hx
  nlinarith [Real.sqrt_nonneg x]

private lemma sqrt_lt_of_lt_sq {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (h : x < a ^ 2) :
    Real.sqrt x < a := by
  have hsq := Real.sq_sqrt hx
  nlinarith [Real.sqrt_nonneg x]

private lemma vec2_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ n : Fin 2, 0 < (![a, b] : Fin 2 → ℝ) n := by
  intro n; fin_cases n <;> simp [ha, hb]

private lemma vec2_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ n : Fin 2, 0 ≤ (![a, b] : Fin 2 → ℝ) n := by
  intro n; fin_cases n <;> simp [ha, hb]

private lemma continuous_sum_fin {N : ℕ} {f : Fin N → ℝ → ℝ} (hf : ∀ n, Continuous (f n)) :
    Continuous (fun x ↦ ∑ n : Fin N, f n x) := by
  classical
  suffices ∀ s : Finset (Fin N), Continuous (fun x ↦ ∑ n ∈ s, f n x) from this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ n ∈ insert a s, f n x) = f a + fun x ↦ ∑ n ∈ s, f n x := by
      ext x; simp [Finset.sum_insert ha]
    rw [hfun]
    exact (hf a).add ih

/-! ### Eviction-timer cost and cache occupancy functionals -/

/-- Long-term average fetching and freshness cost contributed by a single dynamic item of size
`b_n`, request probability `p_n`, refresh rate `lam_n`, and constant eviction timer `τ_n` under
aggregate Poisson request rate `β`, per-unit fetching cost `cf`, and aging cost `ca`. -/
noncomputable def evictionItemCost (β cf ca b_n p_n lam_n τ_n : ℝ) : ℝ :=
  β * p_n * ((1 / 2) * ca * lam_n * p_n * β * τ_n ^ 2 + b_n * cf) / (1 + β * p_n * τ_n)

/-- Definitional expansion of `evictionItemCost`. -/
theorem evictionItemCost_def (β cf ca b_n p_n lam_n τ_n : ℝ) :
    evictionItemCost β cf ca b_n p_n lam_n τ_n =
      β * p_n * ((1 / 2) * ca * lam_n * p_n * β * τ_n ^ 2 + b_n * cf) /
        (1 + β * p_n * τ_n) :=
  rfl

@[simp, grind =]
theorem evictionItemCost_zero_timer (β cf ca b_n p_n lam_n : ℝ) :
    evictionItemCost β cf ca b_n p_n lam_n 0 = β * p_n * (b_n * cf) := by
  simp [evictionItemCost]

/-- Single-item eviction cost is nonnegative for nonnegative system parameters and timer. -/
theorem evictionItemCost_nonneg {β cf ca b_n p_n lam_n τ_n : ℝ}
    (hβ : 0 ≤ β) (hcf : 0 ≤ cf) (hca : 0 ≤ ca) (hb : 0 ≤ b_n) (hp : 0 ≤ p_n)
    (hlam : 0 ≤ lam_n) (hτ : 0 ≤ τ_n) :
    0 ≤ evictionItemCost β cf ca b_n p_n lam_n τ_n := by
  rw [evictionItemCost_def]; positivity

/-- Total long-term average cost across `N` dynamic items under constant eviction timers `τ`. -/
noncomputable def evictionAvgCost {N : ℕ} (β cf ca : ℝ) (b p lam τ : Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, evictionItemCost β cf ca (b n) (p n) (lam n) (τ n)

/-- Definitional expansion of `evictionAvgCost`. -/
theorem evictionAvgCost_def {N : ℕ} (β cf ca : ℝ) (b p lam τ : Fin N → ℝ) :
    evictionAvgCost β cf ca b p lam τ =
      ∑ n : Fin N, evictionItemCost β cf ca (b n) (p n) (lam n) (τ n) :=
  rfl

@[simp, grind =]
theorem evictionAvgCost_zero_items (β cf ca : ℝ) (b p lam τ : Fin 0 → ℝ) :
    evictionAvgCost β cf ca b p lam τ = 0 := by
  simp [evictionAvgCost]

/-- Factorized sum representation of `evictionAvgCost` pulling out the aggregate arrival rate
`β`. -/
theorem evictionAvgCost_eq_mul_sum {N : ℕ} (β cf ca : ℝ) (b p lam τ : Fin N → ℝ) :
    evictionAvgCost β cf ca b p lam τ =
      β * ∑ n : Fin N,
        p n * ((1 / 2) * ca * lam n * p n * β * (τ n) ^ 2 + b n * cf) /
          (1 + β * p n * τ n) := by
  rw [evictionAvgCost_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [evictionItemCost_def]; ring

/-- Total eviction-policy average cost is nonnegative for nonnegative parameters and timers. -/
theorem evictionAvgCost_nonneg {N : ℕ} {β cf ca : ℝ} {b p lam τ : Fin N → ℝ}
    (hβ : 0 ≤ β) (hcf : 0 ≤ cf) (hca : 0 ≤ ca) (hb : ∀ n, 0 ≤ b n) (hp : ∀ n, 0 ≤ p n)
    (hlam : ∀ n, 0 ≤ lam n) (hτ : ∀ n, 0 ≤ τ n) :
    0 ≤ evictionAvgCost β cf ca b p lam τ :=
  Finset.sum_nonneg fun n _ ↦
    evictionItemCost_nonneg hβ hcf hca (hb n) (hp n) (hlam n) (hτ n)

/-- Long-term average size-weighted cache occupancy contributed by a single item of size `b_n`,
request probability `p_n`, and constant eviction timer `τ_n` under aggregate arrival rate `β`. -/
noncomputable def evictionItemOccupancy (β b_n p_n τ_n : ℝ) : ℝ :=
  (β * p_n * τ_n / (β * p_n * τ_n + 1)) * b_n

/-- Definitional expansion of `evictionItemOccupancy`. -/
theorem evictionItemOccupancy_def (β b_n p_n τ_n : ℝ) :
    evictionItemOccupancy β b_n p_n τ_n = (β * p_n * τ_n / (β * p_n * τ_n + 1)) * b_n :=
  rfl

@[simp, grind =]
theorem evictionItemOccupancy_zero_timer (β b_n p_n : ℝ) :
    evictionItemOccupancy β b_n p_n 0 = 0 := by
  simp [evictionItemOccupancy]

/-- Single-item size-weighted cache occupancy is nonnegative for nonnegative parameters. -/
theorem evictionItemOccupancy_nonneg {β b_n p_n τ_n : ℝ}
    (hβ : 0 ≤ β) (hb : 0 ≤ b_n) (hp : 0 ≤ p_n) (hτ : 0 ≤ τ_n) :
    0 ≤ evictionItemOccupancy β b_n p_n τ_n := by
  rw [evictionItemOccupancy_def]; positivity

private lemma evictionItemOccupancy_sub_eq {β b_n p_n τ₁ τ₂ : ℝ}
    (hβ : 0 ≤ β) (hp : 0 ≤ p_n) (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) :
    evictionItemOccupancy β b_n p_n τ₂ - evictionItemOccupancy β b_n p_n τ₁ =
      β * p_n * b_n * (τ₂ - τ₁) / ((β * p_n * τ₁ + 1) * (β * p_n * τ₂ + 1)) := by
  have h1 : 0 < β * p_n * τ₁ + 1 := by positivity
  have h2 : 0 < β * p_n * τ₂ + 1 := by positivity
  rw [evictionItemOccupancy_def, evictionItemOccupancy_def]
  field_simp
  ring

/-- Single-item cache occupancy is strictly increasing in the eviction timer on `[0, ∞)` when
arrival rate, item size, and item popularity are positive. -/
theorem strictMonoOn_evictionItemOccupancy {β b_n p_n : ℝ}
    (hβ : 0 < β) (hb : 0 < b_n) (hp : 0 < p_n) :
    StrictMonoOn (fun τ_n ↦ evictionItemOccupancy β b_n p_n τ_n) (Set.Ici 0) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  have hτ₁' : 0 ≤ τ₁ := hτ₁
  have hτ₂' : 0 ≤ τ₂ := hτ₂
  have hsub : 0 < τ₂ - τ₁ := sub_pos.mpr hlt
  have hdiff := evictionItemOccupancy_sub_eq (b_n := b_n) hβ.le hp.le hτ₁' hτ₂'
  have hpos : 0 < evictionItemOccupancy β b_n p_n τ₂ - evictionItemOccupancy β b_n p_n τ₁ := by
    rw [hdiff]; positivity
  linarith

/-- Single-item cache occupancy is monotone in the eviction timer on `[0, ∞)` when arrival rate,
item size, and item popularity are nonnegative. -/
theorem monotoneOn_evictionItemOccupancy {β b_n p_n : ℝ}
    (hβ : 0 ≤ β) (hb : 0 ≤ b_n) (hp : 0 ≤ p_n) :
    MonotoneOn (fun τ_n ↦ evictionItemOccupancy β b_n p_n τ_n) (Set.Ici 0) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hle
  have hτ₁' : 0 ≤ τ₁ := hτ₁
  have hτ₂' : 0 ≤ τ₂ := hτ₂
  have hsub : 0 ≤ τ₂ - τ₁ := sub_nonneg.mpr hle
  have hdiff := evictionItemOccupancy_sub_eq (b_n := b_n) hβ hp hτ₁' hτ₂'
  have hnn : 0 ≤ evictionItemOccupancy β b_n p_n τ₂ - evictionItemOccupancy β b_n p_n τ₁ := by
    rw [hdiff]; positivity
  linarith

/-- Total long-term average size-weighted cache occupancy across `N` items under timers `τ`. -/
noncomputable def evictionAvgOccupancy {N : ℕ} (β : ℝ) (b p τ : Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, evictionItemOccupancy β (b n) (p n) (τ n)

/-- Definitional expansion of `evictionAvgOccupancy`. -/
theorem evictionAvgOccupancy_def {N : ℕ} (β : ℝ) (b p τ : Fin N → ℝ) :
    evictionAvgOccupancy β b p τ = ∑ n : Fin N, evictionItemOccupancy β (b n) (p n) (τ n) :=
  rfl

@[simp, grind =]
theorem evictionAvgOccupancy_zero_timer {N : ℕ} (β : ℝ) (b p : Fin N → ℝ) :
    evictionAvgOccupancy β b p 0 = 0 := by
  simp [evictionAvgOccupancy]

/-- Total size-weighted cache occupancy is nonnegative for nonnegative parameters and timers. -/
theorem evictionAvgOccupancy_nonneg {N : ℕ} {β : ℝ} {b p τ : Fin N → ℝ}
    (hβ : 0 ≤ β) (hb : ∀ n, 0 ≤ b n) (hp : ∀ n, 0 ≤ p n) (hτ : ∀ n, 0 ≤ τ n) :
    0 ≤ evictionAvgOccupancy β b p τ :=
  Finset.sum_nonneg fun n _ ↦ evictionItemOccupancy_nonneg hβ (hb n) (hp n) (hτ n)

/-- Unweighted cache occupancy sum `∑ n, β * p n * τ n / (1 + β * p n * τ n)` across `N` items. -/
noncomputable def unweightedEvictionOccupancy {N : ℕ} (β : ℝ) (p τ : Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, β * p n * τ n / (1 + β * p n * τ n)

/-- Definitional expansion of `unweightedEvictionOccupancy`. -/
theorem unweightedEvictionOccupancy_def {N : ℕ} (β : ℝ) (p τ : Fin N → ℝ) :
    unweightedEvictionOccupancy β p τ = ∑ n : Fin N, β * p n * τ n / (1 + β * p n * τ n) :=
  rfl

@[simp, grind =]
theorem unweightedEvictionOccupancy_zero_timer {N : ℕ} (β : ℝ) (p : Fin N → ℝ) :
    unweightedEvictionOccupancy β p 0 = 0 := by
  simp [unweightedEvictionOccupancy]

@[simp, grind =]
theorem evictionAvgOccupancy_const_one {N : ℕ} (β : ℝ) (p τ : Fin N → ℝ) :
    evictionAvgOccupancy β (fun _ ↦ 1) p τ = unweightedEvictionOccupancy β p τ := by
  rw [evictionAvgOccupancy_def, unweightedEvictionOccupancy_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [evictionItemOccupancy_def, mul_one, add_comm]

/-! ### Convexity of cost, concavity of occupancy, and non-convexity of the feasible region -/

private lemma inv_one_add_mul_jensen_diff {r τ₁ τ₂ a b : ℝ}
    (hr : 0 ≤ r) (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a / (1 + r * τ₁) + b / (1 + r * τ₂) - 1 / (1 + r * (a * τ₁ + b * τ₂)) =
      a * b * r ^ 2 * (τ₁ - τ₂) ^ 2 /
        ((1 + r * τ₁) * (1 + r * τ₂) * (1 + r * (a * τ₁ + b * τ₂))) := by
  have hd₁ : 0 < 1 + r * τ₁ := by positivity
  have hd₂ : 0 < 1 + r * τ₂ := by positivity
  have hd₃ : 0 < 1 + r * (a * τ₁ + b * τ₂) := by positivity
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq; field_simp; ring

/-- Single-item eviction cost `τ_n ↦ evictionItemCost β cf ca b_n p_n lam_n τ_n` is strictly
convex on `[0, ∞)` whenever `β > 0`, `cf ≥ 0`, `ca > 0`, `b_n ≥ 0`, `p_n > 0`, and
`lam_n > 0`. -/
theorem strictConvexOn_evictionItemCost {β cf ca b_n p_n lam_n : ℝ}
    (hβ : 0 < β) (hcf : 0 ≤ cf) (hca : 0 < ca) (hb : 0 ≤ b_n) (hp : 0 < p_n)
    (hlam : 0 < lam_n) :
    StrictConvexOn ℝ (Set.Ici 0) (fun τ_n ↦ evictionItemCost β cf ca b_n p_n lam_n τ_n) := by
  refine ⟨convex_Ici 0, fun τ₁ hτ₁ τ₂ hτ₂ hne a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hτ₁' : 0 ≤ τ₁ := hτ₁
  have hτ₂' : 0 ≤ τ₂ := hτ₂
  set r := β * p_n
  have hr : 0 < r := mul_pos hβ hp
  have hpart : ∀ τ : ℝ, 0 ≤ τ →
      evictionItemCost β cf ca b_n p_n lam_n τ =
        (1 / 2) * ca * lam_n * (r * τ - 1) +
          ((1 / 2) * ca * lam_n + r * b_n * cf) * (1 / (1 + r * τ)) := by
    intro τ hτ
    have hd : 0 < 1 + r * τ := by positivity
    rw [evictionItemCost_def]; dsimp [r]; field_simp; ring
  have hτ₃ : 0 ≤ a * τ₁ + b * τ₂ := add_nonneg (mul_nonneg ha.le hτ₁') (mul_nonneg hb.le hτ₂')
  have hdiff :
      a * evictionItemCost β cf ca b_n p_n lam_n τ₁ +
          b * evictionItemCost β cf ca b_n p_n lam_n τ₂ -
          evictionItemCost β cf ca b_n p_n lam_n (a * τ₁ + b * τ₂) =
        ((1 / 2) * ca * lam_n + r * b_n * cf) *
          (a / (1 + r * τ₁) + b / (1 + r * τ₂) - 1 / (1 + r * (a * τ₁ + b * τ₂))) := by
    rw [hpart τ₁ hτ₁', hpart τ₂ hτ₂', hpart (a * τ₁ + b * τ₂) hτ₃]
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq; ring
  rw [← sub_pos, hdiff, inv_one_add_mul_jensen_diff hr.le hτ₁' hτ₂' ha.le hb.le hab]
  have hcoeff : 0 < (1 / 2) * ca * lam_n + r * b_n * cf :=
    add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  have hsq : 0 < (τ₁ - τ₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  positivity

/-- Single-item cache occupancy `τ_n ↦ evictionItemOccupancy β b_n p_n τ_n` is concave on
`[0, ∞)` whenever `β ≥ 0`, `b_n ≥ 0`, and `p_n ≥ 0`. -/
theorem concaveOn_evictionItemOccupancy {β b_n p_n : ℝ}
    (hβ : 0 ≤ β) (hb : 0 ≤ b_n) (hp : 0 ≤ p_n) :
    ConcaveOn ℝ (Set.Ici 0) (fun τ_n ↦ evictionItemOccupancy β b_n p_n τ_n) := by
  refine ⟨convex_Ici 0, fun τ₁ hτ₁ τ₂ hτ₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hτ₁' : 0 ≤ τ₁ := hτ₁
  have hτ₂' : 0 ≤ τ₂ := hτ₂
  set r := β * p_n
  have hr : 0 ≤ r := mul_nonneg hβ hp
  have hpart : ∀ τ : ℝ, 0 ≤ τ →
      evictionItemOccupancy β b_n p_n τ = b_n * (1 - 1 / (1 + r * τ)) := by
    intro τ hτ
    have hd : 0 < 1 + r * τ := by positivity
    have hd' : 0 < r * τ + 1 := by linarith
    rw [evictionItemOccupancy_def]; dsimp [r]; field_simp; ring
  have hτ₃ : 0 ≤ a * τ₁ + b * τ₂ := add_nonneg (mul_nonneg ha hτ₁') (mul_nonneg hb hτ₂')
  have hdiff :
      evictionItemOccupancy β b_n p_n (a * τ₁ + b * τ₂) -
          (a * evictionItemOccupancy β b_n p_n τ₁ + b * evictionItemOccupancy β b_n p_n τ₂) =
        b_n * (a / (1 + r * τ₁) + b / (1 + r * τ₂) - 1 / (1 + r * (a * τ₁ + b * τ₂))) := by
    rw [hpart τ₁ hτ₁', hpart τ₂ hτ₂', hpart (a * τ₁ + b * τ₂) hτ₃]
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq; ring
  rw [← sub_nonneg, hdiff, inv_one_add_mul_jensen_diff hr hτ₁' hτ₂' ha hb hab]
  positivity

/-- The occupancy-constrained feasible timer set `{τ ≥ 0 | evictionAvgOccupancy β b p τ ≤ B_tilde}`
is not convex on the positive two-item instance `β = 2`, `b = ![1, 1]`, `p = ![1 / 2, 1 / 2]`,
`B_tilde = 1 / 2`: both `![1, 0]` and `![0, 1]` have occupancy `1 / 2`, whereas their midpoint
`![1 / 2, 1 / 2]` has occupancy `2 / 3 > 1 / 2`. -/
theorem not_convex_evictionFeasibleSet :
    ¬ Convex ℝ {τ : Fin 2 → ℝ |
      (∀ n, 0 ≤ τ n) ∧ evictionAvgOccupancy 2 ![1, 1] ![1 / 2, 1 / 2] τ ≤ 1 / 2} := by
  intro hconv
  let τ₁ : Fin 2 → ℝ := ![1, 0]
  let τ₂ : Fin 2 → ℝ := ![0, 1]
  have hmem₁ : τ₁ ∈ {τ : Fin 2 → ℝ |
      (∀ n, 0 ≤ τ n) ∧ evictionAvgOccupancy 2 ![1, 1] ![1 / 2, 1 / 2] τ ≤ 1 / 2} :=
    ⟨vec2_nonneg zero_le_one le_rfl,
      by norm_num [evictionAvgOccupancy, evictionItemOccupancy, Fin.sum_univ_two, τ₁]⟩
  have hmem₂ : τ₂ ∈ {τ : Fin 2 → ℝ |
      (∀ n, 0 ≤ τ n) ∧ evictionAvgOccupancy 2 ![1, 1] ![1 / 2, 1 / 2] τ ≤ 1 / 2} :=
    ⟨vec2_nonneg le_rfl zero_le_one,
      by norm_num [evictionAvgOccupancy, evictionItemOccupancy, Fin.sum_univ_two, τ₂]⟩
  have hmid := hconv hmem₁ hmem₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hocc : evictionAvgOccupancy 2 ![1, 1] ![1 / 2, 1 / 2]
      ((1 / 2 : ℝ) • τ₁ + (1 / 2 : ℝ) • τ₂) = 2 / 3 := by
    norm_num [evictionAvgOccupancy, evictionItemOccupancy, Fin.sum_univ_two, τ₁, τ₂]
  linarith [hmid.2, hocc]

/-! ### Optimal eviction timer formula and analytic properties -/

/-- Optimal single-item eviction timer under dual occupancy multiplier `α`, clamping the net
marginal fetching gain `max (β * p_n * cf - α) 0` so the square-root radicand is always at
least `1` for nonnegative parameters. -/
noncomputable def optimalEvictionTimerItem (β cf ca α b_n p_n lam_n : ℝ) : ℝ :=
  (Real.sqrt (1 + 2 * b_n * max (β * p_n * cf - α) 0 / (ca * lam_n)) - 1) / (β * p_n)

/-- Definitional expansion of `optimalEvictionTimerItem`. -/
theorem optimalEvictionTimerItem_def (β cf ca α b_n p_n lam_n : ℝ) :
    optimalEvictionTimerItem β cf ca α b_n p_n lam_n =
      (Real.sqrt (1 + 2 * b_n * max (β * p_n * cf - α) 0 / (ca * lam_n)) - 1) / (β * p_n) :=
  rfl

/-- Vector of optimal eviction timers across `N` dynamic items under dual multiplier `α`. -/
noncomputable def optimalEvictionTimer {N : ℕ} (β cf ca α : ℝ)
    (b p lam : Fin N → ℝ) (n : Fin N) : ℝ :=
  optimalEvictionTimerItem β cf ca α (b n) (p n) (lam n)

/-- Definitional expansion of `optimalEvictionTimer`. -/
theorem optimalEvictionTimer_def {N : ℕ} (β cf ca α : ℝ) (b p lam : Fin N → ℝ) :
    optimalEvictionTimer β cf ca α b p lam =
      fun n ↦ optimalEvictionTimerItem β cf ca α (b n) (p n) (lam n) :=
  rfl

@[simp, grind =]
theorem optimalEvictionTimer_apply {N : ℕ} (β cf ca α : ℝ) (b p lam : Fin N → ℝ) (n : Fin N) :
    optimalEvictionTimer β cf ca α b p lam n =
      optimalEvictionTimerItem β cf ca α (b n) (p n) (lam n) :=
  rfl

/-- When the dual multiplier `α` meets or exceeds `β * p_n * cf`, the optimal single-item
eviction timer vanishes. -/
theorem optimalEvictionTimerItem_eq_zero_of_le {β cf ca α b_n p_n lam_n : ℝ}
    (h : β * p_n * cf ≤ α) :
    optimalEvictionTimerItem β cf ca α b_n p_n lam_n = 0 := by
  rw [optimalEvictionTimerItem_def, max_eq_right (sub_nonpos.mpr h)]; simp

/-- The optimal single-item eviction timer is nonnegative whenever `β > 0`, `ca > 0`, `b_n ≥ 0`,
`p_n > 0`, and `lam_n > 0`. -/
theorem optimalEvictionTimerItem_nonneg {β cf ca α b_n p_n lam_n : ℝ}
    (hβ : 0 < β) (hca : 0 < ca) (hb : 0 ≤ b_n) (hp : 0 < p_n) (hlam : 0 < lam_n) :
    0 ≤ optimalEvictionTimerItem β cf ca α b_n p_n lam_n := by
  rw [optimalEvictionTimerItem_def]
  have hextra : 0 ≤ 2 * b_n * max (β * p_n * cf - α) 0 / (ca * lam_n) := by positivity
  have hsqrt := one_le_sqrt_of_one_le (by linarith :
    1 ≤ 1 + 2 * b_n * max (β * p_n * cf - α) 0 / (ca * lam_n))
  exact div_nonneg (by linarith) (mul_pos hβ hp).le

/-- Every coordinate of `optimalEvictionTimer` is nonnegative under positive arrival, aging,
popularity, and refresh rates and nonnegative item sizes. -/
theorem optimalEvictionTimer_nonneg {N : ℕ} {β cf ca α : ℝ} {b p lam : Fin N → ℝ}
    (hβ : 0 < β) (hca : 0 < ca) (hb : ∀ n, 0 ≤ b n) (hp : ∀ n, 0 < p n)
    (hlam : ∀ n, 0 < lam n) (n : Fin N) :
    0 ≤ optimalEvictionTimer β cf ca α b p lam n :=
  optimalEvictionTimerItem_nonneg hβ hca (hb n) (hp n) (hlam n)

/-- For a positive-size item, the optimal eviction timer vanishes if and only if
`β * p_n * cf ≤ α`. -/
theorem optimalEvictionTimerItem_eq_zero_iff {β cf ca α b_n p_n lam_n : ℝ}
    (hβ : 0 < β) (hca : 0 < ca) (hb : 0 < b_n) (hp : 0 < p_n) (hlam : 0 < lam_n) :
    optimalEvictionTimerItem β cf ca α b_n p_n lam_n = 0 ↔ β * p_n * cf ≤ α := by
  constructor
  · intro hzero
    rw [optimalEvictionTimerItem_def, div_eq_zero_iff] at hzero
    rcases hzero with hnum | hbp_zero
    · have hextra : 0 ≤ 2 * b_n * max (β * p_n * cf - α) 0 / (ca * lam_n) := by positivity
      have hsqrt_eq :
          Real.sqrt (1 + 2 * b_n * max (β * p_n * cf - α) 0 / (ca * lam_n)) = 1 := by linarith
      have hsq := Real.sq_sqrt (by linarith :
        0 ≤ 1 + 2 * b_n * max (β * p_n * cf - α) 0 / (ca * lam_n))
      rw [hsqrt_eq, one_pow] at hsq
      have hdiv_zero : 2 * b_n * max (β * p_n * cf - α) 0 / (ca * lam_n) = 0 := by linarith
      rcases div_eq_zero_iff.mp hdiv_zero with hmul_zero | hcalam_zero
      · have hmax_zero : max (β * p_n * cf - α) 0 = 0 := by
          rcases mul_eq_zero.mp hmul_zero with h2b | hmax
          · linarith
          · exact hmax
        linarith [le_max_left (β * p_n * cf - α) 0]
      · exact absurd hcalam_zero (mul_pos hca hlam).ne'
    · exact absurd hbp_zero (mul_pos hβ hp).ne'
  · exact optimalEvictionTimerItem_eq_zero_of_le

/-- For a positive-size item, the optimal eviction timer is strictly positive if and only if
`α < β * p_n * cf`. -/
theorem optimalEvictionTimerItem_pos_iff {β cf ca α b_n p_n lam_n : ℝ}
    (hβ : 0 < β) (hca : 0 < ca) (hb : 0 < b_n) (hp : 0 < p_n) (hlam : 0 < lam_n) :
    0 < optimalEvictionTimerItem β cf ca α b_n p_n lam_n ↔ α < β * p_n * cf := by
  have hnn := optimalEvictionTimerItem_nonneg (cf := cf) (α := α) hβ hca hb.le hp hlam
  rw [lt_iff_le_and_ne]
  exact ⟨fun h ↦ not_le.mp fun hle ↦ h.2 (optimalEvictionTimerItem_eq_zero_of_le hle).symm,
    fun h ↦ ⟨hnn, fun heq ↦ not_le_of_gt h
      ((optimalEvictionTimerItem_eq_zero_iff hβ hca hb hp hlam).mp heq.symm)⟩⟩

/-- Continuity of the optimal single-item eviction timer with respect to the dual multiplier `α`. -/
theorem continuous_optimalEvictionTimerItem (β cf ca b_n p_n lam_n : ℝ) :
    Continuous (fun α ↦ optimalEvictionTimerItem β cf ca α b_n p_n lam_n) := by
  unfold optimalEvictionTimerItem
  have hmax : Continuous (fun α : ℝ ↦ max (β * p_n * cf - α) 0) :=
    (continuous_const.sub continuous_id).max continuous_const
  have hrad : Continuous (fun α : ℝ ↦
      1 + 2 * b_n * max (β * p_n * cf - α) 0 / (ca * lam_n)) :=
    continuous_const.add ((continuous_const.mul hmax).div_const (ca * lam_n))
  exact ((Real.continuous_sqrt.comp hrad).sub continuous_const).div_const (β * p_n)

/-- The optimal single-item eviction timer is antitone in the dual multiplier `α`. -/
theorem antitone_optimalEvictionTimerItem {β cf ca b_n p_n lam_n : ℝ}
    (hβ : 0 < β) (hca : 0 < ca) (hb : 0 ≤ b_n) (hp : 0 < p_n) (hlam : 0 < lam_n) :
    Antitone (fun α ↦ optimalEvictionTimerItem β cf ca α b_n p_n lam_n) := by
  intro α₁ α₂ hle
  dsimp only
  rw [optimalEvictionTimerItem_def, optimalEvictionTimerItem_def]
  have hmax : max (β * p_n * cf - α₂) 0 ≤ max (β * p_n * cf - α₁) 0 :=
    max_le_max_right 0 (by linarith)
  have hdiv : 2 * b_n * max (β * p_n * cf - α₂) 0 / (ca * lam_n) ≤
      2 * b_n * max (β * p_n * cf - α₁) 0 / (ca * lam_n) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmax (by linarith))
      (mul_pos hca hlam).le
  have hsqrt := Real.sqrt_le_sqrt (by linarith :
    1 + 2 * b_n * max (β * p_n * cf - α₂) 0 / (ca * lam_n) ≤
      1 + 2 * b_n * max (β * p_n * cf - α₁) 0 / (ca * lam_n))
  exact div_le_div_of_nonneg_right (by linarith) (mul_pos hβ hp).le

/-- On `(-∞, β * p_n * cf]`, the optimal single-item eviction timer is strictly decreasing in
`α` whenever item size is strictly positive. -/
theorem strictAntiOn_optimalEvictionTimerItem {β cf ca b_n p_n lam_n : ℝ}
    (hβ : 0 < β) (hca : 0 < ca) (hb : 0 < b_n) (hp : 0 < p_n) (hlam : 0 < lam_n) :
    StrictAntiOn (fun α ↦ optimalEvictionTimerItem β cf ca α b_n p_n lam_n)
      (Set.Iic (β * p_n * cf)) := by
  intro α₁ _ α₂ hα₂ hlt
  dsimp only
  rw [optimalEvictionTimerItem_def, optimalEvictionTimerItem_def]
  have h2 : 0 ≤ β * p_n * cf - α₂ := sub_nonneg.mpr (Set.mem_Iic.mp hα₂)
  have h1 : 0 ≤ β * p_n * cf - α₁ := by linarith
  rw [max_eq_left h1, max_eq_left h2]
  have hdiv_lt : 2 * b_n * (β * p_n * cf - α₂) / (ca * lam_n) <
      2 * b_n * (β * p_n * cf - α₁) / (ca * lam_n) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) (by linarith))
      (mul_pos hca hlam)
  have hsqrt_lt := Real.sqrt_lt_sqrt (by positivity) (by linarith :
    1 + 2 * b_n * (β * p_n * cf - α₂) / (ca * lam_n) <
      1 + 2 * b_n * (β * p_n * cf - α₁) / (ca * lam_n))
  exact div_lt_div_of_pos_right (by linarith) (mul_pos hβ hp)

/-- Whenever the unclamped square-root radicand `1 + 2 * b n * (β * p n * cf - α) / (ca * lam n)`
is nonnegative, `optimalEvictionTimer` agrees identically with the outer positive-part formula
`max (Real.sqrt (...) - 1) 0 / (β * p n)`. -/
theorem optimalEvictionTimer_eq_max_sqrt_of_radicand_nonneg {N : ℕ} {β cf ca α : ℝ}
    {b p lam : Fin N → ℝ} {n : Fin N}
    (hβ : 0 < β) (hca : 0 < ca) (hb : 0 ≤ b n) (hp : 0 < p n) (hlam : 0 < lam n)
    (hrad : 0 ≤ 1 + 2 * b n * (β * p n * cf - α) / (ca * lam n)) :
    optimalEvictionTimer β cf ca α b p lam n =
      max (Real.sqrt (1 + 2 * b n * (β * p n * cf - α) / (ca * lam n)) - 1) 0 /
        (β * p n) := by
  rw [optimalEvictionTimer_apply, optimalEvictionTimerItem_def]
  refine (div_left_inj₀ (mul_pos hβ hp).ne').mpr ?_
  by_cases hgain : 0 ≤ β * p n * cf - α
  · rw [max_eq_left hgain]
    have hextra : 0 ≤ 2 * b n * (β * p n * cf - α) / (ca * lam n) :=
      div_nonneg (mul_nonneg (by linarith) hgain) (mul_pos hca hlam).le
    have hsqrt_ge := one_le_sqrt_of_one_le (by linarith :
      1 ≤ 1 + 2 * b n * (β * p n * cf - α) / (ca * lam n))
    rw [max_eq_left (by linarith)]
  · push Not at hgain
    rw [max_eq_right hgain.le]
    have hextra_nonpos : 2 * b n * (β * p n * cf - α) / (ca * lam n) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) hgain.le)
        (mul_pos hca hlam).le
    have hsq := Real.sq_sqrt hrad
    have hsqrt_le : Real.sqrt (1 + 2 * b n * (β * p n * cf - α) / (ca * lam n)) ≤ 1 := by
      nlinarith [Real.sqrt_nonneg (1 + 2 * b n * (β * p n * cf - α) / (ca * lam n))]
    rw [max_eq_right (by linarith)]; simp

/-! ### Per-item Lagrangian identity and strict global minimality -/

/-- Exact rational decomposition of the single-item Lagrangian
`evictionItemCost + α * evictionItemOccupancy` whenever `1 + β * p_n * τ_n > 0`. -/
theorem evictionItemCost_add_mul_evictionItemOccupancy {β cf ca α b_n p_n lam_n τ_n : ℝ}
    (hβ : 0 < β) (hp : 0 < p_n) (hτ : 0 ≤ τ_n) :
    evictionItemCost β cf ca b_n p_n lam_n τ_n + α * evictionItemOccupancy β b_n p_n τ_n =
      α * b_n +
        ((1 / 2) * ca * lam_n * (β * p_n * τ_n) ^ 2 + b_n * (β * p_n * cf - α)) /
          (1 + β * p_n * τ_n) := by
  have hd : 0 < 1 + β * p_n * τ_n := by positivity
  have hd' : 0 < β * p_n * τ_n + 1 := by linarith
  rw [evictionItemCost_def, evictionItemOccupancy_def]; field_simp; ring

private lemma evictionItemLagrangian_sub_optimal_nonneg_and_eq_zero_iff
    {β cf ca α b_n p_n lam_n τ_n : ℝ}
    (hβ : 0 < β) (hca : 0 < ca) (hb : 0 ≤ b_n) (hp : 0 < p_n) (hlam : 0 < lam_n)
    (hτ : 0 ≤ τ_n) :
    let τ_star := optimalEvictionTimerItem β cf ca α b_n p_n lam_n
    (0 ≤ (evictionItemCost β cf ca b_n p_n lam_n τ_n + α * evictionItemOccupancy β b_n p_n τ_n) -
        (evictionItemCost β cf ca b_n p_n lam_n τ_star +
          α * evictionItemOccupancy β b_n p_n τ_star)) ∧
      ((evictionItemCost β cf ca b_n p_n lam_n τ_n + α * evictionItemOccupancy β b_n p_n τ_n) -
          (evictionItemCost β cf ca b_n p_n lam_n τ_star +
            α * evictionItemOccupancy β b_n p_n τ_star) = 0 ↔
        τ_n = τ_star) := by
  intro τ_star
  have hτ_star : 0 ≤ τ_star := optimalEvictionTimerItem_nonneg hβ hca hb hp hlam
  rw [evictionItemCost_add_mul_evictionItemOccupancy hβ hp hτ,
    evictionItemCost_add_mul_evictionItemOccupancy hβ hp hτ_star]
  set x := β * p_n * τ_n
  set x_star := β * p_n * τ_star
  have hbp : 0 < β * p_n := mul_pos hβ hp
  have hx : 0 ≤ x := mul_nonneg hbp.le hτ
  have hx_star : 0 ≤ x_star := mul_nonneg hbp.le hτ_star
  have hd : 0 < 1 + x := by linarith
  have hd_star : 0 < 1 + x_star := by linarith
  by_cases hgain : β * p_n * cf ≤ α
  · have hzero : τ_star = 0 := optimalEvictionTimerItem_eq_zero_of_le hgain
    have hx_star_zero : x_star = 0 := by simp [x_star, hzero]
    have hF_nonpos : b_n * (β * p_n * cf - α) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr hgain)
    have hdiff :
        (α * b_n + ((1 / 2) * ca * lam_n * x ^ 2 + b_n * (β * p_n * cf - α)) / (1 + x)) -
            (α * b_n +
              ((1 / 2) * ca * lam_n * x_star ^ 2 + b_n * (β * p_n * cf - α)) / (1 + x_star)) =
          ((1 / 2) * ca * lam_n * x ^ 2 - b_n * (β * p_n * cf - α) * x) / (1 + x) := by
      rw [hx_star_zero]; field_simp; ring
    rw [hdiff]
    have hA : 0 < (1 / 2) * ca * lam_n := by positivity
    have hAx2 : 0 ≤ (1 / 2) * ca * lam_n * x ^ 2 := by positivity
    have hterm2 : 0 ≤ -b_n * (β * p_n * cf - α) * x := by nlinarith
    refine ⟨div_nonneg (by linarith) hd.le, ?_⟩
    rw [div_eq_zero_iff]
    constructor
    · rintro (hnum | hden)
      · have hAx2_zero : (1 / 2) * ca * lam_n * x ^ 2 = 0 := by linarith
        have hx2_zero : x ^ 2 = 0 :=
          (mul_eq_zero.mp hAx2_zero).resolve_left hA.ne'
        have hx_zero : x = 0 := sq_eq_zero_iff.mp hx2_zero
        have hτ_zero : τ_n = 0 := (mul_eq_zero.mp hx_zero).resolve_left hbp.ne'
        rw [hτ_zero, hzero]
      · linarith
    · intro hτ_eq
      left
      have hx_zero : x = 0 := by simp [x, hτ_eq, hzero]
      rw [hx_zero]; ring
  · push Not at hgain
    have hF_nn : 0 ≤ b_n * (β * p_n * cf - α) := mul_nonneg hb (sub_nonneg.mpr hgain.le)
    have hcalam : 0 < ca * lam_n := mul_pos hca hlam
    have hrad_nn : 0 ≤ 1 + 2 * b_n * (β * p_n * cf - α) / (ca * lam_n) := by positivity
    have hx_star_eq : 1 + x_star =
        Real.sqrt (1 + 2 * b_n * (β * p_n * cf - α) / (ca * lam_n)) := by
      dsimp [x_star, τ_star]
      rw [optimalEvictionTimerItem_def, max_eq_left (sub_nonneg.mpr hgain.le)]
      field_simp; ring
    have hsq : (1 + x_star) ^ 2 = 1 + 2 * b_n * (β * p_n * cf - α) / (ca * lam_n) := by
      rw [hx_star_eq, Real.sq_sqrt hrad_nn]
    have hF_eq : b_n * (β * p_n * cf - α) =
        (1 / 2) * ca * lam_n * x_star ^ 2 + ca * lam_n * x_star := by
      have hmul : ca * lam_n * (1 + x_star) ^ 2 =
          ca * lam_n + 2 * b_n * (β * p_n * cf - α) := by
        rw [hsq]; field_simp
      linarith
    have hdiff :
        (α * b_n + ((1 / 2) * ca * lam_n * x ^ 2 + b_n * (β * p_n * cf - α)) / (1 + x)) -
            (α * b_n +
              ((1 / 2) * ca * lam_n * x_star ^ 2 + b_n * (β * p_n * cf - α)) / (1 + x_star)) =
          (1 / 2) * ca * lam_n * (x - x_star) ^ 2 / (1 + x) := by
      rw [hF_eq]; field_simp; ring
    rw [hdiff]
    refine ⟨by positivity, ?_⟩
    rw [div_eq_zero_iff]
    constructor
    · rintro (hnum | hden)
      · have hA : 0 < (1 / 2) * ca * lam_n := by positivity
        have hsq_zero : (x - x_star) ^ 2 = 0 := (mul_eq_zero.mp hnum).resolve_left hA.ne'
        have hx_eq : x = x_star := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
        exact mul_left_cancel₀ hbp.ne' hx_eq
      · linarith
    · intro hτ_eq
      left
      have hx_eq : x = x_star := by simp [x, x_star, hτ_eq]
      rw [hx_eq]; ring

/-- Global per-item Lagrangian minimality: for any `α : ℝ` and any nonnegative timer `τ_n ≥ 0`,
`optimalEvictionTimerItem β cf ca α b_n p_n lam_n` minimizes
`evictionItemCost + α * evictionItemOccupancy`. -/
theorem evictionItemLagrangian_ge_optimal {β cf ca α b_n p_n lam_n τ_n : ℝ}
    (hβ : 0 < β) (hca : 0 < ca) (hb : 0 ≤ b_n) (hp : 0 < p_n) (hlam : 0 < lam_n)
    (hτ : 0 ≤ τ_n) :
    let τ_star := optimalEvictionTimerItem β cf ca α b_n p_n lam_n
    evictionItemCost β cf ca b_n p_n lam_n τ_star +
        α * evictionItemOccupancy β b_n p_n τ_star ≤
      evictionItemCost β cf ca b_n p_n lam_n τ_n +
        α * evictionItemOccupancy β b_n p_n τ_n := by
  intro τ_star
  linarith [(evictionItemLagrangian_sub_optimal_nonneg_and_eq_zero_iff
    (cf := cf) (α := α) hβ hca hb hp hlam hτ).1]

/-- Strict uniqueness of the per-item Lagrangian minimizer on `[0, ∞)`: equality holds in
`evictionItemLagrangian_ge_optimal` if and only if `τ_n` equals `optimalEvictionTimerItem`. -/
theorem evictionItemLagrangian_eq_optimal_iff {β cf ca α b_n p_n lam_n τ_n : ℝ}
    (hβ : 0 < β) (hca : 0 < ca) (hb : 0 ≤ b_n) (hp : 0 < p_n) (hlam : 0 < lam_n)
    (hτ : 0 ≤ τ_n) :
    let τ_star := optimalEvictionTimerItem β cf ca α b_n p_n lam_n
    evictionItemCost β cf ca b_n p_n lam_n τ_n + α * evictionItemOccupancy β b_n p_n τ_n =
      evictionItemCost β cf ca b_n p_n lam_n τ_star +
        α * evictionItemOccupancy β b_n p_n τ_star ↔
      τ_n = τ_star := by
  intro τ_star
  rw [← sub_eq_zero]
  exact (evictionItemLagrangian_sub_optimal_nonneg_and_eq_zero_iff
    (cf := cf) (α := α) hβ hca hb hp hlam hτ).2

/-! ### Canonical dual multiplier and KKT global constrained optimality -/

private lemma continuous_evictionAvgOccupancy_optimal {N : ℕ} {β cf ca : ℝ}
    {b p lam : Fin N → ℝ}
    (hβ : 0 < β) (hca : 0 < ca) (hb : ∀ n, 0 ≤ b n) (hp : ∀ n, 0 < p n)
    (hlam : ∀ n, 0 < lam n) :
    Continuous (fun α ↦
      evictionAvgOccupancy β b p (optimalEvictionTimer β cf ca α b p lam)) := by
  rw [funext fun α ↦ evictionAvgOccupancy_def β b p (optimalEvictionTimer β cf ca α b p lam)]
  refine continuous_sum_fin fun n ↦ ?_
  have hnum : Continuous (fun α ↦
      β * p n * optimalEvictionTimerItem β cf ca α (b n) (p n) (lam n)) :=
    continuous_const.mul (continuous_optimalEvictionTimerItem β cf ca (b n) (p n) (lam n))
  have hden_ne : ∀ α : ℝ,
      β * p n * optimalEvictionTimerItem β cf ca α (b n) (p n) (lam n) + 1 ≠ 0 := fun α ↦ by
    have hnn := optimalEvictionTimerItem_nonneg (cf := cf) (α := α) hβ hca (hb n) (hp n) (hlam n)
    have hmul : 0 ≤ β * p n * optimalEvictionTimerItem β cf ca α (b n) (p n) (lam n) :=
      mul_nonneg (mul_pos hβ (hp n)).le hnn
    linarith
  exact (hnum.div (hnum.add continuous_const) hden_ne).mul continuous_const

private lemma exists_nonneg_evictionAvgOccupancy_optimal_eq_zero {N : ℕ}
    (β cf ca : ℝ) (b p lam : Fin N → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧
      evictionAvgOccupancy β b p (optimalEvictionTimer β cf ca M b p lam) = 0 := by
  refine ⟨∑ m : Fin N, max (β * p m * cf) 0,
    Finset.sum_nonneg fun m _ ↦ le_max_right _ _, ?_⟩
  rw [evictionAvgOccupancy_def]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  have hle : β * p n * cf ≤ ∑ m : Fin N, max (β * p m * cf) 0 :=
    (le_max_left _ _).trans
      (Finset.single_le_sum (fun m _ ↦ le_max_right (β * p m * cf) 0) (Finset.mem_univ n))
  rw [optimalEvictionTimer_apply, optimalEvictionTimerItem_eq_zero_of_le hle,
    evictionItemOccupancy_zero_timer]

/-- Canonical dual multiplier `α* ≥ 0` for cache occupancy budget `B_tilde`, defined for
`0 ≤ B_tilde` as the infimum of nonnegative multipliers whose induced optimal eviction timers
satisfy the average occupancy constraint `B(τ*(α)) ≤ B_tilde` (and `0` if `B_tilde < 0`). -/
noncomputable def optimalDualMultiplier {N : ℕ} (β cf ca B_tilde : ℝ)
    (b p lam : Fin N → ℝ) : ℝ :=
  if 0 ≤ B_tilde then
    sInf {α : ℝ | 0 ≤ α ∧
      evictionAvgOccupancy β b p (optimalEvictionTimer β cf ca α b p lam) ≤ B_tilde}
  else 0

/-- Definitional expansion of `optimalDualMultiplier`. -/
theorem optimalDualMultiplier_def {N : ℕ} (β cf ca B_tilde : ℝ) (b p lam : Fin N → ℝ) :
    optimalDualMultiplier β cf ca B_tilde b p lam =
      if 0 ≤ B_tilde then
        sInf {α : ℝ | 0 ≤ α ∧
          evictionAvgOccupancy β b p (optimalEvictionTimer β cf ca α b p lam) ≤ B_tilde}
      else 0 :=
  rfl

private lemma optimalDualMultiplier_mem_feasible {N : ℕ} {β cf ca B_tilde : ℝ}
    {b p lam : Fin N → ℝ}
    (hβ : 0 < β) (hca : 0 < ca) (hb : ∀ n, 0 ≤ b n) (hp : ∀ n, 0 < p n)
    (hlam : ∀ n, 0 < lam n) (hB : 0 ≤ B_tilde) :
    optimalDualMultiplier β cf ca B_tilde b p lam ∈
      {α : ℝ | 0 ≤ α ∧
        evictionAvgOccupancy β b p (optimalEvictionTimer β cf ca α b p lam) ≤ B_tilde} := by
  rw [optimalDualMultiplier_def]
  simp only [hB, ↓reduceIte]
  set S : Set ℝ := {α : ℝ | 0 ≤ α ∧
    evictionAvgOccupancy β b p (optimalEvictionTimer β cf ca α b p lam) ≤ B_tilde}
  rcases exists_nonneg_evictionAvgOccupancy_optimal_eq_zero β cf ca b p lam with ⟨M, hM_nn, hM_eq⟩
  have hclosed : IsClosed S := isClosed_Ici.inter
    (isClosed_le (continuous_evictionAvgOccupancy_optimal hβ hca hb hp hlam) continuous_const)
  exact hclosed.csInf_mem ⟨M, hM_nn, by linarith⟩ ⟨0, fun α hα ↦ hα.1⟩

/-- The canonical dual multiplier `optimalDualMultiplier` is always nonnegative. -/
theorem optimalDualMultiplier_nonneg {N : ℕ} (β cf ca B_tilde : ℝ) (b p lam : Fin N → ℝ) :
    0 ≤ optimalDualMultiplier β cf ca B_tilde b p lam := by
  rw [optimalDualMultiplier_def]
  split_ifs
  · exact Real.sInf_nonneg fun α hα ↦ hα.1
  · exact le_rfl

/-- Primal feasibility of the optimal eviction timers evaluated at `optimalDualMultiplier` for any
nonnegative cache budget `B_tilde ≥ 0`. -/
theorem evictionAvgOccupancy_optimal_le {N : ℕ} {β cf ca B_tilde : ℝ}
    {b p lam : Fin N → ℝ}
    (hβ : 0 < β) (hca : 0 < ca) (hb : ∀ n, 0 ≤ b n) (hp : ∀ n, 0 < p n)
    (hlam : ∀ n, 0 < lam n) (hB : 0 ≤ B_tilde) :
    evictionAvgOccupancy β b p
      (optimalEvictionTimer β cf ca
        (optimalDualMultiplier β cf ca B_tilde b p lam) b p lam) ≤ B_tilde :=
  (optimalDualMultiplier_mem_feasible hβ hca hb hp hlam hB).2

/-- Complementary slackness of `optimalDualMultiplier` and its induced optimal eviction timers. -/
theorem optimalDualMultiplier_compl_slackness {N : ℕ} {β cf ca B_tilde : ℝ}
    {b p lam : Fin N → ℝ}
    (hβ : 0 < β) (hca : 0 < ca) (hb : ∀ n, 0 ≤ b n) (hp : ∀ n, 0 < p n)
    (hlam : ∀ n, 0 < lam n) (hB : 0 ≤ B_tilde) :
    optimalDualMultiplier β cf ca B_tilde b p lam *
      (evictionAvgOccupancy β b p
        (optimalEvictionTimer β cf ca
          (optimalDualMultiplier β cf ca B_tilde b p lam) b p lam) - B_tilde) = 0 := by
  set α_star := optimalDualMultiplier β cf ca B_tilde b p lam
  by_cases hα : α_star = 0
  · simp [hα]
  · have hα_pos : 0 < α_star :=
      lt_of_le_of_ne (optimalDualMultiplier_nonneg β cf ca B_tilde b p lam) (Ne.symm hα)
    have hle := evictionAvgOccupancy_optimal_le (cf := cf) hβ hca hb hp hlam hB
    suffices heq :
        evictionAvgOccupancy β b p (optimalEvictionTimer β cf ca α_star b p lam) = B_tilde by
      rw [heq, sub_self, mul_zero]
    by_contra hne
    have hlt : evictionAvgOccupancy β b p (optimalEvictionTimer β cf ca α_star b p lam) <
        B_tilde := lt_of_le_of_ne hle hne
    have hcont : ContinuousAt
        (fun α ↦ evictionAvgOccupancy β b p (optimalEvictionTimer β cf ca α b p lam)) α_star :=
      (continuous_evictionAvgOccupancy_optimal hβ hca hb hp hlam).continuousAt
    rw [Metric.continuousAt_iff] at hcont
    rcases hcont (B_tilde -
      evictionAvgOccupancy β b p (optimalEvictionTimer β cf ca α_star b p lam))
      (sub_pos.mpr hlt) with ⟨δ, hδ_pos, hδ⟩
    let α' := max (α_star - δ / 2) 0
    have hα'_lt : α' < α_star := max_lt (by linarith) hα_pos
    have hdist : dist α' α_star < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hα'_lt)]
      linarith [le_max_left (α_star - δ / 2) 0]
    have hval := hδ hdist
    rw [Real.dist_eq] at hval
    have hocc_le :
        evictionAvgOccupancy β b p (optimalEvictionTimer β cf ca α' b p lam) ≤ B_tilde := by
      linarith [(abs_lt.mp hval).2]
    have hcsInf : α_star ≤ α' := by
      dsimp [α_star]
      rw [optimalDualMultiplier_def]
      simp only [hB, ↓reduceIte]
      exact csInf_le ⟨0, fun α h ↦ h.1⟩ ⟨le_max_right _ _, hocc_le⟩
    linarith

/-- For a nonnegative cache budget `B_tilde`, `optimalDualMultiplier` vanishes if and only if
the unconstrained (`α = 0`) optimal timers already satisfy `evictionAvgOccupancy ≤ B_tilde`. -/
theorem optimalDualMultiplier_eq_zero_iff {N : ℕ} {β cf ca B_tilde : ℝ}
    {b p lam : Fin N → ℝ}
    (hβ : 0 < β) (hca : 0 < ca) (hb : ∀ n, 0 ≤ b n) (hp : ∀ n, 0 < p n)
    (hlam : ∀ n, 0 < lam n) (hB : 0 ≤ B_tilde) :
    optimalDualMultiplier β cf ca B_tilde b p lam = 0 ↔
      evictionAvgOccupancy β b p (optimalEvictionTimer β cf ca 0 b p lam) ≤ B_tilde := by
  constructor
  · intro hzero
    have hle := evictionAvgOccupancy_optimal_le (cf := cf) hβ hca hb hp hlam hB
    rwa [hzero] at hle
  · intro h0_feas
    have hnn := optimalDualMultiplier_nonneg β cf ca B_tilde b p lam
    have hle : optimalDualMultiplier β cf ca B_tilde b p lam ≤ 0 := by
      rw [optimalDualMultiplier_def]
      simp only [hB, ↓reduceIte]
      exact csInf_le ⟨0, fun α h ↦ h.1⟩ ⟨le_rfl, h0_feas⟩
    linarith

/-- Inverse monotonicity of `optimalDualMultiplier` with respect to the cache budget: larger
budgets `0 ≤ B₁ ≤ B₂` require smaller or equal dual multipliers. -/
theorem optimalDualMultiplier_antitone {N : ℕ} {β cf ca B₁ B₂ : ℝ}
    (b p lam : Fin N → ℝ) (hB₁ : 0 ≤ B₁) (hB : B₁ ≤ B₂) :
    optimalDualMultiplier β cf ca B₂ b p lam ≤ optimalDualMultiplier β cf ca B₁ b p lam := by
  have hB₂ : 0 ≤ B₂ := hB₁.trans hB
  rw [optimalDualMultiplier_def, optimalDualMultiplier_def]
  simp only [hB₁, hB₂, ↓reduceIte]
  rcases exists_nonneg_evictionAvgOccupancy_optimal_eq_zero β cf ca b p lam with ⟨M, hM_nn, hM_eq⟩
  exact csInf_le_csInf ⟨0, fun α h ↦ h.1⟩ ⟨M, hM_nn, by linarith⟩
    fun α hα ↦ ⟨hα.1, hα.2.trans hB⟩

/-- Uniqueness of the KKT dual multiplier for strictly positive cache budgets `B_tilde > 0`: any
`α ≥ 0` whose optimal eviction timers satisfy primal feasibility and complementary slackness
equals `optimalDualMultiplier`. -/
theorem optimalDualMultiplier_unique_of_pos {N : ℕ} {β cf ca B_tilde α : ℝ}
    {b p lam : Fin N → ℝ}
    (hβ : 0 < β) (hca : 0 < ca) (hb : ∀ n, 0 < b n) (hp : ∀ n, 0 < p n)
    (hlam : ∀ n, 0 < lam n) (hB : 0 < B_tilde) (hα : 0 ≤ α)
    (hfeas : evictionAvgOccupancy β b p (optimalEvictionTimer β cf ca α b p lam) ≤ B_tilde)
    (hcompl : α *
      (evictionAvgOccupancy β b p (optimalEvictionTimer β cf ca α b p lam) - B_tilde) = 0) :
    α = optimalDualMultiplier β cf ca B_tilde b p lam := by
  set α_star := optimalDualMultiplier β cf ca B_tilde b p lam
  have hB_nn : 0 ≤ B_tilde := hB.le
  have hstar_le : α_star ≤ α := by
    dsimp [α_star]
    rw [optimalDualMultiplier_def]
    simp only [hB_nn, ↓reduceIte]
    exact csInf_le ⟨0, fun x hx ↦ hx.1⟩ ⟨hα, hfeas⟩
  by_cases hα_zero : α = 0
  · linarith [optimalDualMultiplier_nonneg β cf ca B_tilde b p lam]
  · have hocc_eq :
        evictionAvgOccupancy β b p (optimalEvictionTimer β cf ca α b p lam) = B_tilde := by
      linarith [(mul_eq_zero.mp hcompl).resolve_left hα_zero]
    by_contra hne
    have hlt : α_star < α := lt_of_le_of_ne hstar_le (Ne.symm hne)
    have hexists_pos : ∃ n₀ : Fin N,
        0 < evictionItemOccupancy β (b n₀) (p n₀)
          (optimalEvictionTimer β cf ca α b p lam n₀) := by
      by_contra hall
      push Not at hall
      have hsum_nonpos :
          evictionAvgOccupancy β b p (optimalEvictionTimer β cf ca α b p lam) ≤ 0 := by
        rw [evictionAvgOccupancy_def]
        exact Finset.sum_nonpos fun n _ ↦ hall n
      linarith
    rcases hexists_pos with ⟨n₀, hn₀_occ⟩
    have hτ_n₀_pos : 0 < optimalEvictionTimer β cf ca α b p lam n₀ := by
      by_contra hle0
      push Not at hle0
      have heq0 := le_antisymm hle0
        (optimalEvictionTimer_nonneg hβ hca (fun n ↦ (hb n).le) hp hlam n₀)
      rw [heq0, evictionItemOccupancy_zero_timer] at hn₀_occ
      linarith
    have hα_lt_gain : α < β * p n₀ * cf :=
      (optimalEvictionTimerItem_pos_iff hβ hca (hb n₀) (hp n₀) (hlam n₀)).mp hτ_n₀_pos
    have hτ_strict :
        optimalEvictionTimer β cf ca α b p lam n₀ <
          optimalEvictionTimer β cf ca α_star b p lam n₀ :=
      strictAntiOn_optimalEvictionTimerItem hβ hca (hb n₀) (hp n₀) (hlam n₀)
        (Set.mem_Iic.mpr (hlt.trans hα_lt_gain).le) (Set.mem_Iic.mpr hα_lt_gain.le) hlt
    have hocc_strict :
        evictionItemOccupancy β (b n₀) (p n₀) (optimalEvictionTimer β cf ca α b p lam n₀) <
          evictionItemOccupancy β (b n₀) (p n₀)
            (optimalEvictionTimer β cf ca α_star b p lam n₀) :=
      strictMonoOn_evictionItemOccupancy hβ (hb n₀) (hp n₀)
        (optimalEvictionTimer_nonneg hβ hca (fun n ↦ (hb n).le) hp hlam n₀)
        (optimalEvictionTimer_nonneg hβ hca (fun n ↦ (hb n).le) hp hlam n₀) hτ_strict
    have hocc_le_all : ∀ n ∈ Finset.univ,
        evictionItemOccupancy β (b n) (p n) (optimalEvictionTimer β cf ca α b p lam n) ≤
          evictionItemOccupancy β (b n) (p n)
            (optimalEvictionTimer β cf ca α_star b p lam n) := fun n _ ↦
      monotoneOn_evictionItemOccupancy hβ.le (hb n).le (hp n).le
        (optimalEvictionTimer_nonneg hβ hca (fun m ↦ (hb m).le) hp hlam n)
        (optimalEvictionTimer_nonneg hβ hca (fun m ↦ (hb m).le) hp hlam n)
        (antitone_optimalEvictionTimerItem hβ hca (hb n).le (hp n) (hlam n) hlt.le)
    have hsum_lt :
        evictionAvgOccupancy β b p (optimalEvictionTimer β cf ca α b p lam) <
          evictionAvgOccupancy β b p (optimalEvictionTimer β cf ca α_star b p lam) :=
      Finset.sum_lt_sum hocc_le_all ⟨n₀, Finset.mem_univ n₀, hocc_strict⟩
    linarith [evictionAvgOccupancy_optimal_le (cf := cf) hβ hca (fun n ↦ (hb n).le) hp hlam hB_nn]

/-- KKT sufficiency for global constrained optimality: for any nonnegative multiplier `α_star ≥ 0`
whose optimal eviction timers `τ_star` satisfy complementary slackness, `τ_star` globally
minimizes `evictionAvgCost` over all nonnegative timer vectors `τ` with
`evictionAvgOccupancy β b p τ ≤ B_tilde`. -/
theorem evictionAvgCost_le_of_kkt {N : ℕ} {β cf ca B_tilde α_star : ℝ}
    {b p lam τ : Fin N → ℝ}
    (hβ : 0 < β) (hca : 0 < ca) (hb : ∀ n, 0 ≤ b n) (hp : ∀ n, 0 < p n)
    (hlam : ∀ n, 0 < lam n) (hα : 0 ≤ α_star)
    (hcompl : α_star *
      (evictionAvgOccupancy β b p (optimalEvictionTimer β cf ca α_star b p lam) - B_tilde) = 0)
    (hτ : ∀ n, 0 ≤ τ n) (hfeas : evictionAvgOccupancy β b p τ ≤ B_tilde) :
    evictionAvgCost β cf ca b p lam (optimalEvictionTimer β cf ca α_star b p lam) ≤
      evictionAvgCost β cf ca b p lam τ := by
  set τ_star := optimalEvictionTimer β cf ca α_star b p lam
  have hlag_sum :
      evictionAvgCost β cf ca b p lam τ_star + α_star * evictionAvgOccupancy β b p τ_star ≤
        evictionAvgCost β cf ca b p lam τ + α_star * evictionAvgOccupancy β b p τ := by
    rw [evictionAvgCost_def, evictionAvgCost_def, evictionAvgOccupancy_def,
      evictionAvgOccupancy_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun n _ ↦
      evictionItemLagrangian_ge_optimal hβ hca (hb n) (hp n) (hlam n) (hτ n)
  have hpen : α_star * evictionAvgOccupancy β b p τ ≤
      α_star * evictionAvgOccupancy β b p τ_star := by
    linarith [mul_le_mul_of_nonneg_left hfeas hα]
  linarith

/-- Strict global uniqueness of any KKT optimal eviction timer vector: equality of average cost
over the occupancy-constrained feasible region holds if and only if `τ` equals
`optimalEvictionTimer β cf ca α_star b p lam`. -/
theorem evictionAvgCost_eq_iff_of_kkt {N : ℕ} {β cf ca B_tilde α_star : ℝ}
    {b p lam τ : Fin N → ℝ}
    (hβ : 0 < β) (hca : 0 < ca) (hb : ∀ n, 0 ≤ b n) (hp : ∀ n, 0 < p n)
    (hlam : ∀ n, 0 < lam n) (hα : 0 ≤ α_star)
    (hcompl : α_star *
      (evictionAvgOccupancy β b p (optimalEvictionTimer β cf ca α_star b p lam) - B_tilde) = 0)
    (hτ : ∀ n, 0 ≤ τ n) (hfeas : evictionAvgOccupancy β b p τ ≤ B_tilde) :
    evictionAvgCost β cf ca b p lam τ =
        evictionAvgCost β cf ca b p lam (optimalEvictionTimer β cf ca α_star b p lam) ↔
      τ = optimalEvictionTimer β cf ca α_star b p lam := by
  set τ_star := optimalEvictionTimer β cf ca α_star b p lam
  constructor
  · intro hcost_eq
    have hpen : α_star * evictionAvgOccupancy β b p τ ≤
        α_star * evictionAvgOccupancy β b p τ_star := by
      linarith [mul_le_mul_of_nonneg_left hfeas hα]
    have hsum_le_item : ∀ n ∈ Finset.univ,
        evictionItemCost β cf ca (b n) (p n) (lam n) (τ_star n) +
          α_star * evictionItemOccupancy β (b n) (p n) (τ_star n) ≤
        evictionItemCost β cf ca (b n) (p n) (lam n) (τ n) +
          α_star * evictionItemOccupancy β (b n) (p n) (τ n) :=
      fun n _ ↦ evictionItemLagrangian_ge_optimal hβ hca (hb n) (hp n) (hlam n) (hτ n)
    have hsum_ge :
        (∑ n : Fin N, (evictionItemCost β cf ca (b n) (p n) (lam n) (τ n) +
          α_star * evictionItemOccupancy β (b n) (p n) (τ n))) ≤
        ∑ n : Fin N, (evictionItemCost β cf ca (b n) (p n) (lam n) (τ_star n) +
          α_star * evictionItemOccupancy β (b n) (p n) (τ_star n)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← evictionAvgCost_def, ← evictionAvgCost_def, ← evictionAvgOccupancy_def,
        ← evictionAvgOccupancy_def]
      linarith
    have hitem_eq := (Finset.sum_eq_sum_iff_of_le hsum_le_item).mp
      (le_antisymm (Finset.sum_le_sum hsum_le_item) hsum_ge)
    funext n
    exact (evictionItemLagrangian_eq_optimal_iff hβ hca (hb n) (hp n) (hlam n) (hτ n)).mp
      (hitem_eq n (Finset.mem_univ n)).symm
  · intro hτ_eq; rw [hτ_eq]

/-- Global constrained optimality of `optimalEvictionTimer` evaluated at `optimalDualMultiplier`:
for every nonnegative timer vector `τ` satisfying `evictionAvgOccupancy β b p τ ≤ B_tilde`, the
induced optimal eviction timer vector achieves less or equal total average cost. -/
theorem evictionAvgCost_optimal_le {N : ℕ} {β cf ca B_tilde : ℝ}
    {b p lam τ : Fin N → ℝ}
    (hβ : 0 < β) (hca : 0 < ca) (hb : ∀ n, 0 ≤ b n) (hp : ∀ n, 0 < p n)
    (hlam : ∀ n, 0 < lam n) (hB : 0 ≤ B_tilde) (hτ : ∀ n, 0 ≤ τ n)
    (hfeas : evictionAvgOccupancy β b p τ ≤ B_tilde) :
    evictionAvgCost β cf ca b p lam
      (optimalEvictionTimer β cf ca
        (optimalDualMultiplier β cf ca B_tilde b p lam) b p lam) ≤
      evictionAvgCost β cf ca b p lam τ :=
  evictionAvgCost_le_of_kkt hβ hca hb hp hlam
    (optimalDualMultiplier_nonneg β cf ca B_tilde b p lam)
    (optimalDualMultiplier_compl_slackness hβ hca hb hp hlam hB) hτ hfeas

/-- Strict global uniqueness of the constrained optimal eviction timer vector: a feasible
nonnegative timer vector `τ` achieves the optimal average cost if and only if it equals
`optimalEvictionTimer` at `optimalDualMultiplier`. -/
theorem evictionAvgCost_eq_optimal_iff {N : ℕ} {β cf ca B_tilde : ℝ}
    {b p lam τ : Fin N → ℝ}
    (hβ : 0 < β) (hca : 0 < ca) (hb : ∀ n, 0 ≤ b n) (hp : ∀ n, 0 < p n)
    (hlam : ∀ n, 0 < lam n) (hB : 0 ≤ B_tilde) (hτ : ∀ n, 0 ≤ τ n)
    (hfeas : evictionAvgOccupancy β b p τ ≤ B_tilde) :
    evictionAvgCost β cf ca b p lam τ =
        evictionAvgCost β cf ca b p lam
          (optimalEvictionTimer β cf ca
            (optimalDualMultiplier β cf ca B_tilde b p lam) b p lam) ↔
      τ = optimalEvictionTimer β cf ca
        (optimalDualMultiplier β cf ca B_tilde b p lam) b p lam :=
  evictionAvgCost_eq_iff_of_kkt hβ hca hb hp hlam
    (optimalDualMultiplier_nonneg β cf ca B_tilde b p lam)
    (optimalDualMultiplier_compl_slackness hβ hca hb hp hlam hB) hτ hfeas

/-! ### Unlimited cache capacity benchmark cost -/

/-- Closed-form optimal long-term average cost across `N` dynamic items when cache capacity is
unlimited (`α = 0`). -/
noncomputable def unlimitedOptimalCost {N : ℕ} (β cf ca : ℝ) (b p lam : Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, ca * lam n * (Real.sqrt (1 + 2 * b n * (β * p n / lam n) * (cf / ca)) - 1)

/-- Definitional expansion of `unlimitedOptimalCost`. -/
theorem unlimitedOptimalCost_def {N : ℕ} (β cf ca : ℝ) (b p lam : Fin N → ℝ) :
    unlimitedOptimalCost β cf ca b p lam =
      ∑ n : Fin N, ca * lam n * (Real.sqrt (1 + 2 * b n * (β * p n / lam n) * (cf / ca)) - 1) :=
  rfl

@[simp, grind =]
theorem unlimitedOptimalCost_zero_items (β cf ca : ℝ) (b p lam : Fin 0 → ℝ) :
    unlimitedOptimalCost β cf ca b p lam = 0 := by
  simp [unlimitedOptimalCost]

/-- Evaluating `evictionAvgCost` at the unconstrained (`α = 0`) optimal eviction timers yields the
closed-form `unlimitedOptimalCost`. -/
theorem evictionAvgCost_optimal_zero_eq_unlimitedOptimalCost {N : ℕ} {β cf ca : ℝ}
    {b p lam : Fin N → ℝ}
    (hβ : 0 < β) (hcf : 0 ≤ cf) (hca : 0 < ca) (hb : ∀ n, 0 ≤ b n)
    (hp : ∀ n, 0 < p n) (hlam : ∀ n, 0 < lam n) :
    evictionAvgCost β cf ca b p lam (optimalEvictionTimer β cf ca 0 b p lam) =
      unlimitedOptimalCost β cf ca b p lam := by
  rw [evictionAvgCost_def, unlimitedOptimalCost_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  set τ₀ := optimalEvictionTimerItem β cf ca 0 (b n) (p n) (lam n)
  have hbp : 0 < β * p n := mul_pos hβ (hp n)
  have hcalam : 0 < ca * lam n := mul_pos hca (hlam n)
  have hgain : 0 ≤ β * p n * cf - 0 := by
    linarith [mul_nonneg hbp.le hcf]
  have hrad_eq :
      1 + 2 * b n * max (β * p n * cf - 0) 0 / (ca * lam n) =
        1 + 2 * b n * (β * p n / lam n) * (cf / ca) := by
    rw [max_eq_left hgain]
    have hca_ne : ca ≠ 0 := hca.ne'
    have hlam_ne : lam n ≠ 0 := (hlam n).ne'
    field_simp; ring
  set s := Real.sqrt (1 + 2 * b n * (β * p n / lam n) * (cf / ca))
  have hge1 : 1 ≤ 1 + 2 * b n * (β * p n / lam n) * (cf / ca) := by
    rw [← hrad_eq, max_eq_left hgain]
    have hb_nn : 0 ≤ b n := hb n
    linarith [show 0 ≤ 2 * b n * (β * p n * cf - 0) / (ca * lam n) by positivity]
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (one_le_sqrt_of_one_le hge1)
  have hτ₀_eq : β * p n * τ₀ = s - 1 := by
    dsimp [τ₀]
    rw [optimalEvictionTimerItem_def, hrad_eq]
    exact mul_div_cancel₀ _ hbp.ne'
  have hs_sq : s ^ 2 = 1 + 2 * b n * (β * p n / lam n) * (cf / ca) :=
    Real.sq_sqrt (by linarith)
  have hF_eq : β * p n * b n * cf = (1 / 2) * ca * lam n * (s ^ 2 - 1) := by
    have hmul : ca * lam n * (s ^ 2 - 1) = 2 * β * p n * b n * cf := by
      rw [hs_sq]
      have hca_ne : ca ≠ 0 := hca.ne'
      have hlam_ne : lam n ≠ 0 := (hlam n).ne'
      field_simp; ring
    linarith
  have hd : 1 + β * p n * τ₀ = s := by linarith
  have hcost_form :
      evictionItemCost β cf ca (b n) (p n) (lam n) τ₀ =
        ((1 / 2) * ca * lam n * (β * p n * τ₀) ^ 2 + β * p n * b n * cf) /
          (1 + β * p n * τ₀) := by
    rw [evictionItemCost_def]; ring_nf
  change evictionItemCost β cf ca (b n) (p n) (lam n) τ₀ = ca * lam n * (s - 1)
  rw [hcost_form, hd, hτ₀_eq, hF_eq]
  field_simp; ring

/-- Global unconstrained lower bound: for every nonnegative timer vector `τ`,
`unlimitedOptimalCost` is less than or equal to `evictionAvgCost β cf ca b p lam τ`. -/
theorem unlimitedOptimalCost_le_evictionAvgCost {N : ℕ} {β cf ca : ℝ}
    {b p lam τ : Fin N → ℝ}
    (hβ : 0 < β) (hcf : 0 ≤ cf) (hca : 0 < ca) (hb : ∀ n, 0 ≤ b n)
    (hp : ∀ n, 0 < p n) (hlam : ∀ n, 0 < lam n) (hτ : ∀ n, 0 ≤ τ n) :
    unlimitedOptimalCost β cf ca b p lam ≤ evictionAvgCost β cf ca b p lam τ := by
  rw [← evictionAvgCost_optimal_zero_eq_unlimitedOptimalCost hβ hcf hca hb hp hlam,
    evictionAvgCost_def, evictionAvgCost_def]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  simpa using evictionItemLagrangian_ge_optimal (cf := cf) (α := 0)
    hβ hca (hb n) (hp n) (hlam n) (hτ n)

/-- Strict uniqueness of the unlimited-capacity optimal policy: a nonnegative timer vector `τ`
attains `unlimitedOptimalCost` if and only if `τ = optimalEvictionTimer β cf ca 0 b p lam`. -/
theorem evictionAvgCost_eq_unlimitedOptimalCost_iff {N : ℕ} {β cf ca : ℝ}
    {b p lam τ : Fin N → ℝ}
    (hβ : 0 < β) (hcf : 0 ≤ cf) (hca : 0 < ca) (hb : ∀ n, 0 ≤ b n)
    (hp : ∀ n, 0 < p n) (hlam : ∀ n, 0 < lam n) (hτ : ∀ n, 0 ≤ τ n) :
    evictionAvgCost β cf ca b p lam τ = unlimitedOptimalCost β cf ca b p lam ↔
      τ = optimalEvictionTimer β cf ca 0 b p lam := by
  rw [← evictionAvgCost_optimal_zero_eq_unlimitedOptimalCost hβ hcf hca hb hp hlam]
  constructor
  · intro heq
    rw [evictionAvgCost_def, evictionAvgCost_def] at heq
    have hle : ∀ n ∈ Finset.univ,
        evictionItemCost β cf ca (b n) (p n) (lam n)
          (optimalEvictionTimer β cf ca 0 b p lam n) ≤
        evictionItemCost β cf ca (b n) (p n) (lam n) (τ n) := fun n _ ↦ by
      simpa using evictionItemLagrangian_ge_optimal (cf := cf) (α := 0)
        hβ hca (hb n) (hp n) (hlam n) (hτ n)
    have hitem := (Finset.sum_eq_sum_iff_of_le hle).mp heq.symm
    funext n
    have hlag_iff := evictionItemLagrangian_eq_optimal_iff (cf := cf) (α := 0)
      hβ hca (hb n) (hp n) (hlam n) (hτ n)
    simp only [zero_mul, add_zero] at hlag_iff
    exact hlag_iff.mp (hitem n (Finset.mem_univ n)).symm
  · intro hτ_eq; rw [hτ_eq]

/-! ### Counterexamples for source statement discrepancies and active-constraint benchmark -/

/-- Counterexample on `N = 2` (`b = ![1, 1]`, `p = ![99 / 100, 1 / 100]`, `β = 10`,
`lam = ![1, 1]`, `cf = 1`, `ca = 1`, `B_tilde = 1 / 10`) demonstrating that:
(1) all standing positivity and probability-simplex assumptions hold;
(2) `α = 0` satisfies complementary slackness while violating primal cache feasibility; and
(3) every `α ≥ 0` whose induced timers satisfy `evictionAvgOccupancy ≤ B_tilde` (including
`optimalDualMultiplier`) forces the unclamped square-root radicand for item `1` to be strictly
negative. -/
theorem errata_negative_radicand_under_tight_cache :
    let b : Fin 2 → ℝ := ![1, 1]
    let p : Fin 2 → ℝ := ![99 / 100, 1 / 100]
    let β : ℝ := 10
    let lam : Fin 2 → ℝ := ![1, 1]
    let cf : ℝ := 1
    let ca : ℝ := 1
    let B_tilde : ℝ := 1 / 10
    (∀ n, 0 < b n) ∧ (∀ n, 0 < p n) ∧ (∑ n, p n = 1) ∧
      0 < β ∧ (∀ n, 0 < lam n) ∧ 0 < cf ∧ 0 < ca ∧ 0 < B_tilde ∧
      (0 : ℝ) * (evictionAvgOccupancy β b p (optimalEvictionTimer β cf ca 0 b p lam) -
        B_tilde) = 0 ∧
      B_tilde < evictionAvgOccupancy β b p (optimalEvictionTimer β cf ca 0 b p lam) ∧
      (∀ α : ℝ, 0 ≤ α →
        evictionAvgOccupancy β b p (optimalEvictionTimer β cf ca α b p lam) ≤ B_tilde →
        1 + 2 * b 1 * (β * p 1 * cf - α) / (ca * lam 1) < 0) ∧
      1 + 2 * b 1 *
        (β * p 1 * cf - optimalDualMultiplier β cf ca B_tilde b p lam) / (ca * lam 1) < 0 := by
  dsimp only
  have hb_pos := vec2_pos zero_lt_one zero_lt_one
  have hp_pos := vec2_pos (by norm_num : (0 : ℝ) < 99 / 100) (by norm_num : (0 : ℝ) < 1 / 100)
  have hlam_pos := vec2_pos zero_lt_one zero_lt_one
  have hrad_neg_of_feas : ∀ α : ℝ, 0 ≤ α →
      evictionAvgOccupancy 10 ![1, 1] ![99 / 100, 1 / 100]
        (optimalEvictionTimer 10 1 1 α ![1, 1] ![99 / 100, 1 / 100] ![1, 1]) ≤ 1 / 10 →
      1 + 2 * (![1, 1] : Fin 2 → ℝ) 1 *
        (10 * (![99 / 100, 1 / 100] : Fin 2 → ℝ) 1 * 1 - α) /
        (1 * (![1, 1] : Fin 2 → ℝ) 1) < 0 := by
    intro α _ hfeas
    by_contra hnot_lt
    push Not at hnot_lt
    have hα_le : α ≤ 3 / 5 := by norm_num at hnot_lt; linarith
    set R₀ : ℝ := 1 + 2 * 1 * max (10 * (99 / 100 : ℝ) * 1 - α) 0 / (1 * 1)
    have hR₀_ge : 14 / 5 ≤ R₀ := by
      dsimp [R₀]; rw [max_eq_left (by linarith)]; linarith
    have hsqrt_gt : 10 / 9 < Real.sqrt R₀ :=
      lt_sqrt_of_sq_lt (by linarith) (by linarith)
    have hτ₀_eq :
        10 * (99 / 100 : ℝ) *
          optimalEvictionTimer 10 1 1 α ![1, 1] ![99 / 100, 1 / 100] ![1, 1] 0 =
          Real.sqrt R₀ - 1 := by
      rw [optimalEvictionTimer_apply, optimalEvictionTimerItem_def]
      norm_num [R₀]; ring
    have hocc₀_gt :
        1 / 10 < evictionItemOccupancy 10 1 (99 / 100)
          (optimalEvictionTimer 10 1 1 α ![1, 1] ![99 / 100, 1 / 100] ![1, 1] 0) := by
      rw [evictionItemOccupancy_def, hτ₀_eq, show Real.sqrt R₀ - 1 + 1 = Real.sqrt R₀ by ring,
        mul_one, lt_div_iff₀ (by linarith)]
      linarith
    have hocc₁_nn :
        0 ≤ evictionItemOccupancy 10 1 (1 / 100)
          (optimalEvictionTimer 10 1 1 α ![1, 1] ![99 / 100, 1 / 100] ![1, 1] 1) :=
      evictionItemOccupancy_nonneg (by norm_num) (by norm_num) (by norm_num)
        (optimalEvictionTimer_nonneg (by norm_num) (by norm_num)
          (fun n ↦ (hb_pos n).le) hp_pos hlam_pos 1)
    rw [evictionAvgOccupancy_def, Fin.sum_univ_two] at hfeas
    norm_num at hfeas hocc₀_gt hocc₁_nn
    linarith
  have h0_infeas :
      1 / 10 < evictionAvgOccupancy 10 ![1, 1] ![99 / 100, 1 / 100]
        (optimalEvictionTimer 10 1 1 0 ![1, 1] ![99 / 100, 1 / 100] ![1, 1]) := by
    by_contra hle; push Not at hle
    have hneg := hrad_neg_of_feas 0 le_rfl hle
    norm_num at hneg
  have hopt_feas := evictionAvgOccupancy_optimal_le (β := 10) (cf := 1) (ca := 1)
    (B_tilde := 1 / 10) (b := ![1, 1]) (p := ![99 / 100, 1 / 100]) (lam := ![1, 1])
    (by norm_num) (by norm_num) (fun n ↦ (hb_pos n).le) hp_pos hlam_pos (by norm_num)
  refine ⟨hb_pos, hp_pos, by norm_num [Fin.sum_univ_two], by norm_num, hlam_pos, by norm_num,
    by norm_num, by norm_num, by ring, h0_infeas, hrad_neg_of_feas,
    hrad_neg_of_feas _ (optimalDualMultiplier_nonneg 10 1 1 (1 / 10)
      ![1, 1] ![99 / 100, 1 / 100] ![1, 1]) hopt_feas⟩

/-- Counterexample on `N = 2` with heterogeneous item sizes (`b = ![1, 4]`,
`p = ![1 / 2, 1 / 2]`, `β = 2`, `lam = ![1, 1]`, `cf = 2`, `ca = 1`, `B_tilde = 1 / 2`) showing
that all standing positivity and simplex assumptions hold, the timer vector `τ_alt = ![0, 1]`
satisfies the unweighted occupancy constraint `unweightedEvictionOccupancy β p τ_alt ≤ B_tilde`,
and for every `α : ℝ` whose timer vector `optimalEvictionTimer β cf ca α b p lam` satisfies that
unweighted occupancy constraint, `τ_alt` achieves strictly lower `evictionAvgCost`. Hence no
multiplier `α` makes `optimalEvictionTimer` optimal for the unweighted occupancy constraint. -/
theorem errata_unweighted_occupancy_optimizer_ne :
    let b : Fin 2 → ℝ := ![1, 4]
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let β : ℝ := 2
    let lam : Fin 2 → ℝ := ![1, 1]
    let cf : ℝ := 2
    let ca : ℝ := 1
    let B_tilde : ℝ := 1 / 2
    let τ_alt : Fin 2 → ℝ := ![0, 1]
    (∀ n, 0 < b n) ∧ (∀ n, 0 < p n) ∧ (∑ n, p n = 1) ∧
      0 < β ∧ (∀ n, 0 < lam n) ∧ 0 < cf ∧ 0 < ca ∧ 0 < B_tilde ∧
      (∀ n, 0 ≤ τ_alt n) ∧ unweightedEvictionOccupancy β p τ_alt ≤ B_tilde ∧
      (∀ α : ℝ,
        unweightedEvictionOccupancy β p (optimalEvictionTimer β cf ca α b p lam) ≤ B_tilde →
        evictionAvgCost β cf ca b p lam τ_alt <
          evictionAvgCost β cf ca b p lam (optimalEvictionTimer β cf ca α b p lam)) := by
  dsimp only
  refine ⟨vec2_pos zero_lt_one (by norm_num), vec2_pos (by norm_num) (by norm_num),
    by norm_num [Fin.sum_univ_two], by norm_num, vec2_pos zero_lt_one zero_lt_one, by norm_num,
    by norm_num, by norm_num, vec2_nonneg le_rfl zero_le_one,
    by norm_num [unweightedEvictionOccupancy, Fin.sum_univ_two], ?_⟩
  intro α hfeas
  set u : ℝ := max (2 - α) 0
  have hu_nn : 0 ≤ u := le_max_right _ _
  have hτ₀_eq :
      optimalEvictionTimer 2 2 1 α ![1, 4] ![1 / 2, 1 / 2] ![1, 1] 0 =
        Real.sqrt (1 + 2 * u) - 1 := by
    rw [optimalEvictionTimer_apply, optimalEvictionTimerItem_def]; norm_num [u]
  have hτ₁_eq :
      optimalEvictionTimer 2 2 1 α ![1, 4] ![1 / 2, 1 / 2] ![1, 1] 1 =
        Real.sqrt (1 + 8 * u) - 1 := by
    rw [optimalEvictionTimer_apply, optimalEvictionTimerItem_def]; norm_num [u]
  have hu_lt : u < 3 / 16 := by
    by_contra hu_ge; push Not at hu_ge
    have hs₀_gt : 7 / 6 < Real.sqrt (1 + 2 * u) :=
      lt_sqrt_of_sq_lt (by positivity) (by linarith)
    have hs₁_gt : 11 / 7 < Real.sqrt (1 + 8 * u) :=
      lt_sqrt_of_sq_lt (by positivity) (by linarith)
    have hocc₀ : 1 / 7 < (Real.sqrt (1 + 2 * u) - 1) / Real.sqrt (1 + 2 * u) :=
      (lt_div_iff₀ (by linarith)).mpr (by linarith)
    have hocc₁ : 4 / 11 < (Real.sqrt (1 + 8 * u) - 1) / Real.sqrt (1 + 8 * u) :=
      (lt_div_iff₀ (by linarith)).mpr (by linarith)
    have hunw :
        unweightedEvictionOccupancy 2 ![1 / 2, 1 / 2]
          (optimalEvictionTimer 2 2 1 α ![1, 4] ![1 / 2, 1 / 2] ![1, 1]) =
        (Real.sqrt (1 + 2 * u) - 1) / Real.sqrt (1 + 2 * u) +
          (Real.sqrt (1 + 8 * u) - 1) / Real.sqrt (1 + 8 * u) := by
      rw [unweightedEvictionOccupancy_def, Fin.sum_univ_two, hτ₀_eq, hτ₁_eq]; norm_num
    linarith
  have hs₀_lt : Real.sqrt (1 + 2 * u) < 6 / 5 :=
    sqrt_lt_of_lt_sq (by norm_num) (by positivity) (by linarith)
  have hs₁_lt : Real.sqrt (1 + 8 * u) < 8 / 5 :=
    sqrt_lt_of_lt_sq (by norm_num) (by positivity) (by linarith)
  have hs₀_ge1 := one_le_sqrt_of_one_le (by linarith : 1 ≤ 1 + 2 * u)
  have hs₁_ge1 := one_le_sqrt_of_one_le (by linarith : 1 ≤ 1 + 8 * u)
  have hcost_alt :
      evictionAvgCost 2 2 1 ![1, 4] ![1 / 2, 1 / 2] ![1, 1] ![0, 1] = 25 / 4 := by
    norm_num [evictionAvgCost, evictionItemCost, Fin.sum_univ_two]
  have hcost₀_gt :
      5 / 3 < evictionItemCost 2 2 1 1 (1 / 2) 1 (Real.sqrt (1 + 2 * u) - 1) := by
    rw [evictionItemCost_def,
      show 1 + 2 * (1 / 2 : ℝ) * (Real.sqrt (1 + 2 * u) - 1) = Real.sqrt (1 + 2 * u) by ring,
      lt_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (Real.sqrt (1 + 2 * u) - 1)]
  have hcost₁_gt :
      5 < evictionItemCost 2 2 1 4 (1 / 2) 1 (Real.sqrt (1 + 8 * u) - 1) := by
    rw [evictionItemCost_def,
      show 1 + 2 * (1 / 2 : ℝ) * (Real.sqrt (1 + 8 * u) - 1) = Real.sqrt (1 + 8 * u) by ring,
      lt_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (Real.sqrt (1 + 8 * u) - 1)]
  have hcost_α :
      evictionAvgCost 2 2 1 ![1, 4] ![1 / 2, 1 / 2] ![1, 1]
        (optimalEvictionTimer 2 2 1 α ![1, 4] ![1 / 2, 1 / 2] ![1, 1]) =
      evictionItemCost 2 2 1 1 (1 / 2) 1 (Real.sqrt (1 + 2 * u) - 1) +
        evictionItemCost 2 2 1 4 (1 / 2) 1 (Real.sqrt (1 + 8 * u) - 1) := by
    rw [evictionAvgCost_def, Fin.sum_univ_two, hτ₀_eq, hτ₁_eq]; norm_num
  linarith

/-- Non-degenerate intended-domain witness on `N = 2` (`b = ![1, 2]`, `p = ![3 / 5, 2 / 5]`,
`β = 5`, `lam = ![1, 2]`, `cf = 2`, `ca = 1`, `B_tilde = 1 / 2`) in the active constrained
regime: all standing assumptions hold, `optimalDualMultiplier` is strictly positive, the optimal
eviction timers bind the cache occupancy constraint with exact equality, and they uniquely
minimize `evictionAvgCost` over all feasible nonnegative timer vectors. -/
theorem intended_domain_kkt_witness :
    let b : Fin 2 → ℝ := ![1, 2]
    let p : Fin 2 → ℝ := ![3 / 5, 2 / 5]
    let β : ℝ := 5
    let lam : Fin 2 → ℝ := ![1, 2]
    let cf : ℝ := 2
    let ca : ℝ := 1
    let B_tilde : ℝ := 1 / 2
    let α_star := optimalDualMultiplier β cf ca B_tilde b p lam
    let τ_star := optimalEvictionTimer β cf ca α_star b p lam
    (∀ n, 0 < b n) ∧ (∀ n, 0 < p n) ∧ (∑ n, p n = 1) ∧
      0 < β ∧ (∀ n, 0 < lam n) ∧ 0 < cf ∧ 0 < ca ∧ 0 < B_tilde ∧
      0 < α_star ∧ evictionAvgOccupancy β b p τ_star = B_tilde ∧
      (∀ τ : Fin 2 → ℝ, (∀ n, 0 ≤ τ n) → evictionAvgOccupancy β b p τ ≤ B_tilde →
        evictionAvgCost β cf ca b p lam τ_star ≤ evictionAvgCost β cf ca b p lam τ) := by
  dsimp only
  have hb_pos := vec2_pos zero_lt_one zero_lt_two
  have hp_pos := vec2_pos (by norm_num : (0 : ℝ) < 3 / 5) (by norm_num : (0 : ℝ) < 2 / 5)
  have hlam_pos := vec2_pos zero_lt_one zero_lt_two
  set α_star := optimalDualMultiplier 5 2 1 (1 / 2) ![1, 2] ![3 / 5, 2 / 5] ![1, 2]
  set τ_star := optimalEvictionTimer 5 2 1 α_star ![1, 2] ![3 / 5, 2 / 5] ![1, 2]
  have h0_gt :
      1 / 2 < evictionAvgOccupancy 5 ![1, 2] ![3 / 5, 2 / 5]
        (optimalEvictionTimer 5 2 1 0 ![1, 2] ![3 / 5, 2 / 5] ![1, 2]) := by
    have hs₀ : 3 < Real.sqrt 13 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
    have hτ₀_eq :
        5 * (3 / 5 : ℝ) *
          optimalEvictionTimer 5 2 1 0 ![1, 2] ![3 / 5, 2 / 5] ![1, 2] 0 =
          Real.sqrt 13 - 1 := by
      rw [optimalEvictionTimer_apply, optimalEvictionTimerItem_def]; norm_num; ring
    have hocc₀ :
        1 / 2 < evictionItemOccupancy 5 1 (3 / 5)
          (optimalEvictionTimer 5 2 1 0 ![1, 2] ![3 / 5, 2 / 5] ![1, 2] 0) := by
      rw [evictionItemOccupancy_def, hτ₀_eq, show Real.sqrt 13 - 1 + 1 = Real.sqrt 13 by ring,
        mul_one, lt_div_iff₀ (by linarith)]
      linarith
    have hocc₁ :
        0 ≤ evictionItemOccupancy 5 2 (2 / 5)
          (optimalEvictionTimer 5 2 1 0 ![1, 2] ![3 / 5, 2 / 5] ![1, 2] 1) :=
      evictionItemOccupancy_nonneg (by norm_num) (by norm_num) (by norm_num)
        (optimalEvictionTimer_nonneg (by norm_num) (by norm_num)
          (fun n ↦ (hb_pos n).le) hp_pos hlam_pos 1)
    rw [evictionAvgOccupancy_def, Fin.sum_univ_two]
    norm_num at hocc₀ hocc₁ ⊢
    linarith
  have hα_ne : α_star ≠ 0 := fun h0 ↦ by
    have hle := (optimalDualMultiplier_eq_zero_iff (β := 5) (cf := 2) (ca := 1)
      (B_tilde := 1 / 2) (b := ![1, 2]) (p := ![3 / 5, 2 / 5]) (lam := ![1, 2])
      (by norm_num) (by norm_num) (fun n ↦ (hb_pos n).le) hp_pos hlam_pos (by norm_num)).mp h0
    linarith
  have hα_pos : 0 < α_star :=
    lt_of_le_of_ne (optimalDualMultiplier_nonneg 5 2 1 (1 / 2) ![1, 2] ![3 / 5, 2 / 5] ![1, 2])
      (Ne.symm hα_ne)
  have hcompl := optimalDualMultiplier_compl_slackness (β := 5) (cf := 2) (ca := 1)
    (B_tilde := 1 / 2) (b := ![1, 2]) (p := ![3 / 5, 2 / 5]) (lam := ![1, 2])
    (by norm_num) (by norm_num) (fun n ↦ (hb_pos n).le) hp_pos hlam_pos (by norm_num)
  have hocc_eq : evictionAvgOccupancy 5 ![1, 2] ![3 / 5, 2 / 5] τ_star = 1 / 2 := by
    linarith [(mul_eq_zero.mp hcompl).resolve_left hα_ne]
  exact ⟨hb_pos, hp_pos, by norm_num [Fin.sum_univ_two], by norm_num, hlam_pos, by norm_num,
    by norm_num, by norm_num, hα_pos, hocc_eq, fun τ hτ hfeas ↦
      evictionAvgCost_optimal_le (by norm_num) (by norm_num) (fun n ↦ (hb_pos n).le)
        hp_pos hlam_pos (by norm_num) hτ hfeas⟩

end Papers.arxiv_2402_17111

end
