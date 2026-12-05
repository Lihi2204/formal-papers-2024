module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Yixin Tao, László A. Végh,
   "Approximating Competitive Equilibrium by Nash Welfare", arXiv:2402.09994 (v3),
   https://arxiv.org/abs/2402.09994v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2402_09994.Utility

/-!
# Fisher Markets, Equilibria, Nash Welfare, and Gale Dual (`arxiv-2402.09994`, Section 2)

Formalization of Fisher market instances, feasible allocations, competitive equilibria,
`α`-demand-approximate competitive equilibria, `β`-envy-freeness, thrifty competitive equilibria,
Pareto efficiency, weighted Nash welfare, the Eisenberg--Gale convex program, the Lagrangian Gale
dual objective, and concrete non-vacuity benchmarks.

## Main declarations

- **Fisher market model and feasibility**: `FisherMarket`, `IsFeasibleAllocation`.
- **Equilibrium concepts and fairness**: `FisherMarket.IsCompetitiveEquilibrium`,
  `FisherMarket.IsApproxCompetitiveEquilibrium`, `FisherMarket.IsBetaEnvyFree`,
  `approx_envy_free_of_isApproxCompetitiveEquilibrium`,
  `FisherMarket.IsThriftyCompetitiveEquilibrium`,
  `pareto_efficient_of_isThriftyCompetitiveEquilibrium`,
  `isThriftyCompetitiveEquilibrium_iff_isCompetitiveEquilibrium_of_isNonSatiable`.
- **Nash welfare, Eisenberg--Gale program, and Gale dual**: `FisherMarket.nashWelfare`,
  `nashWelfare_nonneg`, `nashWelfare_pos`, `FisherMarket.IsMaxNashWelfare`,
  `FisherMarket.egLogObj`, `FisherMarket.IsEGOptimal`, `exists_feasibleAllocation_pos`,
  `isMaxNashWelfare_iff_isEGOptimal`, `FisherMarket.galeDualDomain`,
  `FisherMarket.galeDualFun`, `FisherMarket.IsGalePrice`.
- **Non-vacuity witnesses**: `linearUtility`, `isUtilityFun_linearUtility`,
  `isNonSatiable_linearUtility`, `hasSequentialDemandAttainment_linearUtility`,
  `exampleFisherMarket`, `exampleFisherMarket_isCompetitiveEquilibrium`,
  `exists_isUtilityFun_isNonSatiable_zero_mem_galePriceDomain`.

## Source correspondence

- `setting.tex`, Section `\label{sec:prelim}`:
  lines 120--167 (`\label{def:approx-market-eq}`, `FisherMarket`, `IsFeasibleAllocation`,
  `IsCompetitiveEquilibrium`, `IsApproxCompetitiveEquilibrium`, `IsBetaEnvyFree`,
  `approx_envy_free_of_isApproxCompetitiveEquilibrium`, `IsThriftyCompetitiveEquilibrium`,
  `pareto_efficient_of_isThriftyCompetitiveEquilibrium`,
  `isThriftyCompetitiveEquilibrium_iff_isCompetitiveEquilibrium_of_isNonSatiable`);
  lines 169--197 (`\eqref{def:log-NSW}`, `\eqref{eq:Gale-dual-function}`, `\eqref{eq:Gale-dual}`,
  `nashWelfare`, `IsMaxNashWelfare`, `egLogObj`, `IsEGOptimal`, `exists_feasibleAllocation_pos`,
  `isMaxNashWelfare_iff_isEGOptimal`, `galeDualDomain`, `galeDualFun`, `IsGalePrice`).

## Formalization notes

- `setting.tex` (`arXiv:2402.09994v3`, lines 33--35, 51--52):
  `exists_isUtilityFun_isNonSatiable_zero_mem_galePriceDomain` exhibits $u(x) = x_0 / (x_0 + 1)$
  on $\mathrm{Fin}\ 1$, which is continuous, non-satiable, and satisfies
  `HasSequentialDemandAttainmentPos` ($b > 0$) with $\mathbf{0} \in \mathrm{pdom}(u)$.
- `IsApproxCompetitiveEquilibrium`, `IsBetaEnvyFree`, and `IsEGOptimal` avoid totalized `/ 0` and
  `Real.log 0 = 0` defaults via multiplicative inequalities and explicit `0 < FM.u i (y i)` guards.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2402_09994

/-! ### Fisher markets, competitive equilibria, Nash welfare, and Gale dual -/

/-- A Fisher market instance with finite agent set `A`, finite divisible good set `M`, utility
functions `u`, and strictly positive budgets `b`. -/
@[ext]
structure FisherMarket (A M : Type*) [Fintype A] [Fintype M] where
  /-- Utility function of each agent `i : A`. -/
  u : A → (M → ℝ) → ℝ
  /-- Strictly positive budget of each agent `i : A`. -/
  b : A → ℝ
  /-- Each agent's utility function satisfies `IsUtilityFun`. -/
  u_util : ∀ i, IsUtilityFun (u i)
  /-- Each agent's budget is strictly positive. -/
  b_pos : ∀ i, 0 < b i

instance instIsUtilityFunFisherMarket {A M : Type*} [Fintype A] [Fintype M]
    (FM : FisherMarket A M) (i : A) : IsUtilityFun (FM.u i) :=
  FM.u_util i

section Feasible

variable {A M : Type*} [Fintype A]

/-- An allocation `x : A → M → ℝ` is feasible if every bundle is nonnegative and no good
exceeds unit total supply. -/
def IsFeasibleAllocation (x : A → M → ℝ) : Prop :=
  (∀ i, x i ∈ nonnegOrthant M) ∧ ∀ j, ∑ i, x i j ≤ 1

theorem isFeasibleAllocation_def (x : A → M → ℝ) :
    IsFeasibleAllocation x = ((∀ i, x i ∈ nonnegOrthant M) ∧ ∀ j, ∑ i, x i j ≤ 1) := rfl

@[simp, grind =]
theorem isFeasibleAllocation_iff {x : A → M → ℝ} :
    IsFeasibleAllocation x ↔ (∀ i, x i ∈ nonnegOrthant M) ∧ ∀ j, ∑ i, x i j ≤ 1 := Iff.rfl

end Feasible

section MarketDefs

variable {A M : Type*} [Fintype A] [Fintype M]

/-- An allocation `x` and nonnegative price vector `p` form a competitive equilibrium if every
agent receives an optimal bundle in their demand set, no good is oversold, and every positively
priced good clears completely. -/
def FisherMarket.IsCompetitiveEquilibrium (FM : FisherMarket A M) (x : A → M → ℝ) (p : M → ℝ) :
    Prop :=
  p ∈ nonnegOrthant M ∧ (∀ i, x i ∈ demandSet (FM.u i) p (FM.b i)) ∧
    (∀ j, ∑ i, x i j ≤ 1) ∧ ∀ j, 0 < p j → ∑ i, x i j = 1

theorem isCompetitiveEquilibrium_def (FM : FisherMarket A M) (x : A → M → ℝ) (p : M → ℝ) :
    FM.IsCompetitiveEquilibrium x p =
      (p ∈ nonnegOrthant M ∧ (∀ i, x i ∈ demandSet (FM.u i) p (FM.b i)) ∧
        (∀ j, ∑ i, x i j ≤ 1) ∧ ∀ j, 0 < p j → ∑ i, x i j = 1) := rfl

@[simp, grind =]
theorem isCompetitiveEquilibrium_iff {FM : FisherMarket A M} {x : A → M → ℝ} {p : M → ℝ} :
    FM.IsCompetitiveEquilibrium x p ↔
      p ∈ nonnegOrthant M ∧ (∀ i, x i ∈ demandSet (FM.u i) p (FM.b i)) ∧
        (∀ j, ∑ i, x i j ≤ 1) ∧ ∀ j, 0 < p j → ∑ i, x i j = 1 := Iff.rfl

/-- The allocation of a competitive equilibrium is feasible. -/
theorem FisherMarket.IsCompetitiveEquilibrium.isFeasibleAllocation {FM : FisherMarket A M}
    {x : A → M → ℝ} {p : M → ℝ} (hce : FM.IsCompetitiveEquilibrium x p) :
    IsFeasibleAllocation x := ⟨fun i => (hce.2.1 i).1, hce.2.2.1⟩

/-- An allocation `x` and nonnegative price vector `p` form an `α`-demand-approximate competitive
equilibrium (`α ≥ 1`) if every agent's bundle is budget-feasible and achieves at least `1 / α`
of every budget-feasible bundle's utility, no good is oversold, and positive-price goods clear. -/
def FisherMarket.IsApproxCompetitiveEquilibrium (FM : FisherMarket A M) (α : ℝ)
    (x : A → M → ℝ) (p : M → ℝ) : Prop :=
  1 ≤ α ∧ p ∈ nonnegOrthant M ∧
    (∀ i, x i ∈ nonnegOrthant M ∧ p ⬝ᵥ x i ≤ FM.b i ∧
      ∀ y ∈ nonnegOrthant M, p ⬝ᵥ y ≤ FM.b i → FM.u i y ≤ α * FM.u i (x i)) ∧
    (∀ j, ∑ i, x i j ≤ 1) ∧ ∀ j, 0 < p j → ∑ i, x i j = 1

theorem isApproxCompetitiveEquilibrium_def (FM : FisherMarket A M) (α : ℝ)
    (x : A → M → ℝ) (p : M → ℝ) :
    FM.IsApproxCompetitiveEquilibrium α x p =
      (1 ≤ α ∧ p ∈ nonnegOrthant M ∧
        (∀ i, x i ∈ nonnegOrthant M ∧ p ⬝ᵥ x i ≤ FM.b i ∧
          ∀ y ∈ nonnegOrthant M, p ⬝ᵥ y ≤ FM.b i → FM.u i y ≤ α * FM.u i (x i)) ∧
        (∀ j, ∑ i, x i j ≤ 1) ∧ ∀ j, 0 < p j → ∑ i, x i j = 1) := rfl

@[simp, grind =]
theorem isApproxCompetitiveEquilibrium_iff {FM : FisherMarket A M} {α : ℝ}
    {x : A → M → ℝ} {p : M → ℝ} :
    FM.IsApproxCompetitiveEquilibrium α x p ↔
      1 ≤ α ∧ p ∈ nonnegOrthant M ∧
        (∀ i, x i ∈ nonnegOrthant M ∧ p ⬝ᵥ x i ≤ FM.b i ∧
          ∀ y ∈ nonnegOrthant M, p ⬝ᵥ y ≤ FM.b i → FM.u i y ≤ α * FM.u i (x i)) ∧
        (∀ j, ∑ i, x i j ≤ 1) ∧ ∀ j, 0 < p j → ∑ i, x i j = 1 := Iff.rfl

theorem isApproxCompetitiveEquilibrium_one_iff {FM : FisherMarket A M}
    {x : A → M → ℝ} {p : M → ℝ} :
    FM.IsApproxCompetitiveEquilibrium 1 x p ↔ FM.IsCompetitiveEquilibrium x p := by simp

/-- An allocation `x` is `β`-envy-free if every agent `i` values their own bundle at least
`1 / β` times the bundle of any other agent `k` (expressed as `FM.u i (x k) ≤ β * FM.u i (x i)`).
-/
def FisherMarket.IsBetaEnvyFree (FM : FisherMarket A M) (β : ℝ) (x : A → M → ℝ) : Prop :=
  (∀ i, x i ∈ nonnegOrthant M) ∧ ∀ i k, FM.u i (x k) ≤ β * FM.u i (x i)

theorem isBetaEnvyFree_def (FM : FisherMarket A M) (β : ℝ) (x : A → M → ℝ) :
    FM.IsBetaEnvyFree β x =
      ((∀ i, x i ∈ nonnegOrthant M) ∧ ∀ i k, FM.u i (x k) ≤ β * FM.u i (x i)) := rfl

@[simp, grind =]
theorem isBetaEnvyFree_iff {FM : FisherMarket A M} {β : ℝ} {x : A → M → ℝ} :
    FM.IsBetaEnvyFree β x ↔
      (∀ i, x i ∈ nonnegOrthant M) ∧ ∀ i k, FM.u i (x k) ≤ β * FM.u i (x i) := Iff.rfl

/-- When all agents have equal budgets, any `α`-demand-approximate competitive equilibrium
allocation is `α`-envy-free. -/
theorem approx_envy_free_of_isApproxCompetitiveEquilibrium {FM : FisherMarket A M} {α : ℝ}
    {x : A → M → ℝ} {p : M → ℝ} (hce : FM.IsApproxCompetitiveEquilibrium α x p)
    (hb : ∀ i k, FM.b i = FM.b k) : FM.IsBetaEnvyFree α x :=
  ⟨fun i => (hce.2.2.1 i).1, fun i k =>
    (hce.2.2.1 i).2.2 (x k) (hce.2.2.1 k).1 ((hb k i) ▸ (hce.2.2.1 k).2.1)⟩

/-- A competitive equilibrium `(x, p)` is thrifty if every agent's bundle `x i` minimizes
expenditure `p ⬝ᵥ ·` among all utility-maximizing bundles in `demandSet (FM.u i) p (FM.b i)`. -/
def FisherMarket.IsThriftyCompetitiveEquilibrium (FM : FisherMarket A M)
    (x : A → M → ℝ) (p : M → ℝ) : Prop :=
  FM.IsCompetitiveEquilibrium x p ∧
    ∀ i, ∀ z ∈ demandSet (FM.u i) p (FM.b i), p ⬝ᵥ x i ≤ p ⬝ᵥ z

theorem isThriftyCompetitiveEquilibrium_def (FM : FisherMarket A M)
    (x : A → M → ℝ) (p : M → ℝ) :
    FM.IsThriftyCompetitiveEquilibrium x p =
      (FM.IsCompetitiveEquilibrium x p ∧
        ∀ i, ∀ z ∈ demandSet (FM.u i) p (FM.b i), p ⬝ᵥ x i ≤ p ⬝ᵥ z) := rfl

@[simp, grind =]
theorem isThriftyCompetitiveEquilibrium_iff {FM : FisherMarket A M}
    {x : A → M → ℝ} {p : M → ℝ} :
    FM.IsThriftyCompetitiveEquilibrium x p ↔
      FM.IsCompetitiveEquilibrium x p ∧
        ∀ i, ∀ z ∈ demandSet (FM.u i) p (FM.b i), p ⬝ᵥ x i ≤ p ⬝ᵥ z := Iff.rfl

/-- Every thrifty competitive equilibrium is Pareto efficient: no feasible allocation `y` can
give all agents at least their equilibrium utility and strictly improve any agent. -/
theorem pareto_efficient_of_isThriftyCompetitiveEquilibrium {FM : FisherMarket A M}
    {x : A → M → ℝ} {p : M → ℝ} (htce : FM.IsThriftyCompetitiveEquilibrium x p)
    {y : A → M → ℝ} (hy : IsFeasibleAllocation y) (hle : ∀ i, FM.u i (x i) ≤ FM.u i (y i)) :
    ∀ i, FM.u i (y i) = FM.u i (x i) := by
  rcases htce with ⟨⟨hp_nn, hx_dem, _, hp_clear⟩, hx_thrifty⟩
  by_contra hne; push Not at hne; obtain ⟨i₀, hi₀⟩ := hne
  have hi₀_lt : FM.u i₀ (x i₀) < FM.u i₀ (y i₀) := lt_of_le_of_ne (hle i₀) (Ne.symm hi₀)
  have hcost_le : ∀ i, p ⬝ᵥ x i ≤ p ⬝ᵥ y i := by
    intro i; by_contra hlt; push Not at hlt
    have hy_dem : y i ∈ demandSet (FM.u i) p (FM.b i) :=
      ⟨hy.1 i, le_trans hlt.le (hx_dem i).2.1,
        fun z hz_nn hz_b => le_trans ((hx_dem i).2.2 z hz_nn hz_b) (hle i)⟩
    exact absurd (hx_thrifty i (y i) hy_dem) (not_le_of_gt hlt)
  have hi₀_cost : p ⬝ᵥ x i₀ < p ⬝ᵥ y i₀ := by
    by_contra hle_cost; push Not at hle_cost
    exact absurd ((hx_dem i₀).2.2 (y i₀) (hy.1 i₀) (le_trans hle_cost (hx_dem i₀).2.1))
      (not_le_of_gt hi₀_lt)
  have hsum_lt : ∑ i, p ⬝ᵥ x i < ∑ i, p ⬝ᵥ y i :=
    Finset.sum_lt_sum (fun i _ => hcost_le i) ⟨i₀, Finset.mem_univ i₀, hi₀_cost⟩
  have hsum_x : ∑ i, p ⬝ᵥ x i = ∑ j, p j := by
    simp_rw [dotProduct]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
    rcases eq_or_lt_of_le (hp_nn j) with hp0 | hp_pos
    · simp [← hp0]
    · rw [hp_clear j hp_pos, mul_one]
  have hsum_y : ∑ i, p ⬝ᵥ y i ≤ ∑ j, p j := by
    simp_rw [dotProduct]; rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.mul_sum]; exact mul_le_of_le_one_right (hp_nn j) (hy.2 j)
  linarith

/-- When all agents have non-satiable utility functions, competitive equilibria and thrifty
competitive equilibria coincide. -/
theorem isThriftyCompetitiveEquilibrium_iff_isCompetitiveEquilibrium_of_isNonSatiable
    (FM : FisherMarket A M) (hns : ∀ i, IsNonSatiable (FM.u i))
    {x : A → M → ℝ} {p : M → ℝ} :
    FM.IsThriftyCompetitiveEquilibrium x p ↔ FM.IsCompetitiveEquilibrium x p := by
  refine ⟨fun h => h.1, fun hce => ⟨hce, fun i z hz => ?_⟩⟩
  rw [(hns i).dotProduct_eq_of_mem_demandSet (hce.2.1 i),
    (hns i).dotProduct_eq_of_mem_demandSet hz]

/-! ### Nash welfare, Eisenberg--Gale program, and Gale dual -/

/-- The weighted Nash welfare of an allocation `x : A → M → ℝ`. -/
noncomputable def FisherMarket.nashWelfare (FM : FisherMarket A M) (x : A → M → ℝ) : ℝ :=
  (∏ i, FM.u i (x i) ^ FM.b i) ^ (1 / ∑ i, FM.b i)

theorem nashWelfare_def (FM : FisherMarket A M) (x : A → M → ℝ) :
    FM.nashWelfare x = (∏ i, FM.u i (x i) ^ FM.b i) ^ (1 / ∑ i, FM.b i) := rfl

/-- Nash welfare is nonnegative for any nonnegative allocation. -/
theorem nashWelfare_nonneg (FM : FisherMarket A M) {x : A → M → ℝ}
    (hx : ∀ i, x i ∈ nonnegOrthant M) : 0 ≤ FM.nashWelfare x :=
  Real.rpow_nonneg
    (Finset.prod_nonneg fun i _ => Real.rpow_nonneg ((FM.u_util i).nonneg (hx i)) _) _

/-- Nash welfare is strictly positive whenever every agent receives strictly positive utility. -/
theorem nashWelfare_pos (FM : FisherMarket A M) {x : A → M → ℝ}
    (hx : ∀ i, 0 < FM.u i (x i)) : 0 < FM.nashWelfare x :=
  Real.rpow_pos_of_pos (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hx i) _) _

/-- An allocation `y` maximizes weighted Nash welfare if it is feasible and attains the maximum
weighted Nash welfare among all feasible allocations. -/
def FisherMarket.IsMaxNashWelfare (FM : FisherMarket A M) (y : A → M → ℝ) : Prop :=
  IsFeasibleAllocation y ∧ ∀ z, IsFeasibleAllocation z → FM.nashWelfare z ≤ FM.nashWelfare y

theorem isMaxNashWelfare_def (FM : FisherMarket A M) (y : A → M → ℝ) :
    FM.IsMaxNashWelfare y =
      (IsFeasibleAllocation y ∧
        ∀ z, IsFeasibleAllocation z → FM.nashWelfare z ≤ FM.nashWelfare y) := rfl

@[simp, grind =]
theorem isMaxNashWelfare_iff {FM : FisherMarket A M} {y : A → M → ℝ} :
    FM.IsMaxNashWelfare y ↔
      IsFeasibleAllocation y ∧
        ∀ z, IsFeasibleAllocation z → FM.nashWelfare z ≤ FM.nashWelfare y := Iff.rfl

/-- The Eisenberg--Gale logarithmic objective `∑ i, b i * log (u i (y i))` (evaluated on
allocations with `∀ i, 0 < u i (y i)`). -/
noncomputable def FisherMarket.egLogObj (FM : FisherMarket A M) (y : A → M → ℝ) : ℝ :=
  ∑ i, FM.b i * Real.log (FM.u i (y i))

theorem egLogObj_def (FM : FisherMarket A M) (y : A → M → ℝ) :
    FM.egLogObj y = ∑ i, FM.b i * Real.log (FM.u i (y i)) := rfl

/-- An allocation `y` is optimal for the Eisenberg--Gale convex program if it is feasible, gives
every agent strictly positive utility (guarding `Real.log`), and maximizes `egLogObj` among all
feasible allocations with strictly positive utilities. -/
def FisherMarket.IsEGOptimal (FM : FisherMarket A M) (y : A → M → ℝ) : Prop :=
  IsFeasibleAllocation y ∧ (∀ i, 0 < FM.u i (y i)) ∧
    ∀ z, IsFeasibleAllocation z → (∀ i, 0 < FM.u i (z i)) → FM.egLogObj z ≤ FM.egLogObj y

theorem isEGOptimal_def (FM : FisherMarket A M) (y : A → M → ℝ) :
    FM.IsEGOptimal y =
      (IsFeasibleAllocation y ∧ (∀ i, 0 < FM.u i (y i)) ∧
        ∀ z, IsFeasibleAllocation z → (∀ i, 0 < FM.u i (z i)) →
          FM.egLogObj z ≤ FM.egLogObj y) := rfl

@[simp, grind =]
theorem isEGOptimal_iff {FM : FisherMarket A M} {y : A → M → ℝ} :
    FM.IsEGOptimal y ↔
      IsFeasibleAllocation y ∧ (∀ i, 0 < FM.u i (y i)) ∧
        ∀ z, IsFeasibleAllocation z → (∀ i, 0 < FM.u i (z i)) →
          FM.egLogObj z ≤ FM.egLogObj y := Iff.rfl

/-- Existence of a Slater-feasible allocation giving every agent strictly positive utility. -/
theorem exists_feasibleAllocation_pos (FM : FisherMarket A M) :
    ∃ x, IsFeasibleAllocation x ∧ ∀ i, 0 < FM.u i (x i) := by
  by_cases hA : Nonempty A
  · choose z hz_nn hz_pos using fun i => (FM.u_util i).exists_pos
    set n : ℝ := (Fintype.card A : ℝ)
    have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    set s : A → ℝ := fun i => max 1 (∑ j, z i j)
    have hs_pos : ∀ i, 0 < s i := fun i => lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    set t : A → ℝ := fun i => 1 / (n * s i)
    have ht_pos : ∀ i, 0 < t i := fun i => div_pos zero_lt_one (mul_pos hn_pos (hs_pos i))
    refine ⟨fun i => t i • z i, ⟨fun i => smul_mem_nonnegOrthant (ht_pos i).le (hz_nn i), ?_⟩,
      fun i => (FM.u_util i).pos_of_pos_smul (hz_nn i) (ht_pos i) (hz_pos i)⟩
    intro j
    have hterm : ∀ i, (t i • z i) j ≤ 1 / n := by
      intro i
      have hzj : z i j ≤ s i :=
        le_trans (Finset.single_le_sum (fun k _ => hz_nn i k) (Finset.mem_univ j))
          (le_max_right 1 _)
      simp only [Pi.smul_apply, smul_eq_mul, t]
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (mul_pos hn_pos (hs_pos i)) hn_pos]
      nlinarith
    calc ∑ i : A, (t i • z i) j ≤ ∑ _i : A, (1 / n) := Finset.sum_le_sum fun i _ => hterm i
      _ = 1 := by simp [n, hn_pos.ne']
  · rw [not_nonempty_iff] at hA
    exact ⟨fun i => isEmptyElim i,
      ⟨fun i => isEmptyElim i, fun _ => by simp⟩, fun i => isEmptyElim i⟩

private lemma log_nashWelfare_eq (FM : FisherMarket A M) {x : A → M → ℝ}
    (hx : ∀ i, 0 < FM.u i (x i)) :
    Real.log (FM.nashWelfare x) = (1 / ∑ i, FM.b i) * FM.egLogObj x := by
  have hprod_pos : 0 < ∏ i, FM.u i (x i) ^ FM.b i :=
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hx i) _
  rw [nashWelfare_def, Real.log_rpow hprod_pos,
    Real.log_prod fun i _ => (Real.rpow_pos_of_pos (hx i) _).ne']
  congr 1; refine Finset.sum_congr rfl fun i _ => Real.log_rpow (hx i) (FM.b i)

private lemma nashWelfare_eq_zero_of_exists_zero [Nonempty A] (FM : FisherMarket A M)
    {x : A → M → ℝ} (hx0 : ∃ i, FM.u i (x i) = 0) : FM.nashWelfare x = 0 := by
  obtain ⟨i₀, hi₀⟩ := hx0
  have hprod : ∏ i, FM.u i (x i) ^ FM.b i = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hi₀, Real.zero_rpow (FM.b_pos i₀).ne'])
  have hexp_ne : (1 / ∑ i, FM.b i) ≠ 0 :=
    one_div_ne_zero (Finset.sum_pos (fun i _ => FM.b_pos i) Finset.univ_nonempty).ne'
  rw [nashWelfare_def, hprod, Real.zero_rpow hexp_ne]

/-- Weighted Nash welfare maximization and Eisenberg--Gale optimality are equivalent. -/
theorem isMaxNashWelfare_iff_isEGOptimal (FM : FisherMarket A M) {y : A → M → ℝ} :
    FM.IsMaxNashWelfare y ↔ FM.IsEGOptimal y := by
  by_cases hA : Nonempty A
  · have hB_pos : 0 < ∑ i, FM.b i :=
      Finset.sum_pos (fun i _ => FM.b_pos i) Finset.univ_nonempty
    have hB_inv_pos : 0 < 1 / ∑ i, FM.b i := one_div_pos.mpr hB_pos
    constructor
    · rintro ⟨hy_feas, hy_max⟩
      obtain ⟨x_pos, hx_feas, hx_pos⟩ := exists_feasibleAllocation_pos FM
      have hy_pos : ∀ i, 0 < FM.u i (y i) := by
        intro i; by_contra hle; push Not at hle
        have hy0 : FM.u i (y i) = 0 := le_antisymm hle ((FM.u_util i).nonneg (hy_feas.1 i))
        have hle_nw := hy_max x_pos hx_feas
        rw [nashWelfare_eq_zero_of_exists_zero FM ⟨i, hy0⟩] at hle_nw
        exact absurd (nashWelfare_pos FM hx_pos) (not_lt_of_ge hle_nw)
      refine ⟨hy_feas, hy_pos, fun z hz_feas hz_pos => ?_⟩
      have hlog_le : Real.log (FM.nashWelfare z) ≤ Real.log (FM.nashWelfare y) :=
        Real.log_le_log (nashWelfare_pos FM hz_pos) (hy_max z hz_feas)
      rw [log_nashWelfare_eq FM hz_pos, log_nashWelfare_eq FM hy_pos] at hlog_le
      exact (mul_le_mul_iff_right₀ hB_inv_pos).mp hlog_le
    · rintro ⟨hy_feas, hy_pos, hy_eg⟩
      refine ⟨hy_feas, fun z hz_feas => ?_⟩
      by_cases hz_pos : ∀ i, 0 < FM.u i (z i)
      · have hlog_le : Real.log (FM.nashWelfare z) ≤ Real.log (FM.nashWelfare y) := by
          rw [log_nashWelfare_eq FM hz_pos, log_nashWelfare_eq FM hy_pos]
          exact mul_le_mul_of_nonneg_left (hy_eg z hz_feas hz_pos) hB_inv_pos.le
        exact (Real.log_le_log_iff
          (nashWelfare_pos FM hz_pos) (nashWelfare_pos FM hy_pos)).mp hlog_le
      · push Not at hz_pos; obtain ⟨i₀, hi₀⟩ := hz_pos
        have hz0 : FM.u i₀ (z i₀) = 0 :=
          le_antisymm hi₀ ((FM.u_util i₀).nonneg (hz_feas.1 i₀))
        rw [nashWelfare_eq_zero_of_exists_zero FM ⟨i₀, hz0⟩]
        exact (nashWelfare_pos FM hy_pos).le
  · rw [not_nonempty_iff] at hA
    simp [isMaxNashWelfare_iff, isEGOptimal_iff, nashWelfare_def, egLogObj_def]

/-- The effective domain `dom(φ) = ⋂ i, pdom(u i)` of the Gale dual objective. -/
def FisherMarket.galeDualDomain (FM : FisherMarket A M) : Set (M → ℝ) :=
  {q ∈ nonnegOrthant M | ∀ i, q ∈ galePriceDomain (FM.u i)}

theorem galeDualDomain_def (FM : FisherMarket A M) :
    FM.galeDualDomain = {q ∈ nonnegOrthant M | ∀ i, q ∈ galePriceDomain (FM.u i)} := rfl

@[simp, grind =]
theorem mem_galeDualDomain_iff {FM : FisherMarket A M} {q : M → ℝ} :
    q ∈ FM.galeDualDomain ↔ q ∈ nonnegOrthant M ∧ ∀ i, q ∈ galePriceDomain (FM.u i) := Iff.rfl

/-- The Gale dual objective `φ(q) = ∑ i, galeDualTerm (u i) q (b i) + ∑ j, q j`. -/
noncomputable def FisherMarket.galeDualFun (FM : FisherMarket A M) (q : M → ℝ) : ℝ :=
  (∑ i, galeDualTerm (FM.u i) q (FM.b i)) + ∑ j, q j

theorem galeDualFun_def (FM : FisherMarket A M) (q : M → ℝ) :
    FM.galeDualFun q = (∑ i, galeDualTerm (FM.u i) q (FM.b i)) + ∑ j, q j := rfl

/-- A price vector `q` is a Gale price if `q ∈ dom(φ)` minimizes `φ` over `dom(φ)`. -/
def FisherMarket.IsGalePrice (FM : FisherMarket A M) (q : M → ℝ) : Prop :=
  q ∈ FM.galeDualDomain ∧ ∀ q' ∈ FM.galeDualDomain, FM.galeDualFun q ≤ FM.galeDualFun q'

theorem isGalePrice_def (FM : FisherMarket A M) (q : M → ℝ) :
    FM.IsGalePrice q =
      (q ∈ FM.galeDualDomain ∧ ∀ q' ∈ FM.galeDualDomain, FM.galeDualFun q ≤ FM.galeDualFun q') :=
  rfl

@[simp, grind =]
theorem isGalePrice_iff {FM : FisherMarket A M} {q : M → ℝ} :
    FM.IsGalePrice q ↔
      q ∈ FM.galeDualDomain ∧ ∀ q' ∈ FM.galeDualDomain, FM.galeDualFun q ≤ FM.galeDualFun q' :=
  Iff.rfl

end MarketDefs

/-! ### Non-vacuity checks: linear utilities, `Fin 2` Fisher market, and `Fin 1` benchmark -/

section NonVacuity

/-- Linear utility function `x ↦ c ⬝ᵥ x` with nonnegative valuation vector `c`. -/
def linearUtility {M : Type*} [Fintype M] (c : M → ℝ) (x : M → ℝ) : ℝ := c ⬝ᵥ x

theorem linearUtility_def {M : Type*} [Fintype M] (c : M → ℝ) (x : M → ℝ) :
    linearUtility c x = c ⬝ᵥ x := rfl

@[simp]
theorem linearUtility_apply {M : Type*} [Fintype M] (c : M → ℝ) (x : M → ℝ) :
    linearUtility c x = c ⬝ᵥ x := rfl

/-- A linear utility with nonnegative weights and at least one positive weight satisfies
`IsUtilityFun`. -/
theorem isUtilityFun_linearUtility {M : Type*} [Fintype M] {c : M → ℝ}
    (hc_nn : c ∈ nonnegOrthant M) (hc_pos : ∃ j, 0 < c j) :
    IsUtilityFun (linearUtility c) where
  map_zero := dotProduct_zero c
  concaveOn := ⟨convex_nonnegOrthant M, fun x _ y _ a b _ _ _ => by
    simp [dotProduct_add, dotProduct_smul, smul_eq_mul]⟩
  continuousOn := by
    have : Continuous (linearUtility c) := by
      unfold linearUtility; simp only [dotProduct]; fun_prop
    exact this.continuousOn
  monotoneOn := fun _ _ _ _ hxy =>
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxy j) (hc_nn j)
  exists_pos := by
    classical
    obtain ⟨j₀, hj₀⟩ := hc_pos
    exact ⟨Pi.single j₀ 1, fun j => by by_cases h : j = j₀ <;> simp [h],
      by simpa [dotProduct_single] using hj₀⟩

/-- A linear utility with at least one positive weight is non-satiable. -/
theorem isNonSatiable_linearUtility {M : Type*} [Fintype M] {c : M → ℝ}
    (hc_pos : ∃ j, 0 < c j) : IsNonSatiable (linearUtility c) := by
  classical
  intro x hx_nn
  obtain ⟨j₀, hj₀⟩ := hc_pos
  exact ⟨x + Pi.single j₀ 1, add_mem_nonnegOrthant hx_nn fun j => by
    by_cases h : j = j₀ <;> simp [h], by simp [dotProduct_add, hj₀]⟩

private lemma tendsto_sum_atTop {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (a : ι → ℝ)
    (hf : ∀ j ∈ s, Tendsto (f j) atTop (𝓝 (a j))) :
    Tendsto (fun k => ∑ j ∈ s, f j k) atTop (𝓝 (∑ j ∈ s, a j)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun j' hj' => hf j' (Finset.mem_insert_of_mem hj'))

/-- A linear utility with strictly positive weights satisfies `HasSequentialDemandAttainment`. -/
theorem hasSequentialDemandAttainment_linearUtility {M : Type*} [Fintype M] {c : M → ℝ}
    (hc_pos : ∀ j, 0 < c j) : HasSequentialDemandAttainment (linearUtility c) := by
  intro p _ b _ x hx_nn val hp_lim hu_lim
  obtain ⟨B, hB⟩ := hu_lim.bddAbove_range
  let box : Set (M → ℝ) := Set.pi Set.univ fun j => Set.Icc 0 (B / c j)
  have hx_box : ∀ k, x k ∈ box := fun k j _ => ⟨hx_nn k j, (le_div_iff₀' (hc_pos j)).mpr
    (le_trans (Finset.single_le_sum (fun j' _ => mul_nonneg (hc_pos j').le (hx_nn k j'))
      (Finset.mem_univ j)) (hB ⟨k, rfl⟩))⟩
  obtain ⟨xStar, hxStar_box, φ, hφ_mono, hxStar_lim⟩ :=
    (isCompact_univ_pi fun _ => isCompact_Icc).tendsto_subseq hx_box
  have htend_dot : ∀ q : M → ℝ, Tendsto (fun k => q ⬝ᵥ x (φ k)) atTop (𝓝 (q ⬝ᵥ xStar)) :=
    fun q => tendsto_sum_atTop Finset.univ (fun j k => q j * x (φ k) j) (fun j => q j * xStar j)
      fun j _ => tendsto_const_nhds.mul ((continuous_apply j).tendsto xStar |>.comp hxStar_lim)
  exact ⟨xStar, fun j => (hxStar_box j trivial).1,
    tendsto_nhds_unique (htend_dot c) (hu_lim.comp hφ_mono.tendsto_atTop),
    (tendsto_nhds_unique (htend_dot p) (hp_lim.comp hφ_mono.tendsto_atTop)).le⟩

/-- Non-degenerate 2-agent, 2-good Fisher market with distinct linear utilities and unit budgets.
-/
def exampleFisherMarket : FisherMarket (Fin 2) (Fin 2) where
  u i := linearUtility (fun j => if i = j then 2 else 1)
  b _ := 1
  u_util i := isUtilityFun_linearUtility (fun j => by split_ifs <;> norm_num) ⟨i, by simp⟩
  b_pos _ := zero_lt_one

/-- Concrete competitive equilibrium `(x, p)` on `exampleFisherMarket`, witnessing non-vacuity of
equilibrium, approximate equilibrium, thrifty equilibrium, and envy-freeness predicates. -/
theorem exampleFisherMarket_isCompetitiveEquilibrium :
    exampleFisherMarket.IsCompetitiveEquilibrium
      (fun i j => if i = j then 1 else 0) (fun _ => 1) := by
  refine ⟨fun _ => zero_le_one, fun i => ⟨fun j => by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩,
    fun j => ?_, fun j _ => ?_⟩
  · fin_cases i <;> simp [exampleFisherMarket, dotProduct]
  · intro y hy_nn hy_b
    fin_cases i <;>
    · have h0 := hy_nn 0; have h1 := hy_nn 1
      simp only [exampleFisherMarket, linearUtility_apply, dotProduct, Fin.sum_univ_two,
        Fin.isValue] at hy_b ⊢
      norm_num at hy_b ⊢; linarith
  · fin_cases j <;> simp
  · fin_cases j <;> simp

/-- Counterexample showing `HasSequentialDemandAttainmentPos` (`b > 0`) is strictly weaker than
`HasSequentialDemandAttainment` (`b ≥ 0`): on `Fin 1`, `u x = x 0 / (x 0 + 1)` is a non-satiable
utility function satisfying `HasSequentialDemandAttainmentPos`, yet `0 ∈ galePriceDomain u`. -/
theorem exists_isUtilityFun_isNonSatiable_zero_mem_galePriceDomain :
    ∃ u : (Fin 1 → ℝ) → ℝ,
      IsUtilityFun u ∧ IsNonSatiable u ∧ HasSequentialDemandAttainmentPos u ∧
        (0 : Fin 1 → ℝ) ∈ galePriceDomain u := by
  let u : (Fin 1 → ℝ) → ℝ := fun x => x 0 / (x 0 + 1)
  have hu_util : IsUtilityFun u := by
    refine ⟨by simp [u], ⟨convex_nonnegOrthant (Fin 1), fun x hx y hy a b ha hb hab => ?_⟩,
      ContinuousOn.div (continuous_apply 0).continuousOn
        ((continuous_apply 0).continuousOn.add continuousOn_const)
        (fun x hx => by linarith [hx 0]),
      fun x hx y hy hxy => ?_, ⟨fun _ => 1, fun _ => zero_le_one, by norm_num [u]⟩⟩
    · have hx0 : 0 ≤ x 0 := hx 0; have hy0 : 0 ≤ y 0 := hy 0
      have hd1 : 0 < x 0 + 1 := by linarith
      have hd2 : 0 < y 0 + 1 := by linarith
      have hd3 : 0 < a * x 0 + b * y 0 + 1 := by nlinarith
      simp only [u, smul_eq_mul, Pi.add_apply, Pi.smul_apply]; rw [← sub_nonneg]
      have hdiff : (a * x 0 + b * y 0) / (a * x 0 + b * y 0 + 1) -
          (a * (x 0 / (x 0 + 1)) + b * (y 0 / (y 0 + 1))) =
          a * b * (x 0 - y 0) ^ 2 /
            ((x 0 + 1) * (y 0 + 1) * (a * x 0 + b * y 0 + 1)) := by
        field_simp
        have hpoly : (a + b) * (a * x 0 + b * y 0) * (x 0 + 1) * (y 0 + 1) -
            (a * x 0 + b * y 0 + (a + b)) * (a * x 0 * (y 0 + 1) + b * y 0 * (x 0 + 1)) =
            a * b * (x 0 - y 0) ^ 2 := by ring
        rw [hab, one_mul] at hpoly; exact hpoly
      rw [hdiff]; positivity
    · have hx0 : 0 ≤ x 0 := hx 0; have hy0 : 0 ≤ y 0 := hy 0; have hxy0 : x 0 ≤ y 0 := hxy 0
      simp only [u]; rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hu_ns : IsNonSatiable u := by
    intro x hx; refine ⟨fun _ => x 0 + 1, fun _ => by linarith [hx 0], ?_⟩
    have hx0 : 0 ≤ x 0 := hx 0; simp only [u]
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hu_att : HasSequentialDemandAttainmentPos u := by
    intro p hp b hb x _ val hp_lim hu_lim
    rcases eq_or_lt_of_le (hp 0) with hp0 | hp_pos
    · have h0 : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 b) := by
        simpa [dotProduct, ← hp0] using hp_lim
      exact absurd (tendsto_nhds_unique h0 tendsto_const_nhds) hb.ne'
    · have hx_lim : Tendsto (fun k => x k 0) atTop (𝓝 (b / p 0)) := by
        have hmul : Tendsto (fun k => p 0 * x k 0) atTop (𝓝 b) := by
          simpa [dotProduct] using hp_lim
        have hmul' := hmul.const_mul (p 0)⁻¹
        simp_rw [inv_mul_cancel_left₀ hp_pos.ne', ← div_eq_inv_mul] at hmul'; exact hmul'
      have hu_cont : Tendsto (fun k => u (x k)) atTop (𝓝 ((b / p 0) / (b / p 0 + 1))) :=
        hx_lim.div (hx_lim.add tendsto_const_nhds) (by linarith [div_nonneg hb.le hp_pos.le])
      exact ⟨fun _ => b / p 0, fun _ => div_nonneg hb.le hp_pos.le,
        tendsto_nhds_unique hu_cont hu_lim, by simp [dotProduct, mul_div_cancel₀ _ hp_pos.ne']⟩
  have h0_dom : (0 : Fin 1 → ℝ) ∈ galePriceDomain u := by
    refine ⟨zero_mem_nonnegOrthant (Fin 1), 1, zero_lt_one, 0, ?_⟩
    rintro r ⟨y, ⟨hy_nn, hy_pos⟩, rfl⟩
    have hy0 : 0 ≤ y 0 := hy_nn 0
    have hlt1 : u y < 1 := by simp only [u]; rw [div_lt_one (by linarith)]; linarith
    rw [galeObj_def]; simpa using (Real.log_neg hy_pos hlt1).le
  exact ⟨u, hu_util, hu_ns, hu_att, h0_dom⟩

end NonVacuity

end Papers.arxiv_2402_09994
