module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryoga Mahara, "A Polynomial-Time Algorithm
   for Fair and Efficient Allocation with a Fixed Number of Agents", arXiv:2411.01810v1,
   https://arxiv.org/abs/2411.01810v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.FairDivision.Indivisible.Basic
public import CslibFrontier.GameTheory.Market.EisenbergGale
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Fair and Efficient Allocation with a Fixed Number of Agents

Core definitions and Section 2 preliminaries of Ryoga Mahara,
*A Polynomial-Time Algorithm for Fair and Efficient Allocation with a Fixed Number of Agents*
(`arXiv:2411.01810`, Section 2, `main.tex:171-325`), built directly on the upstream indivisible
fair-division carriers (`Cslib.GameTheory.FairDivision.Indivisible.BundleAllocation`,
`AdditiveValuation`, `MonotoneValuation.IsEF1`, `MonotoneValuation.IsParetoOptimal`) and linear
Fisher market framework (`Cslib.GameTheory.Market.LinearFisherMarket`, `IsEquilibrium`,
`IsParetoOptimal`).

## Main definitions

* `Papers.«arxiv-2411.01810».IsFractionalAllocation`, `toFractional`,
  `IsFractionalParetoOptimal`: fractional allocations and fractional Pareto optimality (`fPO`).
* `Papers.«arxiv-2411.01810».nashSocialWelfare`: geometric-mean Nash social welfare.
* `Papers.«arxiv-2411.01810».IsValidInstance`, `valNeighbors`, `SatisfiesHallCondition`:
  non-degeneracy and Hall's condition on the valuation bipartite graph.
* `Papers.«arxiv-2411.01810».spending`, `hatPrice`, `IsPriceEnvyFree`, `IsPriceEnvyFree1`,
  `minSpending`, `maxViolation`, `minSpenderSet`, `maxViolatorSet`: price envy-freeness (`pEF`,
  `pEF1`), minimum spenders `L(x, p)`, and maximum violators `K(x, p)`.
* `Papers.«arxiv-2411.01810».mbbRatioOn`, `mbbSetOn`, `mbbRatio`, `mbbSet`,
  `IsMBBAllocationOn`, `IsMBBAllocation`, `mbbGraphOn`, `augMBBGraphOn`, `AugStep`:
  bang-per-buck ratios, MBB sets, MBB graph `G(p)`, and augmented MBB graph `G(x, p)`.

## Main results

* `Papers.«arxiv-2411.01810».prop_first_welfare`: Proposition 2.1 (`prop:first`, First Welfare
  Theorem for linear Fisher markets), delegating directly to
  `Cslib.GameTheory.Market.LinearFisherMarket.IsEquilibrium.isParetoOptimal`.
* `Papers.«arxiv-2411.01810».isPriceEnvyFree1_iff`: Observation 2.2 (`ob:pEF1`).
* `Papers.«arxiv-2411.01810».isEF1_and_fPO_of_pEF1_and_mbb`: Lemma 2.4 (`lem:pEF1`,
  Barman–Krishnamurthy–Vaish 2018).
* `Papers.«arxiv-2411.01810».example_mbbSets`, `example_minSpender_and_maxViolator`,
  `example_valid_and_hall`: Example 2.3 (Table 1).
-/

public section

namespace Papers.arxiv_2411_01810

open Cslib.GameTheory.FairDivision.Indivisible
open Cslib.GameTheory.Market

/-! ### Fractional allocations, fPO, and Nash social welfare -/

section Fractional

variable {n m : ℕ}

/-- A fractional allocation `x : Fin n → Fin m → ℝ` assigns a fraction `x i g ∈ [0, 1]` of each
good `g` to each agent `i` such that at most one unit of each good is allocated in total
(`main.tex:184`). -/
@[expose] def IsFractionalAllocation (x : Fin n → Fin m → ℝ) : Prop :=
  (∀ (i : Fin n) (g : Fin m), 0 ≤ x i g) ∧ ∀ g : Fin m, ∑ i : Fin n, x i g ≤ 1

/-- Any entry of a fractional allocation lies in `[0, 1]`. -/
theorem IsFractionalAllocation.le_one {x : Fin n → Fin m → ℝ}
    (hx : IsFractionalAllocation x) (i : Fin n) (g : Fin m) : x i g ≤ 1 := by
  have hle : x i g ≤ ∑ j : Fin n, x j g :=
    Finset.single_le_sum (f := fun j => x j g) (fun j _ => hx.1 j g) (Finset.mem_univ i)
  exact hle.trans (hx.2 g)

/-- Fractional valuation `∑ g, x i g * v_{i, g}` of agent `i` under fractional allocation `x`
(`main.tex:185`). -/
@[expose] def fracVal (W : AdditiveValuation n m ℝ) (x : Fin n → Fin m → ℝ) (i : Fin n) : ℝ :=
  ∑ g : Fin m, x i g * W.weight i g

/-- Embedding of an integral `BundleAllocation` as a `{0, 1}`-valued fractional allocation. -/
@[expose] def toFractional (A : BundleAllocation n m) : Fin n → Fin m → ℝ :=
  fun i g => if g ∈ A.bundle i then 1 else 0

theorem isFractionalAllocation_toFractional (A : BundleAllocation n m) :
    IsFractionalAllocation (toFractional A) := by
  refine ⟨fun i g => by dsimp [toFractional]; split_ifs <;> norm_num, fun g => ?_⟩
  by_cases h : ∃ i : Fin n, g ∈ A.bundle i
  · obtain ⟨i₀, hi₀⟩ := h
    have hsum : ∑ i : Fin n, toFractional A i g = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp [toFractional, hi₀]
      · intro i _ hne
        have hnot : g ∉ A.bundle i := fun hi => hne (A.eq_of_mem_bundle hi hi₀)
        simp [toFractional, hnot]
      · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
    exact hsum.le
  · push Not at h
    have hsum : ∑ i : Fin n, toFractional A i g = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [toFractional, h i]
    linarith

theorem sum_toFractional_eq_one {A : BundleAllocation n m} (hA : A.IsComplete) (g : Fin m) :
    ∑ i : Fin n, toFractional A i g = 1 := by
  obtain ⟨i₀, hi₀⟩ := hA g
  rw [Finset.sum_eq_single i₀]
  · simp [toFractional, hi₀]
  · intro i _ hne
    have hnot : g ∉ A.bundle i := fun hi => hne (A.eq_of_mem_bundle hi hi₀)
    simp [toFractional, hnot]
  · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim

theorem fracVal_toFractional (W : AdditiveValuation n m ℝ) (A : BundleAllocation n m)
    (i : Fin n) : fracVal W (toFractional A) i = W.bundleVal i (A.bundle i) := by
  simp only [fracVal, toFractional, AdditiveValuation.bundleVal, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_mem, Finset.univ_inter]

theorem fracVal_eq_linearUtility (W : AdditiveValuation n m ℝ) (x : Fin n → Fin m → ℝ)
    (i : Fin n) : fracVal W x i = linearUtility (W.weight i) (x i) := by
  rw [fracVal, linearUtility_eq_sum]
  exact Finset.sum_congr rfl fun g _ => mul_comm _ _

/-- An integral allocation `A` is **fractionally Pareto optimal** (`fPO`, `main.tex:198`) if it is
complete and no fractional allocation `y` makes every agent weakly better off and at least one
agent strictly better off. -/
@[expose] def IsFractionalParetoOptimal (W : AdditiveValuation n m ℝ)
    (A : BundleAllocation n m) : Prop :=
  A.IsComplete ∧
    ¬ ∃ y : Fin n → Fin m → ℝ, IsFractionalAllocation y ∧
      (∀ i : Fin n, W.bundleVal i (A.bundle i) ≤ fracVal W y i) ∧
      ∃ j : Fin n, W.bundleVal j (A.bundle j) < fracVal W y j

/-- Every fractionally Pareto optimal allocation is Pareto optimal (`main.tex:199`). -/
theorem IsFractionalParetoOptimal.isParetoOptimal {W : AdditiveValuation n m ℝ}
    {A : BundleAllocation n m} (hfpo : IsFractionalParetoOptimal W A) :
    W.toMonotoneValuation.IsParetoOptimal A := by
  refine ⟨hfpo.1, ?_⟩
  rintro ⟨B, _, hle, j, hlt⟩
  refine hfpo.2 ⟨toFractional B, isFractionalAllocation_toFractional B, ?_, j, ?_⟩
  · intro i
    rw [fracVal_toFractional]
    exact hle i
  · rw [fracVal_toFractional]
    exact hlt

/-- **Proposition 2.1 (First Welfare Theorem; `prop:first`, `main.tex:236-238`)**: in a linear
Fisher market where every buyer desires at least one good positively, any market equilibrium
outcome is fractionally Pareto optimal. Directly invokes
`Cslib.GameTheory.Market.LinearFisherMarket.IsEquilibrium.isParetoOptimal`. -/
theorem prop_first_welfare {I G : Type*} [Fintype I] [Fintype G]
    {M : LinearFisherMarket I G} {x : I → G → ℝ} {p : G → ℝ}
    (heq : M.IsEquilibrium x p) (hns : ∀ i : I, ∃ g : G, 0 < M.utility i g) :
    M.IsParetoOptimal x :=
  heq.isParetoOptimal hns

/-- Equivalence between `IsFractionalParetoOptimal` and `LinearFisherMarket.IsParetoOptimal` for
any unit-supply linear Fisher market with valuation profile `W`. -/
theorem isFractionalParetoOptimal_iff_market_isParetoOptimal (W : AdditiveValuation n m ℝ)
    (A : BundleAllocation n m) (budget : Fin n → ℝ) (hbud : ∀ i, 0 ≤ budget i) :
    IsFractionalParetoOptimal W A ↔
      A.IsComplete ∧
        (LinearFisherMarket.unitSupply budget W.weight hbud W.weight_nonneg).IsParetoOptimal
          (toFractional A) := by
  set M := LinearFisherMarket.unitSupply budget W.weight hbud W.weight_nonneg
  have hfeas (y : Fin n → Fin m → ℝ) :
      M.toFisherMarket.IsFeasibleAllocation y ↔ IsFractionalAllocation y := by
    simp only [FisherMarket.IsFeasibleAllocation, IsFractionalAllocation, M,
      LinearFisherMarket.toFisherMarket_supply, LinearFisherMarket.unitSupply_supply]
  have hutil (y : Fin n → Fin m → ℝ) (i : Fin n) :
      M.toFisherMarket.utility i (y i) = fracVal W y i := by
    rw [LinearFisherMarket.toFisherMarket_utility, LinearFisherMarket.unitSupply_utility,
      fracVal_eq_linearUtility]
  constructor
  · rintro ⟨hcomp, hno⟩
    refine ⟨hcomp, (hfeas _).2 (isFractionalAllocation_toFractional A), ?_⟩
    rintro ⟨y, hy, hle, j, hlt⟩
    refine hno ⟨y, (hfeas y).1 hy, fun i => ?_, j, ?_⟩
    · have hi := hle i
      rw [hutil, hutil, fracVal_toFractional] at hi
      exact hi
    · rw [hutil, hutil, fracVal_toFractional] at hlt
      exact hlt
  · rintro ⟨hcomp, _, hno⟩
    refine ⟨hcomp, ?_⟩
    rintro ⟨y, hy, hle, j, hlt⟩
    refine hno ⟨y, (hfeas y).2 hy, fun i => ?_, j, ?_⟩
    · rw [hutil, hutil, fracVal_toFractional]
      exact hle i
    · rw [hutil, hutil, fracVal_toFractional]
      exact hlt

/-- Nash social welfare `(∏_{i ∈ N} v_i(x_i))^{1/n}` of an integral allocation `A`
(`main.tex:202`). -/
@[expose] noncomputable def nashSocialWelfare (W : AdditiveValuation n m ℝ)
    (A : BundleAllocation n m) : ℝ :=
  (∏ i : Fin n, W.bundleVal i (A.bundle i)) ^ ((1 : ℝ) / (n : ℝ))

theorem nashSocialWelfare_nonneg (W : AdditiveValuation n m ℝ) (A : BundleAllocation n m) :
    0 ≤ nashSocialWelfare W A :=
  Real.rpow_nonneg (Finset.prod_nonneg fun i _ => W.bundleVal_nonneg i (A.bundle i)) _

theorem nashSocialWelfare_eq_rpow (W : AdditiveValuation n m ℝ) (A : BundleAllocation n m) :
    nashSocialWelfare W A =
      (∏ i : Fin n, W.bundleVal i (A.bundle i)) ^ ((1 : ℝ) / (n : ℝ)) :=
  rfl

end Fractional

/-! ### Non-degeneracy, Hall's condition, prices, pEF1, and MBB graphs -/

section BasicPrices

variable {n m : ℕ} {K : Type*} [Field K]

/-- Total spending `p(S) = ∑_{g ∈ S} p_g` on a bundle `S` (`main.tex:213`). -/
@[expose] def spending (p : Fin m → K) (S : Finset (Fin m)) : K :=
  ∑ g ∈ S, p g

theorem spending_eq_sum (p : Fin m → K) (S : Finset (Fin m)) :
    spending p S = ∑ g ∈ S, p g :=
  rfl

@[simp] theorem spending_empty (p : Fin m → K) : spending p ∅ = 0 :=
  Finset.sum_empty

@[simp] theorem spending_singleton (p : Fin m → K) (g : Fin m) : spending p {g} = p g :=
  Finset.sum_singleton _ _

theorem spending_insert {p : Fin m → K} {g : Fin m} {S : Finset (Fin m)} (hg : g ∉ S) :
    spending p (insert g S) = spending p S + p g := by
  simp only [spending, Finset.sum_insert hg, add_comm]

theorem spending_sdiff_singleton {p : Fin m → K} {g : Fin m} {S : Finset (Fin m)} (hg : g ∈ S) :
    spending p (S \ {g}) = spending p S - p g := by
  have h : spending p (S \ {g}) + p g = spending p S := by
    simpa only [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hg] using
      (spending_insert (p := p) (g := g) (S := S \ {g}) (by simp)).symm
  exact eq_sub_of_add_eq h

theorem spending_smul (β : K) (p : Fin m → K) (S : Finset (Fin m)) :
    spending (fun g => β * p g) S = β * spending p S := by
  simp only [spending, ← Finset.mul_sum]

/-- Bang-per-buck ratio `v_{i, g} / p_g` (`main.tex:216`). -/
@[expose] def bangPerBuck [PartialOrder K] (W : AdditiveValuation n m K) (p : Fin m → K)
    (i : Fin n) (g : Fin m) : K :=
  W.weight i g / p g

theorem bangPerBuck_eq_div [PartialOrder K] (W : AdditiveValuation n m K) (p : Fin m → K)
    (i : Fin n) (g : Fin m) : bangPerBuck W p i g = W.weight i g / p g :=
  rfl

end BasicPrices

section LinearOrderPrices

variable {n m : ℕ} {K : Type*} [Field K] [LinearOrder K]

/-- Standing non-degeneracy assumption (`main.tex:177-180`): every good is positively valued by
at least one agent, and every agent positively values at least one good. -/
@[expose] def IsValidInstance (W : AdditiveValuation n m K) : Prop :=
  (∀ g : Fin m, ∃ i : Fin n, 0 < W.weight i g) ∧
    (∀ i : Fin n, ∃ g : Fin m, 0 < W.weight i g)

/-- Valuation neighborhood `Γ(S) = {g ∈ M | ∃ i ∈ S, v_{i,g} > 0}` (`main.tex:319`). -/
@[expose] def valNeighbors (W : AdditiveValuation n m K) (S : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun g => ∃ i ∈ S, 0 < W.weight i g

theorem mem_valNeighbors {W : AdditiveValuation n m K} {S : Finset (Fin n)} {g : Fin m} :
    g ∈ valNeighbors W S ↔ ∃ i ∈ S, 0 < W.weight i g := by
  simp [valNeighbors]

/-- Hall's condition on the valuation bipartite graph (`main.tex:319`): for every subset of agents
`S ⊆ N`, `|S| ≤ |Γ(S)|`. -/
@[expose] def SatisfiesHallCondition (W : AdditiveValuation n m K) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ (valNeighbors W S).card

theorem SatisfiesHallCondition.agent_has_pos_good {W : AdditiveValuation n m K}
    (hhall : SatisfiesHallCondition W) (i : Fin n) : ∃ g : Fin m, 0 < W.weight i g := by
  have hcard : 1 ≤ (valNeighbors W {i}).card := by simpa using hhall {i}
  obtain ⟨g, hg⟩ := Finset.card_pos.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one hcard)
  obtain ⟨j, hj, hpos⟩ := mem_valNeighbors.1 hg
  rw [Finset.mem_singleton.1 hj] at hpos
  exact ⟨g, hpos⟩

/-- Spending after removing the highest-priced good from `S` (`main.tex:254`):
`hatPrice p S = min_{g ∈ S} p(S \ {g})` if `S ≠ ∅`, and `0` otherwise. -/
@[expose] def hatPrice (p : Fin m → K) (S : Finset (Fin m)) : K :=
  if h : S.Nonempty then
    (S.image fun g => spending p (S \ {g})).min' (h.image _)
  else
    0

@[simp] theorem hatPrice_empty (p : Fin m → K) : hatPrice p ∅ = 0 := by
  simp [hatPrice]

@[simp] theorem hatPrice_singleton (p : Fin m → K) (g : Fin m) : hatPrice p {g} = 0 := by
  have hne : ({g} : Finset (Fin m)).Nonempty := Finset.singleton_nonempty g
  simp [hatPrice, hne]

theorem hatPrice_of_nonempty (p : Fin m → K) {S : Finset (Fin m)} (hS : S.Nonempty) :
    hatPrice p S = (S.image fun g => spending p (S \ {g})).min' (hS.image _) := by
  simp [hatPrice, hS]

theorem hatPrice_le_sdiff_singleton (p : Fin m → K) {S : Finset (Fin m)} {g : Fin m}
    (hg : g ∈ S) : hatPrice p S ≤ spending p (S \ {g}) := by
  have hne : S.Nonempty := ⟨g, hg⟩
  simp only [hatPrice, hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hg)

theorem exists_sdiff_eq_hatPrice (p : Fin m → K) {S : Finset (Fin m)} (hS : S.Nonempty) :
    ∃ g ∈ S, spending p (S \ {g}) = hatPrice p S := by
  simp only [hatPrice, hS, ↓reduceDIte]
  exact Finset.mem_image.1 (Finset.min'_mem (S.image fun g => spending p (S \ {g})) (hS.image _))

theorem hatPrice_congr {p q : Fin m → K} {S : Finset (Fin m)} (h : ∀ g ∈ S, p g = q g) :
    hatPrice p S = hatPrice q S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · simp only [hatPrice, hne, ↓reduceDIte]
    congr 1
    exact Finset.image_congr fun g _ =>
      Finset.sum_congr rfl fun x hx => h x (Finset.sdiff_subset hx)

/-- Price envy-freeness (`pEF`, `main.tex:249`): no agent price-envies any other agent. -/
@[expose] def IsPriceEnvyFree (A : BundleAllocation n m) (p : Fin m → K) : Prop :=
  ∀ i j : Fin n, spending p (A.bundle j) ≤ spending p (A.bundle i)

/-- Price envy-freeness up to one good (`pEF1`, `main.tex:250`): whenever agent `i` price-envies
agent `j` (`p(x_i) < p(x_j)`), there exists a good `g ∈ x_j` such that `p(x_i) ≥ p(x_j \ {g})`. -/
@[expose] def IsPriceEnvyFree1 (A : BundleAllocation n m) (p : Fin m → K) : Prop :=
  ∀ i j : Fin n,
    spending p (A.bundle i) < spending p (A.bundle j) →
      ∃ g ∈ A.bundle j, spending p (A.bundle j \ {g}) ≤ spending p (A.bundle i)

theorem isPriceEnvyFree1_spec (A : BundleAllocation n m) (p : Fin m → K) :
    IsPriceEnvyFree1 A p ↔
      ∀ i j : Fin n,
        spending p (A.bundle i) < spending p (A.bundle j) →
          ∃ g ∈ A.bundle j, spending p (A.bundle j \ {g}) ≤ spending p (A.bundle i) :=
  Iff.rfl

/-- Minimum spending `min(x, p) = min_{i ∈ N} p(x_i)` across all agents (`main.tex:262`). -/
@[expose] def minSpending (hn : 0 < n) (A : BundleAllocation n m) (p : Fin m → K) : K :=
  (Finset.univ.image fun i : Fin n => spending p (A.bundle i)).min'
    ((Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩).image _)

/-- Maximum violation `max(x, p̂) = max_{i ∈ N} p̂(x_i)` across all agents (`main.tex:262`). -/
@[expose] def maxViolation (hn : 0 < n) (A : BundleAllocation n m) (p : Fin m → K) : K :=
  (Finset.univ.image fun i : Fin n => hatPrice p (A.bundle i)).max'
    ((Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩).image _)

theorem minSpending_le (hn : 0 < n) (A : BundleAllocation n m) (p : Fin m → K) (i : Fin n) :
    minSpending hn A p ≤ spending p (A.bundle i) :=
  Finset.min'_le (Finset.univ.image fun j : Fin n => spending p (A.bundle j)) _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem exists_eq_minSpending (hn : 0 < n) (A : BundleAllocation n m) (p : Fin m → K) :
    ∃ i : Fin n, spending p (A.bundle i) = minSpending hn A p := by
  have hne : (Finset.univ.image fun j : Fin n => spending p (A.bundle j)).Nonempty :=
    (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩).image _
  obtain ⟨i, -, hEq⟩ := Finset.mem_image.1 (Finset.min'_mem _ hne)
  exact ⟨i, hEq⟩

theorem le_minSpending_iff (hn : 0 < n) (A : BundleAllocation n m) (p : Fin m → K) (c : K) :
    c ≤ minSpending hn A p ↔ ∀ i : Fin n, c ≤ spending p (A.bundle i) := by
  constructor
  · intro h i; exact h.trans (minSpending_le hn A p i)
  · intro h
    obtain ⟨i, hi⟩ := exists_eq_minSpending hn A p
    exact hi ▸ h i

theorem le_maxViolation (hn : 0 < n) (A : BundleAllocation n m) (p : Fin m → K) (i : Fin n) :
    hatPrice p (A.bundle i) ≤ maxViolation hn A p :=
  Finset.le_max' (Finset.univ.image fun j : Fin n => hatPrice p (A.bundle j)) _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem exists_eq_maxViolation (hn : 0 < n) (A : BundleAllocation n m) (p : Fin m → K) :
    ∃ i : Fin n, hatPrice p (A.bundle i) = maxViolation hn A p := by
  have hne : (Finset.univ.image fun j : Fin n => hatPrice p (A.bundle j)).Nonempty :=
    (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩).image _
  obtain ⟨i, -, hEq⟩ := Finset.mem_image.1 (Finset.max'_mem _ hne)
  exact ⟨i, hEq⟩

theorem maxViolation_le_iff (hn : 0 < n) (A : BundleAllocation n m) (p : Fin m → K) (c : K) :
    maxViolation hn A p ≤ c ↔ ∀ i : Fin n, hatPrice p (A.bundle i) ≤ c := by
  constructor
  · intro h i; exact (le_maxViolation hn A p i).trans h
  · intro h
    obtain ⟨i, hi⟩ := exists_eq_maxViolation hn A p
    exact hi ▸ h i

/-- Minimum spender set `L(x, p) = {i ∈ N | p(x_i) = min(x, p)}` (`main.tex:274`). -/
@[expose] def minSpenderSet (hn : 0 < n) (A : BundleAllocation n m) (p : Fin m → K) :
    Finset (Fin n) :=
  Finset.univ.filter fun i => spending p (A.bundle i) = minSpending hn A p

/-- Maximum violator set `K(x, p) = {i ∈ N | p̂(x_i) = max(x, p̂)}` (`main.tex:275`). -/
@[expose] def maxViolatorSet (hn : 0 < n) (A : BundleAllocation n m) (p : Fin m → K) :
    Finset (Fin n) :=
  Finset.univ.filter fun i => hatPrice p (A.bundle i) = maxViolation hn A p

theorem mem_minSpenderSet {hn : 0 < n} {A : BundleAllocation n m} {p : Fin m → K} {i : Fin n} :
    i ∈ minSpenderSet hn A p ↔ spending p (A.bundle i) = minSpending hn A p := by
  simp [minSpenderSet]

theorem mem_maxViolatorSet {hn : 0 < n} {A : BundleAllocation n m} {p : Fin m → K} {i : Fin n} :
    i ∈ maxViolatorSet hn A p ↔ hatPrice p (A.bundle i) = maxViolation hn A p := by
  simp [maxViolatorSet]

theorem minSpenderSet_nonempty (hn : 0 < n) (A : BundleAllocation n m) (p : Fin m → K) :
    (minSpenderSet hn A p).Nonempty := by
  obtain ⟨i, hi⟩ := exists_eq_minSpending hn A p
  exact ⟨i, mem_minSpenderSet.2 hi⟩

theorem maxViolatorSet_nonempty (hn : 0 < n) (A : BundleAllocation n m) (p : Fin m → K) :
    (maxViolatorSet hn A p).Nonempty := by
  obtain ⟨i, hi⟩ := exists_eq_maxViolation hn A p
  exact ⟨i, mem_maxViolatorSet.2 hi⟩

/-- Maximum bang-per-buck ratio `α_i = max_{g ∈ active} v_{i,g} / p_g` restricted to an active set
of goods `active ⊆ M` (`0` when `active = ∅`) (`main.tex:217`). -/
@[expose] def mbbRatioOn (W : AdditiveValuation n m K) (active : Finset (Fin m))
    (p : Fin m → K) (i : Fin n) : K :=
  if h : active.Nonempty then
    (active.image fun g => bangPerBuck W p i g).max' (h.image _)
  else
    0

/-- Maximum bang-per-buck ratio `α_i = max_{g ∈ M} v_{i,g} / p_g` over all goods
(`main.tex:217`). -/
@[expose] def mbbRatio (W : AdditiveValuation n m K) (p : Fin m → K) (i : Fin n) : K :=
  mbbRatioOn W Finset.univ p i

theorem mbbRatioOn_of_nonempty (W : AdditiveValuation n m K) {active : Finset (Fin m)}
    (hact : active.Nonempty) (p : Fin m → K) (i : Fin n) :
    mbbRatioOn W active p i = (active.image fun g => bangPerBuck W p i g).max' (hact.image _) := by
  simp [mbbRatioOn, hact]

@[simp] theorem mbbRatioOn_empty (W : AdditiveValuation n m K) (p : Fin m → K) (i : Fin n) :
    mbbRatioOn W ∅ p i = 0 := by
  simp [mbbRatioOn]

theorem mbbRatio_eq_mbbRatioOn (W : AdditiveValuation n m K) (p : Fin m → K) (i : Fin n) :
    mbbRatio W p i = mbbRatioOn W Finset.univ p i :=
  rfl

/-- MBB set `MBB_i = {g ∈ active | v_{i,g} / p_g = α_i}` on active goods (`main.tex:218`). -/
@[expose] def mbbSetOn (W : AdditiveValuation n m K) (active : Finset (Fin m))
    (p : Fin m → K) (i : Fin n) : Finset (Fin m) :=
  active.filter fun g => bangPerBuck W p i g = mbbRatioOn W active p i

/-- MBB set `MBB_i` over all goods (`main.tex:218`). -/
@[expose] def mbbSet (W : AdditiveValuation n m K) (p : Fin m → K) (i : Fin n) : Finset (Fin m) :=
  mbbSetOn W Finset.univ p i

theorem bangPerBuck_le_mbbRatioOn (W : AdditiveValuation n m K) {active : Finset (Fin m)}
    (p : Fin m → K) (i : Fin n) {g : Fin m} (hg : g ∈ active) :
    bangPerBuck W p i g ≤ mbbRatioOn W active p i := by
  have hne : active.Nonempty := ⟨g, hg⟩
  simp only [mbbRatioOn, hne, ↓reduceDIte]
  exact Finset.le_max' (active.image fun g => bangPerBuck W p i g) _
    (Finset.mem_image_of_mem _ hg)

theorem exists_mem_mbbSetOn (W : AdditiveValuation n m K) {active : Finset (Fin m)}
    (hact : active.Nonempty) (p : Fin m → K) (i : Fin n) :
    ∃ g ∈ active, g ∈ mbbSetOn W active p i := by
  simp only [mbbSetOn, Finset.mem_filter, mbbRatioOn, hact, ↓reduceDIte]
  obtain ⟨g, hg, hEq⟩ :=
    Finset.mem_image.1 (Finset.max'_mem (active.image fun g => bangPerBuck W p i g) (hact.image _))
  exact ⟨g, hg, hg, hEq⟩

theorem mem_mbbSetOn_iff {W : AdditiveValuation n m K} {active : Finset (Fin m)}
    {p : Fin m → K} {i : Fin n} {g : Fin m} :
    g ∈ mbbSetOn W active p i ↔
      g ∈ active ∧ bangPerBuck W p i g = mbbRatioOn W active p i := by
  simp [mbbSetOn]

/-- Condition `x_i ⊆ MBB_i` for every agent `i` on active goods `active`. -/
@[expose] def IsMBBAllocationOn (W : AdditiveValuation n m K) (active : Finset (Fin m))
    (A : BundleAllocation n m) (p : Fin m → K) : Prop :=
  ∀ i : Fin n, A.bundle i ⊆ mbbSetOn W active p i

/-- Condition `x_i ⊆ MBB_i` for every agent `i` over all goods (`main.tex:313`). -/
@[expose] def IsMBBAllocation (W : AdditiveValuation n m K)
    (A : BundleAllocation n m) (p : Fin m → K) : Prop :=
  IsMBBAllocationOn W Finset.univ A p

/-- Directed MBB graph `G(p)` on `Fin n ⊕ Fin m`: has edge `Sum.inl i → Sum.inr g` iff
`g ∈ mbbSetOn W active p i` (`main.tex:278-279`). -/
@[expose] def mbbGraphOn (W : AdditiveValuation n m K) (active : Finset (Fin m))
    (p : Fin m → K) : Fin n ⊕ Fin m → Fin n ⊕ Fin m → Prop
  | Sum.inl i, Sum.inr g => g ∈ mbbSetOn W active p i
  | _, _ => False

/-- Directed augmented MBB graph `G(x, p)` on `Fin n ⊕ Fin m`: adds allocation edges
`Sum.inr g → Sum.inl i` whenever `g ∈ A.bundle i` (`main.tex:280-281`). -/
@[expose] def augMBBGraphOn (W : AdditiveValuation n m K) (active : Finset (Fin m))
    (A : BundleAllocation n m) (p : Fin m → K) : Fin n ⊕ Fin m → Fin n ⊕ Fin m → Prop
  | Sum.inl i, Sum.inr g => g ∈ mbbSetOn W active p i
  | Sum.inr g, Sum.inl i => g ∈ active ∧ g ∈ A.bundle i
  | _, _ => False

/-- Two-edge agent-to-agent step in `G(x, p)`: there is an active good `g` with MBB edge `(i, g)`
and allocation edge `(g, j)`. -/
@[expose] def AugStep (W : AdditiveValuation n m K) (active : Finset (Fin m))
    (A : BundleAllocation n m) (p : Fin m → K) (i j : Fin n) : Prop :=
  ∃ g ∈ active, g ∈ mbbSetOn W active p i ∧ g ∈ A.bundle j

theorem augStep_iff {W : AdditiveValuation n m K} {active : Finset (Fin m)}
    {A : BundleAllocation n m} {p : Fin m → K} {i j : Fin n} :
    AugStep W active A p i j ↔ ∃ g ∈ active, g ∈ mbbSetOn W active p i ∧ g ∈ A.bundle j :=
  Iff.rfl

instance instDecidableAugStep (W : AdditiveValuation n m K) (active : Finset (Fin m))
    (A : BundleAllocation n m) (p : Fin m → K) (i j : Fin n) :
    Decidable (AugStep W active A p i j) :=
  inferInstanceAs (Decidable (∃ g ∈ active, g ∈ mbbSetOn W active p i ∧ g ∈ A.bundle j))

end LinearOrderPrices

section OrderedField

variable {n m : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem spending_nonneg {p : Fin m → K} (hp : ∀ g, 0 ≤ p g) (S : Finset (Fin m)) :
    0 ≤ spending p S :=
  Finset.sum_nonneg fun g _ => hp g

theorem spending_nonneg_on {p : Fin m → K} {M S : Finset (Fin m)}
    (hp : ∀ g ∈ M, 0 ≤ p g) (hSM : S ⊆ M) : 0 ≤ spending p S :=
  Finset.sum_nonneg fun g hg => hp g (hSM hg)

theorem spending_mono {p : Fin m → K} {S T : Finset (Fin m)}
    (hp : ∀ g ∈ T, 0 ≤ p g) (hST : S ⊆ T) : spending p S ≤ spending p T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun g hg _ => hp g hg

theorem hatPrice_nonneg {p : Fin m → K} {S : Finset (Fin m)} (hp : ∀ g ∈ S, 0 ≤ p g) :
    0 ≤ hatPrice p S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨g, _, hEq⟩ := exists_sdiff_eq_hatPrice p hne
    rw [← hEq]
    exact Finset.sum_nonneg fun x hx => hp x (Finset.sdiff_subset hx)

theorem hatPrice_le_spending {p : Fin m → K} {S : Finset (Fin m)} (hp : ∀ g ∈ S, 0 ≤ p g) :
    hatPrice p S ≤ spending p S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨g, hg⟩ := hne
    calc
      hatPrice p S ≤ spending p (S \ {g}) := hatPrice_le_sdiff_singleton p hg
      _ ≤ spending p S := spending_mono hp Finset.sdiff_subset

theorem hatPrice_mono {p : Fin m → K} {S T : Finset (Fin m)}
    (hp : ∀ g ∈ T, 0 ≤ p g) (hST : S ⊆ T) : hatPrice p S ≤ hatPrice p T := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simpa using hatPrice_nonneg hp
  · have hTne : T.Nonempty := hSne.mono hST
    obtain ⟨gT, hgT, hEqT⟩ := exists_sdiff_eq_hatPrice p hTne
    rw [← hEqT]
    by_cases hgTS : gT ∈ S
    · exact (hatPrice_le_sdiff_singleton p hgTS).trans
        (spending_mono (fun g hg => hp g (Finset.sdiff_subset hg))
          (Finset.sdiff_subset_sdiff hST Finset.Subset.rfl))
    · obtain ⟨gS, hgS⟩ := hSne
      have hsub : S \ {gS} ⊆ T \ {gT} := fun x hx =>
        Finset.mem_sdiff.2 ⟨hST (Finset.mem_sdiff.1 hx).1,
          Finset.notMem_singleton.2 fun hEq => hgTS (hEq ▸ (Finset.mem_sdiff.1 hx).1)⟩
      exact (hatPrice_le_sdiff_singleton p hgS).trans
        (spending_mono (fun g hg => hp g (Finset.sdiff_subset hg)) hsub)

theorem hatPrice_pos_iff {p : Fin m → K} {S : Finset (Fin m)} (hp : ∀ g ∈ S, 0 < p g) :
    0 < hatPrice p S ↔ 2 ≤ S.card := by
  constructor
  · intro hpos
    by_contra hlt
    push Not at hlt
    have hcard : S.card = 0 ∨ S.card = 1 := by omega
    rcases hcard with h0 | h1
    · rw [Finset.card_eq_zero.1 h0, hatPrice_empty] at hpos
      exact lt_irrefl _ hpos
    · obtain ⟨g, rfl⟩ := Finset.card_eq_one.1 h1
      rw [hatPrice_singleton] at hpos
      exact lt_irrefl _ hpos
  · intro hcard
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨g, hg, hEq⟩ := exists_sdiff_eq_hatPrice p hne
    rw [← hEq]
    have hsdiff_card : 1 ≤ (S \ {g}).card := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hg), Finset.card_singleton]
      omega
    obtain ⟨h, hh⟩ := Finset.card_pos.1 (by omega : 0 < (S \ {g}).card)
    have hle : p h ≤ spending p (S \ {g}) :=
      Finset.single_le_sum (fun x hx => (hp x (Finset.sdiff_subset hx)).le) hh
    exact (hp h (Finset.sdiff_subset hh)).trans_le hle

theorem hatPrice_smul {β : K} (hβ : 0 ≤ β) (p : Fin m → K) (S : Finset (Fin m)) :
    hatPrice (fun g => β * p g) S = β * hatPrice p S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨g₁, hg₁, hEq₁⟩ := exists_sdiff_eq_hatPrice (fun g => β * p g) hne
    obtain ⟨g₂, hg₂, hEq₂⟩ := exists_sdiff_eq_hatPrice p hne
    apply le_antisymm
    · calc
        hatPrice (fun g => β * p g) S ≤ spending (fun g => β * p g) (S \ {g₂}) :=
          hatPrice_le_sdiff_singleton _ hg₂
        _ = β * spending p (S \ {g₂}) := spending_smul β p _
        _ = β * hatPrice p S := by rw [hEq₂]
    · rw [← hEq₁, spending_smul]
      exact mul_le_mul_of_nonneg_left (hatPrice_le_sdiff_singleton p hg₁) hβ

/-- **Observation 2.2 (`ob:pEF1`, `main.tex:263-265`)**: under nonnegative prices on allocated
goods, `(x, p)` is `pEF1` if and only if `min(x, p) ≥ max(x, p̂)`. -/
theorem isPriceEnvyFree1_iff (hn : 0 < n) (A : BundleAllocation n m) (p : Fin m → K)
    (hp : ∀ i : Fin n, ∀ g ∈ A.bundle i, 0 ≤ p g) :
    IsPriceEnvyFree1 A p ↔ maxViolation hn A p ≤ minSpending hn A p := by
  have hiff_all : IsPriceEnvyFree1 A p ↔
      ∀ i j : Fin n, hatPrice p (A.bundle j) ≤ spending p (A.bundle i) := by
    constructor
    · intro hpef1 i j
      by_cases hlt : spending p (A.bundle i) < spending p (A.bundle j)
      · obtain ⟨g, hg, hle⟩ := hpef1 i j hlt
        exact (hatPrice_le_sdiff_singleton p hg).trans hle
      · push Not at hlt
        exact (hatPrice_le_spending (hp j)).trans hlt
    · intro hall i j hlt
      have hne : (A.bundle j).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hnn : 0 ≤ spending p (A.bundle i) := Finset.sum_nonneg fun g hg => hp i g hg
        rw [hemp, spending_empty] at hlt
        linarith
      obtain ⟨g, hg, hEq⟩ := exists_sdiff_eq_hatPrice p hne
      exact ⟨g, hg, hEq.trans_le (hall i j)⟩
  rw [hiff_all, le_minSpending_iff]
  constructor
  · intro h i
    exact (maxViolation_le_iff hn A p _).2 fun j => h i j
  · intro h i j
    exact (le_maxViolation hn A p j).trans (h i)

theorem mbbRatioOn_pos {W : AdditiveValuation n m K} {active : Finset (Fin m)}
    {p : Fin m → K} {i : Fin n} {g : Fin m} (hg : g ∈ active)
    (hpos_v : 0 < W.weight i g) (hpos_p : 0 < p g) :
    0 < mbbRatioOn W active p i :=
  (div_pos hpos_v hpos_p).trans_le (bangPerBuck_le_mbbRatioOn W p i hg)

theorem weight_le_mbbRatioOn_mul_price {W : AdditiveValuation n m K} {active : Finset (Fin m)}
    {p : Fin m → K} {i : Fin n} {g : Fin m} (hg : g ∈ active) (hp : 0 < p g) :
    W.weight i g ≤ mbbRatioOn W active p i * p g :=
  (div_le_iff₀ hp).1 (bangPerBuck_le_mbbRatioOn W p i hg)

omit [IsStrictOrderedRing K] in
theorem weight_eq_mbbRatioOn_mul_price {W : AdditiveValuation n m K} {active : Finset (Fin m)}
    {p : Fin m → K} {i : Fin n} {g : Fin m} (hmem : g ∈ mbbSetOn W active p i) (hp : 0 < p g) :
    W.weight i g = mbbRatioOn W active p i * p g :=
  (div_eq_iff hp.ne').1 (mem_mbbSetOn_iff.1 hmem).2

end OrderedField

/-! ### Lemma 2.4 (`lem:pEF1`): pEF1 + MBB implies EF1 and fPO -/

section LemmaPEF1

variable {n m : ℕ}

/-- **Lemma 2.4 (`lem:pEF1`, `main.tex:311-315`; Barman–Krishnamurthy–Vaish 2018)**: on a valid
fair division instance `(N, M, V)`, if `(x, p)` is a complete solution with positive prices such
that `(x, p)` is `pEF1` and `x_i ⊆ MBB_i` for every agent `i`, then `x` is both `EF1` and `fPO`. -/
theorem isEF1_and_fPO_of_pEF1_and_mbb {W : AdditiveValuation n m ℝ}
    (hvalid : IsValidInstance W) {A : BundleAllocation n m} (hcomp : A.IsComplete)
    {p : Fin m → ℝ} (hp : ∀ g : Fin m, 0 < p g)
    (hpef1 : IsPriceEnvyFree1 A p) (hmbb : IsMBBAllocation W A p) :
    W.toMonotoneValuation.IsEF1 A ∧ IsFractionalParetoOptimal W A := by
  have hα_pos : ∀ i : Fin n, 0 < mbbRatio W p i := fun i => by
    obtain ⟨g, hg⟩ := hvalid.2 i
    exact mbbRatioOn_pos (Finset.mem_univ g) hg (hp g)
  have hval_eq : ∀ i : Fin n,
      W.bundleVal i (A.bundle i) = mbbRatio W p i * spending p (A.bundle i) := fun i => by
    rw [AdditiveValuation.bundleVal, spending, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g hg => weight_eq_mbbRatioOn_mul_price (hmbb i hg) (hp g)
  have hval_le : ∀ (i : Fin n) (S : Finset (Fin m)),
      W.bundleVal i S ≤ mbbRatio W p i * spending p S := fun i S => by
    rw [AdditiveValuation.bundleVal, spending, Finset.mul_sum]
    exact Finset.sum_le_sum fun g _ =>
      weight_le_mbbRatioOn_mul_price (Finset.mem_univ g) (hp g)
  constructor
  · -- Part 1: EF1
    intro i j
    simp only [AdditiveValuation.toMonotoneValuation_val]
    by_cases hlt : W.bundleVal i (A.bundle i) < W.bundleVal i (A.bundle j)
    · right
      have hplt : spending p (A.bundle i) < spending p (A.bundle j) := by
        have hmul : mbbRatio W p i * spending p (A.bundle i) <
            mbbRatio W p i * spending p (A.bundle j) := by
          calc
            mbbRatio W p i * spending p (A.bundle i) = W.bundleVal i (A.bundle i) :=
              (hval_eq i).symm
            _ < W.bundleVal i (A.bundle j) := hlt
            _ ≤ mbbRatio W p i * spending p (A.bundle j) := hval_le i (A.bundle j)
        exact lt_of_mul_lt_mul_left hmul (hα_pos i).le
      obtain ⟨g, hg, hple⟩ := hpef1 i j hplt
      refine ⟨g, hg, ?_⟩
      calc
        W.bundleVal i (A.bundle j \ {g}) ≤ mbbRatio W p i * spending p (A.bundle j \ {g}) :=
          hval_le i _
        _ ≤ mbbRatio W p i * spending p (A.bundle i) :=
          mul_le_mul_of_nonneg_left hple (hα_pos i).le
        _ = W.bundleVal i (A.bundle i) := (hval_eq i).symm
    · exact Or.inl (not_lt.1 hlt)
  · -- Part 2: fPO via Proposition 2.1 (First Welfare Theorem)
    let budget : Fin n → ℝ := fun i => spending p (A.bundle i)
    have hbud : ∀ i : Fin n, 0 ≤ budget i := fun i => spending_nonneg (fun g => (hp g).le) _
    let M := LinearFisherMarket.unitSupply budget W.weight hbud W.weight_nonneg
    have hM_buyer : ∀ i : Fin n, ∃ g : Fin m, 0 < M.utility i g := by
      simpa [M] using hvalid.2
    have hM_good : ∀ g : Fin m, ∃ i : Fin n, 0 < M.utility i g := by
      simpa [M] using hvalid.1
    rw [isFractionalParetoOptimal_iff_market_isParetoOptimal W A budget hbud]
    refine ⟨hcomp, prop_first_welfare (M := M) (p := p) ?_ hM_buyer⟩
    rw [LinearFisherMarket.isEquilibrium_iff_bangPerBuck hM_buyer hM_good]
    refine ⟨hp, (isFractionalAllocation_toFractional A).1, fun g => by
        simpa [M] using sum_toFractional_eq_one hcomp g,
      fun i => ?_, fun i g hxg g' => ?_⟩
    · simp only [expenditure_eq_sum, toFractional, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_mem, Finset.univ_inter, M, LinearFisherMarket.unitSupply_budget, budget,
        spending]
    · have hmem : g ∈ A.bundle i := by
        dsimp [toFractional] at hxg
        split_ifs at hxg with hm
        · exact hm
        · exact (lt_irrefl (0 : ℝ) hxg).elim
      have hgmbb := (mem_mbbSetOn_iff.1 (hmbb i hmem)).2
      have hle := bangPerBuck_le_mbbRatioOn W p i (Finset.mem_univ g')
      simpa only [M, LinearFisherMarket.bangPerBuck_eq, LinearFisherMarket.unitSupply_utility,
        bangPerBuck, ← hgmbb] using hle

end LemmaPEF1

/-! ### Example 2.3 (Table 1, `main.tex:282-308`) -/

section Example23

/-- Valuation matrix of Example 2.3 (Table 1, `main.tex:284-297`) with 3 agents and 5 goods. -/
@[expose] def exampleVal : AdditiveValuation 3 5 ℚ where
  weight
    | 0, 0 => 6 | 0, 1 => 5 | 0, 2 => 0 | 0, 3 => 0 | 0, 4 => 0
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 7 | 1, 3 => 3 | 1, 4 => 0
    | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 6 | 2, 3 => 3 | 2, 4 => 4
  weight_nonneg i g := by fin_cases i <;> fin_cases g <;> norm_num

/-- Allocation `x_1 = {1,2}, x_2 = {3,4}, x_3 = {5}` of Example 2.3 (`main.tex:299`). -/
@[expose] def exampleAlloc : BundleAllocation 3 5 :=
  BundleAllocation.ofAssignment fun
    | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2

/-- Price vector `p = (6, 5, 7, 3, 4)` of Example 2.3 (`main.tex:299`). -/
@[expose] def examplePrice : Fin 5 → ℚ
  | 0 => 6 | 1 => 5 | 2 => 7 | 3 => 3 | 4 => 4

private theorem example_mbbRatio_eq (i : Fin 3) :
    mbbRatioOn exampleVal Finset.univ examplePrice i = 1 := by
  apply le_antisymm
  · obtain ⟨g, -, hg⟩ := exists_mem_mbbSetOn exampleVal Finset.univ_nonempty examplePrice i
    rw [← (mem_mbbSetOn_iff.1 hg).2]
    fin_cases i <;> fin_cases g <;>
      simp [bangPerBuck, exampleVal, examplePrice] <;> norm_num
  · fin_cases i
    · simpa [bangPerBuck, exampleVal, examplePrice] using
        bangPerBuck_le_mbbRatioOn exampleVal examplePrice (0 : Fin 3) (Finset.mem_univ (0 : Fin 5))
    · simpa [bangPerBuck, exampleVal, examplePrice] using
        bangPerBuck_le_mbbRatioOn exampleVal examplePrice (1 : Fin 3) (Finset.mem_univ (2 : Fin 5))
    · simpa [bangPerBuck, exampleVal, examplePrice] using
        bangPerBuck_le_mbbRatioOn exampleVal examplePrice (2 : Fin 3) (Finset.mem_univ (4 : Fin 5))

/-- Verification of the MBB sets in Example 2.3 (`main.tex:300-306`). -/
theorem example_mbbSets :
    mbbSet exampleVal examplePrice 0 = {0, 1} ∧
    mbbSet exampleVal examplePrice 1 = {2, 3} ∧
    mbbSet exampleVal examplePrice 2 = {3, 4} := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext g
    simp only [mbbSet, mem_mbbSetOn_iff, Finset.mem_univ, true_and, example_mbbRatio_eq,
      Finset.mem_insert, Finset.mem_singleton]
    fin_cases g <;> simp [bangPerBuck, exampleVal, examplePrice] <;> norm_num

private theorem example_bundles :
    exampleAlloc.bundle 0 = {0, 1} ∧
    exampleAlloc.bundle 1 = {2, 3} ∧
    exampleAlloc.bundle 2 = {4} := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext g; fin_cases g <;> simp [exampleAlloc])

private theorem example_spendings :
    spending examplePrice (exampleAlloc.bundle 0) = 11 ∧
    spending examplePrice (exampleAlloc.bundle 1) = 10 ∧
    spending examplePrice (exampleAlloc.bundle 2) = 4 := by
  rcases example_bundles with ⟨h0, h1, h2⟩
  rw [h0, h1, h2]
  refine ⟨?_, ?_, ?_⟩ <;> simp [spending, examplePrice] <;> norm_num

private theorem example_hatPrices :
    hatPrice examplePrice (exampleAlloc.bundle 0) = 5 ∧
    hatPrice examplePrice (exampleAlloc.bundle 1) = 3 ∧
    hatPrice examplePrice (exampleAlloc.bundle 2) = 0 := by
  rcases example_bundles with ⟨h0, h1, h2⟩
  rw [h0, h1, h2]
  refine ⟨?_, ?_, by simp⟩
  · apply le_antisymm
    · exact (hatPrice_le_sdiff_singleton examplePrice (g := 0) (by simp)).trans_eq
        (by simp [spending, examplePrice])
    · obtain ⟨g, hg, hEq⟩ := exists_sdiff_eq_hatPrice examplePrice (S := {0, 1}) (by simp)
      rw [← hEq]
      rcases Finset.mem_insert.1 hg with rfl | hg1
      · simp [spending, examplePrice]
      · rw [Finset.mem_singleton.1 hg1]; simp [spending, examplePrice]; norm_num
  · apply le_antisymm
    · exact (hatPrice_le_sdiff_singleton examplePrice (g := 2) (by simp)).trans_eq
        (by simp [spending, examplePrice])
    · obtain ⟨g, hg, hEq⟩ := exists_sdiff_eq_hatPrice examplePrice (S := {2, 3}) (by simp)
      rw [← hEq]
      rcases Finset.mem_insert.1 hg with rfl | hg1
      · simp [spending, examplePrice]
      · rw [Finset.mem_singleton.1 hg1]; simp [spending, examplePrice]; norm_num

/-- Verification that agent 3 (`2 : Fin 3`) is the unique minimum spender and agent 1
(`0 : Fin 3`) is the unique maximum violator in Example 2.3 (`main.tex:301`). -/
theorem example_minSpender_and_maxViolator :
    minSpenderSet (by omega) exampleAlloc examplePrice = {2} ∧
    maxViolatorSet (by omega) exampleAlloc examplePrice = {0} := by
  rcases example_spendings with ⟨hs0, hs1, hs2⟩
  rcases example_hatPrices with ⟨hh0, hh1, hh2⟩
  have hmin : minSpending (by omega) exampleAlloc examplePrice = 4 := by
    apply le_antisymm
    · exact hs2 ▸ minSpending_le (by omega) exampleAlloc examplePrice 2
    · rw [le_minSpending_iff]
      rintro ⟨_ | _ | _ | _, hlt⟩
      · rw [show (⟨0, hlt⟩ : Fin 3) = 0 from rfl, hs0]; norm_num
      · rw [show (⟨1, hlt⟩ : Fin 3) = 1 from rfl, hs1]; norm_num
      · rw [show (⟨2, hlt⟩ : Fin 3) = 2 from rfl, hs2]
      · omega
  have hmax : maxViolation (by omega) exampleAlloc examplePrice = 5 := by
    apply le_antisymm
    · rw [maxViolation_le_iff]
      rintro ⟨_ | _ | _ | _, hlt⟩
      · rw [show (⟨0, hlt⟩ : Fin 3) = 0 from rfl, hh0]
      · rw [show (⟨1, hlt⟩ : Fin 3) = 1 from rfl, hh1]; norm_num
      · rw [show (⟨2, hlt⟩ : Fin 3) = 2 from rfl, hh2]; norm_num
      · omega
    · exact hh0 ▸ le_maxViolation (by omega) exampleAlloc examplePrice 0
  refine ⟨?_, ?_⟩
  · ext i
    simp only [mem_minSpenderSet, hmin, Finset.mem_singleton]
    fin_cases i <;> dsimp only <;> simp [hs0, hs1, hs2]
  · ext i
    simp only [mem_maxViolatorSet, hmax, Finset.mem_singleton]
    fin_cases i <;> dsimp only <;> simp [hh0, hh1, hh2]

/-- Example 2.3 is a valid instance satisfying Hall's condition. -/
theorem example_valid_and_hall :
    IsValidInstance exampleVal ∧ SatisfiesHallCondition exampleVal := by
  refine ⟨⟨fun g => ?_, fun i => ?_⟩, fun S => ?_⟩
  · fin_cases g
    · exact ⟨0, by norm_num [exampleVal]⟩
    · exact ⟨0, by norm_num [exampleVal]⟩
    · exact ⟨1, by norm_num [exampleVal]⟩
    · exact ⟨1, by norm_num [exampleVal]⟩
    · exact ⟨2, by norm_num [exampleVal]⟩
  · fin_cases i
    · exact ⟨0, by norm_num [exampleVal]⟩
    · exact ⟨2, by norm_num [exampleVal]⟩
    · exact ⟨4, by norm_num [exampleVal]⟩
  · have hinj : Function.Injective (fun i : Fin 3 =>
        match i with | 0 => (0 : Fin 5) | 1 => 2 | 2 => 4) := by
      intro a b h; fin_cases a <;> fin_cases b <;> simp_all
    let f : Fin 3 → Fin 5 := fun i => match i with | 0 => 0 | 1 => 2 | 2 => 4
    have hsub : S.image f ⊆ valNeighbors exampleVal S := by
      intro g hg
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hg
      rw [mem_valNeighbors]
      refine ⟨i, hi, ?_⟩
      fin_cases i <;> norm_num [f, exampleVal]
    calc
      S.card = (S.image f).card := (Finset.card_image_of_injective S hinj).symm
      _ ≤ (valNeighbors exampleVal S).card := Finset.card_le_card hsub

end Example23

end Papers.arxiv_2411_01810
