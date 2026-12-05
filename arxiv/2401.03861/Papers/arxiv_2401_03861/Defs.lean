module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenjiro Takazawa, "Pure Nash Equilibria in
   Weighted Congestion Games with Complementarities and Beyond", arXiv:2401.03861 (v1),
   https://arxiv.org/abs/2401.03861. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.BasisExchange
public import PaperLib.Optimization.GameTheory.ResourceCongestionGame
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Foundational Matroid Lemmas, Set-Functional Costs, and Symmetric Aggregation

This module formalizes the foundational matroid properties, set-functional congestion games, and
symmetric aggregation primitives from Sections 2.1, 2.3, 2.4, and 3.1 of Kenjiro Takazawa,
*Pure Nash Equilibria in Weighted Congestion Games with Complementarities and Beyond*
(`arXiv:2401.03861v1`), under standard Lean axioms:

- **Section 2.1**: Equivalence between Takazawa's base-family exchange
  characterization `(EX)` and `GameTheory.IsMatroidStrategyFamily` on finite resource sets
  (`isMatroidStrategyFamily_iff_exchange`), equicardinality of strategy bases
  (`isMatroidStrategyFamily_ncard_eq`), Lemma 2.1 (`\label{LEMsimul}`, simultaneous basis exchange
  `matroid_simultaneous_exchange` and `isMatroidStrategyFamily_simultaneous_exchange`), and
  Lemma 2.2 (`\label{LEMgreedy}`, sum-minimizing matroid bases minimize bottleneck cost via `(EX)`,
  `matroid_forall_exists_le_of_finsum_le` and `matroid_sSup_le_of_finsum_le`).
- **Section 2.3**: Congestion games with set-functional costs
  (`SetFunctionalCongestionGame`, `SetFunctionalCongestionGame.cost`,
  `SetFunctionalCongestionGame.IsPureNashEquilibrium`) and the canonical reduction
  `\eqref{EQreduction}` from weighted congestion games (`weightedToSetFunctional`).
- **Sections 2.4 and 3.1**: Coordinate extension
  (`appendLast`), symmetric aggregation (`IsSymmetricAggregation`), Definition 3.1
  (`\label{DEFwm}`, `IsWeaklyMonotone`), monotonicity implies weak monotonicity
  (`isWeaklyMonotone_of_monotone`), Definition 3.2 (`\label{DEFmonotonecost}`, `IsMonotoneWrt`),
  bottleneck and `L^p` aggregation (`\eqref{EQlp}`, `bottleneckAggregation`, `lpAggregation`,
  `lpAggregation_eq_piLp_norm`), and permutation-invariant subset evaluation (`evalSymmetric`).

## Source correspondence

Anchored to `main.tex` (`arXiv:2401.03861v1`):

- `\label{SECmatroid}` (`main.tex:314-331`): `isMatroidStrategyFamily_iff_exchange`,
  `isMatroidStrategyFamily_ncard_eq`.
- `\label{LEMsimul}` (`main.tex:333-360`): `matroid_simultaneous_exchange`,
  `isMatroidStrategyFamily_simultaneous_exchange`.
- `\label{LEMgreedy}` (`main.tex:362-396`): `matroid_forall_exists_le_of_finsum_le`,
  `matroid_sSup_le_of_finsum_le`.
- `\label{SECwp}` (`main.tex:518-547`, `\eqref{EQreduction}`): `SetFunctionalCongestionGame`,
  `SetFunctionalCongestionGame.cost`, `SetFunctionalCongestionGame.IsPureNashEquilibrium`,
  `weightedToSetFunctional`.
- `\label{DEFwm}`, `\eqref{EQlp}` (`main.tex:685-689`, `766-813`):
  `appendLast`, `IsSymmetricAggregation`, `IsWeaklyMonotone`, `isWeaklyMonotone_of_monotone`,
  `IsMonotoneWrt`, `isMonotoneWrt_of_monotone`, `bottleneckAggregation`, `lpAggregation`,
  `lpAggregation_eq_piLp_norm`, `evalSymmetric`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2401_03861

open scoped NNReal

/-! ### Section 2.1: Matroid Base Families, Simultaneous Exchange, and Bottleneck Optimality -/

/-- On a finite resource set `E`, `GameTheory.IsMatroidStrategyFamily S` holds if and only if each
player's strategy family `S i` is nonempty and satisfies the base exchange axiom `(EX)`. -/
theorem isMatroidStrategyFamily_iff_exchange {N E : Type*} [Finite E] {S : N → Set (Set E)} :
    GameTheory.IsMatroidStrategyFamily S ↔
      ∀ i, (S i).Nonempty ∧ Matroid.ExchangeProperty (· ∈ S i) := by
  refine ⟨fun hmat i ↦ ⟨hmat.strategies_nonempty i, ?_⟩, fun hex ↦ ?_⟩
  · obtain ⟨M, hM⟩ := GameTheory.isMatroidStrategyFamily_iff.mp hmat
    rw [hM i]
    intro B₁ B₂ hB₁ hB₂ e he
    exact hB₁.exchange hB₂ he
  · rw [GameTheory.isMatroidStrategyFamily_iff]
    refine ⟨fun i ↦ Matroid.ofIsBaseOfFinite (Set.toFinite Set.univ) (· ∈ S i)
      (hex i).1 (hex i).2 (fun B _ ↦ Set.subset_univ B), fun i ↦ ?_⟩
    ext B
    have hEq := congr_fun (Matroid.ofIsBaseOfFinite_isBase (Set.toFinite Set.univ) (· ∈ S i)
      (hex i).1 (hex i).2 (fun B _ ↦ Set.subset_univ B)) B
    exact Iff.of_eq hEq.symm

/-- All feasible strategies of a player in a matroid strategy family have equal cardinality. -/
theorem isMatroidStrategyFamily_ncard_eq {N E : Type*} [Finite E] {S : N → Set (Set E)}
    (hmat : GameTheory.IsMatroidStrategyFamily S) {i : N} {B₁ B₂ : Set E}
    (hB₁ : B₁ ∈ S i) (hB₂ : B₂ ∈ S i) :
    B₁.ncard = B₂.ncard := by
  have hfin₁ : B₁.Finite := Set.toFinite B₁
  have hfin₂ : B₂.Finite := Set.toFinite B₂
  obtain ⟨M, hM⟩ := GameTheory.isMatroidStrategyFamily_iff.mp hmat
  rw [hM i] at hB₁ hB₂
  exact (Nat.cast_inj (R := ℕ∞)).mp
    ((hfin₁.cast_ncard_eq.trans (hB₁.encard_eq_encard_of_isBase hB₂)).trans
      hfin₂.cast_ncard_eq.symm)

/-- Brualdi simultaneous exchange in `Matroid` form: for any two bases `B₁` and `B₂` of a matroid
`M` and any `e ∈ B₁ \ B₂`, there exists `f ∈ B₂ \ B₁` such that both `insert f (B₁ \ {e})` and
`insert e (B₂ \ {f})` are bases of `M`. -/
theorem matroid_simultaneous_exchange {E : Type*} {M : Matroid E} {B₁ B₂ : Set E}
    (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂) {e : E} (he : e ∈ B₁ \ B₂) :
    ∃ f ∈ B₂ \ B₁, M.IsBase (insert f (B₁ \ {e})) ∧ M.IsBase (insert e (B₂ \ {f})) :=
  hB₁.symmetric_exchange hB₂ he

/-- Simultaneous basis exchange for matroid strategy families: in any matroid strategy family `S`,
for `B₁, B₂ ∈ S i` and `e ∈ B₁ \ B₂`, there exists `f ∈ B₂ \ B₁` such that both
`insert f (B₁ \ {e})` and `insert e (B₂ \ {f})` belong to `S i`. -/
theorem isMatroidStrategyFamily_simultaneous_exchange {N E : Type*} {S : N → Set (Set E)}
    (hmat : GameTheory.IsMatroidStrategyFamily S) {i : N} {B₁ B₂ : Set E}
    (hB₁ : B₁ ∈ S i) (hB₂ : B₂ ∈ S i) {e : E} (he : e ∈ B₁ \ B₂) :
    ∃ f ∈ B₂ \ B₁, insert f (B₁ \ {e}) ∈ S i ∧ insert e (B₂ \ {f}) ∈ S i := by
  obtain ⟨M, hM⟩ := GameTheory.isMatroidStrategyFamily_iff.mp hmat
  rw [hM i] at hB₁ hB₂ ⊢
  exact matroid_simultaneous_exchange hB₁ hB₂ he

private lemma finsum_mem_insert_of_notMem {E : Type*} [Finite E] (c : E → ℝ) {s : Set E} {x : E}
    (hx : x ∉ s) :
    (∑ᶠ y ∈ insert x s, c y) = c x + ∑ᶠ y ∈ s, c y := by
  classical
  have hs : s.Finite := Set.toFinite s
  have hxs : (insert x s).Finite := hs.insert x
  rw [finsum_mem_eq_finite_toFinset_sum _ hxs, finsum_mem_eq_finite_toFinset_sum _ hs]
  have hfinset : hxs.toFinset = insert x hs.toFinset := by
    ext y
    simp
  rw [hfinset, Finset.sum_insert (by simpa using hx)]

/-- Elementwise basis optimality via base exchange: on a finite ground set `E`, if a base `B₁` of
`M` minimizes `∑ᶠ e ∈ B, c e` over all bases `B` of `M`, then for every base `B₂` and every
`e ∈ B₁` there exists `f ∈ B₂` with `c e ≤ c f`. -/
theorem matroid_forall_exists_le_of_finsum_le {E : Type*} [Finite E] {M : Matroid E} (c : E → ℝ)
    {B₁ B₂ : Set E} (hB₁ : M.IsBase B₁)
    (hmin : ∀ B, M.IsBase B → (∑ᶠ e ∈ B₁, c e) ≤ ∑ᶠ e ∈ B, c e) (hB₂ : M.IsBase B₂) :
    ∀ e ∈ B₁, ∃ f ∈ B₂, c e ≤ c f := by
  intro e heB₁
  by_contra! hlt
  have he_not_B₂ : e ∉ B₂ := fun heB₂ ↦ lt_irrefl (c e) (hlt e heB₂)
  obtain ⟨f, hf, hB₁'⟩ := hB₁.exchange hB₂ ⟨heB₁, he_not_B₂⟩
  have hf_not : f ∉ B₁ \ {e} := fun h ↦ hf.2 h.1
  have he_not : e ∉ B₁ \ {e} := fun h ↦ h.2 rfl
  have hsum_B₁ : (∑ᶠ x ∈ B₁, c x) = c e + ∑ᶠ x ∈ B₁ \ {e}, c x := by
    conv_lhs => rw [← Set.insert_sdiff_self_of_mem heB₁]
    exact finsum_mem_insert_of_notMem c he_not
  have hsum_B₁' : (∑ᶠ x ∈ insert f (B₁ \ {e}), c x) = c f + ∑ᶠ x ∈ B₁ \ {e}, c x :=
    finsum_mem_insert_of_notMem c hf_not
  have hle := hmin (insert f (B₁ \ {e})) hB₁'
  have hcf_lt : c f < c e := hlt f hf.1
  linarith

/-- Bottleneck optimality of sum-minimizing bases: on a finite ground set `E`, any base `B₁`
minimizing `∑ᶠ e ∈ B, c e` among all bases of `M` also minimizes `sSup (c '' B)` among all bases
of `M`. -/
theorem matroid_sSup_le_of_finsum_le {E : Type*} [Finite E] {M : Matroid E} (c : E → ℝ)
    {B₁ B₂ : Set E} (hB₁ : M.IsBase B₁)
    (hmin : ∀ B, M.IsBase B → (∑ᶠ e ∈ B₁, c e) ≤ ∑ᶠ e ∈ B, c e) (hB₂ : M.IsBase B₂) :
    sSup (c '' B₁) ≤ sSup (c '' B₂) := by
  rcases B₁.eq_empty_or_nonempty with rfl | hne
  · have hB₂_empty : B₂ = ∅ := by
      have henc := hB₁.encard_eq_encard_of_isBase hB₂
      simpa using henc.symm
    subst hB₂_empty
    exact le_rfl
  · refine csSup_le (hne.image c) ?_
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨f, hf, hle⟩ := matroid_forall_exists_le_of_finsum_le c hB₁ hmin hB₂ e he
    exact hle.trans (le_csSup (Set.toFinite (c '' B₂)).bddAbove (Set.mem_image_of_mem c hf))

/-! ### Section 2.3: Set-Functional Congestion Games and Reduction from Weighted Games -/

/-- A congestion game with set-functional costs: each resource `e : E` has a monotonically
nondecreasing player-subset cost function `resourceCost e : Set N → ℝ≥0`. -/
@[ext]
structure SetFunctionalCongestionGame (N E : Type*) where
  /-- Feasible resource-subset strategies available to each player. -/
  strategies : N → Set (Set E)
  /-- Every player possesses at least one feasible strategy. -/
  strategies_nonempty : ∀ i, (strategies i).Nonempty
  /-- Set-functional resource cost `c_e : Set N → ℝ≥0` of each resource `e`. -/
  resourceCost : E → Set N → ℝ≥0
  /-- Each resource cost set-function is monotonically nondecreasing under `⊆`. -/
  resourceCost_mono : ∀ e, Monotone (resourceCost e)

/-- Cost `γ_i(S) = ∑_{e ∈ S_i} c_e(N_e(S))` imposed on player `i` under profile `S`. -/
noncomputable def SetFunctionalCongestionGame.cost {N E : Type*}
    (G : SetFunctionalCongestionGame N E) (i : N) (S : N → Set E) : ℝ :=
  ∑ᶠ e ∈ S i, (G.resourceCost e (GameTheory.playersUsing S e) : ℝ)

/-- Definitional equality for `SetFunctionalCongestionGame.cost`. -/
theorem SetFunctionalCongestionGame.cost_def {N E : Type*} (G : SetFunctionalCongestionGame N E)
    (i : N) (S : N → Set E) :
    G.cost i S = ∑ᶠ e ∈ S i, (G.resourceCost e (GameTheory.playersUsing S e) : ℝ) := by
  rfl

/-- Pure Nash equilibrium in a congestion game with set-functional costs. -/
def SetFunctionalCongestionGame.IsPureNashEquilibrium {N E : Type*} [DecidableEq N]
    (G : SetFunctionalCongestionGame N E) (S : N → Set E) : Prop :=
  GameTheory.IsNashEquilibriumOn G.strategies (fun i x ↦ OrderDual.toDual (G.cost i x)) S

/-- Definitional equality for `SetFunctionalCongestionGame.IsPureNashEquilibrium`. -/
theorem SetFunctionalCongestionGame.isPureNashEquilibrium_def {N E : Type*} [DecidableEq N]
    (G : SetFunctionalCongestionGame N E) (S : N → Set E) :
    G.IsPureNashEquilibrium S =
      GameTheory.IsNashEquilibriumOn G.strategies (fun i x ↦ OrderDual.toDual (G.cost i x)) S := by
  rfl

@[simp, grind =]
theorem SetFunctionalCongestionGame.isPureNashEquilibrium_iff {N E : Type*} [DecidableEq N]
    {G : SetFunctionalCongestionGame N E} {S : N → Set E} :
    G.IsPureNashEquilibrium S ↔
      (∀ i, S i ∈ G.strategies i) ∧
        ∀ i, ∀ B ∈ G.strategies i, G.cost i S ≤ G.cost i (Function.update S i B) := by
  exact GameTheory.isNashEquilibriumOn_iff

/-- Canonical player-weight reduction embedding a weighted congestion game on a finite player set
into a set-functional congestion game via `c'_e(X) = c_e(w(X))`. -/
noncomputable def weightedToSetFunctional {N E : Type*} [Finite N]
    (G : GameTheory.WeightedResourceCongestionGame N E) : SetFunctionalCongestionGame N E where
  strategies := G.strategies
  strategies_nonempty := G.strategies_nonempty
  resourceCost e X := G.resourceCost e (GameTheory.totalPlayerWeight G.weight X)
  resourceCost_mono e := (G.resourceCost_mono e).comp (GameTheory.totalPlayerWeight_mono G.weight)

/-- Definitional equality for `weightedToSetFunctional`. -/
theorem weightedToSetFunctional_def {N E : Type*} [Finite N]
    (G : GameTheory.WeightedResourceCongestionGame N E) :
    weightedToSetFunctional G =
      { strategies := G.strategies
        strategies_nonempty := G.strategies_nonempty
        resourceCost := fun e X ↦ G.resourceCost e (GameTheory.totalPlayerWeight G.weight X)
        resourceCost_mono := fun e ↦
          (G.resourceCost_mono e).comp (GameTheory.totalPlayerWeight_mono G.weight) } := by
  rfl

@[simp, grind =]
theorem weightedToSetFunctional_strategies {N E : Type*} [Finite N]
    (G : GameTheory.WeightedResourceCongestionGame N E) :
    (weightedToSetFunctional G).strategies = G.strategies := by
  rfl

@[simp, grind =]
theorem weightedToSetFunctional_resourceCost {N E : Type*} [Finite N]
    (G : GameTheory.WeightedResourceCongestionGame N E) (e : E) (X : Set N) :
    (weightedToSetFunctional G).resourceCost e X =
      G.resourceCost e (GameTheory.totalPlayerWeight G.weight X) := by
  rfl

@[simp, grind =]
theorem weightedToSetFunctional_cost {N E : Type*} [Finite N]
    (G : GameTheory.WeightedResourceCongestionGame N E) (i : N) (S : N → Set E) :
    (weightedToSetFunctional G).cost i S = G.cost i S := by
  rw [SetFunctionalCongestionGame.cost_def, GameTheory.WeightedResourceCongestionGame.cost_def]
  rfl

/-- Pure Nash equilibria of `weightedToSetFunctional G` coincide with those of `G`. -/
theorem weightedToSetFunctional_isPureNashEquilibrium_iff {N E : Type*} [Finite N] [DecidableEq N]
    {G : GameTheory.WeightedResourceCongestionGame N E} {S : N → Set E} :
    (weightedToSetFunctional G).IsPureNashEquilibrium S ↔ G.IsPureNashEquilibrium S := by
  simp [SetFunctionalCongestionGame.isPureNashEquilibrium_iff,
    GameTheory.WeightedResourceCongestionGame.isPureNashEquilibrium_iff]

/-! ### Sections 2.4 & 3.1: Symmetric Aggregation Functions and Weak Monotonicity -/

/-- Extends an `(r - 1)`-tuple `v' : Fin (r - 1) → ℝ≥0` by placing `x : ℝ≥0` in the final slot
`(v', x)`. -/
def appendLast {r : ℕ} (v' : Fin (r - 1) → ℝ≥0) (x : ℝ≥0) : Fin r → ℝ≥0 :=
  fun j ↦ if h : j.1 < r - 1 then v' ⟨j.1, h⟩ else x

/-- Definitional equality for `appendLast`. -/
theorem appendLast_def {r : ℕ} (v' : Fin (r - 1) → ℝ≥0) (x : ℝ≥0) :
    appendLast v' x = fun j ↦ if h : j.1 < r - 1 then v' ⟨j.1, h⟩ else x := by
  rfl

@[simp, grind =]
theorem appendLast_apply_lt {r : ℕ} (v' : Fin (r - 1) → ℝ≥0) (x : ℝ≥0) (j : Fin r)
    (h : j.1 < r - 1) :
    appendLast v' x j = v' ⟨j.1, h⟩ := by
  rw [appendLast_def]
  simp [h]

@[simp, grind =]
theorem appendLast_apply_ge {r : ℕ} (v' : Fin (r - 1) → ℝ≥0) (x : ℝ≥0) (j : Fin r)
    (h : r - 1 ≤ j.1) :
    appendLast v' x j = x := by
  rw [appendLast_def]
  simp [not_lt.mpr h]

/-- Coordinatewise monotonicity of `appendLast` in both arguments. -/
theorem appendLast_mono {r : ℕ} {v₁ v₂ : Fin (r - 1) → ℝ≥0} {x₁ x₂ : ℝ≥0}
    (hv : v₁ ≤ v₂) (hx : x₁ ≤ x₂) :
    appendLast v₁ x₁ ≤ appendLast v₂ x₂ := by
  intro j
  by_cases hj : j.1 < r - 1
  · simp [hj, hv ⟨j.1, hj⟩]
  · simp [not_lt.mp hj, hx]

/-- Permutation invariance `g(v ∘ σ) = g(v)` of an `r`-ary aggregation function `g`. -/
def IsSymmetricAggregation {r : ℕ} (g : (Fin r → ℝ≥0) → ℝ) : Prop :=
  ∀ (v : Fin r → ℝ≥0) (σ : Equiv.Perm (Fin r)), g (v ∘ σ) = g v

/-- Definitional equality for `IsSymmetricAggregation`. -/
theorem isSymmetricAggregation_def {r : ℕ} (g : (Fin r → ℝ≥0) → ℝ) :
    IsSymmetricAggregation g = ∀ (v : Fin r → ℝ≥0) (σ : Equiv.Perm (Fin r)), g (v ∘ σ) = g v := by
  rfl

@[simp, grind =]
theorem isSymmetricAggregation_iff {r : ℕ} {g : (Fin r → ℝ≥0) → ℝ} :
    IsSymmetricAggregation g ↔ ∀ (v : Fin r → ℝ≥0) (σ : Equiv.Perm (Fin r)), g (v ∘ σ) = g v := by
  rfl

/-- An aggregation function `g : (Fin r → ℝ≥0) → ℝ` is *weakly monotone* if for all
`x, y ∈ ℝ≥0`, either `g(v', x) ≤ g(v', y)` for all `v'` or `g(v', y) ≤ g(v', x)` for all `v'`. -/
def IsWeaklyMonotone {r : ℕ} (g : (Fin r → ℝ≥0) → ℝ) : Prop :=
  ∀ x y : ℝ≥0,
    (∀ v' : Fin (r - 1) → ℝ≥0, g (appendLast v' x) ≤ g (appendLast v' y)) ∨
      (∀ v' : Fin (r - 1) → ℝ≥0, g (appendLast v' y) ≤ g (appendLast v' x))

/-- Definitional equality for `IsWeaklyMonotone`. -/
theorem isWeaklyMonotone_def {r : ℕ} (g : (Fin r → ℝ≥0) → ℝ) :
    IsWeaklyMonotone g =
      ∀ x y : ℝ≥0,
        (∀ v' : Fin (r - 1) → ℝ≥0, g (appendLast v' x) ≤ g (appendLast v' y)) ∨
          (∀ v' : Fin (r - 1) → ℝ≥0, g (appendLast v' y) ≤ g (appendLast v' x)) := by
  rfl

@[simp, grind =]
theorem isWeaklyMonotone_iff {r : ℕ} {g : (Fin r → ℝ≥0) → ℝ} :
    IsWeaklyMonotone g ↔
      ∀ x y : ℝ≥0,
        (∀ v' : Fin (r - 1) → ℝ≥0, g (appendLast v' x) ≤ g (appendLast v' y)) ∨
          (∀ v' : Fin (r - 1) → ℝ≥0, g (appendLast v' y) ≤ g (appendLast v' x)) := by
  rfl

/-- Every coordinatewise monotonically nondecreasing aggregation function is weakly monotone. -/
theorem isWeaklyMonotone_of_monotone {r : ℕ} {g : (Fin r → ℝ≥0) → ℝ} (hg : Monotone g) :
    IsWeaklyMonotone g := by
  rw [isWeaklyMonotone_iff]
  intro x y
  rcases le_total x y with hxy | hyx
  · exact Or.inl fun v' ↦ hg (appendLast_mono (le_refl v') hxy)
  · exact Or.inr fun v' ↦ hg (appendLast_mono (le_refl v') hyx)

/-- A cost function `c : α → ℝ≥0` on a preordered domain `α` is *monotonically nondecreasing with
respect to `g`* if `x ≤ y` implies `g(v', c(x)) ≤ g(v', c(y))` for all `v'`. -/
def IsMonotoneWrt {α : Type*} [Preorder α] {r : ℕ} (g : (Fin r → ℝ≥0) → ℝ)
    (c : α → ℝ≥0) : Prop :=
  ∀ ⦃x y : α⦄, x ≤ y →
    ∀ v' : Fin (r - 1) → ℝ≥0, g (appendLast v' (c x)) ≤ g (appendLast v' (c y))

/-- Definitional equality for `IsMonotoneWrt`. -/
theorem isMonotoneWrt_def {α : Type*} [Preorder α] {r : ℕ} (g : (Fin r → ℝ≥0) → ℝ)
    (c : α → ℝ≥0) :
    IsMonotoneWrt g c =
      ∀ ⦃x y : α⦄, x ≤ y →
        ∀ v' : Fin (r - 1) → ℝ≥0, g (appendLast v' (c x)) ≤ g (appendLast v' (c y)) := by
  rfl

@[simp, grind =]
theorem isMonotoneWrt_iff {α : Type*} [Preorder α] {r : ℕ} {g : (Fin r → ℝ≥0) → ℝ}
    {c : α → ℝ≥0} :
    IsMonotoneWrt g c ↔
      ∀ ⦃x y : α⦄, x ≤ y →
        ∀ v' : Fin (r - 1) → ℝ≥0, g (appendLast v' (c x)) ≤ g (appendLast v' (c y)) := by
  rfl

/-- Any monotonically nondecreasing cost function `c` is monotonically nondecreasing with respect
to any coordinatewise monotone aggregation function `g`. -/
theorem isMonotoneWrt_of_monotone {α : Type*} [Preorder α] {r : ℕ} {g : (Fin r → ℝ≥0) → ℝ}
    {c : α → ℝ≥0} (hg : Monotone g) (hc : Monotone c) :
    IsMonotoneWrt g c := by
  rw [isMonotoneWrt_iff]
  intro x y hxy v'
  exact hg (appendLast_mono (le_refl v') (hc hxy))

/-- Bottleneck (maximum) aggregation function `v ↦ sup_{j} v_j` on `Fin r → ℝ≥0`. -/
noncomputable def bottleneckAggregation (r : ℕ) (v : Fin r → ℝ≥0) : ℝ :=
  sSup ((fun j : Fin r ↦ (v j : ℝ)) '' Set.univ)

/-- Definitional equality for `bottleneckAggregation`. -/
theorem bottleneckAggregation_def (r : ℕ) (v : Fin r → ℝ≥0) :
    bottleneckAggregation r v = sSup ((fun j : Fin r ↦ (v j : ℝ)) '' Set.univ) := by
  rfl

/-- `bottleneckAggregation r` is symmetric under coordinate permutations. -/
theorem isSymmetricAggregation_bottleneckAggregation {r : ℕ} :
    IsSymmetricAggregation (bottleneckAggregation r) := by
  rw [isSymmetricAggregation_iff]
  intro v σ
  rw [bottleneckAggregation_def, bottleneckAggregation_def]
  congr 1
  ext z
  simp only [Set.mem_image, Set.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨σ j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩

/-- `bottleneckAggregation r` is coordinatewise monotonically nondecreasing. -/
theorem monotone_bottleneckAggregation {r : ℕ} :
    Monotone (bottleneckAggregation r) := by
  intro v₁ v₂ hv
  rw [bottleneckAggregation_def, bottleneckAggregation_def]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hemp₁ : ((fun j : Fin 0 ↦ (v₁ j : ℝ)) '' Set.univ) = ∅ := by simp
    have hemp₂ : ((fun j : Fin 0 ↦ (v₂ j : ℝ)) '' Set.univ) = ∅ := by simp
    rw [hemp₁, hemp₂]
  · have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
    refine csSup_le (Set.univ_nonempty.image _) ?_
    rintro _ ⟨j, -, rfl⟩
    have hle : (v₁ j : ℝ) ≤ (v₂ j : ℝ) := NNReal.coe_le_coe.mpr (hv j)
    exact hle.trans
      (le_csSup (Set.toFinite _).bddAbove (Set.mem_image_of_mem _ (Set.mem_univ j)))

/-- `bottleneckAggregation r` is weakly monotone. -/
theorem isWeaklyMonotone_bottleneckAggregation {r : ℕ} :
    IsWeaklyMonotone (bottleneckAggregation r) :=
  isWeaklyMonotone_of_monotone monotone_bottleneckAggregation

/-- `L^p` aggregation function `g(x_1, …, x_r) = (∑_{j=1}^r x_j^p)^{1/p}`. -/
noncomputable def lpAggregation (r : ℕ) (p : ℝ) (v : Fin r → ℝ≥0) : ℝ :=
  (∑ j : Fin r, (v j : ℝ) ^ p) ^ (1 / p)

/-- Definitional equality for `lpAggregation`. -/
theorem lpAggregation_def (r : ℕ) (p : ℝ) (v : Fin r → ℝ≥0) :
    lpAggregation r p v = (∑ j : Fin r, (v j : ℝ) ^ p) ^ (1 / p) := by
  rfl

/-- `lpAggregation r p` is symmetric under coordinate permutations. -/
theorem isSymmetricAggregation_lpAggregation {r : ℕ} {p : ℝ} :
    IsSymmetricAggregation (lpAggregation r p) := by
  rw [isSymmetricAggregation_iff]
  intro v σ
  rw [lpAggregation_def, lpAggregation_def]
  congr 1
  exact Equiv.sum_comp σ (fun j ↦ (v j : ℝ) ^ p)

/-- For `0 < p`, `lpAggregation r p` is coordinatewise monotonically nondecreasing. -/
theorem monotone_lpAggregation {r : ℕ} {p : ℝ} (hp : 0 < p) :
    Monotone (lpAggregation r p) := by
  intro v₁ v₂ hv
  rw [lpAggregation_def, lpAggregation_def]
  refine Real.rpow_le_rpow
    (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (NNReal.coe_nonneg _) p) ?_
    (div_nonneg zero_le_one hp.le)
  exact Finset.sum_le_sum fun j _ ↦
    Real.rpow_le_rpow (NNReal.coe_nonneg _) (NNReal.coe_le_coe.mpr (hv j)) hp.le

/-- For `0 < p`, `lpAggregation r p` is weakly monotone. -/
theorem isWeaklyMonotone_lpAggregation {r : ℕ} {p : ℝ} (hp : 0 < p) :
    IsWeaklyMonotone (lpAggregation r p) :=
  isWeaklyMonotone_of_monotone (monotone_lpAggregation hp)

/-- For `1 ≤ p`, `lpAggregation r p v` coincides with the `PiLp` norm on `Fin r → ℝ`. -/
theorem lpAggregation_eq_piLp_norm {r : ℕ} {p : ℝ} (hp : 1 ≤ p) (v : Fin r → ℝ≥0) :
    lpAggregation r p v = ‖WithLp.toLp (ENNReal.ofReal p) (fun j : Fin r ↦ (v j : ℝ))‖ := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  rw [PiLp.norm_eq_sum (by rw [htoReal]; exact hp0), htoReal, lpAggregation_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Real.norm_of_nonneg (NNReal.coe_nonneg (v j))]

/-! ### Symmetric Aggregation Evaluation on Finite `r`-Element Subsets -/

/-- Evaluates a symmetric `r`-ary aggregation function `g` on a finite `r`-element subset
`B : Set E` with resource values `f : E → ℝ≥0` (returning `0` outside finite `r`-element sets). -/
noncomputable def evalSymmetric {E : Type*} (r : ℕ) (g : (Fin r → ℝ≥0) → ℝ) (B : Set E)
    (f : E → ℝ≥0) : ℝ := by
  classical
  exact if h : B.Finite ∧ B.ncard = r then
    let _ : Finite B := h.1.to_subtype
    g (fun j ↦ f ((Finite.equivFinOfCardEq ((Nat.card_coe_set_eq B).trans h.2)).symm j))
  else 0

/-- Definitional equality for `evalSymmetric`. -/
theorem evalSymmetric_def {E : Type*} (r : ℕ) (g : (Fin r → ℝ≥0) → ℝ) (B : Set E)
    (f : E → ℝ≥0) :
    evalSymmetric r g B f =
      by
        classical
        exact if h : B.Finite ∧ B.ncard = r then
          let _ : Finite B := h.1.to_subtype
          g (fun j ↦ f ((Finite.equivFinOfCardEq ((Nat.card_coe_set_eq B).trans h.2)).symm j))
        else 0 := by
  rfl

/-- Canonical enumeration `Fin (r - 1) ≃ ↑(B \ {e})` of `B \ {e}` for a finite `r`-element set `B`
containing `e`. -/
noncomputable def equivSdiffSingleton {E : Type*} {r : ℕ} {B : Set E} (hfin : B.Finite)
    (hcard : B.ncard = r) {e : E} (he : e ∈ B) : Fin (r - 1) ≃ ↑(B \ {e}) := by
  let _ : Finite ↑(B \ {e}) := hfin.sdiff.to_subtype
  exact (Finite.equivFinOfCardEq
    ((Nat.card_coe_set_eq (B \ {e})).trans
      (by rw [Set.ncard_sdiff_singleton_of_mem he, hcard]))).symm

/-- Definitional equality for `equivSdiffSingleton`. -/
theorem equivSdiffSingleton_def {E : Type*} {r : ℕ} {B : Set E} (hfin : B.Finite)
    (hcard : B.ncard = r) {e : E} (he : e ∈ B) :
    equivSdiffSingleton hfin hcard he =
      (by
        let _ : Finite ↑(B \ {e}) := hfin.sdiff.to_subtype
        exact (Finite.equivFinOfCardEq
          ((Nat.card_coe_set_eq (B \ {e})).trans
            (by rw [Set.ncard_sdiff_singleton_of_mem he, hcard]))).symm) := by
  rfl

/-- For any symmetric aggregation function `g`, `evalSymmetric r g B f` agrees with `g` along any
bijection `σ : Fin r ≃ B`. -/
theorem evalSymmetric_eq_of_equiv {E : Type*} {r : ℕ} {g : (Fin r → ℝ≥0) → ℝ}
    (hsym : IsSymmetricAggregation g) {B : Set E} [Finite B] (f : E → ℝ≥0) (σ : Fin r ≃ B) :
    evalSymmetric r g B f = g (fun j ↦ f (σ j)) := by
  classical
  have hfin : B.Finite := Set.toFinite B
  have hcard : B.ncard = r := by
    rw [← Nat.card_coe_set_eq B, Nat.card_congr σ.symm, Nat.card_fin]
  have hcond : B.Finite ∧ B.ncard = r := ⟨hfin, hcard⟩
  rw [evalSymmetric_def]
  simp only [hcond]
  let τ : Fin r ≃ B := (Finite.equivFinOfCardEq ((Nat.card_coe_set_eq B).trans hcard)).symm
  have hcomp : (fun j ↦ f (σ j)) = (fun j ↦ f (τ j)) ∘ (σ.trans τ.symm) := by
    ext j
    simp [τ]
  rw [hcomp]
  exact (isSymmetricAggregation_iff.mp hsym (fun j ↦ f (τ j)) (σ.trans τ.symm)).symm

/-- Congruence of `evalSymmetric` with respect to resource values on `B`. -/
theorem evalSymmetric_congr {E : Type*} {r : ℕ} {g : (Fin r → ℝ≥0) → ℝ} {B : Set E}
    {f₁ f₂ : E → ℝ≥0} (h : ∀ e ∈ B, f₁ e = f₂ e) :
    evalSymmetric r g B f₁ = evalSymmetric r g B f₂ := by
  classical
  rw [evalSymmetric_def, evalSymmetric_def]
  split_ifs with hB
  · let _ : Finite B := hB.1.to_subtype
    dsimp only
    congr 1
    funext j
    exact h _ ((Finite.equivFinOfCardEq ((Nat.card_coe_set_eq B).trans hB.2)).symm j).2
  · rfl

/-- Evaluating a symmetric aggregation `g` after exchanging `e ∈ B` for `f₀ ∉ B \ {e}` rewrites to
`g (appendLast (fun j ↦ f (σ' j)) (f f₀))` along any enumeration `σ' : Fin (r - 1) ≃ ↑(B \ {e})`. -/
theorem evalSymmetric_insert_sdiff_singleton {E : Type*} {r : ℕ} (hr : 0 < r)
    {g : (Fin r → ℝ≥0) → ℝ} (hsym : IsSymmetricAggregation g) {B : Set E} (hfin : B.Finite)
    (hcard : B.ncard = r) {e f₀ : E} (he : e ∈ B) (hf₀ : f₀ ∉ B \ {e}) (f : E → ℝ≥0)
    (σ' : Fin (r - 1) ≃ ↑(B \ {e})) :
    evalSymmetric r g (insert f₀ (B \ {e})) f =
      g (appendLast (fun j ↦ f (σ' j)) (f f₀)) := by
  classical
  let B' : Set E := insert f₀ (B \ {e})
  have hB'_fin : B'.Finite := hfin.sdiff.insert f₀
  have hB'_card : B'.ncard = r := by
    rw [Set.ncard_insert_of_notMem hf₀ hfin.sdiff, Set.ncard_sdiff_singleton_of_mem he,
      hcard, Nat.sub_add_cancel hr]
  let _ : Finite B' := hB'_fin.to_subtype
  let toFun : Fin r → B' := fun j ↦
    if hj : j.1 < r - 1 then
      ⟨(σ' ⟨j.1, hj⟩).1, Set.mem_insert_of_mem f₀ (σ' ⟨j.1, hj⟩).2⟩
    else
      ⟨f₀, Set.mem_insert f₀ (B \ {e})⟩
  have hinj : Function.Injective toFun := by
    intro i j hij
    have hval : (toFun i : E) = (toFun j : E) := congr_arg Subtype.val hij
    dsimp [toFun] at hval
    split_ifs at hval with hi hj hj
    · exact Fin.ext (Fin.mk.inj (σ'.injective (Subtype.ext hval)))
    · change (σ' ⟨i.1, hi⟩ : E) = f₀ at hval
      exact (hf₀ (hval ▸ (σ' ⟨i.1, hi⟩).2)).elim
    · change f₀ = (σ' ⟨j.1, hj⟩ : E) at hval
      exact (hf₀ (hval.symm ▸ (σ' ⟨j.1, hj⟩).2)).elim
    · exact Fin.ext (by omega)
  have hsurj : Function.Surjective toFun := by
    rintro ⟨y, hy⟩
    rcases hy with rfl | hy'
    · refine ⟨⟨r - 1, Nat.sub_lt hr zero_lt_one⟩, ?_⟩
      apply Subtype.ext
      simp [toFun]
    · let k : Fin (r - 1) := σ'.symm ⟨y, hy'⟩
      refine ⟨⟨k.1, by omega⟩, ?_⟩
      apply Subtype.ext
      have hk : k.1 < r - 1 := k.2
      simp [toFun, hk, k]
  let σ : Fin r ≃ B' := Equiv.ofBijective toFun ⟨hinj, hsurj⟩
  rw [show evalSymmetric r g B' f = g (fun j ↦ f (σ j)) from
    evalSymmetric_eq_of_equiv hsym f σ]
  congr 1
  ext j
  have hσj : σ j = toFun j := Equiv.ofBijective_apply toFun ⟨hinj, hsurj⟩ j
  rw [hσj]
  by_cases hj : j.1 < r - 1
  · simp [toFun, hj]
  · simp [toFun, hj, not_lt.mp hj]

/-- Evaluating a symmetric aggregation `g` on `B` singles out any element `e ∈ B` in the last slot
via `appendLast`. -/
theorem evalSymmetric_eq_appendLast {E : Type*} {r : ℕ} (hr : 0 < r) {g : (Fin r → ℝ≥0) → ℝ}
    (hsym : IsSymmetricAggregation g) {B : Set E} (hfin : B.Finite) (hcard : B.ncard = r)
    {e : E} (he : e ∈ B) (f : E → ℝ≥0) (σ' : Fin (r - 1) ≃ ↑(B \ {e})) :
    evalSymmetric r g B f = g (appendLast (fun j ↦ f (σ' j)) (f e)) := by
  have he_not : e ∉ B \ {e} := fun h ↦ h.2 rfl
  simpa [Set.insert_sdiff_self_of_mem he] using
    evalSymmetric_insert_sdiff_singleton hr hsym hfin hcard he he_not f σ'

/-- On any finite `r`-element subset `B`, `evalSymmetric r (bottleneckAggregation r) B f` equals
`sSup ((fun e ↦ (f e : ℝ)) '' B)`. -/
theorem evalSymmetric_bottleneckAggregation {E : Type*} {r : ℕ} {B : Set E} (hfin : B.Finite)
    (hcard : B.ncard = r) (f : E → ℝ≥0) :
    evalSymmetric r (bottleneckAggregation r) B f = sSup ((fun e ↦ (f e : ℝ)) '' B) := by
  let _ : Finite B := hfin.to_subtype
  let σ : Fin r ≃ B :=
    (Finite.equivFinOfCardEq ((Nat.card_coe_set_eq B).trans hcard)).symm
  rw [evalSymmetric_eq_of_equiv isSymmetricAggregation_bottleneckAggregation f σ,
    bottleneckAggregation_def]
  congr 1
  ext z
  simp only [Set.mem_image, Set.mem_univ, true_and]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨(σ j : E), (σ j).2, hj⟩, fun ⟨e, he, hz⟩ ↦ ?_⟩
  refine ⟨σ.symm ⟨e, he⟩, ?_⟩
  simpa using hz

/-- On any finite `r`-element subset `B`, `evalSymmetric r (lpAggregation r p) B f` equals
`(∑ᶠ e ∈ B, (f e : ℝ) ^ p) ^ (1 / p)`. -/
theorem evalSymmetric_lpAggregation {E : Type*} {r : ℕ} {p : ℝ} {B : Set E} (hfin : B.Finite)
    (hcard : B.ncard = r) (f : E → ℝ≥0) :
    evalSymmetric r (lpAggregation r p) B f = (∑ᶠ e ∈ B, (f e : ℝ) ^ p) ^ (1 / p) := by
  classical
  let _ : Finite B := hfin.to_subtype
  let σ : Fin r ≃ B :=
    (Finite.equivFinOfCardEq ((Nat.card_coe_set_eq B).trans hcard)).symm
  rw [evalSymmetric_eq_of_equiv isSymmetricAggregation_lpAggregation f σ, lpAggregation_def,
    finsum_mem_eq_finite_toFinset_sum _ hfin]
  congr 1
  let eFin : B ≃ hfin.toFinset :=
    { toFun := fun x ↦ ⟨x.1, hfin.mem_toFinset.mpr x.2⟩
      invFun := fun y ↦ ⟨y.1, hfin.mem_toFinset.mp y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Finset.sum_coe_sort hfin.toFinset]
  exact Equiv.sum_comp (σ.trans eFin) (fun x : hfin.toFinset ↦ (f x.1 : ℝ) ^ p)

end Papers.arxiv_2401_03861
