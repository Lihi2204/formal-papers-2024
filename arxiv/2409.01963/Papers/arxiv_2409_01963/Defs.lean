module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Nidhi Rathi, "Achieving
   Maximin Share and EFX/EF1 Guarantees Simultaneously", arXiv:2409.01963,
   https://arxiv.org/abs/2409.01963. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.FairDivision.Indivisible.Basic
public import CslibFrontier.GameTheory.FairDivision.Indivisible.EnvyCycle
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Definitions and Notation for Simultaneous MMS and EFX/EF1 Guarantees

This module formalizes Section 2 (`sec:prelim`, `main.tex:376-441`) of Hannaneh Akrami and
Nidhi Rathi, *Achieving Maximin Share and EFX/EF1 Guarantees Simultaneously* (`arXiv:2409.01963`).

We build directly on the canonical indivisible-goods fair division carriers from `CslibFrontier`:
`Cslib.GameTheory.FairDivision.Indivisible.BundleAllocation`, `AdditiveValuation`,
`MonotoneValuation.IsEFX`, `MonotoneValuation.IsEF1`, `MonotoneValuation.envies`, and
`MonotoneValuation.IsUnenvied`.

## Main definitions

* `Papers.arxiv_2409_01963.pool`: set `P(X)` of unallocated goods in a partial allocation `X`.
* `Papers.arxiv_2409_01963.StronglyEnviesBundle`, `StronglyEnvies`,
  `ApproxStronglyEnviesBundle`: strong envy and approximate strong envy (`main.tex:384-386`).
* `Papers.arxiv_2409_01963.IsEFX`, `IsApproxEFX`, `IsEF1`, `IsApproxEF1`: exact and
  approximate EFX/EF1 fairness (`main.tex:388-398`).
* `Papers.arxiv_2409_01963.IsMostEnviousAgent`: most envious agent of a bundle
  (`main.tex:401-403`).
* `Papers.arxiv_2409_01963.mmsValue`, `IsMMSPartition`, `IsApproxMMSPartition`, `IsApproxMMS`,
  `IsMMS`: maximin share value and approximate MMS allocations (`main.tex:415-425`).
* `Papers.arxiv_2409_01963.thresholdAdj`, `thresholdNeighbors`, `envyAdj`, `envySources`:
  threshold-graph and envy-graph definitions (`main.tex:432-440`).

## Main results

* `Papers.arxiv_2409_01963.exists_mostEnviousAgent`: Observation (`obs`, `main.tex:405-411`)
  establishing existence of a most envious agent whenever some agent strongly envies a bundle.
* `Papers.arxiv_2409_01963.exists_isMMSPartition`, `mmsValue_nonneg`, `mmsValue_scaleValuation`:
  attainment, nonnegativity, and positive scale-invariance of maximin share.
* Additive valuation helper lemmas `bundleVal_biUnion`, `bundleVal_union_of_disjoint`, and
  `bundleVal_mono` used across the section proofs.
-/

public section

namespace Papers.arxiv_2409_01963

open Cslib.GameTheory.FairDivision.Indivisible

section Pool

variable {n m : ℕ}

/-- Pool `P(X) = M \ ⋃_i X_i` of unallocated goods under a (partial) allocation `X`
(`main.tex:380`). -/
@[expose] def pool (X : BundleAllocation n m) : Finset (Fin m) :=
  Finset.univ \ X.allocatedGoods

/-- A good belongs to the unallocated pool iff it does not belong to any agent's bundle. -/
theorem mem_pool_iff {X : BundleAllocation n m} {g : Fin m} :
    g ∈ pool X ↔ ∀ i : Fin n, g ∉ X.bundle i := by
  simp [pool, BundleAllocation.mem_allocatedGoods]

/-- Membership characterization of `pool X` in terms of `X.allocatedGoods`. -/
theorem mem_pool_iff_not_mem_allocatedGoods {X : BundleAllocation n m} {g : Fin m} :
    g ∈ pool X ↔ g ∉ X.allocatedGoods := by
  simp [pool]

/-- The unallocated pool is the complement of `X.allocatedGoods` in `Finset.univ`. -/
theorem pool_eq_sdiff_allocatedGoods (X : BundleAllocation n m) :
    pool X = Finset.univ \ X.allocatedGoods := rfl

/-- Giving an unallocated good `g` to an agent removes `g` from `pool X`. -/
theorem pool_giveGood (X : BundleAllocation n m) (i : Fin n) (g : Fin m)
    (hg : g ∉ X.allocatedGoods) :
    pool (X.giveGood i g hg) = (pool X).erase g := by
  ext x
  simp only [pool, BundleAllocation.allocatedGoods_giveGood, Finset.mem_sdiff,
    Finset.mem_univ, true_and, Finset.mem_insert, not_or, Finset.mem_erase]

/-- An allocation is complete iff its unallocated pool is empty (`main.tex:380`). -/
theorem pool_eq_empty_iff_isComplete {X : BundleAllocation n m} :
    pool X = ∅ ↔ X.IsComplete := by
  rw [pool, Finset.sdiff_eq_empty_iff_subset, Finset.univ_subset_iff,
    BundleAllocation.isComplete_iff_allocatedGoods_eq_univ]

/-- The unallocated pool is disjoint from every agent's bundle. -/
theorem disjoint_pool_bundle (X : BundleAllocation n m) (i : Fin n) :
    Disjoint (pool X) (X.bundle i) := by
  refine Finset.disjoint_left.2 fun g hgpool hgi => ?_
  exact (mem_pool_iff.1 hgpool) i hgi

/-- The union of allocated goods and the unallocated pool is the full item set. -/
theorem allocatedGoods_union_pool (X : BundleAllocation n m) :
    X.allocatedGoods ∪ pool X = Finset.univ :=
  Finset.union_sdiff_of_subset (Finset.subset_univ _)

/-- The allocated goods and the unallocated pool are disjoint. -/
theorem disjoint_allocatedGoods_pool (X : BundleAllocation n m) :
    Disjoint X.allocatedGoods (pool X) :=
  Finset.disjoint_sdiff

/-- Additive valuation of any bundle union over pairwise disjoint bundles equals the sum of
bundle values. -/
theorem bundleVal_biUnion {R : Type*} [AddCommMonoid R] [PartialOrder R]
    (W : AdditiveValuation n m R) (i : Fin n) {ι : Type*}
    (s : Finset ι) (f : ι → Finset (Fin m))
    (hdisj : Set.PairwiseDisjoint (s : Set ι) f) :
    W.bundleVal i (s.biUnion f) = ∑ a ∈ s, W.bundleVal i (f a) :=
  Finset.sum_biUnion hdisj

/-- Additive valuation is additive on disjoint unions. -/
theorem bundleVal_union_of_disjoint {R : Type*} [AddCommMonoid R] [PartialOrder R]
    (W : AdditiveValuation n m R) (i : Fin n) {S T : Finset (Fin m)} (h : Disjoint S T) :
    W.bundleVal i (S ∪ T) = W.bundleVal i S + W.bundleVal i T :=
  Finset.sum_union h

/-- Additive valuation is monotone on subsets. -/
theorem bundleVal_mono {R : Type*} [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (W : AdditiveValuation n m R) (i : Fin n) {S T : Finset (Fin m)} (hST : S ⊆ T) :
    W.bundleVal i S ≤ W.bundleVal i T :=
  W.toMonotoneValuation.mono i hST

/-- Additive valuation is subadditive on unions. -/
theorem bundleVal_union_le {R : Type*} [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (W : AdditiveValuation n m R) (i : Fin n) (S T : Finset (Fin m)) :
    W.bundleVal i (S ∪ T) ≤ W.bundleVal i S + W.bundleVal i T := by
  classical
  have hdisj : Disjoint S (T \ S) := Finset.disjoint_sdiff
  have hunion : S ∪ T = S ∪ (T \ S) := (Finset.union_sdiff_self_eq_union).symm
  rw [hunion, bundleVal_union_of_disjoint W i hdisj]
  exact add_le_add_right (bundleVal_mono W i Finset.sdiff_subset) _

/-- Additive valuation is subadditive on finite unions. -/
theorem bundleVal_biUnion_le {R : Type*} [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (W : AdditiveValuation n m R) (i : Fin n) {ι : Type*}
    (s : Finset ι) (f : ι → Finset (Fin m)) :
    W.bundleVal i (s.biUnion f) ≤ ∑ a ∈ s, W.bundleVal i (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (bundleVal_union_le W i (f a) (s.biUnion f)).trans (add_le_add_right ih _)

/-- For any allocation `X`, the sum of agent `i`'s values over all bundles plus `pool X` equals
the total value of all goods. -/
theorem sum_bundleVal_add_pool (W : AdditiveValuation n m ℝ) (i : Fin n)
    (X : BundleAllocation n m) :
    (∑ j : Fin n, W.bundleVal i (X.bundle j)) + W.bundleVal i (pool X) =
      W.bundleVal i Finset.univ := by
  have halloc : W.bundleVal i X.allocatedGoods = ∑ j : Fin n, W.bundleVal i (X.bundle j) :=
    bundleVal_biUnion W i Finset.univ X.bundle (fun x _ y _ hxy => X.pairwiseDisjoint hxy)
  rw [← halloc, ← bundleVal_union_of_disjoint W i (disjoint_allocatedGoods_pool X),
    allocatedGoods_union_pool]

/-- Removing a subset `T ⊆ S` subtracts its additive value. -/
theorem bundleVal_sdiff_of_subset (W : AdditiveValuation n m ℝ) (i : Fin n)
    {S T : Finset (Fin m)} (hTS : T ⊆ S) :
    W.bundleVal i (S \ T) = W.bundleVal i S - W.bundleVal i T := by
  have h := bundleVal_union_of_disjoint W i (S := S \ T) (T := T) Finset.sdiff_disjoint
  rw [Finset.sdiff_union_of_subset hTS] at h
  linarith

/-- Splitting a bundle along intersection and difference with any set `A`. -/
theorem bundleVal_inter_add_sdiff (W : AdditiveValuation n m ℝ) (i : Fin n)
    (S A : Finset (Fin m)) :
    W.bundleVal i (S ∩ A) + W.bundleVal i (S \ A) = W.bundleVal i S := by
  have hdisj : Disjoint (S ∩ A) (S \ A) := Finset.disjoint_left.2 fun g h1 h2 =>
    (Finset.mem_sdiff.1 h2).2 (Finset.mem_inter.1 h1).2
  have hunion : S ∩ A ∪ S \ A = S := by
    ext g
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases h : g ∈ A
    · exact ⟨fun hx => hx.elim And.left And.left, fun hg => Or.inl ⟨hg, h⟩⟩
    · exact ⟨fun hx => hx.elim And.left And.left, fun hg => Or.inr ⟨hg, h⟩⟩
  rw [← bundleVal_union_of_disjoint W i hdisj, hunion]

end Pool

section EnvyAndFairness

variable {n m : ℕ}

/-- Agent `i` strongly envies bundle `B` upon receiving bundle `A` when there exists `g ∈ B` with
`v_i(A) < v_i(B \ {g})` (Definition "Strong Envy", `main.tex:384-386`). -/
def StronglyEnviesBundle (W : AdditiveValuation n m ℝ) (i : Fin n)
    (A B : Finset (Fin m)) : Prop :=
  ∃ g ∈ B, W.bundleVal i A < W.bundleVal i (B \ {g})

theorem stronglyEnviesBundle_iff (W : AdditiveValuation n m ℝ) (i : Fin n)
    (A B : Finset (Fin m)) :
    StronglyEnviesBundle W i A B ↔ ∃ g ∈ B, W.bundleVal i A < W.bundleVal i (B \ {g}) :=
  Iff.rfl

/-- Agent `i` strongly envies agent `j` under allocation `X` (`main.tex:385`). -/
def StronglyEnvies (W : AdditiveValuation n m ℝ) (X : BundleAllocation n m)
    (i j : Fin n) : Prop :=
  StronglyEnviesBundle W i (X.bundle i) (X.bundle j)

theorem stronglyEnvies_iff (W : AdditiveValuation n m ℝ) (X : BundleAllocation n m)
    (i j : Fin n) :
    StronglyEnvies W X i j ↔ StronglyEnviesBundle W i (X.bundle i) (X.bundle j) :=
  Iff.rfl

/-- Agent `i` `α`-strongly envies bundle `B` upon receiving `A` when `∃ g ∈ B` with
`v_i(A) < α * v_i(B \ {g})`. Setting `α = 1` recovers exact strong envy. -/
def ApproxStronglyEnviesBundle (W : AdditiveValuation n m ℝ) (α : ℝ) (i : Fin n)
    (A B : Finset (Fin m)) : Prop :=
  ∃ g ∈ B, W.bundleVal i A < α * W.bundleVal i (B \ {g})

theorem approxStronglyEnviesBundle_iff (W : AdditiveValuation n m ℝ) (α : ℝ) (i : Fin n)
    (A B : Finset (Fin m)) :
    ApproxStronglyEnviesBundle W α i A B ↔
      ∃ g ∈ B, W.bundleVal i A < α * W.bundleVal i (B \ {g}) :=
  Iff.rfl

theorem approxStronglyEnviesBundle_one_iff (W : AdditiveValuation n m ℝ) (i : Fin n)
    (A B : Finset (Fin m)) :
    ApproxStronglyEnviesBundle W 1 i A B ↔ StronglyEnviesBundle W i A B := by
  simp [ApproxStronglyEnviesBundle, StronglyEnviesBundle]

/-- Envy-freeness up to any item (`EFX`, `main.tex:388-390`), defined directly via the canonical
`CslibFrontier` predicate `MonotoneValuation.IsEFX`. -/
abbrev IsEFX (W : AdditiveValuation n m ℝ) (X : BundleAllocation n m) : Prop :=
  W.toMonotoneValuation.IsEFX X

/-- `X` is `EFX` iff no agent strongly envies any other agent (`main.tex:389`). -/
theorem isEFX_iff_not_stronglyEnvies (W : AdditiveValuation n m ℝ) (X : BundleAllocation n m) :
    IsEFX W X ↔ ∀ i j : Fin n, ¬ StronglyEnvies W X i j := by
  simp [IsEFX, MonotoneValuation.IsEFX, StronglyEnvies, StronglyEnviesBundle]

/-- Approximate envy-freeness up to any item (`α-EFX`, `main.tex:392`): for all `i, j` and
`g ∈ X_j`, `α * v_i(X_j \ {g}) ≤ v_i(X_i)`. -/
def IsApproxEFX (W : AdditiveValuation n m ℝ) (α : ℝ) (X : BundleAllocation n m) : Prop :=
  ∀ i j : Fin n, ∀ g ∈ X.bundle j,
    α * W.bundleVal i (X.bundle j \ {g}) ≤ W.bundleVal i (X.bundle i)

theorem isApproxEFX_iff (W : AdditiveValuation n m ℝ) (α : ℝ) (X : BundleAllocation n m) :
    IsApproxEFX W α X ↔
      ∀ i j : Fin n, ∀ g ∈ X.bundle j,
        α * W.bundleVal i (X.bundle j \ {g}) ≤ W.bundleVal i (X.bundle i) :=
  Iff.rfl

theorem isApproxEFX_one_iff (W : AdditiveValuation n m ℝ) (X : BundleAllocation n m) :
    IsApproxEFX W 1 X ↔ IsEFX W X := by
  simp [IsApproxEFX, IsEFX, MonotoneValuation.IsEFX]

/-- Envy-freeness up to one item (`EF1`, `main.tex:394-396`), defined directly via the canonical
`CslibFrontier` predicate `MonotoneValuation.IsEF1`. -/
abbrev IsEF1 (W : AdditiveValuation n m ℝ) (X : BundleAllocation n m) : Prop :=
  W.toMonotoneValuation.IsEF1 X

/-- Approximate envy-freeness up to one item (`α-EF1`, `main.tex:398`): for all `i, j`, either
`α * v_i(X_j) ≤ v_i(X_i)` or there exists `g ∈ X_j` with `α * v_i(X_j \ {g}) ≤ v_i(X_i)`. -/
def IsApproxEF1 (W : AdditiveValuation n m ℝ) (α : ℝ) (X : BundleAllocation n m) : Prop :=
  ∀ i j : Fin n,
    α * W.bundleVal i (X.bundle j) ≤ W.bundleVal i (X.bundle i) ∨
      ∃ g ∈ X.bundle j, α * W.bundleVal i (X.bundle j \ {g}) ≤ W.bundleVal i (X.bundle i)

theorem isApproxEF1_iff (W : AdditiveValuation n m ℝ) (α : ℝ) (X : BundleAllocation n m) :
    IsApproxEF1 W α X ↔
      ∀ i j : Fin n,
        α * W.bundleVal i (X.bundle j) ≤ W.bundleVal i (X.bundle i) ∨
          ∃ g ∈ X.bundle j, α * W.bundleVal i (X.bundle j \ {g}) ≤ W.bundleVal i (X.bundle i) :=
  Iff.rfl

theorem isApproxEF1_one_iff (W : AdditiveValuation n m ℝ) (X : BundleAllocation n m) :
    IsApproxEF1 W 1 X ↔ IsEF1 W X := by
  simp [IsApproxEF1, IsEF1, MonotoneValuation.IsEF1]

/-- Every `α`-`EFX` allocation is `α`-`EF1`. -/
theorem IsApproxEFX.isApproxEF1 {W : AdditiveValuation n m ℝ} {α : ℝ} {X : BundleAllocation n m}
    (hEFX : IsApproxEFX W α X) : IsApproxEF1 W α X := fun i j => by
  rcases (X.bundle j).eq_empty_or_nonempty with hEmpty | ⟨g, hg⟩
  · left
    rw [hEmpty, W.bundleVal_empty, mul_zero]
    exact W.bundleVal_nonneg i _
  · exact Or.inr ⟨g, hg, hEFX i j g hg⟩

/-- Monotonicity of `α`-`EFX` in `α`: smaller `α` is weaker. -/
theorem IsApproxEFX.mono {W : AdditiveValuation n m ℝ} {α β : ℝ} {X : BundleAllocation n m}
    (h : IsApproxEFX W β X) (hαβ : α ≤ β) : IsApproxEFX W α X := fun i j g hg =>
  (mul_le_mul_of_nonneg_right hαβ (W.bundleVal_nonneg i _)).trans (h i j g hg)

/-- Monotonicity of `α`-`EF1` in `α`: smaller `α` is weaker. -/
theorem IsApproxEF1.mono {W : AdditiveValuation n m ℝ} {α β : ℝ} {X : BundleAllocation n m}
    (h : IsApproxEF1 W β X) (hαβ : α ≤ β) : IsApproxEF1 W α X := fun i j =>
  (h i j).imp
    (fun hle => (mul_le_mul_of_nonneg_right hαβ (W.bundleVal_nonneg i _)).trans hle)
    (fun ⟨g, hg, hle⟩ =>
      ⟨g, hg, (mul_le_mul_of_nonneg_right hαβ (W.bundleVal_nonneg i _)).trans hle⟩)

/-- Agent `i` is a *most envious agent* of bundle `B` under allocation `X` if there exists a proper
subset `B' ⊂ B` with `v_i(X_i) < v_i(B')` such that no other agent `j ≠ i` strongly envies `B'`
(Definition "Most envious agent", `main.tex:401-403`). -/
def IsMostEnviousAgent (W : AdditiveValuation n m ℝ) (X : BundleAllocation n m)
    (B : Finset (Fin m)) (i : Fin n) : Prop :=
  ∃ B' ⊂ B,
    W.bundleVal i (X.bundle i) < W.bundleVal i B' ∧
      ∀ j : Fin n, j ≠ i → ¬ StronglyEnviesBundle W j (X.bundle j) B'

theorem isMostEnviousAgent_iff (W : AdditiveValuation n m ℝ) (X : BundleAllocation n m)
    (B : Finset (Fin m)) (i : Fin n) :
    IsMostEnviousAgent W X B i ↔
      ∃ B' ⊂ B,
        W.bundleVal i (X.bundle i) < W.bundleVal i B' ∧
          ∀ j : Fin n, j ≠ i → ¬ StronglyEnviesBundle W j (X.bundle j) B' :=
  Iff.rfl

/-- Generalized minimum-cardinality witness for Observation (`obs`, `main.tex:405-411`):
for any subset `S` of agents, any `α : ℝ`, and any bundle `B`, if some agent in `S`
`α`-strongly envies `B`, then there exist `i* ∈ S` and a proper subset `B' ⊂ B` such that
`v_{i*}(X_{i*}) < α * v_{i*}(B')` and no agent in `S` (including `i*`) `α`-strongly envies `B'`. -/
theorem exists_minCard_approxMostEnviousAgent (W : AdditiveValuation n m ℝ)
    (X : BundleAllocation n m) (S : Finset (Fin n)) (α : ℝ) (B : Finset (Fin m))
    (hStrong : ∃ i ∈ S, ApproxStronglyEnviesBundle W α i (X.bundle i) B) :
    ∃ i ∈ S, ∃ B' ⊂ B,
      W.bundleVal i (X.bundle i) < α * W.bundleVal i B' ∧
        ∀ j ∈ S, ¬ ApproxStronglyEnviesBundle W α j (X.bundle j) B' := by
  classical
  let cand : Finset (Fin n × Finset (Fin m)) :=
    (S ×ˢ B.powerset).filter fun p =>
      p.2 ⊂ B ∧ W.bundleVal p.1 (X.bundle p.1) < α * W.bundleVal p.1 p.2
  have hcand : cand.Nonempty := by
    obtain ⟨i, hiS, g, hgB, hlt⟩ := hStrong
    refine ⟨(i, B \ {g}), Finset.mem_filter.2 ⟨Finset.mem_product.2
      ⟨hiS, Finset.mem_powerset.2 Finset.sdiff_subset⟩, ?_, hlt⟩⟩
    exact Finset.ssubset_iff_subset_ne.2
      ⟨Finset.sdiff_subset, fun hEq =>
        (Finset.mem_sdiff.1 (hEq ▸ hgB)).2 (Finset.mem_singleton_self g)⟩
  obtain ⟨⟨i₀, B₀⟩, hmem₀, hmin⟩ := Finset.exists_min_image cand (fun p => p.2.card) hcand
  obtain ⟨hprod₀, hssub₀, hlt₀⟩ := Finset.mem_filter.1 hmem₀
  have hi₀S : i₀ ∈ S := (Finset.mem_product.1 hprod₀).1
  refine ⟨i₀, hi₀S, B₀, hssub₀, hlt₀, fun j hjS ⟨g, hgB₀, hltj⟩ => ?_⟩
  have hsub_erase : B₀ \ {g} ⊂ B :=
    Finset.ssubset_of_subset_of_ssubset Finset.sdiff_subset hssub₀
  have hmem_new : (j, B₀ \ {g}) ∈ cand := Finset.mem_filter.2
    ⟨Finset.mem_product.2 ⟨hjS, Finset.mem_powerset.2 hsub_erase.subset⟩, hsub_erase, hltj⟩
  have hcard_le : B₀.card ≤ (B₀ \ {g}).card := hmin (j, B₀ \ {g}) hmem_new
  have hcard_lt : (B₀ \ {g}).card < B₀.card := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hgB₀), Finset.card_singleton]
    have hpos : 0 < B₀.card := Finset.card_pos.2 ⟨g, hgB₀⟩
    omega
  omega

/-- **Observation (`obs`, `main.tex:405-411`)**: If some agent strongly envies a bundle `B` under
a (partial) allocation `X`, then there exists a most envious agent of `B` (in fact witnessed by a
proper subset `B' ⊂ B` that no agent strongly envies). -/
theorem exists_mostEnviousAgent (W : AdditiveValuation n m ℝ) (X : BundleAllocation n m)
    (B : Finset (Fin m)) (hStrong : ∃ i : Fin n, StronglyEnviesBundle W i (X.bundle i) B) :
    ∃ i : Fin n, IsMostEnviousAgent W X B i := by
  have hStrong' : ∃ i ∈ (Finset.univ : Finset (Fin n)),
      ApproxStronglyEnviesBundle W 1 i (X.bundle i) B := by
    obtain ⟨i, hi⟩ := hStrong
    exact ⟨i, Finset.mem_univ i, (approxStronglyEnviesBundle_one_iff W i _ B).2 hi⟩
  obtain ⟨i, _, B', hB', hlt, hno⟩ :=
    exists_minCard_approxMostEnviousAgent W X Finset.univ 1 B hStrong'
  refine ⟨i, B', hB', by simpa using hlt, fun j _ hj => ?_⟩
  exact hno j (Finset.mem_univ j) ((approxStronglyEnviesBundle_one_iff W j _ B').2 hj)

end EnvyAndFairness

section MaximinShare

variable {n m : ℕ}

/-- `completeAllocations n m` is nonempty whenever `0 < n`. -/
theorem completeAllocations_nonempty (hn : 0 < n) :
    (BundleAllocation.completeAllocations n m).Nonempty :=
  ⟨BundleAllocation.ofAssignment fun _ => ⟨0, hn⟩,
    BundleAllocation.mem_completeAllocations_iff.2 (BundleAllocation.isComplete_ofAssignment _)⟩

/-- The minimum bundle value of agent `i` across all `n` bundles in partition `P`. -/
noncomputable def minBundleVal (W : AdditiveValuation n m ℝ) (hn : 0 < n)
    (i : Fin n) (P : BundleAllocation n m) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) fun j => W.bundleVal i (P.bundle j)

theorem le_minBundleVal_iff (W : AdditiveValuation n m ℝ) (hn : 0 < n) (i : Fin n)
    (P : BundleAllocation n m) (r : ℝ) :
    r ≤ minBundleVal W hn i P ↔ ∀ j : Fin n, r ≤ W.bundleVal i (P.bundle j) := by
  simp [minBundleVal]

theorem minBundleVal_le (W : AdditiveValuation n m ℝ) (hn : 0 < n) (i : Fin n)
    (P : BundleAllocation n m) (j : Fin n) :
    minBundleVal W hn i P ≤ W.bundleVal i (P.bundle j) :=
  Finset.inf'_le _ (Finset.mem_univ j)

theorem minBundleVal_nonneg (W : AdditiveValuation n m ℝ) (hn : 0 < n) (i : Fin n)
    (P : BundleAllocation n m) :
    0 ≤ minBundleVal W hn i P :=
  (le_minBundleVal_iff W hn i P 0).2 fun j => W.bundleVal_nonneg i (P.bundle j)

/-- The maximin share value `MMS^n_i(M) = max_{(A_1, ..., A_n) ∈ Π_n} min_j v_i(A_j)`
(`main.tex:415-417`). -/
noncomputable def mmsValue (W : AdditiveValuation n m ℝ) (hn : 0 < n) (i : Fin n) : ℝ :=
  (BundleAllocation.completeAllocations n m).sup' (completeAllocations_nonempty hn)
    (minBundleVal W hn i)

/-- Every complete allocation gives a lower bound on `mmsValue`. -/
theorem minBundleVal_le_mmsValue (W : AdditiveValuation n m ℝ) (hn : 0 < n) (i : Fin n)
    {P : BundleAllocation n m} (hP : P.IsComplete) :
    minBundleVal W hn i P ≤ mmsValue W hn i :=
  Finset.le_sup' (minBundleVal W hn i) (BundleAllocation.mem_completeAllocations_iff.2 hP)

/-- If every bundle of a complete allocation `P` has value at least `r` to agent `i`, then
`r ≤ mmsValue W hn i`. -/
theorem le_mmsValue_of_partition (W : AdditiveValuation n m ℝ) (hn : 0 < n) (i : Fin n)
    {P : BundleAllocation n m} (hP : P.IsComplete) {r : ℝ}
    (hr : ∀ j : Fin n, r ≤ W.bundleVal i (P.bundle j)) :
    r ≤ mmsValue W hn i :=
  ((le_minBundleVal_iff W hn i P r).2 hr).trans (minBundleVal_le_mmsValue W hn i hP)

/-- `mmsValue` is always nonnegative. -/
theorem mmsValue_nonneg (W : AdditiveValuation n m ℝ) (hn : 0 < n) (i : Fin n) :
    0 ≤ mmsValue W hn i := by
  obtain ⟨P, hP⟩ := completeAllocations_nonempty (m := m) hn
  exact (minBundleVal_nonneg W hn i P).trans
    (Finset.le_sup' (minBundleVal W hn i) hP)

/-- Upper bound criterion for `mmsValue`: `mmsValue W hn i ≤ r` iff every complete allocation
contains a bundle of value at most `r` for agent `i`. -/
theorem mmsValue_le_iff (W : AdditiveValuation n m ℝ) (hn : 0 < n) (i : Fin n) (r : ℝ) :
    mmsValue W hn i ≤ r ↔
      ∀ P : BundleAllocation n m, P.IsComplete → ∃ j : Fin n, W.bundleVal i (P.bundle j) ≤ r := by
  simp only [mmsValue, Finset.sup'_le_iff, BundleAllocation.mem_completeAllocations_iff,
    minBundleVal, Finset.inf'_le_iff, Finset.mem_univ, true_and]

/-- An `α`-`MMS`-partition of agent `i` is a complete `n`-partition `P` with
`v_i(P_j) ≥ α * MMS_i` for every `j ∈ [n]` (`main.tex:424`). -/
def IsApproxMMSPartition (W : AdditiveValuation n m ℝ) (hn : 0 < n) (α : ℝ)
    (i : Fin n) (P : BundleAllocation n m) : Prop :=
  P.IsComplete ∧ ∀ j : Fin n, α * mmsValue W hn i ≤ W.bundleVal i (P.bundle j)

theorem isApproxMMSPartition_iff (W : AdditiveValuation n m ℝ) (hn : 0 < n) (α : ℝ)
    (i : Fin n) (P : BundleAllocation n m) :
    IsApproxMMSPartition W hn α i P ↔
      P.IsComplete ∧ ∀ j : Fin n, α * mmsValue W hn i ≤ W.bundleVal i (P.bundle j) :=
  Iff.rfl

/-- An `MMS`-partition of agent `i` (`main.tex:424`). -/
def IsMMSPartition (W : AdditiveValuation n m ℝ) (hn : 0 < n)
    (i : Fin n) (P : BundleAllocation n m) : Prop :=
  P.IsComplete ∧ ∀ j : Fin n, mmsValue W hn i ≤ W.bundleVal i (P.bundle j)

theorem isMMSPartition_iff (W : AdditiveValuation n m ℝ) (hn : 0 < n)
    (i : Fin n) (P : BundleAllocation n m) :
    IsMMSPartition W hn i P ↔
      P.IsComplete ∧ ∀ j : Fin n, mmsValue W hn i ≤ W.bundleVal i (P.bundle j) :=
  Iff.rfl

/-- Every agent `i` admits an `MMS`-partition (`main.tex:424`). -/
theorem exists_isMMSPartition (W : AdditiveValuation n m ℝ) (hn : 0 < n) (i : Fin n) :
    ∃ P : BundleAllocation n m, IsMMSPartition W hn i P := by
  obtain ⟨P, hPmem, hPeq⟩ :=
    Finset.exists_mem_eq_sup' (completeAllocations_nonempty (m := m) hn) (minBundleVal W hn i)
  refine ⟨P, BundleAllocation.mem_completeAllocations_iff.1 hPmem, fun j => ?_⟩
  rw [mmsValue, hPeq]
  exact minBundleVal_le W hn i P j

/-- Average-value upper bound: `n * mmsValue W hn i ≤ v_i(M)`. -/
theorem n_mul_mmsValue_le_total (W : AdditiveValuation n m ℝ) (hn : 0 < n) (i : Fin n) :
    (n : ℝ) * mmsValue W hn i ≤ W.bundleVal i Finset.univ := by
  obtain ⟨P, hcomp, hge⟩ := exists_isMMSPartition W hn i
  have hpool : pool P = ∅ := pool_eq_empty_iff_isComplete.2 hcomp
  have hsum := sum_bundleVal_add_pool W i P
  rw [hpool, W.bundleVal_empty, add_zero] at hsum
  calc
    (n : ℝ) * mmsValue W hn i = ∑ _j : Fin n, mmsValue W hn i := by simp
    _ ≤ ∑ j : Fin n, W.bundleVal i (P.bundle j) := Finset.sum_le_sum fun j _ => hge j
    _ = W.bundleVal i Finset.univ := hsum

/-- An allocation `X` is `α`-`MMS` if `v_i(X_i) ≥ α * MMS_i` for every agent `i`
(Definition "`α`-`MMS` Allocation", `main.tex:420-422`). -/
def IsApproxMMS (W : AdditiveValuation n m ℝ) (hn : 0 < n) (α : ℝ)
    (X : BundleAllocation n m) : Prop :=
  ∀ i : Fin n, α * mmsValue W hn i ≤ W.bundleVal i (X.bundle i)

theorem isApproxMMS_iff (W : AdditiveValuation n m ℝ) (hn : 0 < n) (α : ℝ)
    (X : BundleAllocation n m) :
    IsApproxMMS W hn α X ↔ ∀ i : Fin n, α * mmsValue W hn i ≤ W.bundleVal i (X.bundle i) :=
  Iff.rfl

/-- An allocation `X` is `MMS` iff it is `1`-`MMS` (`main.tex:421`). -/
def IsMMS (W : AdditiveValuation n m ℝ) (hn : 0 < n) (X : BundleAllocation n m) : Prop :=
  IsApproxMMS W hn 1 X

theorem isMMS_iff (W : AdditiveValuation n m ℝ) (hn : 0 < n) (X : BundleAllocation n m) :
    IsMMS W hn X ↔ IsApproxMMS W hn 1 X :=
  Iff.rfl

/-- Monotonicity of `α`-`MMS` in `α`: smaller `α` is weaker. -/
theorem IsApproxMMS.mono {W : AdditiveValuation n m ℝ} {hn : 0 < n} {α β : ℝ}
    {X : BundleAllocation n m} (h : IsApproxMMS W hn β X) (hαβ : α ≤ β) :
    IsApproxMMS W hn α X := fun i =>
  (mul_le_mul_of_nonneg_right hαβ (mmsValue_nonneg W hn i)).trans (h i)

/-- Scaling an additive valuation profile by a nonnegative per-agent factor `c : Fin n → ℝ`. -/
def scaleValuation (W : AdditiveValuation n m ℝ) (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) :
    AdditiveValuation n m ℝ where
  weight i g := c i * W.weight i g
  weight_nonneg i g := mul_nonneg (hc i) (W.weight_nonneg i g)

theorem bundleVal_scaleValuation (W : AdditiveValuation n m ℝ) (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (i : Fin n) (S : Finset (Fin m)) :
    (scaleValuation W c hc).bundleVal i S = c i * W.bundleVal i S := by
  simp [scaleValuation, AdditiveValuation.bundleVal, Finset.mul_sum]

/-- Scale-invariance of `MMS` (`main.tex:479`, Budish 2011): scaling agent `i`'s valuation by
`c i ≥ 0` scales `MMS_i` by `c i`. -/
theorem mmsValue_scaleValuation (W : AdditiveValuation n m ℝ) (hn : 0 < n) (c : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ c i) (i : Fin n) :
    mmsValue (scaleValuation W c hc) hn i = c i * mmsValue W hn i := by
  apply le_antisymm
  · rw [mmsValue_le_iff]
    intro P hP
    obtain ⟨j, hj⟩ := (mmsValue_le_iff W hn i (mmsValue W hn i)).1 le_rfl P hP
    exact ⟨j, by rw [bundleVal_scaleValuation]; exact mul_le_mul_of_nonneg_left hj (hc i)⟩
  · obtain ⟨P, hPcomp, hPmms⟩ := exists_isMMSPartition W hn i
    refine le_mmsValue_of_partition (scaleValuation W c hc) hn i hPcomp fun j => ?_
    rw [bundleVal_scaleValuation]
    exact mul_le_mul_of_nonneg_left (hPmms j) (hc i)

end MaximinShare

section Graphs

variable {n m : ℕ}

/-- Adjacency in the bipartite threshold-graph `T_{⟨Y, t⟩}` (`main.tex:432-436`): agent `i` is
adjacent to bundle `Y_j` iff `v_i(Y_j) ≥ t_i`. -/
def thresholdAdj (W : AdditiveValuation n m ℝ) (Y : Fin n → Finset (Fin m))
    (t : Fin n → ℝ) (i j : Fin n) : Prop :=
  t i ≤ W.bundleVal i (Y j)

theorem thresholdAdj_iff (W : AdditiveValuation n m ℝ) (Y : Fin n → Finset (Fin m))
    (t : Fin n → ℝ) (i j : Fin n) :
    thresholdAdj W Y t i j ↔ t i ≤ W.bundleVal i (Y j) :=
  Iff.rfl

/-- Set `N(S)` of agent neighbors of a subset `S` of bundle indices in the threshold-graph
`T_{⟨Y, t⟩}` (`main.tex:435`). -/
noncomputable def thresholdNeighbors (W : AdditiveValuation n m ℝ) (Y : Fin n → Finset (Fin m))
    (t : Fin n → ℝ) (S : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => ∃ j ∈ S, thresholdAdj W Y t i j

theorem mem_thresholdNeighbors_iff (W : AdditiveValuation n m ℝ) (Y : Fin n → Finset (Fin m))
    (t : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n) :
    i ∈ thresholdNeighbors W Y t S ↔ ∃ j ∈ S, thresholdAdj W Y t i j := by
  classical
  simp [thresholdNeighbors]

/-- Directed adjacency in the envy-graph `G_X` (`main.tex:438-440`), delegating directly to
`CslibFrontier`'s `MonotoneValuation.envies`. -/
abbrev envyAdj (W : AdditiveValuation n m ℝ) (X : BundleAllocation n m)
    (i j : Fin n) : Prop :=
  W.toMonotoneValuation.envies X i j

/-- The set of sources (unenvied agents) in the envy-graph `G_X` (`main.tex:692, 734`). -/
noncomputable def envySources (W : AdditiveValuation n m ℝ) (X : BundleAllocation n m) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (W.toMonotoneValuation.IsUnenvied X)

theorem mem_envySources_iff (W : AdditiveValuation n m ℝ) (X : BundleAllocation n m) (s : Fin n) :
    s ∈ envySources W X ↔ ∀ i : Fin n, W.bundleVal i (X.bundle s) ≤ W.bundleVal i (X.bundle i) := by
  classical
  simp [envySources, MonotoneValuation.IsUnenvied, MonotoneValuation.envies]

end Graphs

end Papers.arxiv_2409_01963
