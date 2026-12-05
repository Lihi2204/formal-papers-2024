module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsófia Dornai, Miklós Pintér, "TU-games
   with utilities: the prenucleolus and its characterization set", arXiv:2407.15372 (v1),
   https://arxiv.org/abs/2407.15372. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15372.AssignmentCore
public import Papers.arxiv_2407_15372.Huberman

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Assignment Game Applications of the $\mathbf{u}$-Prenucleolus

This module formalizes Section 10 (`\label{sec:application}`) of Dornai and Pintér
(`arXiv:2407.15372v1`) under standard Lean axioms, analyzing bipartite assignment games
`assignmentGame a` under `reciprocalPercapitaUtility` (`u_S(t) = |S| * t`):

- Core and balancedness invariance: `uCore_assignmentGame_reciprocalPercapita_eq`,
  `mem_uCore_assignmentGame_reciprocalPercapita_iff`,
  `uCore_assignmentGame_reciprocalPercapita_nonempty`,
  `isUBalanced_assignmentGame_reciprocalPercapita`.
- Singleton `u`-essentiality: `singleton_mem_uEssentialCoalitions`,
  `singleton_inl_mem_uEssentialCoalitions_assignmentGame`,
  `singleton_inr_mem_uEssentialCoalitions_assignmentGame`.
- Non-essentiality of same-side pairs (`not_isUEssential_pair_inl`,
  `not_isUEssential_pair_inr`) and coalitions of size `≥ 3` (`not_isUEssential_of_three_le_card`).
- Classification, polynomial bound, and generalized Huberman invariance:
  `mem_uEssentialCoalitions_assignmentGame_imp`, `card_uEssentialCoalitions_assignmentGame_le`,
  `uPrenucleolus_assignmentGame_uEssentialCoalitions_eq`.
- Erratum counterexample: `exists_counterexample_assignmentGame_matching_not_uEssential`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.15372v1`), Section 10
(`\label{sec:application}`), lines 1308–1383. In `main.tex:1345`, the paper states: "The
matchings are $\mathbf{u}$-essential, but the other pairs are not $\mathbf{u}$-essential."
`exists_counterexample_assignmentGame_matching_not_uEssential` refutes the first clause on a
`2 × 3` assignment game with nonnegative matrix `!![1, 4, 3; 5, 1, 1]` (all entries positive,
`a 0 0 = 1 > 0`) in which `{Sum.inl 0, Sum.inr 0}` is not `u`-essential. The classification of
`u`-essential coalitions as a subset of singletons and matching pairs, and the resulting
`≤ |M| + |M'| + |M| * |M'|` bound, hold in full generality.
-/

public section

namespace Papers.arxiv_2407_15372

open scoped BigOperators

section CoreAndBalancedness

variable {M M' : Type*} [Fintype M] [Fintype M'] [DecidableEq M] [DecidableEq M']

/-- For any assignment game, the `reciprocalPercapitaUtility`-core coincides with the classical
core (`main.tex:1343`), since `|S| * 0 = 0` for every nontrivial coalition `S`. -/
theorem uCore_assignmentGame_reciprocalPercapita_eq (a : M → M' → ℝ) :
    uCore Finset.univ (assignmentGame a) reciprocalPercapitaUtility =
      uCore Finset.univ (assignmentGame a) idUtility :=
  uCore_eq_classical_of_map_zero (reciprocalPercapitaUtility_isUtilityFn Finset.univ)
    fun _ _ ↦ by simp

/-- Explicit characterization of the `reciprocalPercapitaUtility`-core of an assignment game with
nonnegative profits. -/
theorem mem_uCore_assignmentGame_reciprocalPercapita_iff {a : M → M' → ℝ}
    (ha : ∀ i j, 0 ≤ a i j) {z : M ⊕ M' → ℝ} :
    z ∈ uCore Finset.univ (assignmentGame a) reciprocalPercapitaUtility ↔
      (∑ i, z (Sum.inl i) + ∑ j, z (Sum.inr j) = assignmentGame a Finset.univ) ∧
        (∀ i j, a i j ≤ z (Sum.inl i) + z (Sum.inr j)) ∧
        (∀ i, 0 ≤ z (Sum.inl i)) ∧ (∀ j, 0 ≤ z (Sum.inr j)) := by
  rw [uCore_assignmentGame_reciprocalPercapita_eq a]
  exact mem_uCore_assignmentGame_iff ha

/-- Every assignment game with nonnegative profits has a nonempty
`reciprocalPercapitaUtility`-core (`main.tex:1343`). -/
theorem uCore_assignmentGame_reciprocalPercapita_nonempty {a : M → M' → ℝ}
    (ha : ∀ i j, 0 ≤ a i j) :
    (uCore Finset.univ (assignmentGame a) reciprocalPercapitaUtility).Nonempty := by
  rw [uCore_assignmentGame_reciprocalPercapita_eq a]
  exact uCore_assignmentGame_nonempty ha

/-- Every assignment game with nonnegative profits is `reciprocalPercapitaUtility`-balanced
(`main.tex:1343`). -/
theorem isUBalanced_assignmentGame_reciprocalPercapita {a : M → M' → ℝ}
    (ha : ∀ i j, 0 ≤ a i j) :
    IsUBalanced Finset.univ (assignmentGame a) reciprocalPercapitaUtility := by
  rw [isUBalanced_iff_classical_of_map_zero (reciprocalPercapitaUtility_isUtilityFn Finset.univ)
    (fun _ _ ↦ by simp)]
  exact isUBalanced_assignmentGame ha

end CoreAndBalancedness

section SingletonUEssential

private lemma singleton_mem_nontrivialCoalitions_univ {N : Type*} [Fintype N] [DecidableEq N]
    (hcard : 2 ≤ Fintype.card N) (p : N) :
    ({p} : Finset N) ∈ nontrivialCoalitions (Finset.univ : Finset (Finset N)) := by
  rw [mem_nontrivialCoalitions_iff]
  refine ⟨Finset.mem_univ _, Finset.singleton_ne_empty p, fun huniv ↦ ?_⟩
  have h1 : Fintype.card N = 1 := by
    rw [← Finset.card_univ, ← huniv, Finset.card_singleton]
  omega

/-- Every singleton coalition is `u`-essential in the full coalition system `Finset.univ` whenever
there are at least two players (`main.tex:1345`), since `feasiblePartitions Finset.univ {p} = ∅`.
-/
theorem singleton_mem_uEssentialCoalitions {N : Type*} [Fintype N] [DecidableEq N]
    (hcard : 2 ≤ Fintype.card N) (v : Finset N → ℝ) (u : Finset N → ℝ → ℝ) (p : N) :
    ({p} : Finset N) ∈ uEssentialCoalitions Finset.univ v u := by
  rw [mem_uEssentialCoalitions_iff, isUEssential_def]
  have hp := singleton_mem_nontrivialCoalitions_univ hcard p
  exact ⟨hp, Or.inl ((feasiblePartitions_univ_eq_empty_iff hp).mpr (Finset.card_singleton p))⟩

/-- Buyer singletons are `u`-essential in any assignment game with at least two players
(`main.tex:1345`). -/
theorem singleton_inl_mem_uEssentialCoalitions_assignmentGame {M M' : Type*} [Fintype M]
    [Fintype M'] [DecidableEq M] [DecidableEq M'] (hcard : 2 ≤ Fintype.card (M ⊕ M'))
    (a : M → M' → ℝ) (i : M) :
    ({Sum.inl i} : Finset (M ⊕ M')) ∈
      uEssentialCoalitions Finset.univ (assignmentGame a) reciprocalPercapitaUtility :=
  singleton_mem_uEssentialCoalitions hcard (assignmentGame a) reciprocalPercapitaUtility (Sum.inl i)

/-- Seller singletons are `u`-essential in any assignment game with at least two players
(`main.tex:1345`). -/
theorem singleton_inr_mem_uEssentialCoalitions_assignmentGame {M M' : Type*} [Fintype M]
    [Fintype M'] [DecidableEq M] [DecidableEq M'] (hcard : 2 ≤ Fintype.card (M ⊕ M'))
    (a : M → M' → ℝ) (j : M') :
    ({Sum.inr j} : Finset (M ⊕ M')) ∈
      uEssentialCoalitions Finset.univ (assignmentGame a) reciprocalPercapitaUtility :=
  singleton_mem_uEssentialCoalitions hcard (assignmentGame a) reciprocalPercapitaUtility (Sum.inr j)

end SingletonUEssential

section PairPartitionHelpers

private noncomputable def pairFinpartition {N : Type*} [DecidableEq N] {p q : N} (hpq : p ≠ q) :
    Finpartition ({p, q} : Finset N) :=
  Finpartition.ofExistsUnique ({{p}, {q}} : Finset (Finset N))
    (fun T hT ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl <;> simp [Finset.subset_iff])
    (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;>
        refine ⟨{x}, ⟨by simp, Finset.mem_singleton_self x⟩, fun T ⟨hT, hxT⟩ ↦ ?_⟩ <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hT <;>
        rcases hT with rfl | rfl
      · rfl
      · exact False.elim (hpq (Finset.mem_singleton.mp hxT))
      · exact False.elim (hpq (Finset.mem_singleton.mp hxT).symm)
      · rfl)
    (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(Finset.singleton_ne_empty p).symm, (Finset.singleton_ne_empty q).symm⟩)

private lemma pairFinpartition_parts {N : Type*} [DecidableEq N] {p q : N} (hpq : p ≠ q) :
    (pairFinpartition hpq).parts = {{p}, {q}} :=
  Finpartition.ofExistsUnique_parts _ _ _ _

private lemma pairFinpartition_mem_feasiblePartitions {N : Type*} [Fintype N] [DecidableEq N]
    {p q : N} (hpq : p ≠ q)
    (hnt : ({p, q} : Finset N) ∈ nontrivialCoalitions (Finset.univ : Finset (Finset N))) :
    pairFinpartition hpq ∈ feasiblePartitions Finset.univ ({p, q} : Finset N) := by
  rw [mem_feasiblePartitions_iff]
  have hSuniv : ({p, q} : Finset N) ≠ Finset.univ := (mem_nontrivialCoalitions_iff.mp hnt).2.2
  refine ⟨fun heq ↦ ?_, fun T hT ↦ ?_⟩
  · have hmem : ({p} : Finset N) ∈ (pairFinpartition hpq).parts := by
      rw [pairFinpartition_parts]; exact Finset.mem_insert_self _ _
    rw [heq, Finset.mem_singleton] at hmem
    have hcard := congrArg Finset.card hmem
    rw [Finset.card_singleton, Finset.card_pair hpq] at hcard; omega
  · refine mem_nontrivialCoalitions_iff.mpr ⟨Finset.mem_univ _, (pairFinpartition hpq).ne_empty hT,
      fun hTuniv ↦ hSuniv (Finset.eq_univ_iff_forall.mpr fun x ↦
        (pairFinpartition hpq).le hT (hTuniv.symm ▸ Finset.mem_univ x))⟩

end PairPartitionHelpers

section NonEssentialSameSidePairs

variable {M M' : Type*} [Fintype M] [Fintype M'] [DecidableEq M] [DecidableEq M']

private lemma assignmentGame_singleton (a : M → M' → ℝ) (p : M ⊕ M') :
    assignmentGame a {p} = 0 := by
  cases p <;> [exact assignmentGame_singleton_left a _; exact assignmentGame_singleton_right a _]

private lemma sum_pairFinpartition_uExcess (a : M → M' → ℝ) {p q : M ⊕ M'} (hpq : p ≠ q)
    (z : M ⊕ M' → ℝ) :
    ∑ T ∈ (pairFinpartition hpq).parts,
        uExcess (assignmentGame a) reciprocalPercapitaUtility T z = -(z p + z q) := by
  rw [pairFinpartition_parts, Finset.sum_pair fun h ↦ hpq (Finset.singleton_injective h)]
  simp [uExcess_apply, reciprocalPercapitaUtility_apply, excess_apply, assignmentGame_singleton]
  ring

private lemma assignmentGame_pair_inl (a : M → M' → ℝ) (i₁ i₂ : M) :
    assignmentGame a {Sum.inl i₁, Sum.inl i₂} = 0 := by
  have hsellers : sellersIn ({Sum.inl i₁, Sum.inl i₂} : Finset (M ⊕ M')) = ∅ := by ext j; simp
  refine le_antisymm ?_ (assignmentGame_nonneg a _)
  rw [assignmentGame_def]
  refine Finset.sup'_le _ _ fun μ hμ ↦ ?_
  rw [hsellers, mem_matchingsOn_iff] at hμ
  rw [hμ.eq_empty_of_right_empty, Finset.sum_empty]

private lemma assignmentGame_pair_inr (a : M → M' → ℝ) (j₁ j₂ : M') :
    assignmentGame a {Sum.inr j₁, Sum.inr j₂} = 0 := by
  have hbuyers : buyersIn ({Sum.inr j₁, Sum.inr j₂} : Finset (M ⊕ M')) = ∅ := by ext i; simp
  refine le_antisymm ?_ (assignmentGame_nonneg a _)
  rw [assignmentGame_def]
  refine Finset.sup'_le _ _ fun μ hμ ↦ ?_
  rw [hbuyers, mem_matchingsOn_iff] at hμ
  rw [hμ.eq_empty_of_left_empty, Finset.sum_empty]

private lemma not_isUEssential_pair_of_val_zero {a : M → M' → ℝ} (ha : ∀ i j, 0 ≤ a i j)
    {p q : M ⊕ M'} (hpq : p ≠ q) (hval : assignmentGame a {p, q} = 0) :
    ({p, q} : Finset (M ⊕ M')) ∉
      uEssentialCoalitions Finset.univ (assignmentGame a) reciprocalPercapitaUtility := by
  rw [mem_uEssentialCoalitions_iff, isUEssential_def]
  rintro ⟨hnt, hdisj⟩
  have hne_empty : feasiblePartitions (Finset.univ : Finset (Finset (M ⊕ M'))) {p, q} ≠ ∅ := by
    rw [ne_eq, feasiblePartitions_univ_eq_empty_iff hnt, Finset.card_pair hpq]; omega
  rcases hdisj with hempty | ⟨z, hz_core, hz_lt⟩
  · exact hne_empty hempty
  · obtain ⟨_, _, hx, hy⟩ := (mem_uCore_assignmentGame_reciprocalPercapita_iff ha).mp hz_core
    have hz_nonneg : ∀ k : M ⊕ M', 0 ≤ z k := fun k ↦ by cases k <;> [exact hx _; exact hy _]
    have hlt := hz_lt (pairFinpartition hpq) (pairFinpartition_mem_feasiblePartitions hpq hnt)
    have hS_val :
        uExcess (assignmentGame a) reciprocalPercapitaUtility {p, q} z = -2 * (z p + z q) := by
      simp only [uExcess_apply, reciprocalPercapitaUtility_apply, excess_apply,
        Finset.card_pair hpq, Nat.cast_ofNat, hval, coalitionSum_apply, Finset.sum_pair hpq]
      ring
    rw [sum_pairFinpartition_uExcess a hpq z, hS_val] at hlt
    linarith [hz_nonneg p, hz_nonneg q]

/-- Distinct buyers never form a `u`-essential pair under `reciprocalPercapitaUtility`
(`main.tex:1345`). -/
theorem not_isUEssential_pair_inl {a : M → M' → ℝ} (ha : ∀ i j, 0 ≤ a i j) {i₁ i₂ : M}
    (hi : i₁ ≠ i₂) :
    ({Sum.inl i₁, Sum.inl i₂} : Finset (M ⊕ M')) ∉
      uEssentialCoalitions Finset.univ (assignmentGame a) reciprocalPercapitaUtility :=
  not_isUEssential_pair_of_val_zero ha (fun h ↦ hi (Sum.inl.inj h))
    (assignmentGame_pair_inl a i₁ i₂)

/-- Distinct sellers never form a `u`-essential pair under `reciprocalPercapitaUtility`
(`main.tex:1345`). -/
theorem not_isUEssential_pair_inr {a : M → M' → ℝ} (ha : ∀ i j, 0 ≤ a i j) {j₁ j₂ : M'}
    (hj : j₁ ≠ j₂) :
    ({Sum.inr j₁, Sum.inr j₂} : Finset (M ⊕ M')) ∉
      uEssentialCoalitions Finset.univ (assignmentGame a) reciprocalPercapitaUtility :=
  not_isUEssential_pair_of_val_zero ha (fun h ↦ hj (Sum.inr.inj h))
    (assignmentGame_pair_inr a j₁ j₂)

end NonEssentialSameSidePairs

section NonEssentialLargeCoalitions

section PartitionParts

variable {M M' : Type*} [DecidableEq M] [DecidableEq M']

private def matchedOf (μ : Finset (M × M')) : Finset (M ⊕ M') :=
  μ.image (fun p ↦ Sum.inl p.1) ∪ μ.image (fun p ↦ Sum.inr p.2)

private def unmatchedOf (S : Finset (M ⊕ M')) (μ : Finset (M × M')) : Finset (M ⊕ M') :=
  S \ matchedOf μ

private def pairPartsOf (μ : Finset (M × M')) : Finset (Finset (M ⊕ M')) :=
  μ.image (fun p ↦ ({Sum.inl p.1, Sum.inr p.2} : Finset (M ⊕ M')))

private def singPartsOf (S : Finset (M ⊕ M')) (μ : Finset (M × M')) : Finset (Finset (M ⊕ M')) :=
  (unmatchedOf S μ).image (fun k ↦ ({k} : Finset (M ⊕ M')))

private def matchingParts (S : Finset (M ⊕ M')) (μ : Finset (M × M')) : Finset (Finset (M ⊕ M')) :=
  pairPartsOf μ ∪ singPartsOf S μ

private lemma mem_matchedOf_inl {μ : Finset (M × M')} {i : M} :
    Sum.inl i ∈ matchedOf μ ↔ ∃ p ∈ μ, p.1 = i := by simp [matchedOf]

private lemma mem_matchedOf_inr {μ : Finset (M × M')} {j : M'} :
    Sum.inr j ∈ matchedOf μ ↔ ∃ p ∈ μ, p.2 = j := by simp [matchedOf]

private lemma card_eq_two_of_mem_pairPartsOf {μ : Finset (M × M')} {T : Finset (M ⊕ M')}
    (hT : T ∈ pairPartsOf μ) : T.card = 2 := by
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hT; exact Finset.card_pair Sum.inl_ne_inr

private lemma card_eq_one_of_mem_singPartsOf {S : Finset (M ⊕ M')} {μ : Finset (M × M')}
    {T : Finset (M ⊕ M')} (hT : T ∈ singPartsOf S μ) : T.card = 1 := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hT; exact Finset.card_singleton k

private lemma disjoint_pairPartsOf_singPartsOf (S : Finset (M ⊕ M')) (μ : Finset (M × M')) :
    Disjoint (pairPartsOf μ) (singPartsOf S μ) := by
  rw [Finset.disjoint_left]
  intro T hT1 hT2
  have := card_eq_two_of_mem_pairPartsOf hT1
  have := card_eq_one_of_mem_singPartsOf hT2
  omega

private lemma pairMap_injective :
    Function.Injective (fun p : M × M' ↦ ({Sum.inl p.1, Sum.inr p.2} : Finset (M ⊕ M'))) := by
  intro p q hpq
  dsimp only at hpq
  have hp1 : Sum.inl p.1 ∈ ({Sum.inl q.1, Sum.inr q.2} : Finset (M ⊕ M')) :=
    hpq ▸ Finset.mem_insert_self _ _
  have hp2 : Sum.inr p.2 ∈ ({Sum.inl q.1, Sum.inr q.2} : Finset (M ⊕ M')) :=
    hpq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Sum.inr.injEq,
    Sum.inl_ne_inr, Sum.inr_ne_inl, or_false, false_or] at hp1 hp2
  exact Prod.ext hp1 hp2

end PartitionParts

variable {M M' : Type*} [Fintype M] [Fintype M'] [DecidableEq M] [DecidableEq M']

private noncomputable def matchingFinpartition (S : Finset (M ⊕ M')) (μ : Finset (M × M'))
    (hμ : IsMatchingOn (buyersIn S) (sellersIn S) μ) : Finpartition S :=
  Finpartition.ofExistsUnique (matchingParts S μ)
    (fun T hT ↦ by
      have hμ_mem := (isMatchingOn_iff.mp hμ).1
      rcases Finset.mem_union.mp hT with hT | hT
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hT
        have hpS := hμ_mem p hp
        rw [mem_buyersIn_iff, mem_sellersIn_iff] at hpS
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> [exact hpS.1; exact hpS.2]
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hT
        exact Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hk).1)
    (fun k hkS ↦ by
      obtain ⟨_, hμ_fst, hμ_snd⟩ := isMatchingOn_iff.mp hμ
      by_cases hkm : k ∈ matchedOf μ
      · cases k with
        | inl i =>
            obtain ⟨p, hp, hpi⟩ := mem_matchedOf_inl.mp hkm
            refine ⟨{Sum.inl p.1, Sum.inr p.2},
              ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp),
                hpi ▸ Finset.mem_insert_self _ _⟩, fun T ⟨hT, hkT⟩ ↦ ?_⟩
            rcases Finset.mem_union.mp hT with hT | hT
            · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hT
              simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
                Sum.inl_ne_inr, or_false] at hkT
              rw [hμ_fst q hq p hp (by rw [← hkT, hpi])]
            · obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hT
              exact False.elim ((Finset.mem_sdiff.mp hk').2 (Finset.mem_singleton.mp hkT ▸ hkm))
        | inr j =>
            obtain ⟨p, hp, hpj⟩ := mem_matchedOf_inr.mp hkm
            refine ⟨{Sum.inl p.1, Sum.inr p.2},
              ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp),
                hpj ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩,
              fun T ⟨hT, hkT⟩ ↦ ?_⟩
            rcases Finset.mem_union.mp hT with hT | hT
            · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hT
              simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr_ne_inl,
                Sum.inr.injEq, false_or] at hkT
              rw [hμ_snd q hq p hp (by rw [← hkT, hpj])]
            · obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hT
              exact False.elim ((Finset.mem_sdiff.mp hk').2 (Finset.mem_singleton.mp hkT ▸ hkm))
      · refine ⟨{k}, ⟨Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hkS, hkm⟩)),
          Finset.mem_singleton_self k⟩, fun T ⟨hT, hkT⟩ ↦ ?_⟩
        rcases Finset.mem_union.mp hT with hT | hT
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hT
          simp only [Finset.mem_insert, Finset.mem_singleton] at hkT
          rcases hkT with rfl | rfl
          · exact False.elim (hkm (mem_matchedOf_inl.mpr ⟨q, hq, rfl⟩))
          · exact False.elim (hkm (mem_matchedOf_inr.mpr ⟨q, hq, rfl⟩))
        · obtain ⟨k', _, rfl⟩ := Finset.mem_image.mp hT
          rw [Finset.mem_singleton.mp hkT])
    (by
      intro hbot
      rcases Finset.mem_union.mp hbot with hbot | hbot
      · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hbot
        exact Finset.notMem_empty (Sum.inl p.1) (hp ▸ Finset.mem_insert_self _ _)
      · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hbot
        exact Finset.notMem_empty k (hk ▸ Finset.mem_singleton_self k))

private lemma matchingFinpartition_parts (S : Finset (M ⊕ M')) (μ : Finset (M × M'))
    (hμ : IsMatchingOn (buyersIn S) (sellersIn S) μ) :
    (matchingFinpartition S μ hμ).parts = matchingParts S μ :=
  Finpartition.ofExistsUnique_parts _ _ _ _

private lemma matchingFinpartition_mem_feasiblePartitions {S : Finset (M ⊕ M')}
    (hnt : S ∈ nontrivialCoalitions (Finset.univ : Finset (Finset (M ⊕ M'))))
    (hcard : 3 ≤ S.card) (μ : Finset (M × M'))
    (hμ : IsMatchingOn (buyersIn S) (sellersIn S) μ) :
    matchingFinpartition S μ hμ ∈ feasiblePartitions Finset.univ S := by
  rw [mem_feasiblePartitions_iff]
  have hSuniv : S ≠ Finset.univ := (mem_nontrivialCoalitions_iff.mp hnt).2.2
  refine ⟨?_, fun T hT ↦ ?_⟩
  · intro heq
    have hSmem : S ∈ matchingParts S μ := by
      rw [← matchingFinpartition_parts S μ hμ, heq]; exact Finset.mem_singleton_self S
    rcases Finset.mem_union.mp hSmem with hS1 | hS2
    · have := card_eq_two_of_mem_pairPartsOf hS1; omega
    · have := card_eq_one_of_mem_singPartsOf hS2; omega
  · rw [mem_nontrivialCoalitions_iff]
    refine ⟨Finset.mem_univ _, (matchingFinpartition S μ hμ).ne_empty hT, fun hTuniv ↦ hSuniv ?_⟩
    exact Finset.eq_univ_iff_forall.mpr fun x ↦
      (matchingFinpartition S μ hμ).le hT (hTuniv.symm ▸ Finset.mem_univ x)

private lemma sum_matchingFinpartition (S : Finset (M ⊕ M')) (μ : Finset (M × M'))
    (hμ : IsMatchingOn (buyersIn S) (sellersIn S) μ) (f : Finset (M ⊕ M') → ℝ) :
    ∑ T ∈ (matchingFinpartition S μ hμ).parts, f T =
      (∑ p ∈ μ, f {Sum.inl p.1, Sum.inr p.2}) + ∑ k ∈ unmatchedOf S μ, f {k} := by
  rw [matchingFinpartition_parts, matchingParts,
    Finset.sum_union (disjoint_pairPartsOf_singPartsOf S μ)]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact Finset.sum_image fun p _ q _ h ↦ pairMap_injective h
  · exact Finset.sum_image fun x _ y _ h ↦ Finset.singleton_injective h

private lemma sum_coalitionSum_matchingFinpartition (S : Finset (M ⊕ M')) (μ : Finset (M × M'))
    (hμ : IsMatchingOn (buyersIn S) (sellersIn S) μ) (z : M ⊕ M' → ℝ) :
    ∑ T ∈ (matchingFinpartition S μ hμ).parts, coalitionSum z T = coalitionSum z S := by
  simp_rw [coalitionSum_apply]
  conv_rhs => rw [← (matchingFinpartition S μ hμ).biUnion_parts]
  exact (Finset.sum_biUnion (matchingFinpartition S μ hμ).supIndep.pairwiseDisjoint).symm

/-- No coalition of size at least `3` is `u`-essential in an assignment game with nonnegative
profits under `reciprocalPercapitaUtility` (`main.tex:1347-1381`). -/
theorem not_isUEssential_of_three_le_card {a : M → M' → ℝ} (ha : ∀ i j, 0 ≤ a i j)
    {S : Finset (M ⊕ M')} (hcard : 3 ≤ S.card) :
    S ∉ uEssentialCoalitions Finset.univ (assignmentGame a) reciprocalPercapitaUtility := by
  rw [mem_uEssentialCoalitions_iff, isUEssential_def]
  rintro ⟨hnt, hdisj⟩
  have hne_empty : feasiblePartitions (Finset.univ : Finset (Finset (M ⊕ M'))) S ≠ ∅ := by
    rw [ne_eq, feasiblePartitions_univ_eq_empty_iff hnt]; omega
  rcases hdisj with hempty | ⟨z, hz_core, hz_lt⟩
  · exact hne_empty hempty
  · obtain ⟨_, hpair, hx, hy⟩ :=
      (mem_uCore_assignmentGame_reciprocalPercapita_iff ha).mp hz_core
    have hz_nonneg : ∀ k : M ⊕ M', 0 ≤ z k := fun k ↦ by cases k <;> [exact hx _; exact hy _]
    obtain ⟨μ, hμ_mem, hμ_eq⟩ := exists_optimal_matchingOn a S
    have hμ : IsMatchingOn (buyersIn S) (sellersIn S) μ := mem_matchingsOn_iff.mp hμ_mem
    let ℬ : Finpartition S := matchingFinpartition S μ hμ
    have hlt := hz_lt ℬ (matchingFinpartition_mem_feasiblePartitions hnt hcard μ hμ)
    let M_sum : ℝ := ∑ p ∈ μ, (a p.1 p.2 - z (Sum.inl p.1) - z (Sum.inr p.2))
    let U_sum : ℝ := ∑ k ∈ unmatchedOf S μ, z k
    have hcoal_S :
        coalitionSum z S = (∑ p ∈ μ, (z (Sum.inl p.1) + z (Sum.inr p.2))) + U_sum := by
      rw [← sum_coalitionSum_matchingFinpartition S μ hμ z,
        sum_matchingFinpartition S μ hμ (coalitionSum z)]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ ↦ ?_)
        (Finset.sum_congr rfl fun k _ ↦ coalitionSum_singleton z k)
      rw [coalitionSum_apply, Finset.sum_pair Sum.inl_ne_inr]
    have hM_eq :
        M_sum = assignmentGame a S - ∑ p ∈ μ, (z (Sum.inl p.1) + z (Sum.inr p.2)) := by
      rw [← hμ_eq, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    have hLHS :
        uExcess (assignmentGame a) reciprocalPercapitaUtility S z =
          (S.card : ℝ) * (M_sum - U_sum) := by
      rw [uExcess_apply, reciprocalPercapitaUtility_apply, excess_apply, hcoal_S, hM_eq]; ring
    have hRHS :
        ∑ T ∈ ℬ.parts, uExcess (assignmentGame a) reciprocalPercapitaUtility T z =
          2 * M_sum - U_sum := by
      rw [sum_matchingFinpartition S μ hμ
        (fun T ↦ uExcess (assignmentGame a) reciprocalPercapitaUtility T z)]
      have h1 :
          ∑ p ∈ μ, uExcess (assignmentGame a) reciprocalPercapitaUtility
              {Sum.inl p.1, Sum.inr p.2} z = 2 * M_sum := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [uExcess_apply, reciprocalPercapitaUtility_apply, excess_apply,
          Finset.card_pair Sum.inl_ne_inr, Nat.cast_ofNat,
          assignmentGame_pair a (ha p.1 p.2), coalitionSum_apply, Finset.sum_pair Sum.inl_ne_inr]
        ring
      have h2 :
          ∑ k ∈ unmatchedOf S μ,
            uExcess (assignmentGame a) reciprocalPercapitaUtility {k} z = -U_sum := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by
          simp [uExcess_apply, reciprocalPercapitaUtility_apply, excess_apply,
            assignmentGame_singleton]
      rw [h1, h2, sub_eq_add_neg]
    have hM_nonpos : M_sum ≤ 0 := Finset.sum_nonpos fun p _ ↦ by linarith [hpair p.1 p.2]
    have hU_nonneg : 0 ≤ U_sum := Finset.sum_nonneg fun k _ ↦ hz_nonneg k
    have hc3 : (3 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard
    have hdiff_nonneg : 0 ≤ ((S.card : ℝ) - 2) * (-M_sum) + ((S.card : ℝ) - 1) * U_sum :=
      add_nonneg (mul_nonneg (by linarith) (neg_nonneg.mpr hM_nonpos))
        (mul_nonneg (by linarith) hU_nonneg)
    rw [hLHS, hRHS] at hlt
    linarith [show (2 * M_sum - U_sum) - (S.card : ℝ) * (M_sum - U_sum) =
      ((S.card : ℝ) - 2) * (-M_sum) + ((S.card : ℝ) - 1) * U_sum by ring]

end NonEssentialLargeCoalitions

section PolynomialBoundAndHuberman

variable {M M' : Type*} [Fintype M] [Fintype M'] [DecidableEq M] [DecidableEq M']

/-- Every `u`-essential coalition of an assignment game with nonnegative profits under
`reciprocalPercapitaUtility` is either a singleton or a buyer-seller pair (`main.tex:1382`). -/
theorem mem_uEssentialCoalitions_assignmentGame_imp {a : M → M' → ℝ} (ha : ∀ i j, 0 ≤ a i j)
    {S : Finset (M ⊕ M')}
    (hS : S ∈ uEssentialCoalitions Finset.univ (assignmentGame a) reciprocalPercapitaUtility) :
    (∃ p : M ⊕ M', S = {p}) ∨ (∃ (i : M) (j : M'), S = {Sum.inl i, Sum.inr j}) := by
  have hnt := uEssentialCoalitions_subset _ _ _ hS
  have hpos : 1 ≤ S.card :=
    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (mem_nontrivialCoalitions_iff.mp hnt).2.1)
  have hle2 : S.card ≤ 2 := by
    by_contra hgt
    exact not_isUEssential_of_three_le_card ha (by omega) hS
  rcases (show S.card = 1 ∨ S.card = 2 by omega) with h1 | h2
  · exact Or.inl (Finset.card_eq_one.mp h1)
  · obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp h2
    cases p with
    | inl i₁ =>
        cases q with
        | inl i₂ =>
            exact False.elim (not_isUEssential_pair_inl ha (fun h ↦ hpq (congrArg Sum.inl h)) hS)
        | inr j => exact Or.inr ⟨i₁, j, rfl⟩
    | inr j₁ =>
        cases q with
        | inl i => exact Or.inr ⟨i, j₁, Finset.pair_comm (Sum.inr j₁) (Sum.inl i)⟩
        | inr j₂ =>
            exact False.elim (not_isUEssential_pair_inr ha (fun h ↦ hpq (congrArg Sum.inr h)) hS)

/-- Polynomial upper bound on the number of `u`-essential coalitions of an assignment game under
`reciprocalPercapitaUtility` (`main.tex:1382`): at most `|M| + |M'| + |M| * |M'|`. -/
theorem card_uEssentialCoalitions_assignmentGame_le {a : M → M' → ℝ} (ha : ∀ i j, 0 ≤ a i j) :
    (uEssentialCoalitions Finset.univ (assignmentGame a) reciprocalPercapitaUtility).card ≤
      Fintype.card M + Fintype.card M' + Fintype.card M * Fintype.card M' := by
  let singletons : Finset (Finset (M ⊕ M')) :=
    Finset.univ.image (fun p : M ⊕ M' ↦ ({p} : Finset (M ⊕ M')))
  let pairs : Finset (Finset (M ⊕ M')) :=
    Finset.univ.image (fun p : M × M' ↦ ({Sum.inl p.1, Sum.inr p.2} : Finset (M ⊕ M')))
  have hsub :
      uEssentialCoalitions Finset.univ (assignmentGame a) reciprocalPercapitaUtility ⊆
        singletons ∪ pairs := by
    intro S hS
    rcases mem_uEssentialCoalitions_assignmentGame_imp ha hS with ⟨p, rfl⟩ | ⟨i, j, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))
  have hcard_s : singletons.card ≤ Fintype.card M + Fintype.card M' :=
    Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_sum])
  have hcard_p : pairs.card ≤ Fintype.card M * Fintype.card M' :=
    Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_prod])
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le singletons pairs).trans (by omega))

/-- Generalized Huberman characterization set invariance (`main.tex:1382`) for assignment games
under `reciprocalPercapitaUtility` whenever there are at least two players. -/
theorem uPrenucleolus_assignmentGame_uEssentialCoalitions_eq
    (hcard : 2 ≤ Fintype.card (M ⊕ M')) {a : M → M' → ℝ} (ha : ∀ i j, 0 ≤ a i j) :
    uPrenucleolus
        (insert ∅
          (insert Finset.univ
            (uEssentialCoalitions Finset.univ (assignmentGame a) reciprocalPercapitaUtility)))
        (assignmentGame a) reciprocalPercapitaUtility =
      uPrenucleolus Finset.univ (assignmentGame a) reciprocalPercapitaUtility := by
  have : Nonempty (M ⊕ M') := Fintype.card_pos_iff.mp (by omega)
  exact uPrenucleolus_uEssentialCoalitions_eq
    (reciprocalPercapitaUtility_isUtilityFn Finset.univ)
    (isBalancedSystem_univ_nontrivial hcard)
    (isUBalanced_assignmentGame_reciprocalPercapita ha)

end PolynomialBoundAndHuberman

section ErratumCounterexample

/-- **Erratum counterexample to `main.tex:1345`** ("The matchings are $\mathbf{u}$-essential"):
for `M = Fin 2`, `M' = Fin 3`, and the strictly positive profit matrix `!![1, 4, 3; 5, 1, 1]`,
every entry is nonnegative (and `a 0 0 = 1 > 0`), yet the matching coalition
`{Sum.inl 0, Sum.inr 0}` is not `u`-essential under `reciprocalPercapitaUtility` because
`w_A(M ⊕ M') = 9` forces `y₂ = 0`, `x₀ ≥ 3`, and hence `x₀ + y₀ ≥ 3 > 2 * a_{0,0}` on the
entire `u`-core. -/
theorem exists_counterexample_assignmentGame_matching_not_uEssential :
    ∃ (a : Fin 2 → Fin 3 → ℝ) (i : Fin 2) (j : Fin 3),
      (∀ i' j', 0 ≤ a i' j') ∧ 0 < a i j ∧
      ({Sum.inl i, Sum.inr j} : Finset (Fin 2 ⊕ Fin 3)) ∉
        uEssentialCoalitions Finset.univ (assignmentGame a) reciprocalPercapitaUtility := by
  let a : Fin 2 → Fin 3 → ℝ := !![1, 4, 3; 5, 1, 1]
  have ha : ∀ i' j', 0 ≤ a i' j' := fun i' j' ↦ by fin_cases i' <;> fin_cases j' <;> norm_num [a]
  have ha00 : 0 < a 0 0 := by norm_num [a]
  have hgrand : assignmentGame a Finset.univ = 9 := by
    apply le_antisymm
    · rw [assignmentGame_def]
      refine Finset.sup'_le _ _ fun μ hμ ↦ ?_
      rw [buyersIn_univ, sellersIn_univ, mem_matchingsOn_iff] at hμ
      let rowBound : Fin 2 → ℝ := ![4, 5]
      have hrow : ∀ i' j', a i' j' ≤ rowBound i' := fun i' j' ↦ by
        fin_cases i' <;> fin_cases j' <;> norm_num [a, rowBound]
      calc ∑ p ∈ μ, a p.1 p.2
          ≤ ∑ p ∈ μ, rowBound p.1 := Finset.sum_le_sum fun p _ ↦ hrow p.1 p.2
        _ = ∑ i' ∈ μ.image Prod.fst, rowBound i' :=
              (Finset.sum_image (isMatchingOn_iff.mp hμ).2.1).symm
        _ ≤ ∑ i' : Fin 2, rowBound i' :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i' _ _ ↦ by
                fin_cases i' <;> norm_num [rowBound]
        _ = 9 := by rw [Fin.sum_univ_two]; norm_num [rowBound]
    · let μ₀ : Finset (Fin 2 × Fin 3) := {((0 : Fin 2), (1 : Fin 3)), ((1 : Fin 2), (0 : Fin 3))}
      have hμ₀ : IsMatchingOn (buyersIn (Finset.univ : Finset (Fin 2 ⊕ Fin 3)))
          (sellersIn (Finset.univ : Finset (Fin 2 ⊕ Fin 3))) μ₀ := by
        rw [buyersIn_univ, sellersIn_univ, isMatchingOn_iff]
        refine ⟨fun p _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩, fun p hp q hq hpq ↦ ?_,
          fun p hp q hq hpq ↦ ?_⟩ <;>
        · simp only [μ₀, Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp at hpq ⊢
      have hsum₀ : ∑ p ∈ μ₀, a p.1 p.2 = 9 := by
        rw [Finset.sum_pair (by decide : ((0 : Fin 2), (1 : Fin 3)) ≠ (1, 0))]; norm_num [a]
      exact hsum₀.symm.trans_le (sum_le_assignmentGame_of_isMatchingOn a hμ₀)
  refine ⟨a, 0, 0, ha, ha00, ?_⟩
  rw [mem_uEssentialCoalitions_iff, isUEssential_def]
  rintro ⟨hnt, hdisj⟩
  let S : Finset (Fin 2 ⊕ Fin 3) := {Sum.inl 0, Sum.inr 0}
  have hpq : (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin 3) ≠ Sum.inr 0 := Sum.inl_ne_inr
  have hne_empty : feasiblePartitions (Finset.univ : Finset (Finset (Fin 2 ⊕ Fin 3))) S ≠ ∅ := by
    rw [ne_eq, show S = {Sum.inl 0, Sum.inr 0} from rfl,
      feasiblePartitions_univ_eq_empty_iff hnt, Finset.card_pair hpq]
    omega
  rcases hdisj with hempty | ⟨z, hz_core, hz_lt⟩
  · exact hne_empty hempty
  · obtain ⟨heff, hpair, _, hy⟩ :=
      (mem_uCore_assignmentGame_reciprocalPercapita_iff ha).mp hz_core
    rw [Fin.sum_univ_two, Fin.sum_univ_three, hgrand] at heff
    have h01 := hpair 0 1
    have h10 := hpair 1 0
    have h02 := hpair 0 2
    norm_num [a] at h01 h10 h02
    have hsum_ge3 : 3 ≤ z (Sum.inl 0) + z (Sum.inr 0) := by linarith [hy 0, hy 2]
    have hlt := hz_lt (pairFinpartition hpq) (pairFinpartition_mem_feasiblePartitions hpq hnt)
    have hS_val :
        uExcess (assignmentGame a) reciprocalPercapitaUtility S z =
          2 * (1 - (z (Sum.inl 0) + z (Sum.inr 0))) := by
      have ha00_eq : a 0 0 = 1 := by norm_num [a]
      simp only [S, uExcess_apply, reciprocalPercapitaUtility_apply, excess_apply,
        Finset.card_pair hpq, Nat.cast_ofNat, assignmentGame_pair a (ha 0 0), ha00_eq,
        coalitionSum_apply, Finset.sum_pair hpq]
    rw [sum_pairFinpartition_uExcess a hpq z, hS_val] at hlt
    linarith

end ErratumCounterexample

end Papers.arxiv_2407_15372
