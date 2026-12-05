module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "A Schur-Weyl duality
   analogue based on a commutative bilinear operation", arXiv:2406.02478v1,
   https://arxiv.org/abs/2406.02478v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2406_02478.DiagramOrbits
public import Papers.arxiv_2406_02478.DimensionFormula
public import Papers.arxiv_2406_02478.SymmetricTensorCentralizer

import Mathlib.Data.List.Nodup

/-!
# Bipartite Partial-Matching Formula and Counterexamples

This module formalizes Campbell's bipartite partial-matching dimension formula, its computable
evaluation, the explicit `k = 3, n = 6` counterexample (`31 ≠ 29`) together with the two omitted
`k = 3` set partitions, and the sharp repaired statement valid for `k ≤ 2` (`2 * k ≤ n`) from
Section 2 of John M. Campbell's preprint *"A Schur--Weyl duality analogue based on a commutative
bilinear operation"* (`arXiv:2406.02478`, `CommutativeTensorV91.tex`, lines 875--894, 940--1401).

## Main declarations

* `Papers.arxiv_2406_02478.IsBipartitePartialMatching` and
  `Papers.arxiv_2406_02478.BipartitePartialMatching`: set partitions `P` of `S ⊔ T'` whose parts
  have size `1` or `2` (with every size-`2` part meeting both `S` and `T'`).
* `Papers.arxiv_2406_02478.matchingEdges`,
  `Papers.arxiv_2406_02478.BipartiteMatchingEdges`, and
  `Papers.arxiv_2406_02478.bipartitePartialMatchingEquivEdges`: edge-set representation and
  explicit bijection with `BipartitePartialMatching S T`.
* `Papers.arxiv_2406_02478.campbellFormula`, `Papers.arxiv_2406_02478.campbellFormulaFast`,
  `Papers.arxiv_2406_02478.campbellFormula_zero` through
  `Papers.arxiv_2406_02478.campbellFormula_four`: Campbell's matching formula (`1, 2, 9, 29, 94`).
* `Papers.arxiv_2406_02478.missingSetPartitionK3A`,
  `Papers.arxiv_2406_02478.missingSetPartitionK3B`, and
  `Papers.arxiv_2406_02478.campbell_formula_counterexample_k3`: the two omitted `k = 3`
  block-type witnesses and proof that `Module.finrank ℂ (centralizerAlg v 3) = 31 ≠ 29` at
  `k = 3, n = 6`.
* `Papers.arxiv_2406_02478.finrank_centralizerAlg_eq_campbellFormula_of_le_two`: sharp repaired
  equality valid for `k ≤ 2` (`2 * k ≤ n`).

## Source correspondence

* `CommutativeTensorV91.tex`, lines 875--894, 940--1401: `IsBipartitePartialMatching`,
  `BipartitePartialMatching`, `campbellFormula`, `campbellFormula_zero` through
  `campbellFormula_four`, `missingSetPartitionK3A`, `missingSetPartitionK3B`,
  `campbell_formula_counterexample_k3`, and `finrank_centralizerAlg_eq_campbellFormula_of_le_two`.
-/

@[expose] public section

namespace Papers.arxiv_2406_02478

open Finset

/-! ### Bipartite partial matchings and Campbell's formula -/

section MatchingFormula

private theorem blockTypeMultiset_eq_map {k : ℕ} (S : SetPartition k) :
    blockTypeMultiset S = S.parts.val.map fun B => (upperCount B, lowerCount B) := rfl

/-- A set partition `P` of `S ⊔ T` lies in `match(S, T')` if every part of `P` has size `1` or
size `2`, and every size-`2` part meets both `S` and `T'`. -/
def IsBipartitePartialMatching (S T : Finset ℕ) (P : Finpartition (S.disjSum T)) : Prop :=
  ∀ Q ∈ P.parts,
    Q.card = 1 ∨ (Q.card = 2 ∧ ∃ s ∈ S, ∃ t ∈ T, Q = {Sum.inl s, Sum.inr t})

/-- Unfolding equivalence for `IsBipartitePartialMatching S T P`. -/
theorem isBipartitePartialMatching_iff (S T : Finset ℕ) (P : Finpartition (S.disjSum T)) :
    IsBipartitePartialMatching S T P ↔
      ∀ Q ∈ P.parts,
        Q.card = 1 ∨ (Q.card = 2 ∧ ∃ s ∈ S, ∃ t ∈ T, Q = {Sum.inl s, Sum.inr t}) :=
  Iff.rfl

/-- Decidability of the bipartite partial matching predicate `IsBipartitePartialMatching S T`. -/
instance instDecidablePredIsBipartitePartialMatching (S T : Finset ℕ) :
    DecidablePred (IsBipartitePartialMatching S T) := fun P =>
  inferInstanceAs (Decidable (∀ Q ∈ P.parts,
    Q.card = 1 ∨ (Q.card = 2 ∧ ∃ s ∈ S, ∃ t ∈ T, Q = {Sum.inl s, Sum.inr t})))

/-- The type of bipartite partial matchings `match(S, T')` as partitions of `S.disjSum T`. -/
abbrev BipartitePartialMatching (S T : Finset ℕ) : Type :=
  {P : Finpartition (S.disjSum T) // IsBipartitePartialMatching S T P}

/-- The finite set `E_P` of matched pairs `(s, t) ∈ S × T` corresponding to size-`2` parts
`{Sum.inl s, Sum.inr t}` of `P`. -/
def matchingEdges {S T : Finset ℕ} (P : BipartitePartialMatching S T) : Finset (ℕ × ℕ) :=
  (S ×ˢ T).filter fun e => {Sum.inl e.1, Sum.inr e.2} ∈ P.1.parts

/-- Characterization of membership in `matchingEdges P`. -/
@[simp]
theorem mem_matchingEdges_iff {S T : Finset ℕ} (P : BipartitePartialMatching S T) (e : ℕ × ℕ) :
    e ∈ matchingEdges P ↔ e.1 ∈ S ∧ e.2 ∈ T ∧ {Sum.inl e.1, Sum.inr e.2} ∈ P.1.parts := by
  simp [matchingEdges, Finset.mem_product, and_assoc]

/-- The summation over `(λ, μ)` and `P ∈ match(distinct(λ), distinct(μ)')` from Campbell's
formula. -/
noncomputable def campbellFormula (k : ℕ) : ℕ :=
  ∑ lam : Nat.Partition k, ∑ mu : Nat.Partition k,
    ∑ P : BipartitePartialMatching (distinctParts lam) (distinctParts mu),
      ∏ e ∈ matchingEdges P, min (lam.parts.count e.1) (mu.parts.count e.2)

/-- Edge-set representation of bipartite partial matchings between `S` and `T`. -/
abbrev BipartiteMatchingEdges (S T : Finset ℕ) : Type :=
  {E : Finset (ℕ × ℕ) //
    E ⊆ S ×ˢ T ∧
      (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁.1 = e₂.1 → e₁ = e₂) ∧
      (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁.2 = e₂.2 → e₁ = e₂)}

/-- Every edge of `matchingEdges P` lies in `S ×ˢ T`. -/
theorem matchingEdges_sub {S T : Finset ℕ} (P : BipartitePartialMatching S T) :
    matchingEdges P ⊆ S ×ˢ T := Finset.filter_subset _ _

/-- Matched edges in `matchingEdges P` are injective in their first coordinate. -/
theorem matchingEdges_fst_inj {S T : Finset ℕ} (P : BipartitePartialMatching S T)
    {e₁ e₂ : ℕ × ℕ} (h₁ : e₁ ∈ matchingEdges P) (h₂ : e₂ ∈ matchingEdges P)
    (hfst : e₁.1 = e₂.1) : e₁ = e₂ := by
  rw [mem_matchingEdges_iff] at h₁ h₂
  have hinr : (Sum.inr e₁.2 : ℕ ⊕ ℕ) ∈ ({Sum.inl e₂.1, Sum.inr e₂.2} : Finset (ℕ ⊕ ℕ)) :=
    (P.1.eq_of_mem_parts (a := Sum.inl e₁.1) h₁.2.2 h₂.2.2 (mem_insert_self _ _)
      (hfst ▸ mem_insert_self _ _)) ▸ by simp
  simp only [mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq, false_or] at hinr
  exact Prod.ext hfst hinr

/-- Matched edges in `matchingEdges P` are injective in their second coordinate. -/
theorem matchingEdges_snd_inj {S T : Finset ℕ} (P : BipartitePartialMatching S T)
    {e₁ e₂ : ℕ × ℕ} (h₁ : e₁ ∈ matchingEdges P) (h₂ : e₂ ∈ matchingEdges P)
    (hsnd : e₁.2 = e₂.2) : e₁ = e₂ := by
  rw [mem_matchingEdges_iff] at h₁ h₂
  have hinl : (Sum.inl e₁.1 : ℕ ⊕ ℕ) ∈ ({Sum.inl e₂.1, Sum.inr e₂.2} : Finset (ℕ ⊕ ℕ)) :=
    (P.1.eq_of_mem_parts (a := Sum.inr e₁.2) h₁.2.2 h₂.2.2 (by simp) (by simp [hsnd])) ▸ by simp
  simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at hinl
  exact Prod.ext hinl hsnd

/-- Construct a `BipartitePartialMatching S T` from a matching edge set
`E : BipartiteMatchingEdges S T`. -/
def edgesToFinpartition {S T : Finset ℕ} (E : BipartiteMatchingEdges S T) :
    BipartitePartialMatching S T := by
  let parts : Finset (Finset (ℕ ⊕ ℕ)) :=
    (E.1.image fun e => ({Sum.inl e.1, Sum.inr e.2} : Finset (ℕ ⊕ ℕ))) ∪
    ((S \ E.1.image Prod.fst).image fun s => ({Sum.inl s} : Finset (ℕ ⊕ ℕ))) ∪
    ((T \ E.1.image Prod.snd).image fun t => ({Sum.inr t} : Finset (ℕ ⊕ ℕ)))
  have hsub : ∀ Q ∈ parts, Q ⊆ S.disjSum T := by
    intro Q hQ; simp only [parts, mem_union, mem_image, mem_sdiff] at hQ
    rcases hQ with (⟨e, he, rfl⟩ | ⟨s, ⟨hs, _⟩, rfl⟩) | ⟨t, ⟨ht, _⟩, rfl⟩
    · have he' := Finset.mem_product.1 (E.2.1 he); intro v hv
      simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl
      · exact Finset.inl_mem_disjSum.2 he'.1
      · exact Finset.inr_mem_disjSum.2 he'.2
    · intro v hv; simp only [mem_singleton] at hv; subst hv; exact Finset.inl_mem_disjSum.2 hs
    · intro v hv; simp only [mem_singleton] at hv; subst hv; exact Finset.inr_mem_disjSum.2 ht
  have huniq : ∀ v ∈ S.disjSum T, ∃! Q ∈ parts, v ∈ Q := by
    intro v hv; rcases v with s | t
    · have hs := Finset.inl_mem_disjSum.1 hv; by_cases hm : s ∈ E.1.image Prod.fst
      · obtain ⟨e, he, hes⟩ := mem_image.1 hm; have : e.1 = s := hes; subst this
        refine ⟨{Sum.inl e.1, Sum.inr e.2},
          ⟨mem_union_left _ (mem_union_left _ (mem_image_of_mem _ he)), by simp⟩, fun Q h => ?_⟩
        simp only [parts, mem_union, mem_image, mem_sdiff] at h
        rcases h.1 with (⟨e', he', rfl⟩ | ⟨s', ⟨_, hs'⟩, rfl⟩) | ⟨t', _, rfl⟩
        · simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at h
          rw [E.2.2.1 e' he' e he h.2.symm]
        · simp only [mem_singleton, Sum.inl.injEq] at h
          exact False.elim (hs' (mem_image.1 (h.2 ▸ hm)))
        · simp at h
      · refine ⟨{Sum.inl s}, ⟨mem_union_left _ (mem_union_right _
            (mem_image_of_mem _ (mem_sdiff.2 ⟨hs, hm⟩))), by simp⟩, fun Q h => ?_⟩
        simp only [parts, mem_union, mem_image, mem_sdiff] at h
        rcases h.1 with (⟨e', he', rfl⟩ | ⟨s', _, rfl⟩) | ⟨t', _, rfl⟩
        · simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at h
          exact False.elim (hm (mem_image.2 ⟨e', he', h.2.symm⟩))
        · simp only [mem_singleton, Sum.inl.injEq] at h; rw [h.2]
        · simp at h
    · have ht := Finset.inr_mem_disjSum.1 hv; by_cases hm : t ∈ E.1.image Prod.snd
      · obtain ⟨e, he, het⟩ := mem_image.1 hm; have : e.2 = t := het; subst this
        refine ⟨{Sum.inl e.1, Sum.inr e.2},
          ⟨mem_union_left _ (mem_union_left _ (mem_image_of_mem _ he)), by simp⟩, fun Q h => ?_⟩
        simp only [parts, mem_union, mem_image, mem_sdiff] at h
        rcases h.1 with (⟨e', he', rfl⟩ | ⟨s', _, rfl⟩) | ⟨t', ⟨_, ht'⟩, rfl⟩
        · simp only [mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq, false_or] at h
          rw [E.2.2.2 e' he' e he h.2.symm]
        · simp at h
        · simp only [mem_singleton, Sum.inr.injEq] at h
          exact False.elim (ht' (mem_image.1 (h.2 ▸ hm)))
      · refine ⟨{Sum.inr t},
          ⟨mem_union_right _ (mem_image_of_mem _ (mem_sdiff.2 ⟨ht, hm⟩)), by simp⟩, fun Q h => ?_⟩
        simp only [parts, mem_union, mem_image, mem_sdiff] at h
        rcases h.1 with (⟨e', he', rfl⟩ | ⟨s', _, rfl⟩) | ⟨t', _, rfl⟩
        · simp only [mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq, false_or] at h
          exact False.elim (hm (mem_image.2 ⟨e', he', h.2.symm⟩))
        · simp at h
        · simp only [mem_singleton, Sum.inr.injEq] at h; rw [h.2]
  have hne : ∅ ∉ parts := by
    intro hemp; simp only [parts, mem_union, mem_image] at hemp
    rcases hemp with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> simp at h
  refine ⟨Finpartition.ofExistsUnique parts hsub huniq hne, fun Q hQ => ?_⟩
  rw [Finpartition.ofExistsUnique_parts] at hQ; simp only [parts, mem_union, mem_image] at hQ
  rcases hQ with (⟨e, he, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
  · have he' := Finset.mem_product.1 (E.2.1 he)
    exact Or.inr ⟨Finset.card_pair (by simp), e.1, he'.1, e.2, he'.2, rfl⟩
  · exact Or.inl (by simp)
  · exact Or.inl (by simp)

/-- Explicit expression for the parts finset of `edgesToFinpartition E`. -/
theorem edgesToFinpartition_parts {S T : Finset ℕ} (E : BipartiteMatchingEdges S T) :
    (edgesToFinpartition E).1.parts =
      (E.1.image fun e => ({Sum.inl e.1, Sum.inr e.2} : Finset (ℕ ⊕ ℕ))) ∪
      ((S \ E.1.image Prod.fst).image fun s => ({Sum.inl s} : Finset (ℕ ⊕ ℕ))) ∪
      ((T \ E.1.image Prod.snd).image fun t => ({Sum.inr t} : Finset (ℕ ⊕ ℕ))) := rfl

/-- Equivalence between `BipartitePartialMatching S T` and edge sets
`BipartiteMatchingEdges S T`. -/
def bipartitePartialMatchingEquivEdges (S T : Finset ℕ) :
    BipartitePartialMatching S T ≃ BipartiteMatchingEdges S T where
  toFun P := ⟨matchingEdges P, matchingEdges_sub P,
    fun _ h₁ _ h₂ => matchingEdges_fst_inj P h₁ h₂,
    fun _ h₁ _ h₂ => matchingEdges_snd_inj P h₁ h₂⟩
  invFun E := edgesToFinpartition E
  left_inv P := by
    apply Subtype.ext; ext Q; rw [edgesToFinpartition_parts]
    simp only [mem_union, mem_image, mem_sdiff]; constructor
    · rintro ((⟨e, he, rfl⟩ | ⟨s, ⟨hs, hns⟩, rfl⟩) | ⟨t, ⟨ht, hnt⟩, rfl⟩)
      · exact ((mem_matchingEdges_iff P e).1 he).2.2
      · obtain ⟨Q₀, hQ₀, hsQ₀⟩ := P.1.exists_mem (Finset.inl_mem_disjSum.2 hs)
        rcases P.2 Q₀ hQ₀ with hcard1 | ⟨_, s', hs', t', ht', hQ₀eq⟩
        · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hcard1
          simp only [mem_singleton] at hsQ₀; rwa [hsQ₀]
        · rw [hQ₀eq] at hsQ₀
          simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at hsQ₀
          rw [← hsQ₀] at hs'; exact False.elim (hns ⟨(s, t'), (mem_matchingEdges_iff P _).2
            ⟨hs', ht', by rw [hsQ₀]; exact hQ₀eq ▸ hQ₀⟩, rfl⟩)
      · obtain ⟨Q₀, hQ₀, htQ₀⟩ := P.1.exists_mem (Finset.inr_mem_disjSum.2 ht)
        rcases P.2 Q₀ hQ₀ with hcard1 | ⟨_, s', hs', t', ht', hQ₀eq⟩
        · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hcard1
          simp only [mem_singleton] at htQ₀; rwa [htQ₀]
        · rw [hQ₀eq] at htQ₀
          simp only [mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq, false_or] at htQ₀
          rw [← htQ₀] at ht'; exact False.elim (hnt ⟨(s', t), (mem_matchingEdges_iff P _).2
            ⟨hs', ht', by rw [htQ₀]; exact hQ₀eq ▸ hQ₀⟩, rfl⟩)
    · intro hQ; rcases P.2 Q hQ with hcard1 | ⟨_, s, hs, t, ht, rfl⟩
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hcard1
        have hv : v ∈ S.disjSum T := P.1.le hQ (mem_singleton_self v)
        rcases v with s | t
        · left; right; refine ⟨s, ⟨Finset.inl_mem_disjSum.1 hv, fun ⟨e, he, hes⟩ => ?_⟩, rfl⟩
          have : e.1 = s := hes; subst this
          have hcard := congrArg Finset.card (P.1.eq_of_mem_parts (a := Sum.inl e.1) hQ
            ((mem_matchingEdges_iff P e).1 he).2.2 (mem_singleton_self _) (mem_insert_self _ _))
          simp at hcard
        · right; refine ⟨t, ⟨Finset.inr_mem_disjSum.1 hv, fun ⟨e, he, het⟩ => ?_⟩, rfl⟩
          have : e.2 = t := het; subst this
          have hcard := congrArg Finset.card (P.1.eq_of_mem_parts (a := Sum.inr e.2) hQ
            ((mem_matchingEdges_iff P e).1 he).2.2 (by simp) (by simp))
          simp at hcard
      · exact Or.inl (Or.inl ⟨(s, t), (mem_matchingEdges_iff P (s, t)).2 ⟨hs, ht, hQ⟩, rfl⟩)
  right_inv E := by
    apply Subtype.ext; ext ⟨s, t⟩; rw [mem_matchingEdges_iff]; dsimp only
    rw [edgesToFinpartition_parts]; simp only [mem_union, mem_image, mem_sdiff]; constructor
    · rintro ⟨_, _, (⟨e, he, heq⟩ | ⟨s', _, heq⟩) | ⟨t', _, heq⟩⟩
      · have hinl : (Sum.inl s : ℕ ⊕ ℕ) ∈ ({Sum.inl e.1, Sum.inr e.2} : Finset _) := heq ▸ by simp
        have hinr : (Sum.inr t : ℕ ⊕ ℕ) ∈ ({Sum.inl e.1, Sum.inr e.2} : Finset _) := heq ▸ by simp
        simp at hinl hinr; have hest : e = (s, t) := Prod.ext hinl.symm hinr.symm; rwa [← hest]
      · have h := congrArg Finset.card heq; simp at h
      · have h := congrArg Finset.card heq; simp at h
    · intro hst; have hmem := Finset.mem_product.1 (E.2.1 hst)
      exact ⟨hmem.1, hmem.2, Or.inl (Or.inl ⟨(s, t), hst, rfl⟩)⟩

/-- Forward evaluation of `bipartitePartialMatchingEquivEdges S T` extracts `matchingEdges P`. -/
@[simp]
theorem bipartitePartialMatchingEquivEdges_apply (S T : Finset ℕ)
    (P : BipartitePartialMatching S T) :
    (bipartitePartialMatchingEquivEdges S T P).1 = matchingEdges P :=
  rfl

/-- Inverse evaluation of `bipartitePartialMatchingEquivEdges S T` builds `edgesToFinpartition E`.
-/
@[simp]
theorem bipartitePartialMatchingEquivEdges_symm_apply (S T : Finset ℕ)
    (E : BipartiteMatchingEdges S T) :
    (bipartitePartialMatchingEquivEdges S T).symm E = edgesToFinpartition E :=
  rfl

/-- `Fintype` instance on `BipartiteMatchingEdges S T` transported from
`BipartitePartialMatching S T`. -/
instance instFintypeBipartiteMatchingEdges (S T : Finset ℕ) :
    Fintype (BipartiteMatchingEdges S T) :=
  Fintype.ofEquiv _ (bipartitePartialMatchingEquivEdges S T)

/-- Computable enumeration of all bipartite partial matching edge lists between `sl` and `tl`. -/
def enumMatchingsList : List ℕ → List ℕ → List (List (ℕ × ℕ))
  | [], _ => [[]]
  | s :: ss, ts =>
    enumMatchingsList ss ts ++
      ts.flatMap fun t => (enumMatchingsList ss (ts.erase t)).map ((s, t) :: ·)

private theorem enumMatchingsList_spec (sl tl : List ℕ) (hsl : sl.Nodup) (htl : tl.Nodup)
    (edges : List (ℕ × ℕ)) (hedges : edges ∈ enumMatchingsList sl tl) :
    (∀ e ∈ edges, e.1 ∈ sl ∧ e.2 ∈ tl) ∧
      (edges.map Prod.fst).Nodup ∧ (edges.map Prod.snd).Nodup ∧ edges.Nodup := by
  induction sl generalizing tl edges with
  | nil => simp only [enumMatchingsList, List.mem_singleton] at hedges; subst hedges; simp
  | cons s ss ih =>
    rw [enumMatchingsList, List.mem_append] at hedges; rcases hedges with hedges | hedges
    · obtain ⟨hmem, h1, h2, hnd⟩ := ih tl hsl.of_cons htl edges hedges
      exact ⟨fun e he => ⟨List.mem_cons_of_mem _ (hmem e he).1, (hmem e he).2⟩, h1, h2, hnd⟩
    · obtain ⟨t, ht, hedges'⟩ := List.mem_flatMap.1 hedges
      obtain ⟨es, hes, rfl⟩ := List.mem_map.1 hedges'
      obtain ⟨hmem, h1, h2, _⟩ := ih (tl.erase t) hsl.of_cons (htl.erase t) es hes
      have hf : (((s, t) :: es).map Prod.fst).Nodup := List.nodup_cons.2 ⟨fun hs => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hs; exact (List.nodup_cons.1 hsl).1 (hmem e he).1, h1⟩
      have hs : (((s, t) :: es).map Prod.snd).Nodup := List.nodup_cons.2 ⟨fun htm => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 htm
        exact ((htl.mem_erase_iff).1 (hmem e he).2).1 rfl, h2⟩
      refine ⟨fun e he => ?_, hf, hs, hf.of_map Prod.fst⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨List.mem_cons_self, ht⟩
      · exact ⟨List.mem_cons_of_mem _ (hmem e he).1, List.erase_subset (hmem e he).2⟩

private theorem enumMatchingsList_nodup_toFinset (sl tl : List ℕ) (hsl : sl.Nodup)
    (htl : tl.Nodup) : ((enumMatchingsList sl tl).map List.toFinset).Nodup := by
  induction sl generalizing tl with
  | nil => simp [enumMatchingsList]
  | cons s ss ih =>
    rw [enumMatchingsList, List.map_append, List.nodup_append]
    refine ⟨ih tl hsl.of_cons htl, ?_, ?_⟩
    · rw [List.map_flatMap, List.nodup_flatMap]; refine ⟨fun t _ => ?_, ?_⟩
      · rw [List.map_map, show ((enumMatchingsList ss (tl.erase t)).map
            (List.toFinset ∘ ((s, t) :: ·))) =
            ((enumMatchingsList ss (tl.erase t)).map List.toFinset).map (insert (s, t)) by
          rw [List.map_map]; congr 1; funext es; simp [List.toFinset_cons]]
        refine List.Nodup.map_on (fun A hA B hB hAB => ?_)
          (ih (tl.erase t) hsl.of_cons (htl.erase t))
        obtain ⟨es₁, hes₁, rfl⟩ := List.mem_map.1 hA; obtain ⟨es₂, hes₂, rfl⟩ := List.mem_map.1 hB
        have hnot₁ : (s, t) ∉ es₁.toFinset := fun hm => (List.nodup_cons.1 hsl).1
          ((enumMatchingsList_spec ss (tl.erase t) hsl.of_cons (htl.erase t) es₁ hes₁).1
            (s, t) (List.mem_toFinset.1 hm)).1
        have hnot₂ : (s, t) ∉ es₂.toFinset := fun hm => (List.nodup_cons.1 hsl).1
          ((enumMatchingsList_spec ss (tl.erase t) hsl.of_cons (htl.erase t) es₂ hes₂).1
            (s, t) (List.mem_toFinset.1 hm)).1
        rw [← Finset.erase_insert hnot₁, hAB, Finset.erase_insert hnot₂]
      · rw [List.pairwise_iff_getElem]; intro i j hi hj hij S hS₁ hS₂
        obtain ⟨l₁, hl₁, rfl⟩ := List.mem_map.1 hS₁; obtain ⟨es₁, _, rfl⟩ := List.mem_map.1 hl₁
        obtain ⟨l₂, hl₂, heq⟩ := List.mem_map.1 hS₂; obtain ⟨es₂, hes₂, rfl⟩ := List.mem_map.1 hl₂
        have hmem : (s, tl[i]) ∈ ((s, tl[j]) :: es₂).toFinset := heq ▸ by simp
        rw [List.mem_toFinset, List.mem_cons] at hmem; rcases hmem with hpair | hmem
        · exact (Fin.mk.inj_iff.not.2 (Nat.ne_of_lt hij) : (⟨i, hi⟩ : Fin tl.length) ≠ ⟨j, hj⟩)
            ((List.nodup_iff_injective_getElem.1 htl) (Prod.mk.inj hpair).2)
        · exact (List.nodup_cons.1 hsl).1 ((enumMatchingsList_spec ss (tl.erase tl[j])
            hsl.of_cons (htl.erase tl[j]) es₂ hes₂).1 (s, tl[i]) hmem).1
    · intro S hS₁ S' hS₂ heq; subst heq
      obtain ⟨es₁, hes₁, rfl⟩ := List.mem_map.1 hS₁; obtain ⟨l₂, hl₂, heq2⟩ := List.mem_map.1 hS₂
      obtain ⟨t, _, hl₂⟩ := List.mem_flatMap.1 hl₂; obtain ⟨es₂, _, rfl⟩ := List.mem_map.1 hl₂
      exact (List.nodup_cons.1 hsl).1 ((enumMatchingsList_spec ss tl hsl.of_cons htl es₁ hes₁).1
        (s, t) (List.mem_toFinset.1 (heq2 ▸ by simp))).1

private theorem nodup_map_inj {α β : Type*} (l : List α) (f : α → β)
    (hf : (l.map f).Nodup) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (heq : f a = f b) : a = b := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have hij : i = j := congrArg Fin.val ((List.nodup_iff_injective_getElem.1 hf)
    (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩) (by simpa using heq))
  subst hij; rfl

private theorem enumMatchingsList_complete (sl tl : List ℕ) (hsl : sl.Nodup) (htl : tl.Nodup)
    (E : BipartiteMatchingEdges sl.toFinset tl.toFinset) :
    ∃ edges ∈ enumMatchingsList sl tl, edges.toFinset = E.1 := by
  induction sl generalizing tl with
  | nil => exact ⟨[], by simp [enumMatchingsList], by
      simpa using (Finset.eq_empty_of_forall_notMem fun e he => by
        have h := Finset.mem_product.1 (E.2.1 he); simp at h).symm⟩
  | cons s ss ih =>
    by_cases hex : ∃ t, (s, t) ∈ E.1
    · obtain ⟨t, hst⟩ := hex
      have ht : t ∈ tl := List.mem_toFinset.1 (Finset.mem_product.1 (E.2.1 hst)).2
      have hE'sub : E.1.erase (s, t) ⊆ ss.toFinset ×ˢ (tl.erase t).toFinset := fun e he => by
        rcases Finset.mem_erase.1 he with ⟨hne, heE⟩; have hmem := Finset.mem_product.1 (E.2.1 heE)
        rw [Finset.mem_product]; refine ⟨?_, List.mem_toFinset.2 ((htl.mem_erase_iff).2
          ⟨fun h => hne (E.2.2.2 e heE (s, t) hst h), List.mem_toFinset.1 hmem.2⟩)⟩
        rcases List.mem_cons.1 (List.mem_toFinset.1 hmem.1) with h | h
        · exact False.elim (hne (E.2.2.1 e heE (s, t) hst h))
        · exact List.mem_toFinset.2 h
      obtain ⟨es, hes, hesEq⟩ := ih (tl.erase t) hsl.of_cons (htl.erase t) ⟨E.1.erase (s, t),
        hE'sub, fun e₁ h₁ e₂ h₂ => E.2.2.1 e₁ (erase_subset _ _ h₁) e₂ (erase_subset _ _ h₂),
        fun e₁ h₁ e₂ h₂ => E.2.2.2 e₁ (erase_subset _ _ h₁) e₂ (erase_subset _ _ h₂)⟩
      have hmem : (s, t) :: es ∈ enumMatchingsList (s :: ss) tl := by
        rw [enumMatchingsList, List.mem_append]
        exact Or.inr (List.mem_flatMap.2 ⟨t, ht, List.mem_map.2 ⟨es, hes, rfl⟩⟩)
      exact ⟨(s, t) :: es, hmem, by rw [List.toFinset_cons, hesEq, Finset.insert_erase hst]⟩
    · have hEsub : E.1 ⊆ ss.toFinset ×ˢ tl.toFinset := fun e heE => by
        have hmem := Finset.mem_product.1 (E.2.1 heE); rw [Finset.mem_product]; refine ⟨?_, hmem.2⟩
        rcases List.mem_cons.1 (List.mem_toFinset.1 hmem.1) with h | h
        · exact False.elim (hex ⟨e.2, h ▸ heE⟩)
        · exact List.mem_toFinset.2 h
      obtain ⟨es, hes, hesEq⟩ := ih tl hsl.of_cons htl ⟨E.1, hEsub, E.2.2.1, E.2.2.2⟩
      exact ⟨es, by rw [enumMatchingsList, List.mem_append]; exact Or.inl hes, hesEq⟩

private theorem sum_bipartiteMatchingEdges_eq_list
    (sl tl : List ℕ) (hsl : sl.Nodup) (htl : tl.Nodup) (w : ℕ × ℕ → ℕ) :
    (∑ E : BipartiteMatchingEdges sl.toFinset tl.toFinset, ∏ e ∈ E.1, w e) =
      ((enumMatchingsList sl tl).map fun edges => (edges.map w).prod).sum := by
  let toEdge : (edges : List (ℕ × ℕ)) → edges ∈ enumMatchingsList sl tl →
      BipartiteMatchingEdges sl.toFinset tl.toFinset := fun edges hedges =>
    let hs := enumMatchingsList_spec sl tl hsl htl edges hedges
    ⟨edges.toFinset, fun e he => Finset.mem_product.2
        ⟨List.mem_toFinset.2 (hs.1 e (List.mem_toFinset.1 he)).1,
         List.mem_toFinset.2 (hs.1 e (List.mem_toFinset.1 he)).2⟩,
      fun e₁ h₁ e₂ h₂ => nodup_map_inj edges Prod.fst hs.2.1
        (List.mem_toFinset.1 h₁) (List.mem_toFinset.1 h₂),
      fun e₁ h₁ e₂ h₂ => nodup_map_inj edges Prod.snd hs.2.2.1
        (List.mem_toFinset.1 h₁) (List.mem_toFinset.1 h₂)⟩
  let esList := (enumMatchingsList sl tl).pmap toEdge (fun _ h => h)
  have hnodup : esList.Nodup := List.Nodup.of_map Subtype.val (by
    have hm : esList.map Subtype.val = (enumMatchingsList sl tl).map List.toFinset := by
      dsimp [esList]; rw [List.map_pmap]; simp [toEdge]
    exact hm ▸ enumMatchingsList_nodup_toFinset sl tl hsl htl)
  have huniv : esList.toFinset = Finset.univ := by
    ext E; simp only [List.mem_toFinset, Finset.mem_univ, iff_true, esList, List.mem_pmap]
    obtain ⟨edges, hedges, heq⟩ := enumMatchingsList_complete sl tl hsl htl E
    exact ⟨edges, hedges, Subtype.ext heq⟩
  rw [← huniv, List.sum_toFinset _ hnodup, List.map_pmap]; congr 1
  have hp : ((enumMatchingsList sl tl).pmap (fun a ha => ∏ e ∈ (toEdge a ha).1, w e)
      (fun _ h => h)) =
      (enumMatchingsList sl tl).pmap (fun edges _ => (edges.map w).prod) (fun _ h => h) :=
    List.pmap_congr_left _ fun edges hedges _ _ =>
      List.prod_toFinset w (enumMatchingsList_spec sl tl hsl htl edges hedges).2.2.2
  rw [hp, List.pmap_eq_map]

/-- Fast computable evaluation of `campbellFormula k`. -/
def campbellFormulaFast (k : ℕ) : ℕ :=
  let ps := enumPartitionListsFuel (2 * k) k k
  (ps.map fun lam => (ps.map fun mu =>
    ((enumMatchingsList lam.dedup mu.dedup).map fun edges =>
      (edges.map fun e => min (lam.count e.1) (mu.count e.2)).prod).sum).sum).sum

/-- Equivalence between `campbellFormula k` and its computable evaluation
`campbellFormulaFast k`. -/
theorem campbellFormula_eq_fast (k : ℕ) : campbellFormula k = campbellFormulaFast k := by
  rw [campbellFormula, sum_partition_eq_list]
  dsimp [campbellFormulaFast]; congr 1; refine List.map_congr_left fun l₁ hl₁ => ?_
  dsimp [Function.comp_def]; rw [sum_partition_eq_list]; congr 1
  refine List.map_congr_left fun l₂ hl₂ => ?_; dsimp [Function.comp_def]
  have hp₁ : (toPartition k l₁).parts = (l₁ : Multiset ℕ) := toPartition_parts_of_mem hl₁
  have hp₂ : (toPartition k l₂).parts = (l₂ : Multiset ℕ) := toPartition_parts_of_mem hl₂
  have hd₁ : distinctParts (toPartition k l₁) = l₁.dedup.toFinset := by
    rw [distinctParts_def, hp₁]; ext; simp
  have hd₂ : distinctParts (toPartition k l₂) = l₂.dedup.toFinset := by
    rw [distinctParts_def, hp₂]; ext; simp
  rw [Fintype.sum_equiv
      (bipartitePartialMatchingEquivEdges (distinctParts (toPartition k l₁))
        (distinctParts (toPartition k l₂)))
      (fun P => ∏ e ∈ matchingEdges P,
        min ((toPartition k l₁).parts.count e.1) ((toPartition k l₂).parts.count e.2))
      (fun E => ∏ e ∈ E.1,
        min ((toPartition k l₁).parts.count e.1) ((toPartition k l₂).parts.count e.2))
      (fun _ => rfl)]
  simp only [hp₁, hp₂, Multiset.coe_count]; rw [hd₁, hd₂]
  exact sum_bipartiteMatchingEdges_eq_list l₁.dedup l₂.dedup
    (List.nodup_dedup l₁) (List.nodup_dedup l₂) (fun e => min (l₁.count e.1) (l₂.count e.2))

/-- Value of Campbell's matching formula at `k = 0`. -/
theorem campbellFormula_zero : campbellFormula 0 = 1 := by rw [campbellFormula_eq_fast]; decide

/-- Value of Campbell's matching formula at `k = 1`. -/
theorem campbellFormula_one : campbellFormula 1 = 2 := by rw [campbellFormula_eq_fast]; decide

/-- Value of Campbell's matching formula at `k = 2`. -/
theorem campbellFormula_two : campbellFormula 2 = 9 := by rw [campbellFormula_eq_fast]; decide

/-- Value of Campbell's matching formula at `k = 3`. -/
theorem campbellFormula_three : campbellFormula 3 = 29 := by rw [campbellFormula_eq_fast]; decide

/-- Value of Campbell's matching formula at `k = 4`. -/
theorem campbellFormula_four : campbellFormula 4 = 94 := by rw [campbellFormula_eq_fast]; decide

/-- First omitted `k = 3` set partition `{{1, 2, 1'}, {3, 2'}, {3'}}` of block types
`{(2, 1), (1, 1), (0, 1)}`. -/
def missingSetPartitionK3A : SetPartition 3 :=
  mkSetPartition { {Sum.inl 0, Sum.inl 1, Sum.inr 0}, {Sum.inl 2, Sum.inr 1}, {Sum.inr 2} }
    (by decide) (finPairwiseDisjointOfForall _ (by decide)) (by decide)

/-- Second omitted `k = 3` set partition `{{1, 1', 2'}, {2, 3'}, {3}}` of block types
`{(1, 2), (1, 1), (1, 0)}`. -/
def missingSetPartitionK3B : SetPartition 3 :=
  mkSetPartition { {Sum.inl 0, Sum.inr 0, Sum.inr 1}, {Sum.inl 1, Sum.inr 2}, {Sum.inl 2} }
    (by decide) (finPairwiseDisjointOfForall _ (by decide)) (by decide)

/-- The block-type multiset of `missingSetPartitionK3A` is `{(2, 1), (1, 1), (0, 1)}`. -/
theorem blockTypeMultiset_missingSetPartitionK3A :
    blockTypeMultiset missingSetPartitionK3A = {(2, 1), (1, 1), (0, 1)} := by
  rw [blockTypeMultiset_eq_map]; simp only [missingSetPartitionK3A, mkSetPartition_parts]; decide

/-- The block-type multiset of `missingSetPartitionK3B` is `{(1, 2), (1, 1), (1, 0)}`. -/
theorem blockTypeMultiset_missingSetPartitionK3B :
    blockTypeMultiset missingSetPartitionK3B = {(1, 2), (1, 1), (1, 0)} := by
  rw [blockTypeMultiset_eq_map]; simp only [missingSetPartitionK3B, mkSetPartition_parts]; decide

/-- The valid `BlockTypeMultiset 3` element `{(2, 1), (1, 1), (0, 1)}` omitted by
`campbellFormula 3`. -/
def missingBlockTypeK3A : BlockTypeMultiset 3 :=
  ⟨{(2, 1), (1, 1), (0, 1)}, by decide, by decide, by decide⟩

/-- The valid `BlockTypeMultiset 3` element `{(1, 2), (1, 1), (1, 0)}` omitted by
`campbellFormula 3`. -/
def missingBlockTypeK3B : BlockTypeMultiset 3 :=
  ⟨{(1, 2), (1, 1), (1, 0)}, by decide, by decide, by decide⟩

/-- Counterexample refuting Campbell's matching formula at `k = 3, n = 6` (`0 < 3`, `2 * 3 ≤ 6`):
`Module.finrank ℂ (centralizerAlg (Pi.basisFun ℂ (Fin 6)) 3) = 31` whereas
`campbellFormula 3 = 29`. -/
theorem campbell_formula_counterexample_k3 :
    let v := Pi.basisFun ℂ (Fin 6)
    0 < (3 : ℕ) ∧ 2 * 3 ≤ 6 ∧ Module.finrank ℂ (centralizerAlg v 3) = 31 ∧
      campbellFormula 3 = 29 ∧ Module.finrank ℂ (centralizerAlg v 3) ≠ campbellFormula 3 := by
  intro v; have hfin : Module.finrank ℂ (centralizerAlg v 3) = 31 :=
    (finrank_centralizerAlg_eq_card_diagramOrbit v (by decide)).trans card_diagramOrbit_three
  exact ⟨by decide, by decide, hfin, campbellFormula_three,
    by rw [hfin, campbellFormula_three]; decide⟩

/-- Sharp repaired dimension formula for `k ≤ 2` (`2 * k ≤ n`): Campbell's matching formula
holds for `k = 0, 1, 2`. -/
theorem finrank_centralizerAlg_eq_campbellFormula_of_le_two
    {V : Type*} [AddCommGroup V] [Module ℂ V] {n k : ℕ}
    (v : Module.Basis (Fin n) ℂ V) (hk : k ≤ 2) (hn : 2 * k ≤ n) :
    Module.finrank ℂ (centralizerAlg v k) = campbellFormula k := by
  rw [finrank_centralizerAlg_eq_card_diagramOrbit v hn]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · rw [card_diagramOrbit_zero, campbellFormula_zero]
  · rw [card_diagramOrbit_one, campbellFormula_one]
  · rw [card_diagramOrbit_two, campbellFormula_two]

end MatchingFormula

end Papers.arxiv_2406_02478
