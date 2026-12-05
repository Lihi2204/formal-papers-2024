module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Dallot, Maciej Pacut, Marcin
   Bienkowski, Darya Melnyk, Stefan Schmid, "Learning Minimum Linear Arrangement of Cliques and
   Lines", arXiv:2405.15963, https://arxiv.org/abs/2405.15963. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.Online.Basic
public import Papers.arxiv_2405_15963.LineGraphs

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith

/-!
# Online MinLA Problems, Rank Permutations, and Static Optimality

This module instantiates `Cslib.DataStructure.Online.Problem` for online learning of Minimum Linear
Arrangements of cliques (`cliqueProblem n`) and lines (`lineProblem n`), proves the graph-update
invariants of clique and line merges, formalizes Observation `obs:opt_lower_bound`
(`main.tex:625-629`), and proves static optimality of offline schedules on both problem families.

## Main definitions

* `Papers.arxiv_2405_15963.rankPerm`: the unique permutation of `Fin n` ordering vertices by an
  injective key function `f : Fin n → ℕ`.
* `Papers.arxiv_2405_15963.cliqueMergeStep`, `Papers.arxiv_2405_15963.lineMergeStep`:
  deterministic graph transitions upon receiving a merge request `(u, v)`.
* `Papers.arxiv_2405_15963.cliqueProblem`, `Papers.arxiv_2405_15963.lineProblem`:
  `Cslib.DataStructure.Online.Problem` instances for cliques and lines.

## Main results

* `opt_lower_bound_clique`, `opt_lower_bound_line` (`obs:opt_lower_bound`): any valid offline
  schedule has cost at least `kendallDist π₀ π_k`.
* `exists_static_opt_clique`, `exists_static_opt_line`: static optimality for cliques and lines.
-/

public section

namespace Papers.arxiv_2405_15963

open Cslib.DataStructure.Online
open Cslib.DataStructure.ListUpdate

/-! ### Rank permutations from injective `ℕ`-valued keys -/

/-- Given an injective key function `f : Fin n → ℕ`, `rankPerm f hf` is the unique permutation of
`Fin n` strictly preserving the order of `f`. -/
noncomputable def rankPerm {n : ℕ} (f : Fin n → ℕ) (hf : Function.Injective f) :
    Equiv.Perm (Fin n) := by
  classical
  let r : Fin n → Fin n := fun u ↦
    ⟨(Finset.univ.filter fun w : Fin n ↦ f w < f u).card, by
      have hsub : (Finset.univ.filter fun w : Fin n ↦ f w < f u) ⊆ Finset.univ.erase u := by
        intro w hw
        rw [Finset.mem_filter] at hw
        exact Finset.mem_erase.mpr ⟨fun heq ↦ lt_irrefl _ (heq ▸ hw.2), Finset.mem_univ w⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin] at hcard
      have hpos : 0 < n := Fin.pos u
      omega⟩
  have hmono : ∀ u v : Fin n, f u < f v → r u < r v := by
    intro u v huv
    change (Finset.univ.filter fun w : Fin n ↦ f w < f u).card <
      (Finset.univ.filter fun w : Fin n ↦ f w < f v).card
    refine Finset.card_lt_card ⟨fun w hw ↦ ?_, fun hsub ↦ ?_⟩
    · rw [Finset.mem_filter] at hw ⊢
      exact ⟨Finset.mem_univ w, lt_trans hw.2 huv⟩
    · have hu_in : u ∈ Finset.univ.filter fun w : Fin n ↦ f w < f v :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv⟩
      have hu_l := Finset.mem_filter.mp (hsub hu_in)
      exact lt_irrefl _ hu_l.2
  have hinj : Function.Injective r := by
    intro u v huv
    by_contra hne
    have hfne : f u ≠ f v := fun h ↦ hne (hf h)
    rcases lt_or_gt_of_ne hfne with hlt | hgt
    · exact absurd huv (ne_of_lt (hmono u v hlt))
    · exact absurd huv.symm (ne_of_lt (hmono v u hgt))
  exact Equiv.ofBijective r (Finite.injective_iff_bijective.mp hinj)

/-- `rankPerm f hf` strictly preserves the order of the key function `f`. -/
theorem rankPerm_lt_iff {n : ℕ} {f : Fin n → ℕ} (hf : Function.Injective f) (u v : Fin n) :
    rankPerm f hf u < rankPerm f hf v ↔ f u < f v := by
  classical
  have hmono : ∀ a b : Fin n, f a < f b → rankPerm f hf a < rankPerm f hf b := by
    intro a b hab
    change (Finset.univ.filter fun w : Fin n ↦ f w < f a).card <
      (Finset.univ.filter fun w : Fin n ↦ f w < f b).card
    refine Finset.card_lt_card ⟨fun w hw ↦ ?_, fun hsub ↦ ?_⟩
    · rw [Finset.mem_filter] at hw ⊢
      exact ⟨Finset.mem_univ w, lt_trans hw.2 hab⟩
    · have ha_in : a ∈ Finset.univ.filter fun w : Fin n ↦ f w < f b :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩
      exact lt_irrefl _ (Finset.mem_filter.mp (hsub ha_in)).2
  constructor
  · intro hlt
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
    · have huv : u = v := hf heq.symm
      subst huv; exact lt_irrefl _ hlt
    · exact absurd (lt_trans hlt (hmono v u hgt)) (lt_irrefl _)
  · exact hmono u v

/-! ### Clique-graph merge transitions -/

/-- Clique-graph update step: if `r.1` and `r.2` lie in distinct connected components of `G`,
merge their components into a single clique; otherwise leave `G` unchanged. -/
noncomputable def cliqueMergeStep {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n × Fin n) :
    SimpleGraph (Fin n) := by
  classical
  exact if ¬ G.Reachable r.1 r.2 then
    SimpleGraph.fromRel fun u v ↦
      G.Adj u v ∨
        (G.Reachable r.1 u ∧ G.Reachable r.2 v) ∨
        (G.Reachable r.2 u ∧ G.Reachable r.1 v)
  else
    G

/-- When `r.1` and `r.2` are already reachable in `G`, `cliqueMergeStep G r = G`. -/
theorem cliqueMergeStep_of_reachable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n × Fin n}
    (h : G.Reachable r.1 r.2) : cliqueMergeStep G r = G := by
  unfold cliqueMergeStep
  split_ifs
  rfl

/-- Adjacency characterization of `cliqueMergeStep G r` on a genuine merge. -/
theorem adj_cliqueMergeStep_iff {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n × Fin n}
    (h : ¬ G.Reachable r.1 r.2) {u v : Fin n} :
    (cliqueMergeStep G r).Adj u v ↔
      G.Adj u v ∨
        (u ≠ v ∧ G.Reachable r.1 u ∧ G.Reachable r.2 v) ∨
        (u ≠ v ∧ G.Reachable r.2 u ∧ G.Reachable r.1 v) := by
  have heq : cliqueMergeStep G r = SimpleGraph.fromRel fun a b ↦
      G.Adj a b ∨ (G.Reachable r.1 a ∧ G.Reachable r.2 b) ∨
        (G.Reachable r.2 a ∧ G.Reachable r.1 b) := by
    unfold cliqueMergeStep
    split_ifs
    rfl
  rw [heq, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, (h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩) | (h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨hne, h1, h2⟩)
    · exact Or.inr (Or.inr ⟨hne, h1, h2⟩)
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inr ⟨hne, h2, h1⟩)
    · exact Or.inr (Or.inl ⟨hne, h2, h1⟩)
  · rintro (h1 | ⟨hne, h1, h2⟩ | ⟨hne, h1, h2⟩)
    · exact ⟨h1.ne, Or.inl (Or.inl h1)⟩
    · exact ⟨hne, Or.inl (Or.inr (Or.inl ⟨h1, h2⟩))⟩
    · exact ⟨hne, Or.inl (Or.inr (Or.inr ⟨h1, h2⟩))⟩

/-- `cliqueMergeStep G r` is a supergraph of `G`. -/
theorem le_cliqueMergeStep {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n × Fin n) :
    G ≤ cliqueMergeStep G r := by
  intro u v huv
  by_cases h : G.Reachable r.1 r.2
  · rw [cliqueMergeStep_of_reachable h]; exact huv
  · exact (adj_cliqueMergeStep_iff h).mpr (Or.inl huv)

/-- Reachability characterization after `cliqueMergeStep`. -/
theorem reachable_cliqueMergeStep_iff {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n × Fin n}
    (h : ¬ G.Reachable r.1 r.2) {u v : Fin n} :
    (cliqueMergeStep G r).Reachable u v ↔
      G.Reachable u v ∨
        (G.Reachable r.1 u ∧ G.Reachable r.2 v) ∨
        (G.Reachable r.2 u ∧ G.Reachable r.1 v) := by
  have hmerge : ∀ a b, (cliqueMergeStep G r).Adj a b →
      G.Reachable a b ∨
        (G.Reachable r.1 a ∧ G.Reachable r.2 b) ∨
        (G.Reachable r.2 a ∧ G.Reachable r.1 b) := by
    intro a b hab
    rcases (adj_cliqueMergeStep_iff h).mp hab with h1 | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
    · exact Or.inl h1.reachable
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons a b c hab _ ih =>
      rcases hmerge a b hab with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases ih with hbc | ⟨hb1, hc2⟩ | ⟨hb2, hc1⟩
        · exact Or.inl (h1.trans hbc)
        · exact Or.inr (Or.inl ⟨hb1.trans h1.symm, hc2⟩)
        · exact Or.inr (Or.inr ⟨hb2.trans h1.symm, hc1⟩)
      · rcases ih with hbc | ⟨hb1, hc2⟩ | ⟨hb2, hc1⟩
        · exact Or.inr (Or.inl ⟨h1, h2.trans hbc⟩)
        · exact absurd (hb1.trans h2.symm) h
        · exact Or.inl (h1.symm.trans hc1)
      · rcases ih with hbc | ⟨hb1, hc2⟩ | ⟨hb2, hc1⟩
        · exact Or.inr (Or.inr ⟨h1, h2.trans hbc⟩)
        · exact Or.inl (h1.symm.trans hc2)
        · exact absurd (h2.trans hb2.symm) h
  · rintro (huv | ⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact huv.mono (le_cliqueMergeStep G r)
    · have hadj : (cliqueMergeStep G r).Adj u v :=
        (adj_cliqueMergeStep_iff h).mpr
          (Or.inr (Or.inl ⟨fun heq ↦ h (hu.trans (heq ▸ hv.symm)), hu, hv⟩))
      exact hadj.reachable
    · have hadj : (cliqueMergeStep G r).Adj u v :=
        (adj_cliqueMergeStep_iff h).mpr
          (Or.inr (Or.inr ⟨fun heq ↦ h (hv.trans (heq ▸ hu.symm)), hu, hv⟩))
      exact hadj.reachable

/-- `cliqueMergeStep` preserves `IsCliqueGraph`. -/
theorem isCliqueGraph_cliqueMergeStep {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsCliqueGraph G)
    (r : Fin n × Fin n) : IsCliqueGraph (cliqueMergeStep G r) := by
  by_cases h : G.Reachable r.1 r.2
  · rw [cliqueMergeStep_of_reachable h]; exact hG
  · rw [isCliqueGraph_iff]
    intro u v huv hne
    rw [reachable_cliqueMergeStep_iff h] at huv
    rw [adj_cliqueMergeStep_iff h]
    rcases huv with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (isCliqueGraph_iff.mp hG u v h1 hne)
    · exact Or.inr (Or.inl ⟨hne, h1, h2⟩)
    · exact Or.inr (Or.inr ⟨hne, h1, h2⟩)

/-- Component of a vertex lying in one of the two merged components after `cliqueMergeStep`. -/
theorem compFinset_cliqueMergeStep_of_mem {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n × Fin n}
    (h : ¬ G.Reachable r.1 r.2) {v : Fin n} (hv : G.Reachable r.1 v ∨ G.Reachable r.2 v) :
    compFinset (cliqueMergeStep G r) v = compFinset G r.1 ∪ compFinset G r.2 := by
  ext u
  simp only [mem_compFinset, reachable_cliqueMergeStep_iff h, Finset.mem_union]
  rcases hv with hv1 | hv2
  · constructor
    · rintro (hvu | ⟨_, hu2⟩ | ⟨hv2, _⟩)
      · exact Or.inl (hv1.trans hvu)
      · exact Or.inr hu2
      · exact absurd (hv1.trans hv2.symm) h
    · rintro (hu1 | hu2)
      · exact Or.inl (hv1.symm.trans hu1)
      · exact Or.inr (Or.inl ⟨hv1, hu2⟩)
  · constructor
    · rintro (hvu | ⟨hv1, _⟩ | ⟨_, hu1⟩)
      · exact Or.inr (hv2.trans hvu)
      · exact absurd (hv1.trans hv2.symm) h
      · exact Or.inl hu1
    · rintro (hu1 | hu2)
      · exact Or.inr (Or.inr ⟨hv2, hu1⟩)
      · exact Or.inl (hv2.symm.trans hu2)

/-- Component of a vertex outside both merged components is unchanged by `cliqueMergeStep`. -/
theorem compFinset_cliqueMergeStep_of_notMem {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n × Fin n}
    (h : ¬ G.Reachable r.1 r.2) {v : Fin n}
    (hv1 : ¬ G.Reachable r.1 v) (hv2 : ¬ G.Reachable r.2 v) :
    compFinset (cliqueMergeStep G r) v = compFinset G v := by
  ext u
  simp only [mem_compFinset, reachable_cliqueMergeStep_iff h]
  constructor
  · rintro (hvu | ⟨h1, _⟩ | ⟨h2, _⟩)
    · exact hvu
    · exact absurd h1 hv1
    · exact absurd h2 hv2
  · exact Or.inl

/-- Exact update of `components` under a genuine clique merge: `X` and `Z` are replaced by
`X ∪ Z`, reducing the component count by `1`. -/
theorem components_cliqueMergeStep {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n × Fin n}
    (h : ¬ G.Reachable r.1 r.2) :
    components (cliqueMergeStep G r) =
      insert (compFinset G r.1 ∪ compFinset G r.2)
        (((components G).erase (compFinset G r.1)).erase (compFinset G r.2)) ∧
    (components (cliqueMergeStep G r)).card + 1 = (components G).card := by
  classical
  set X := compFinset G r.1
  set Z := compFinset G r.2
  have hXZ : X ≠ Z := fun heq ↦ h (compFinset_eq_iff.mp heq)
  have hX_mem : X ∈ components G := compFinset_mem_components G r.1
  have hZ_mem : Z ∈ components G := compFinset_mem_components G r.2
  have heq_set :
      components (cliqueMergeStep G r) = insert (X ∪ Z) (((components G).erase X).erase Z) := by
    ext C
    simp only [mem_components_iff, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨v, rfl⟩
      by_cases hv : G.Reachable r.1 v ∨ G.Reachable r.2 v
      · exact Or.inl (compFinset_cliqueMergeStep_of_mem h hv)
      · push Not at hv
        rw [compFinset_cliqueMergeStep_of_notMem h hv.1 hv.2]
        right
        refine ⟨fun heq ↦ hv.2 (compFinset_eq_iff.mp heq.symm),
          fun heq ↦ hv.1 (compFinset_eq_iff.mp heq.symm), v, rfl⟩
    · rintro (rfl | ⟨hCZ, hCX, v, rfl⟩)
      · exact ⟨r.1, compFinset_cliqueMergeStep_of_mem h (Or.inl (SimpleGraph.Reachable.refl r.1))⟩
      · refine ⟨v, compFinset_cliqueMergeStep_of_notMem h ?_ ?_⟩
        · intro h1; exact hCX (compFinset_eq_iff.mpr h1.symm)
        · intro h2; exact hCZ (compFinset_eq_iff.mpr h2.symm)
  have hnotmem : X ∪ Z ∉ ((components G).erase X).erase Z := by
    simp only [Finset.mem_erase, not_and]
    intro _ _ hmem
    obtain ⟨v, hv⟩ := mem_components_iff.mp hmem
    have h1 : r.1 ∈ compFinset G v := hv ▸ Finset.mem_union_left Z (self_mem_compFinset G r.1)
    have h2 : r.2 ∈ compFinset G v := hv ▸ Finset.mem_union_right X (self_mem_compFinset G r.2)
    exact h ((mem_compFinset.mp h1).symm.trans (mem_compFinset.mp h2))
  refine ⟨heq_set, ?_⟩
  rw [heq_set, Finset.card_insert_of_notMem hnotmem,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hXZ.symm, hZ_mem⟩),
    Finset.card_erase_of_mem hX_mem]
  have h2 : 2 ≤ (components G).card := by
    have hsub : ({X, Z} : Finset (Finset (Fin n))) ⊆ components G := by
      intro C hC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    rwa [Finset.card_pair hXZ] at hc
  omega

/-! ### Line-graph merge transitions -/

/-- A request `r = (x, z)` is a valid line merge on `G` if `x` and `z` lie in distinct connected
components and both are endpoints (`vertexDegree ≤ 1`). -/
def IsValidLineMerge {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n × Fin n) : Prop :=
  ¬ G.Reachable r.1 r.2 ∧ vertexDegree G r.1 ≤ 1 ∧ vertexDegree G r.2 ≤ 1

/-- Unfolding lemma for `IsValidLineMerge`. -/
theorem isValidLineMerge_iff {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n × Fin n} :
    IsValidLineMerge G r ↔
      ¬ G.Reachable r.1 r.2 ∧ vertexDegree G r.1 ≤ 1 ∧ vertexDegree G r.2 ≤ 1 := Iff.rfl

/-- Line-graph update step: if `IsValidLineMerge G r`, add the undirected edge `{r.1, r.2}`;
otherwise leave `G` unchanged. -/
noncomputable def lineMergeStep {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n × Fin n) :
    SimpleGraph (Fin n) := by
  classical
  exact if IsValidLineMerge G r then
    G ⊔ SimpleGraph.fromEdgeSet {s(r.1, r.2)}
  else
    G

/-- When `r` is not a valid line merge on `G`, `lineMergeStep G r = G`. -/
theorem lineMergeStep_of_not_valid {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n × Fin n}
    (h : ¬ IsValidLineMerge G r) : lineMergeStep G r = G := by
  unfold lineMergeStep
  split_ifs
  rfl

/-- `lineMergeStep G r` is a supergraph of `G`. -/
theorem le_lineMergeStep {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n × Fin n) :
    G ≤ lineMergeStep G r := by
  unfold lineMergeStep
  split_ifs
  · exact le_sup_left
  · exact le_rfl

/-- Adjacency characterization after a valid line merge. -/
theorem adj_lineMergeStep_iff {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n × Fin n}
    (h : IsValidLineMerge G r) {u v : Fin n} :
    (lineMergeStep G r).Adj u v ↔
      G.Adj u v ∨ (u = r.1 ∧ v = r.2) ∨ (u = r.2 ∧ v = r.1) := by
  have heq : lineMergeStep G r = G ⊔ SimpleGraph.fromEdgeSet {s(r.1, r.2)} := by
    unfold lineMergeStep
    split_ifs
    rfl
  have hne : r.1 ≠ r.2 := fun h' ↦ h.1 (h' ▸ SimpleGraph.Reachable.refl r.1)
  rw [heq, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro (h1 | ⟨h2, _⟩)
    · exact Or.inl h1
    · exact Or.inr h2
  · rintro (h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
    · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hne.symm⟩

/-- Reachability characterization after a valid line merge. -/
theorem reachable_lineMergeStep_iff {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n × Fin n}
    (h : IsValidLineMerge G r) {u v : Fin n} :
    (lineMergeStep G r).Reachable u v ↔
      G.Reachable u v ∨
        (G.Reachable r.1 u ∧ G.Reachable r.2 v) ∨
        (G.Reachable r.2 u ∧ G.Reachable r.1 v) := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons a b c hab _ ih =>
      rcases (adj_lineMergeStep_iff h).mp hab with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with hbc | ⟨hb1, hc2⟩ | ⟨hb2, hc1⟩
        · exact Or.inl (h1.reachable.trans hbc)
        · exact Or.inr (Or.inl ⟨hb1.trans h1.symm.reachable, hc2⟩)
        · exact Or.inr (Or.inr ⟨hb2.trans h1.symm.reachable, hc1⟩)
      · rcases ih with hbc | ⟨hb1, hc2⟩ | ⟨hb2, hc1⟩
        · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, hbc⟩)
        · exact absurd hb1 h.1
        · exact Or.inl hc1
      · rcases ih with hbc | ⟨hb1, hc2⟩ | ⟨hb2, hc1⟩
        · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, hbc⟩)
        · exact Or.inl hc2
        · exact absurd hb2.symm h.1
  · rintro (huv | ⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact huv.mono (le_lineMergeStep G r)
    · have hadj : (lineMergeStep G r).Adj r.1 r.2 :=
        (adj_lineMergeStep_iff h).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      exact (hu.symm.mono (le_lineMergeStep G r)).trans
        (hadj.reachable.trans (hv.mono (le_lineMergeStep G r)))
    · have hadj : (lineMergeStep G r).Adj r.2 r.1 :=
        (adj_lineMergeStep_iff h).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      exact (hu.symm.mono (le_lineMergeStep G r)).trans
        (hadj.reachable.trans (hv.mono (le_lineMergeStep G r)))

/-- `lineMergeStep` preserves `IsLineGraph`. -/
theorem isLineGraph_lineMergeStep {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsLineGraph G)
    (r : Fin n × Fin n) : IsLineGraph (lineMergeStep G r) := by
  classical
  by_cases h : IsValidLineMerge G r
  · have hne : r.1 ≠ r.2 := fun heq ↦ h.1 (heq ▸ SimpleGraph.Reachable.refl r.1)
    rw [isLineGraph_iff]
    refine ⟨?_, ?_⟩
    · intro v p hp
      by_cases hmem : s(r.1, r.2) ∈ p.edges
      · have htrail : p.IsTrail := hp.isTrail
        have hlift : ∀ {a b : Fin n} (q : (lineMergeStep G r).Walk a b),
            s(r.1, r.2) ∉ q.edges → G.Reachable a b := by
          intro a b q hq
          induction q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x y z hxy q' ih =>
            rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hq
            have hxyG : G.Adj x y := by
              rw [adj_lineMergeStep_iff h] at hxy
              rcases hxy with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact h1
              · exact absurd rfl hq.1
              · exact absurd Sym2.eq_swap hq.1
            exact hxyG.reachable.trans (ih hq.2)
        have hsplit : ∀ {a b : Fin n} (q : (lineMergeStep G r).Walk a b),
            q.edges.Nodup → s(r.1, r.2) ∈ q.edges →
            ∃ u w : Fin n, s(u, w) = s(r.1, r.2) ∧ G.Reachable a u ∧ G.Reachable w b := by
          intro a b q hnd hqmem
          induction q with
          | nil => cases hqmem
          | @cons x y z hxy q' ih =>
            rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
            rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hqmem
            rcases hqmem with heq | htail
            · refine ⟨x, y, heq.symm, SimpleGraph.Reachable.refl x, ?_⟩
              exact hlift q' (heq ▸ hnd.1)
            · have hxyG : G.Adj x y := by
                rw [adj_lineMergeStep_iff h] at hxy
                rcases hxy with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact h1
                · exact absurd htail hnd.1
                · exact absurd (Sym2.eq_swap ▸ htail) hnd.1
              obtain ⟨u, w, huw, h1, h2⟩ := ih hnd.2 htail
              exact ⟨u, w, huw, hxyG.reachable.trans h1, h2⟩
        obtain ⟨u, w, huw, hvu, hwv⟩ := hsplit p htrail.edges_nodup hmem
        have hwu : G.Reachable w u := hwv.trans hvu
        rcases Sym2.eq_iff.mp huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h.1 hwu.symm
        · exact h.1 hwu
      · have hle_p : ∀ e ∈ p.edges, e ∈ G.edgeSet := by
          intro e he
          induction e using Sym2.ind with
          | _ x y =>
            have hxyG' : (lineMergeStep G r).Adj x y := p.adj_of_mem_edges he
            rw [adj_lineMergeStep_iff h] at hxyG'
            rcases hxyG' with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h1
            · exact absurd he hmem
            · exact absurd (Sym2.eq_swap ▸ he) hmem
        let pG : G.Walk v v := p.transfer G hle_p
        have hpG_cyc : pG.IsCycle := by
          rw [SimpleGraph.Walk.isCycle_def] at hp ⊢
          refine ⟨?_, ?_, ?_⟩
          · rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_transfer]
            exact hp.1.edges_nodup
          · intro hnil
            exact hp.2.1 (by
              have hl : pG.length = p.length := SimpleGraph.Walk.length_transfer p hle_p
              rw [hnil] at hl
              cases p with
              | nil => rfl
              | cons _ _ => simp [SimpleGraph.Walk.length_cons] at hl)
          · rw [SimpleGraph.Walk.support_transfer]
            exact hp.2.2
        exact (isLineGraph_iff.mp hG).1 pG hpG_cyc
    · intro v
      rw [vertexDegree_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      by_cases hv1 : v = r.1
      · subst hv1
        have hsub : (lineMergeStep G r).neighborFinset r.1 ⊆ insert r.2 (G.neighborFinset r.1) := by
          intro w hw
          rw [SimpleGraph.mem_neighborFinset, adj_lineMergeStep_iff h] at hw
          rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset]
          rcases hw with h1 | ⟨_, rfl⟩ | ⟨heq, _⟩
          · exact Or.inr h1
          · exact Or.inl rfl
          · exact absurd heq hne
        have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        simp only [SimpleGraph.card_neighborFinset_eq_degree, ← vertexDegree_eq_degree] at hle
        have := h.2.1
        rw [SimpleGraph.card_neighborFinset_eq_degree, ← vertexDegree_eq_degree]
        omega
      · by_cases hv2 : v = r.2
        · subst hv2
          have hsub :
              (lineMergeStep G r).neighborFinset r.2 ⊆ insert r.1 (G.neighborFinset r.2) := by
            intro w hw
            rw [SimpleGraph.mem_neighborFinset, adj_lineMergeStep_iff h] at hw
            rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset]
            rcases hw with h1 | ⟨heq, _⟩ | ⟨_, rfl⟩
            · exact Or.inr h1
            · exact absurd heq hne.symm
            · exact Or.inl rfl
          have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
          simp only [SimpleGraph.card_neighborFinset_eq_degree, ← vertexDegree_eq_degree] at hle
          have := h.2.2
          rw [SimpleGraph.card_neighborFinset_eq_degree, ← vertexDegree_eq_degree]
          omega
        · have heq : (lineMergeStep G r).neighborFinset v = G.neighborFinset v := by
            ext w
            simp only [SimpleGraph.mem_neighborFinset, adj_lineMergeStep_iff h, hv1, hv2,
              false_and, or_false]
          rw [heq, SimpleGraph.card_neighborFinset_eq_degree, ← vertexDegree_eq_degree]
          exact (isLineGraph_iff.mp hG).2 v
  · rw [lineMergeStep_of_not_valid h]; exact hG

/-- Component of a vertex lying in one of the two merged components after `lineMergeStep`. -/
theorem compFinset_lineMergeStep_of_mem {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n × Fin n}
    (h : IsValidLineMerge G r) {v : Fin n} (hv : G.Reachable r.1 v ∨ G.Reachable r.2 v) :
    compFinset (lineMergeStep G r) v = compFinset G r.1 ∪ compFinset G r.2 := by
  ext u
  simp only [mem_compFinset, reachable_lineMergeStep_iff h, Finset.mem_union]
  rcases hv with hv1 | hv2
  · constructor
    · rintro (hvu | ⟨_, hu2⟩ | ⟨hv2, _⟩)
      · exact Or.inl (hv1.trans hvu)
      · exact Or.inr hu2
      · exact absurd (hv1.trans hv2.symm) h.1
    · rintro (hu1 | hu2)
      · exact Or.inl (hv1.symm.trans hu1)
      · exact Or.inr (Or.inl ⟨hv1, hu2⟩)
  · constructor
    · rintro (hvu | ⟨hv1, _⟩ | ⟨_, hu1⟩)
      · exact Or.inr (hv2.trans hvu)
      · exact absurd (hv1.trans hv2.symm) h.1
      · exact Or.inl hu1
    · rintro (hu1 | hu2)
      · exact Or.inr (Or.inr ⟨hv2, hu1⟩)
      · exact Or.inl (hv2.symm.trans hu2)

/-- Component of a vertex outside both merged components is unchanged by `lineMergeStep`. -/
theorem compFinset_lineMergeStep_of_notMem {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n × Fin n}
    (h : IsValidLineMerge G r) {v : Fin n}
    (hv1 : ¬ G.Reachable r.1 v) (hv2 : ¬ G.Reachable r.2 v) :
    compFinset (lineMergeStep G r) v = compFinset G v := by
  ext u
  simp only [mem_compFinset, reachable_lineMergeStep_iff h]
  constructor
  · rintro (hvu | ⟨h1, _⟩ | ⟨h2, _⟩)
    · exact hvu
    · exact absurd h1 hv1
    · exact absurd h2 hv2
  · exact Or.inl

/-- Exact update of `components` under a genuine line merge. -/
theorem components_lineMergeStep {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n × Fin n}
    (h : IsValidLineMerge G r) :
    components (lineMergeStep G r) =
      insert (compFinset G r.1 ∪ compFinset G r.2)
        (((components G).erase (compFinset G r.1)).erase (compFinset G r.2)) ∧
    (components (lineMergeStep G r)).card + 1 = (components G).card := by
  classical
  set X := compFinset G r.1
  set Z := compFinset G r.2
  have hXZ : X ≠ Z := fun heq ↦ h.1 (compFinset_eq_iff.mp heq)
  have hX_mem : X ∈ components G := compFinset_mem_components G r.1
  have hZ_mem : Z ∈ components G := compFinset_mem_components G r.2
  have heq_set :
      components (lineMergeStep G r) = insert (X ∪ Z) (((components G).erase X).erase Z) := by
    ext C
    simp only [mem_components_iff, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨v, rfl⟩
      by_cases hv : G.Reachable r.1 v ∨ G.Reachable r.2 v
      · exact Or.inl (compFinset_lineMergeStep_of_mem h hv)
      · push Not at hv
        rw [compFinset_lineMergeStep_of_notMem h hv.1 hv.2]
        right
        refine ⟨fun heq ↦ hv.2 (compFinset_eq_iff.mp heq.symm),
          fun heq ↦ hv.1 (compFinset_eq_iff.mp heq.symm), v, rfl⟩
    · rintro (rfl | ⟨hCZ, hCX, v, rfl⟩)
      · exact ⟨r.1, compFinset_lineMergeStep_of_mem h (Or.inl (SimpleGraph.Reachable.refl r.1))⟩
      · refine ⟨v, compFinset_lineMergeStep_of_notMem h ?_ ?_⟩
        · intro h1; exact hCX (compFinset_eq_iff.mpr h1.symm)
        · intro h2; exact hCZ (compFinset_eq_iff.mpr h2.symm)
  have hnotmem : X ∪ Z ∉ ((components G).erase X).erase Z := by
    simp only [Finset.mem_erase, not_and]
    intro _ _ hmem
    obtain ⟨v, hv⟩ := mem_components_iff.mp hmem
    have h1 : r.1 ∈ compFinset G v := hv ▸ Finset.mem_union_left Z (self_mem_compFinset G r.1)
    have h2 : r.2 ∈ compFinset G v := hv ▸ Finset.mem_union_right X (self_mem_compFinset G r.2)
    exact h.1 ((mem_compFinset.mp h1).symm.trans (mem_compFinset.mp h2))
  refine ⟨heq_set, ?_⟩
  rw [heq_set, Finset.card_insert_of_notMem hnotmem,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hXZ.symm, hZ_mem⟩),
    Finset.card_erase_of_mem hX_mem]
  have h2 : 2 ≤ (components G).card := by
    have hsub : ({X, Z} : Finset (Finset (Fin n))) ⊆ components G := by
      intro C hC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    rwa [Finset.card_pair hXZ] at hc
  omega

/-! ### `Cslib.DataStructure.Online.Problem` instantiations -/

/-- The online learning MinLA `Problem` for collections of cliques on `Fin n`. -/
noncomputable abbrev cliqueProblem (n : ℕ) : Problem where
  State := SimpleGraph (Fin n) × Equiv.Perm (Fin n)
  Req := Fin n × Fin n
  ValidInit s := s.1 = ⊥
  ValidStep s r s' :=
    IsCliqueGraph s.1 ∧ s'.1 = cliqueMergeStep s.1 r ∧
      (¬ s.1.Reachable r.1 r.2 → IsMinLA s'.1 s'.2) ∧
      (s.1.Reachable r.1 r.2 → s'.2 = s.2)
  stepCost s _ s' := kendallDist s.2 s'.2

/-- The online learning MinLA `Problem` for collections of lines on `Fin n`. -/
noncomputable abbrev lineProblem (n : ℕ) : Problem where
  State := SimpleGraph (Fin n) × Equiv.Perm (Fin n)
  Req := Fin n × Fin n
  ValidInit s := s.1 = ⊥
  ValidStep s r s' :=
    IsLineGraph s.1 ∧ s'.1 = lineMergeStep s.1 r ∧
      (IsValidLineMerge s.1 r → IsMinLA s'.1 s'.2) ∧
      (¬ IsValidLineMerge s.1 r → s'.2 = s.2)
  stepCost s _ s' := kendallDist s.2 s'.2

/-- Deterministic graph obtained from `G` after applying `cliqueMergeStep` along `reqs`. -/
noncomputable def cliqueGraphAfter {n : ℕ} (G : SimpleGraph (Fin n)) :
    List (Fin n × Fin n) → SimpleGraph (Fin n)
  | [] => G
  | r :: rs => cliqueGraphAfter (cliqueMergeStep G r) rs

@[simp]
theorem cliqueGraphAfter_nil {n : ℕ} (G : SimpleGraph (Fin n)) :
    cliqueGraphAfter G [] = G := by rfl

@[simp]
theorem cliqueGraphAfter_cons {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n × Fin n)
    (rs : List (Fin n × Fin n)) :
    cliqueGraphAfter G (r :: rs) = cliqueGraphAfter (cliqueMergeStep G r) rs := by rfl

theorem cliqueGraphAfter_append {n : ℕ} (G : SimpleGraph (Fin n))
    (rs₁ rs₂ : List (Fin n × Fin n)) :
    cliqueGraphAfter G (rs₁ ++ rs₂) = cliqueGraphAfter (cliqueGraphAfter G rs₁) rs₂ := by
  induction rs₁ generalizing G with
  | nil => rfl
  | cons r rs ih => exact ih (cliqueMergeStep G r)

/-- Deterministic graph obtained from `G` after applying `lineMergeStep` along `reqs`. -/
noncomputable def lineGraphAfter {n : ℕ} (G : SimpleGraph (Fin n)) :
    List (Fin n × Fin n) → SimpleGraph (Fin n)
  | [] => G
  | r :: rs => lineGraphAfter (lineMergeStep G r) rs

@[simp]
theorem lineGraphAfter_nil {n : ℕ} (G : SimpleGraph (Fin n)) :
    lineGraphAfter G [] = G := by rfl

@[simp]
theorem lineGraphAfter_cons {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n × Fin n)
    (rs : List (Fin n × Fin n)) :
    lineGraphAfter G (r :: rs) = lineGraphAfter (lineMergeStep G r) rs := by rfl

theorem lineGraphAfter_append {n : ℕ} (G : SimpleGraph (Fin n))
    (rs₁ rs₂ : List (Fin n × Fin n)) :
    lineGraphAfter G (rs₁ ++ rs₂) = lineGraphAfter (lineGraphAfter G rs₁) rs₂ := by
  induction rs₁ generalizing G with
  | nil => rfl
  | cons r rs ih => exact ih (lineMergeStep G r)

/-- Number of genuine component merges executed by `cliqueMergeStep` along `reqs`. -/
noncomputable def countCliqueMerges {n : ℕ} (G : SimpleGraph (Fin n)) :
    List (Fin n × Fin n) → ℕ
  | [] => 0
  | r :: rs =>
    (by classical exact if ¬ G.Reachable r.1 r.2 then 1 else 0) +
      countCliqueMerges (cliqueMergeStep G r) rs

@[simp]
theorem countCliqueMerges_nil {n : ℕ} (G : SimpleGraph (Fin n)) :
    countCliqueMerges G [] = 0 := by rfl

/-- Number of genuine edge merges executed by `lineMergeStep` along `reqs`. -/
noncomputable def countLineMerges {n : ℕ} (G : SimpleGraph (Fin n)) :
    List (Fin n × Fin n) → ℕ
  | [] => 0
  | r :: rs =>
    (by classical exact if IsValidLineMerge G r then 1 else 0) +
      countLineMerges (lineMergeStep G r) rs

@[simp]
theorem countLineMerges_nil {n : ℕ} (G : SimpleGraph (Fin n)) :
    countLineMerges G [] = 0 := by rfl

/-- Reduction equation for `countCliqueMerges` on a genuine merge. -/
theorem countCliqueMerges_cons_of_not_reachable {n : ℕ} {G : SimpleGraph (Fin n)}
    {r : Fin n × Fin n} (h : ¬ G.Reachable r.1 r.2) (rs : List (Fin n × Fin n)) :
    countCliqueMerges G (r :: rs) = 1 + countCliqueMerges (cliqueMergeStep G r) rs := by
  rw [countCliqueMerges]
  congr 1
  split_ifs
  rfl

/-- Reduction equation for `countCliqueMerges` on a redundant request. -/
theorem countCliqueMerges_cons_of_reachable {n : ℕ} {G : SimpleGraph (Fin n)}
    {r : Fin n × Fin n} (h : G.Reachable r.1 r.2) (rs : List (Fin n × Fin n)) :
    countCliqueMerges G (r :: rs) = countCliqueMerges G rs := by
  rw [countCliqueMerges, cliqueMergeStep_of_reachable h]
  have h0 : (by classical exact if ¬ G.Reachable r.1 r.2 then 1 else 0) = 0 := by
    split_ifs
    rfl
  rw [h0, zero_add]

/-- Reduction equation for `countLineMerges` on a valid line merge. -/
theorem countLineMerges_cons_of_valid {n : ℕ} {G : SimpleGraph (Fin n)}
    {r : Fin n × Fin n} (h : IsValidLineMerge G r) (rs : List (Fin n × Fin n)) :
    countLineMerges G (r :: rs) = 1 + countLineMerges (lineMergeStep G r) rs := by
  rw [countLineMerges]
  congr 1
  split_ifs
  rfl

/-- Reduction equation for `countLineMerges` on a non-merge request. -/
theorem countLineMerges_cons_of_not_valid {n : ℕ} {G : SimpleGraph (Fin n)}
    {r : Fin n × Fin n} (h : ¬ IsValidLineMerge G r) (rs : List (Fin n × Fin n)) :
    countLineMerges G (r :: rs) = countLineMerges G rs := by
  rw [countLineMerges, lineMergeStep_of_not_valid h]
  have h0 : (by classical exact if IsValidLineMerge G r then 1 else 0) = 0 := by
    split_ifs
    rfl
  rw [h0, zero_add]

/-- Every genuine clique merge drops `(components G).card` by `1`. -/
theorem countCliqueMerges_add_card {n : ℕ} (G : SimpleGraph (Fin n)) (reqs : List (Fin n × Fin n)) :
    countCliqueMerges G reqs + (components (cliqueGraphAfter G reqs)).card =
      (components G).card := by
  induction reqs generalizing G with
  | nil => simp [countCliqueMerges, cliqueGraphAfter]
  | cons r rs ih =>
    simp only [cliqueGraphAfter]
    by_cases h : G.Reachable r.1 r.2
    · rw [countCliqueMerges_cons_of_reachable h, cliqueMergeStep_of_reachable h]
      exact ih G
    · rw [countCliqueMerges_cons_of_not_reachable h]
      have hih := ih (cliqueMergeStep G r)
      have hcard := (components_cliqueMergeStep h).2
      omega

/-- Starting from `⊥` on `n` vertices, at most `n - 1` genuine clique merges can occur. -/
theorem countCliqueMerges_le {n : ℕ} (reqs : List (Fin n × Fin n)) :
    countCliqueMerges (⊥ : SimpleGraph (Fin n)) reqs ≤ n - 1 := by
  have h := countCliqueMerges_add_card (⊥ : SimpleGraph (Fin n)) reqs
  rw [components_bot_card] at h
  by_cases hn : n = 0
  · subst hn; omega
  · have hpos : 1 ≤ (components (cliqueGraphAfter (⊥ : SimpleGraph (Fin n)) reqs)).card :=
      Finset.card_pos.mpr ⟨compFinset _ ⟨0, Nat.pos_of_ne_zero hn⟩,
        compFinset_mem_components _ _⟩
    omega

/-- Every genuine line merge drops `(components G).card` by `1`. -/
theorem countLineMerges_add_card {n : ℕ} (G : SimpleGraph (Fin n)) (reqs : List (Fin n × Fin n)) :
    countLineMerges G reqs + (components (lineGraphAfter G reqs)).card =
      (components G).card := by
  induction reqs generalizing G with
  | nil => simp [countLineMerges, lineGraphAfter]
  | cons r rs ih =>
    simp only [lineGraphAfter]
    by_cases h : IsValidLineMerge G r
    · rw [countLineMerges_cons_of_valid h]
      have hih := ih (lineMergeStep G r)
      have hcard := (components_lineMergeStep h).2
      omega
    · rw [countLineMerges_cons_of_not_valid h, lineMergeStep_of_not_valid h]
      exact ih G

/-- Starting from `⊥` on `n` vertices, at most `n - 1` genuine line merges can occur. -/
theorem countLineMerges_le {n : ℕ} (reqs : List (Fin n × Fin n)) :
    countLineMerges (⊥ : SimpleGraph (Fin n)) reqs ≤ n - 1 := by
  have h := countLineMerges_add_card (⊥ : SimpleGraph (Fin n)) reqs
  rw [components_bot_card] at h
  by_cases hn : n = 0
  · subst hn; omega
  · have hpos : 1 ≤ (components (lineGraphAfter (⊥ : SimpleGraph (Fin n)) reqs)).card :=
      Finset.card_pos.mpr ⟨compFinset _ ⟨0, Nat.pos_of_ne_zero hn⟩,
        compFinset_mem_components _ _⟩
    omega

/-! ### Observation `obs:opt_lower_bound` (`main.tex:625-629`) -/

/-- **Observation `obs:opt_lower_bound` (`main.tex:625-629`) for cliques**: any valid schedule
starting at `s₀` with final permutation `π_k` satisfies `|L_{π₀} \ L_{π_k}| ≤ scheduleCost`. -/
theorem opt_lower_bound_clique {n : ℕ} {s₀ : (cliqueProblem n).State}
    {reqs : List (Fin n × Fin n)} {offStates : List (cliqueProblem n).State}
    (hv : (cliqueProblem n).ValidSchedule s₀ reqs offStates) :
    kendallDist s₀.2 ((cliqueProblem n).finalState s₀ offStates).2 ≤
      (cliqueProblem n).scheduleCost s₀ reqs offStates := by
  induction hv using Problem.ValidSchedule.induction (P := cliqueProblem n) with
  | nil s =>
    rw [Problem.finalState_nil, Problem.scheduleCost_nil, kendallDist_self]
  | cons s r rs s' ss _ _ ih =>
    rw [Problem.finalState_cons, Problem.scheduleCost_cons]
    have htri := kendallDist_triangle s.2 s'.2 ((cliqueProblem n).finalState s' ss).2
    change kendallDist s.2 ((cliqueProblem n).finalState s' ss).2 ≤
      kendallDist s.2 s'.2 + (cliqueProblem n).scheduleCost s' rs ss
    omega

/-- **Observation `obs:opt_lower_bound` (`main.tex:625-629`) for lines**: any valid schedule
starting at `s₀` with final permutation `π_k` satisfies `|L_{π₀} \ L_{π_k}| ≤ scheduleCost`. -/
theorem opt_lower_bound_line {n : ℕ} {s₀ : (lineProblem n).State}
    {reqs : List (Fin n × Fin n)} {offStates : List (lineProblem n).State}
    (hv : (lineProblem n).ValidSchedule s₀ reqs offStates) :
    kendallDist s₀.2 ((lineProblem n).finalState s₀ offStates).2 ≤
      (lineProblem n).scheduleCost s₀ reqs offStates := by
  induction hv using Problem.ValidSchedule.induction (P := lineProblem n) with
  | nil s =>
    rw [Problem.finalState_nil, Problem.scheduleCost_nil, kendallDist_self]
  | cons s r rs s' ss _ _ ih =>
    rw [Problem.finalState_cons, Problem.scheduleCost_cons]
    have htri := kendallDist_triangle s.2 s'.2 ((lineProblem n).finalState s' ss).2
    change kendallDist s.2 ((lineProblem n).finalState s' ss).2 ≤
      kendallDist s.2 s'.2 + (lineProblem n).scheduleCost s' rs ss
    omega

/-! ### Static optimality for offline schedules on cliques and lines -/

/-- Block-reordering existence lemma: given `σ` contiguous on all components of `G'` and any
reference permutation `π`, there exists a permutation `π'` that preserves contiguity of every
component of `G'`, agrees with `π` inside each component, and agrees with `σ` between distinct
components. -/
private theorem exists_reorderBlocks {n : ℕ} {G' : SimpleGraph (Fin n)}
    {σ π : Equiv.Perm (Fin n)} (hσ : ∀ D ∈ components G', IsContiguous σ D) :
    ∃ π' : Equiv.Perm (Fin n),
      (∀ D ∈ components G', IsContiguous π' D) ∧
      (∀ u v : Fin n, G'.Reachable u v → (π' u < π' v ↔ π u < π v)) ∧
      (∀ u v : Fin n, ¬ G'.Reachable u v → (π' u < π' v ↔ σ u < σ v)) := by
  classical
  let minPos (v : Fin n) : ℕ :=
    ((compFinset G' v).image fun w ↦ (σ w).val).min'
      (Finset.Nonempty.image ⟨v, self_mem_compFinset G' v⟩ _)
  let key (v : Fin n) : ℕ := minPos v * n + (π v).val
  have hmin_eq : ∀ u v : Fin n, G'.Reachable u v → minPos u = minPos v := by
    intro u v huv
    have hcomp : compFinset G' u = compFinset G' v := compFinset_eq_iff.mpr huv
    simp only [minPos, hcomp]
  have hmin_lt : ∀ u v : Fin n, ¬ G'.Reachable u v → σ u < σ v → minPos u < minPos v := by
    intro u v hnot hσuv
    set C₁ := compFinset G' u
    set C₂ := compFinset G' v
    have hC₁ : C₁ ∈ components G' := compFinset_mem_components G' u
    have hC₂ : C₂ ∈ components G' := compFinset_mem_components G' v
    have hne : C₁ ≠ C₂ := fun heq ↦ hnot (compFinset_eq_iff.mp heq)
    have hdisj : Disjoint C₁ C₂ := disjoint_of_mem_components hC₁ hC₂ hne
    have hall : ∀ x ∈ C₁, ∀ y ∈ C₂, σ x < σ y := by
      rcases block_left_or_right (hσ C₁ hC₁) (hσ C₂ hC₂) hdisj with h12 | h21
      · exact h12
      · exfalso
        have hvu := h21 v (self_mem_compFinset G' v) u (self_mem_compFinset G' u)
        exact absurd (lt_trans hσuv hvu) (lt_irrefl _)
    have hm2_mem := Finset.min'_mem (C₂.image fun w ↦ (σ w).val)
      (Finset.Nonempty.image ⟨v, self_mem_compFinset G' v⟩ _)
    obtain ⟨y, hyC₂, hy_eq⟩ := Finset.mem_image.mp hm2_mem
    have h1 : minPos u ≤ (σ u).val :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ (self_mem_compFinset G' u))
    have h2 : (σ u).val < (σ y).val := hall u (self_mem_compFinset G' u) y hyC₂
    have h3 : minPos v = (σ y).val := hy_eq.symm
    omega
  have hkey_lt_of_reach : ∀ u v : Fin n, G'.Reachable u v → (key u < key v ↔ π u < π v) := by
    intro u v huv
    simp only [key, hmin_eq u v huv, Nat.add_lt_add_iff_left]
    rfl
  have hkey_lt_of_not_reach : ∀ u v : Fin n, ¬ G'.Reachable u v → (key u < key v ↔ σ u < σ v) := by
    intro u v hnot
    have hpu : (π u).val < n := (π u).isLt
    have hpv : (π v).val < n := (π v).isLt
    constructor
    · intro hlt
      by_contra hge
      have hne : u ≠ v := fun heq ↦ hnot (heq ▸ SimpleGraph.Reachable.refl u)
      have hσvu : σ v < σ u := lt_of_le_of_ne (not_lt.mp hge) (fun heq ↦ hne (σ.injective heq.symm))
      have hm := hmin_lt v u (fun h ↦ hnot h.symm) hσvu
      have hmul : minPos v * n + n ≤ minPos u * n := by
        have h1 : minPos v + 1 ≤ minPos u := hm
        have := Nat.mul_le_mul_right n h1
        rw [Nat.add_mul, Nat.one_mul] at this
        exact this
      dsimp only [key] at hlt
      omega
    · intro hσuv
      have hm := hmin_lt u v hnot hσuv
      have hmul : minPos u * n + n ≤ minPos v * n := by
        have h1 : minPos u + 1 ≤ minPos v := hm
        have := Nat.mul_le_mul_right n h1
        rw [Nat.add_mul, Nat.one_mul] at this
        exact this
      dsimp only [key]
      omega
  have hkey_inj : Function.Injective key := by
    intro u v heq
    by_contra hne
    by_cases hr : G'.Reachable u v
    · rcases lt_or_gt_of_ne (fun h ↦ hne (π.injective h)) with hlt | hgt
      · exact absurd heq (ne_of_lt ((hkey_lt_of_reach u v hr).mpr hlt))
      · exact absurd heq.symm (ne_of_lt ((hkey_lt_of_reach v u hr.symm).mpr hgt))
    · rcases lt_or_gt_of_ne (fun h ↦ hne (σ.injective h)) with hlt | hgt
      · exact absurd heq (ne_of_lt ((hkey_lt_of_not_reach u v hr).mpr hlt))
      · exact absurd heq.symm (ne_of_lt ((hkey_lt_of_not_reach v u (fun h ↦ hr h.symm)).mpr hgt))
  refine ⟨rankPerm key hkey_inj, ?_, ?_, ?_⟩
  · intro D hD
    rw [isContiguous_iff]
    intro x hx y hy z hxz hzy
    by_contra hzD
    obtain ⟨w, rfl⟩ := mem_components_iff.mp hD
    have hnot_xz : ¬ G'.Reachable x z := fun h ↦
      hzD (mem_compFinset.mpr ((mem_compFinset.mp hx).trans h))
    have hnot_zy : ¬ G'.Reachable z y := fun h ↦
      hzD (mem_compFinset.mpr ((mem_compFinset.mp hy).trans h.symm))
    have hσ_xz : σ x < σ z :=
      (hkey_lt_of_not_reach x z hnot_xz).mp ((rankPerm_lt_iff hkey_inj x z).mp hxz)
    have hσ_zy : σ z < σ y :=
      (hkey_lt_of_not_reach z y hnot_zy).mp ((rankPerm_lt_iff hkey_inj z y).mp hzy)
    exact hzD ((isContiguous_iff.mp (hσ _ hD)) x hx y hy z hσ_xz hσ_zy)
  · intro u v huv
    rw [rankPerm_lt_iff hkey_inj, hkey_lt_of_reach u v huv]
  · intro u v hnot
    rw [rankPerm_lt_iff hkey_inj, hkey_lt_of_not_reach u v hnot]

/-- **Static optimality for cliques**: every valid offline schedule from `(G, π)` (with
`IsCliqueGraph G` and `IsMinLA G π`) yields a single permutation `π*` that is a MinLA of `G` and
of every intermediate graph along the schedule, satisfies `kendallDist π π* ≤ scheduleCost`, and
equals the schedule's final permutation whenever `kendallDist π π* = scheduleCost`. -/
theorem exists_static_opt_clique_from {n : ℕ} {G : SimpleGraph (Fin n)} {π : Equiv.Perm (Fin n)}
    (hG : IsCliqueGraph G) (hπ : IsMinLA G π)
    {reqs : List (Fin n × Fin n)} {offStates : List (cliqueProblem n).State}
    (hv : (cliqueProblem n).ValidSchedule (G, π) reqs offStates) :
    ∃ πStar : Equiv.Perm (Fin n),
      IsMinLA G πStar ∧
      (∀ s ∈ offStates, IsMinLA s.1 πStar) ∧
      kendallDist π πStar ≤ (cliqueProblem n).scheduleCost (G, π) reqs offStates ∧
      (kendallDist π πStar = (cliqueProblem n).scheduleCost (G, π) reqs offStates →
        πStar = ((cliqueProblem n).finalState (G, π) offStates).2) := by
  have hmain : ∀ (s₀ : (cliqueProblem n).State) (rs : List (Fin n × Fin n))
      (st : List (cliqueProblem n).State),
      (cliqueProblem n).ValidSchedule s₀ rs st →
      IsCliqueGraph s₀.1 → IsMinLA s₀.1 s₀.2 →
      ∃ πStar : Equiv.Perm (Fin n),
        IsMinLA s₀.1 πStar ∧
        (∀ s ∈ st, IsMinLA s.1 πStar) ∧
        kendallDist s₀.2 πStar ≤ (cliqueProblem n).scheduleCost s₀ rs st ∧
        (kendallDist s₀.2 πStar = (cliqueProblem n).scheduleCost s₀ rs st →
          πStar = ((cliqueProblem n).finalState s₀ st).2) := by
    intro s₀ rs st hv'
    induction hv' using Problem.ValidSchedule.induction (P := cliqueProblem n) with
    | nil s =>
      intro _ hπ'
      exact ⟨s.2, hπ', fun _ hs ↦ absurd hs (List.not_mem_nil), by simp, fun _ ↦ rfl⟩
    | cons s r rs s' ss hstep hrest ih =>
      intro _ hπ'
      obtain ⟨hG₁_cl, hG₂_eq, hmin_if, hstay_if⟩ := hstep
      have hG₂_cl : IsCliqueGraph s'.1 := hG₂_eq ▸ isCliqueGraph_cliqueMergeStep hG₁_cl r
      by_cases hmerge : ¬ s.1.Reachable r.1 r.2
      · have hmin₂ : IsMinLA s'.1 s'.2 := hmin_if hmerge
        obtain ⟨σStar, hσ_G₂, hσ_ss, hσ_cost, hσ_eq⟩ := ih hG₂_cl hmin₂
        have hσ_contig : ∀ D ∈ components s'.1, IsContiguous σStar D :=
          (isMinLA_cliqueGraph_iff hG₂_cl σStar).mp hσ_G₂
        obtain ⟨πStar, hπStar_G₂_c, hπStar_in, hπStar_out⟩ :=
          exists_reorderBlocks (π := s.2) hσ_contig
        have hπStar_G₂ : IsMinLA s'.1 πStar :=
          (isMinLA_cliqueGraph_iff hG₂_cl πStar).mpr hπStar_G₂_c
        have hπStar_G₁ : IsMinLA s.1 πStar := by
          rw [isMinLA_cliqueGraph_iff hG₁_cl]
          intro C hC
          rw [isContiguous_iff]
          intro x hx y hy z hxz hzy
          have hC_sub_G₂ : ∀ a ∈ C, ∀ b ∈ C, s'.1.Reachable a b := by
            intro a ha b hb
            obtain ⟨w, rfl⟩ := mem_components_iff.mp hC
            have hab : s.1.Reachable a b := (mem_compFinset.mp ha).symm.trans (mem_compFinset.mp hb)
            exact hab.mono (hG₂_eq ▸ le_cliqueMergeStep s.1 r)
          have hD_contig : IsContiguous πStar (compFinset s'.1 x) :=
            hπStar_G₂_c _ (compFinset_mem_components s'.1 x)
          have hz_G₂ : s'.1.Reachable x z :=
            mem_compFinset.mp ((isContiguous_iff.mp hD_contig) x (self_mem_compFinset s'.1 x) y
              (mem_compFinset.mpr (hC_sub_G₂ x hx y hy)) z hxz hzy)
          have hxz_π₁ : s.2 x < s.2 z := (hπStar_in x z hz_G₂).mp hxz
          have hzy_π₁ : s.2 z < s.2 y :=
            (hπStar_in z y (hz_G₂.symm.trans (hC_sub_G₂ x hx y hy))).mp hzy
          exact (isContiguous_iff.mp ((isMinLA_cliqueGraph_iff hG₁_cl s.2).mp hπ' C hC))
            x hx y hy z hxz_π₁ hzy_π₁
        have hG₂_le_ss : ∀ t ∈ ss, IsCliqueGraph t.1 ∧ s'.1 ≤ t.1 := by
          have haux : ∀ (s₀' : (cliqueProblem n).State) (reqs' : List (Fin n × Fin n))
              (st' : List (cliqueProblem n).State),
              (cliqueProblem n).ValidSchedule s₀' reqs' st' →
              IsCliqueGraph s₀'.1 →
              ∀ t ∈ st', IsCliqueGraph t.1 ∧ s₀'.1 ≤ t.1 := by
            intro s₀' reqs' st' hv''
            induction hv'' using Problem.ValidSchedule.induction (P := cliqueProblem n) with
            | nil _ => intro _ _ ht; cases ht
            | cons a req _ b bs hst _ ih' =>
              intro ha t ht
              have hb_cl : IsCliqueGraph b.1 := hst.2.1 ▸ isCliqueGraph_cliqueMergeStep ha req
              have hab_le : a.1 ≤ b.1 := hst.2.1 ▸ le_cliqueMergeStep a.1 req
              rcases List.mem_cons.mp ht with rfl | htb
              · exact ⟨hb_cl, hab_le⟩
              · obtain ⟨ht_cl, hbt⟩ := ih' hb_cl t htb
                exact ⟨ht_cl, le_trans hab_le hbt⟩
          exact haux s' rs ss hrest hG₂_cl
        have hπStar_ss : ∀ t ∈ ss, IsMinLA t.1 πStar := by
          intro t ht
          obtain ⟨ht_cl, hG₂t⟩ := hG₂_le_ss t ht
          rw [isMinLA_cliqueGraph_iff ht_cl]
          have hσ_t := (isMinLA_cliqueGraph_iff ht_cl σStar).mp (hσ_ss t ht)
          intro D hD
          rw [isContiguous_iff]
          intro x hx y hy z hxz hzy
          by_cases hzx : s'.1.Reachable z x
          · obtain ⟨w, rfl⟩ := mem_components_iff.mp hD
            exact mem_compFinset.mpr ((mem_compFinset.mp hx).trans (hzx.symm.mono hG₂t))
          · by_cases hzy_r : s'.1.Reachable z y
            · obtain ⟨w, rfl⟩ := mem_components_iff.mp hD
              exact mem_compFinset.mpr ((mem_compFinset.mp hy).trans (hzy_r.symm.mono hG₂t))
            · have hxz_σ : σStar x < σStar z := (hπStar_out x z (fun h ↦ hzx h.symm)).mp hxz
              have hzy_σ : σStar z < σStar y := (hπStar_out z y hzy_r).mp hzy
              exact (isContiguous_iff.mp (hσ_t D hD)) x hx y hy z hxz_σ hzy_σ
        have hsub_inv : leftOfSet s.2 \ leftOfSet πStar ⊆ leftOfSet s.2 \ leftOfSet σStar := by
          rintro ⟨u, v⟩ huv
          rw [mem_leftOfSet_sdiff] at huv ⊢
          by_cases hr : s'.1.Reachable u v
          · exfalso
            have h1 : πStar u < πStar v := (hπStar_in u v hr).mpr huv.1
            exact absurd (lt_trans h1 huv.2) (lt_irrefl _)
          · exact ⟨huv.1, (hπStar_out v u (fun h ↦ hr h.symm)).mp huv.2⟩
        have hdist_le : kendallDist s.2 πStar ≤ kendallDist s.2 σStar := by
          rw [kendallDist_eq_card_sdiff, kendallDist_eq_card_sdiff]
          exact Finset.card_le_card hsub_inv
        have htri := kendallDist_triangle s.2 s'.2 σStar
        have hcost_le : kendallDist s.2 πStar ≤
            (cliqueProblem n).scheduleCost s (r :: rs) (s' :: ss) := by
          rw [Problem.scheduleCost_cons]
          change kendallDist s.2 πStar ≤ kendallDist s.2 s'.2 +
            (cliqueProblem n).scheduleCost s' rs ss
          omega
        refine ⟨πStar, hπStar_G₁, ?_, hcost_le, ?_⟩
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | hts
          · exact hπStar_G₂
          · exact hπStar_ss t hts
        · intro heq
          rw [Problem.scheduleCost_cons] at heq
          rw [Problem.finalState_cons]
          change kendallDist s.2 πStar = kendallDist s.2 s'.2 +
            (cliqueProblem n).scheduleCost s' rs ss at heq
          have hσ_cost_eq : kendallDist s'.2 σStar =
              (cliqueProblem n).scheduleCost s' rs ss := by omega
          have hdist_eq : kendallDist s.2 πStar = kendallDist s.2 σStar := by omega
          have hσ_final : σStar = ((cliqueProblem n).finalState s' ss).2 := hσ_eq hσ_cost_eq
          rw [← hσ_final]
          have hset_eq : leftOfSet s.2 \ leftOfSet πStar = leftOfSet s.2 \ leftOfSet σStar := by
            refine Finset.eq_of_subset_of_card_le hsub_inv ?_
            rw [← kendallDist_eq_card_sdiff, ← kendallDist_eq_card_sdiff]
            exact le_of_eq hdist_eq.symm
          rw [← kendallDist_eq_zero_iff, kendallDist_eq_card_sdiff, Finset.card_eq_zero,
            Finset.eq_empty_iff_forall_notMem]
          rintro ⟨u, v⟩ huv
          rw [mem_leftOfSet_sdiff] at huv
          by_cases hr : s'.1.Reachable u v
          · have hπ₁_uv : s.2 u < s.2 v := (hπStar_in u v hr).mp huv.1
            have hin : (u, v) ∈ leftOfSet s.2 \ leftOfSet σStar :=
              mem_leftOfSet_sdiff.mpr ⟨hπ₁_uv, huv.2⟩
            rw [← hset_eq, mem_leftOfSet_sdiff] at hin
            exact absurd (lt_trans huv.1 hin.2) (lt_irrefl _)
          · have hσ_uv : σStar u < σStar v := (hπStar_out u v hr).mp huv.1
            exact absurd (lt_trans hσ_uv huv.2) (lt_irrefl _)
      · have hreach : s.1.Reachable r.1 r.2 := not_not.mp hmerge
        have hstay : s'.2 = s.2 := hstay_if hreach
        have hG₂_eq' : s'.1 = s.1 := by rw [hG₂_eq, cliqueMergeStep_of_reachable hreach]
        have hmin₂ : IsMinLA s'.1 s'.2 := by rw [hG₂_eq', hstay]; exact hπ'
        obtain ⟨σStar, hσ_G₂, hσ_ss, hσ_cost, hσ_eq⟩ := ih hG₂_cl hmin₂
        refine ⟨σStar, hG₂_eq' ▸ hσ_G₂, ?_, ?_, ?_⟩
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | hts
          · exact hσ_G₂
          · exact hσ_ss t hts
        · rw [Problem.scheduleCost_cons]
          change kendallDist s.2 σStar ≤ kendallDist s.2 s'.2 +
            (cliqueProblem n).scheduleCost s' rs ss
          rw [hstay, kendallDist_self, zero_add]
          rw [hstay] at hσ_cost
          exact hσ_cost
        · intro heq
          rw [Problem.scheduleCost_cons] at heq
          rw [Problem.finalState_cons]
          change kendallDist s.2 σStar = kendallDist s.2 s'.2 +
            (cliqueProblem n).scheduleCost s' rs ss at heq
          rw [hstay, kendallDist_self, zero_add] at heq
          rw [hstay] at hσ_eq
          exact hσ_eq heq
  exact hmain (G, π) reqs offStates hv hG hπ

/-- **Static optimality for cliques from `ValidInit`**: given any valid schedule from `s₀`
(`s₀.1 = ⊥`), there exists `πStar` that is a MinLA of every revealed graph along `offStates`,
satisfies `kendallDist s₀.2 πStar ≤ scheduleCost`, and equals `(finalState s₀ offStates).2`
whenever `kendallDist s₀.2 πStar = scheduleCost`. -/
theorem exists_static_opt_clique {n : ℕ} {s₀ : (cliqueProblem n).State}
    (hs₀ : (cliqueProblem n).ValidInit s₀)
    {reqs : List (Fin n × Fin n)} {offStates : List (cliqueProblem n).State}
    (hv : (cliqueProblem n).ValidSchedule s₀ reqs offStates) :
    ∃ πStar : Equiv.Perm (Fin n),
      (∀ s ∈ offStates, IsMinLA s.1 πStar) ∧
      kendallDist s₀.2 πStar ≤ (cliqueProblem n).scheduleCost s₀ reqs offStates ∧
      (kendallDist s₀.2 πStar = (cliqueProblem n).scheduleCost s₀ reqs offStates →
        πStar = ((cliqueProblem n).finalState s₀ offStates).2) := by
  rcases s₀ with ⟨G₀, π₀⟩
  change G₀ = ⊥ at hs₀
  subst hs₀
  obtain ⟨πStar, _, hss, hcost, heq⟩ :=
    exists_static_opt_clique_from isCliqueGraph_bot (isMinLA_bot π₀) hv
  exact ⟨πStar, hss, hcost, heq⟩

/-- **Static optimality for lines**: along any valid schedule of `lineProblem n`, the final
permutation `π_k` itself is a MinLA of every intermediate graph and satisfies
`kendallDist s₀.2 π_k ≤ scheduleCost`. -/
theorem exists_static_opt_line {n : ℕ} {s₀ : (lineProblem n).State}
    (hs₀ : (lineProblem n).ValidInit s₀)
    {reqs : List (Fin n × Fin n)} {offStates : List (lineProblem n).State}
    (hv : (lineProblem n).ValidSchedule s₀ reqs offStates) :
    let πStar := ((lineProblem n).finalState s₀ offStates).2
    (∀ s ∈ offStates, IsMinLA s.1 πStar) ∧
    kendallDist s₀.2 πStar ≤ (lineProblem n).scheduleCost s₀ reqs offStates := by
  have haux : ∀ (a : (lineProblem n).State) (rs : List (Fin n × Fin n))
      (st : List (lineProblem n).State),
      (lineProblem n).ValidSchedule a rs st →
      IsLineGraph a.1 → IsMinLA a.1 a.2 →
      IsLineGraph ((lineProblem n).finalState a st).1 ∧
      IsMinLA ((lineProblem n).finalState a st).1 ((lineProblem n).finalState a st).2 ∧
      (∀ s ∈ st, IsLineGraph s.1 ∧ s.1 ≤ ((lineProblem n).finalState a st).1) := by
    intro a rs st hv'
    induction hv' using Problem.ValidSchedule.induction (P := lineProblem n) with
    | nil s => intro hG hmin; exact ⟨hG, hmin, fun _ ht ↦ absurd ht List.not_mem_nil⟩
    | cons s r rs' s' ss hstep hrest ih =>
      intro hG hmin
      have hG' : IsLineGraph s'.1 := hstep.2.1 ▸ isLineGraph_lineMergeStep hG r
      have hmin' : IsMinLA s'.1 s'.2 := by
        by_cases hm : IsValidLineMerge s.1 r
        · exact hstep.2.2.1 hm
        · have hg : s'.1 = s.1 := by rw [hstep.2.1, lineMergeStep_of_not_valid hm]
          rw [hg, hstep.2.2.2 hm]; exact hmin
      obtain ⟨hfinG, hfinMin, hall⟩ := ih hG' hmin'
      refine ⟨hfinG, hfinMin, fun t ht ↦ ?_⟩
      rcases List.mem_cons.mp ht with hteq | hts
      · rw [hteq]
        refine ⟨hG', ?_⟩
        cases ss with
        | nil => exact le_rfl
        | cons s'' ss' =>
          have h1 : s'.1 ≤ s''.1 := by
            cases rs' with
            | nil => cases hrest
            | cons r' _ => exact hrest.1.2.1 ▸ le_lineMergeStep s'.1 r'
          exact le_trans h1 (hall s'' (List.mem_cons_self ..)).2
      · exact hall t hts
  rcases s₀ with ⟨G₀, π₀⟩
  change G₀ = ⊥ at hs₀
  subst hs₀
  obtain ⟨hfinG, hfinMin, hall⟩ := haux (⊥, π₀) reqs offStates hv isLineGraph_bot (isMinLA_bot π₀)
  refine ⟨fun s hs ↦ ?_, opt_lower_bound_line hv⟩
  obtain ⟨hsG, hsle⟩ := hall s hs
  exact isMinLA_lineGraph_of_le hsG hfinG hsle hfinMin

end Papers.arxiv_2405_15963
