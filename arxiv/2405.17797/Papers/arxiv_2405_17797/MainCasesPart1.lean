module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dania Mezher, Moussa Daamouch, "A note on
   the second neighborhood problem for $k$-anti-transitive and $m$-free digraphs",
   arXiv:2405.17797, https://arxiv.org/abs/2405.17797. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17797.RequisiteResults

import Mathlib.Tactic.Linarith

/-!
# Shared Path Obstructions and Cases 1–2 for $k$-Anti-Transitive, $(k - 4)$-Free Digraphs

This auxiliary module provides the neighborhood/Seymour-vertex lemmas, periodic path-segment
builders, `C_{≤ m}` and `C(k, 1)` obstruction helpers, and Cases 1 (`ℓ = m`) and 2 (`ℓ = m + 1`,
including Subcases 2.1–2.2 and Claim 3.1) for `Papers.arxiv_2405_17797.MainCases`.

## Main declarations

- `case_one_seymour`
- `claim_three_one`
- `case_two_seymour`

## Source correspondence

- `main.tex` (Section 3, lines 146–187):
  - Case 1 (`\ell = m`, lines 146–150): `case_one_seymour`.
  - Case 2 (`\ell = m + 1`, lines 152–187): `case_two_seymour`, including Claim 3.1
    (`\label{cl.1}`, lines 171–180, `claim_three_one`).
-/

public section

open Finset Function

namespace Papers.arxiv_2405_17797

section NeighborhoodAndSeymourHelpers

variable {V : Type*}

lemma outDegreeCompl_le_secondOutDegree [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    {v r : V} (hr : r ∈ D.outNeighborSet v) :
    outDegreeCompl D (D.outNeighborSet v) r ≤ D.secondOutDegree v := by
  rw [outDegreeCompl_def, D.secondOutDegree_def]
  exact Set.ncard_le_ncard (outNeighborCompl_subset_secondOutNeighborSet hD hr)
    (Set.toFinite _)

lemma outDegree_eq_of_outDegreeIn_eq_one [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    {v r : V} (hv : D.outDegree v = D.minOutDegree)
    (hvv : D.secondOutDegree v ≤ D.minOutDegree - 1)
    (hr : r ∈ D.outNeighborSet v) (hin : outDegreeIn D (D.outNeighborSet v) r = 1) :
    D.outDegree r = D.minOutDegree ∧
      outDegreeCompl D (D.outNeighborSet v) r = D.minOutDegree - 1 := by
  have h1 : 1 ≤ D.minOutDegree := by
    rw [← hv]
    exact D.outDegree_pos_iff.mpr ⟨r, hr⟩
  have hpart := outDegreeIn_add_outDegreeCompl D (D.outNeighborSet v) r
  have hc := (outDegreeCompl_le_secondOutDegree hD hr).trans hvv
  have hm := D.minOutDegree_le r
  omega

lemma outDegree_le_succ_of_outDegreeIn_le_two [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) {v r : V} (hv : D.outDegree v = D.minOutDegree)
    (hvv : D.secondOutDegree v ≤ D.minOutDegree - 1)
    (hr : r ∈ D.outNeighborSet v) (hin : outDegreeIn D (D.outNeighborSet v) r ≤ 2) :
    D.outDegree r ≤ D.minOutDegree + 1 := by
  have h1 : 1 ≤ D.minOutDegree := by
    rw [← hv]
    exact D.outDegree_pos_iff.mpr ⟨r, hr⟩
  have hpart := outDegreeIn_add_outDegreeCompl D (D.outNeighborSet v) r
  have hc := (outDegreeCompl_le_secondOutDegree hD hr).trans hvv
  omega

lemma exists_commonOutCompl_two [Fintype V] {D : Digraph V} (hD : D.IsOriented) {v : V}
    (hv : D.outDegree v = D.minOutDegree) (hvv : D.secondOutDegree v ≤ D.minOutDegree - 1)
    {r₁ r₂ : V} (hr₁ : r₁ ∈ D.outNeighborSet v) (hr₂ : r₂ ∈ D.outNeighborSet v)
    (hsum : outDegreeIn D (D.outNeighborSet v) r₁ +
      outDegreeIn D (D.outNeighborSet v) r₂ ≤ D.minOutDegree) :
    ∃ z, z ∈ outNeighborCompl D (D.outNeighborSet v) r₁ ∩
      outNeighborCompl D (D.outNeighborSet v) r₂ := by
  have hle := le_ncard_commonOutCompl_two hD hv hvv hr₁ hr₂
  have hpos : 0 < (outNeighborCompl D (D.outNeighborSet v) r₁ ∩
      outNeighborCompl D (D.outNeighborSet v) r₂).ncard := by
    have hsumZ : (outDegreeIn D (D.outNeighborSet v) r₁ : ℤ) +
        (outDegreeIn D (D.outNeighborSet v) r₂ : ℤ) ≤ (D.minOutDegree : ℤ) := by
      exact_mod_cast hsum
    omega
  exact (Set.ncard_pos (Set.toFinite _)).mp hpos

lemma exists_commonOutCompl_three [Fintype V] {D : Digraph V} (hD : D.IsOriented) {v : V}
    (hv : D.outDegree v = D.minOutDegree) (hvv : D.secondOutDegree v ≤ D.minOutDegree - 1)
    {r₁ r₂ r₃ : V} (hr₁ : r₁ ∈ D.outNeighborSet v) (hr₂ : r₂ ∈ D.outNeighborSet v)
    (hr₃ : r₃ ∈ D.outNeighborSet v)
    (hsum : outDegreeIn D (D.outNeighborSet v) r₁ +
      outDegreeIn D (D.outNeighborSet v) r₂ +
      outDegreeIn D (D.outNeighborSet v) r₃ ≤ D.minOutDegree + 1) :
    ∃ z, z ∈ outNeighborCompl D (D.outNeighborSet v) r₁ ∩
      outNeighborCompl D (D.outNeighborSet v) r₂ ∩
      outNeighborCompl D (D.outNeighborSet v) r₃ := by
  have hle := le_ncard_commonOutCompl_three hD hv hvv hr₁ hr₂ hr₃
  have hpos : 0 < (outNeighborCompl D (D.outNeighborSet v) r₁ ∩
      outNeighborCompl D (D.outNeighborSet v) r₂ ∩
      outNeighborCompl D (D.outNeighborSet v) r₃).ncard := by
    have hsumZ : (outDegreeIn D (D.outNeighborSet v) r₁ : ℤ) +
        (outDegreeIn D (D.outNeighborSet v) r₂ : ℤ) +
        (outDegreeIn D (D.outNeighborSet v) r₃ : ℤ) ≤ (D.minOutDegree : ℤ) + 1 := by
      exact_mod_cast hsum
    omega
  exact (Set.ncard_pos (Set.toFinite _)).mp hpos

private lemma outDegreeIn_add_ncard_le_of_subset [Fintype V] {D : Digraph V} {R S : Set V}
    {x : V} (hSR : S ⊆ R) (hdisj : ∀ s ∈ S, ¬ D.Adj x s) :
    outDegreeIn D R x + S.ncard ≤ R.ncard := by
  have hsub : outNeighborIn D R x ⊆ R \ S := by
    intro w ⟨hwx, hwR⟩
    exact ⟨hwR, fun hwS ↦ hdisj w hwS hwx⟩
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard R S (Set.toFinite _)
  rw [Set.inter_eq_right.mpr hSR] at h2
  rw [← outDegreeIn_def] at h1
  omega

lemma outDegreeIn_le_sub_two [Fintype V] {D : Digraph V} {R : Set V} {x a b : V}
    (ha : a ∈ R) (hb : b ∈ R) (hab : a ≠ b) (hna : ¬ D.Adj x a) (hnb : ¬ D.Adj x b) :
    outDegreeIn D R x + 2 ≤ R.ncard := by
  have hsub : ({a, b} : Set V) ⊆ R := Set.pair_subset ha hb
  have hdisj : ∀ s ∈ ({a, b} : Set V), ¬ D.Adj x s := by
    rintro s (rfl | rfl) <;> assumption
  have hle := outDegreeIn_add_ncard_le_of_subset hsub hdisj
  rwa [Set.ncard_pair hab] at hle

lemma outDegreeIn_le_sub_three [Fintype V] {D : Digraph V} {R : Set V} {x a b c : V}
    (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hna : ¬ D.Adj x a) (hnb : ¬ D.Adj x b) (hnc : ¬ D.Adj x c) :
    outDegreeIn D R x + 3 ≤ R.ncard := by
  have hsub : ({a, b, c} : Set V) ⊆ R := by
    rintro s (rfl | rfl | rfl) <;> assumption
  have hdisj : ∀ s ∈ ({a, b, c} : Set V), ¬ D.Adj x s := by
    rintro s (rfl | rfl | rfl) <;> assumption
  have hle := outDegreeIn_add_ncard_le_of_subset hsub hdisj
  have ha_not : a ∉ ({b, c} : Set V) := by simp [hab, hac]
  rw [Set.ncard_insert_of_notMem ha_not (Set.toFinite _), Set.ncard_pair hbc] at hle
  omega

lemma outDegreeIn_le_sub_four [Fintype V] {D : Digraph V} {R : Set V} {x a b c d : V}
    (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) (hd : d ∈ R)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hna : ¬ D.Adj x a) (hnb : ¬ D.Adj x b) (hnc : ¬ D.Adj x c) (hnd : ¬ D.Adj x d) :
    outDegreeIn D R x + 4 ≤ R.ncard := by
  have hsub : ({a, b, c, d} : Set V) ⊆ R := by
    rintro s (rfl | rfl | rfl | rfl) <;> assumption
  have hdisj : ∀ s ∈ ({a, b, c, d} : Set V), ¬ D.Adj x s := by
    rintro s (rfl | rfl | rfl | rfl) <;> assumption
  have hle := outDegreeIn_add_ncard_le_of_subset hsub hdisj
  have ha_not : a ∉ ({b, c, d} : Set V) := by simp [hab, hac, had]
  have hb_not : b ∉ ({c, d} : Set V) := by simp [hbc, hbd]
  rw [Set.ncard_insert_of_notMem ha_not (Set.toFinite _),
    Set.ncard_insert_of_notMem hb_not (Set.toFinite _), Set.ncard_pair hcd] at hle
  omega

lemma outDegreeIn_le_ncard_of_subset [Fintype V] {D : Digraph V} {R S : Set V} {x : V}
    (hsub : outNeighborIn D R x ⊆ S) :
    outDegreeIn D R x ≤ S.ncard := by
  rw [outDegreeIn_def]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

lemma outDegreeIn_le_one_of_subset_singleton [Fintype V] {D : Digraph V} {R : Set V}
    {x a : V} (hsub : outNeighborIn D R x ⊆ {a}) :
    outDegreeIn D R x ≤ 1 := by
  have h := outDegreeIn_le_ncard_of_subset hsub
  rwa [Set.ncard_singleton] at h

lemma outDegreeIn_le_two_of_subset_pair [Fintype V] {D : Digraph V} {R : Set V}
    {x a b : V} (hsub : outNeighborIn D R x ⊆ {a, b}) :
    outDegreeIn D R x ≤ 2 := by
  have h := outDegreeIn_le_ncard_of_subset hsub
  have h1 := Set.ncard_insert_le a ({b} : Set V)
  rw [Set.ncard_singleton] at h1
  omega

lemma outDegreeIn_le_three_of_subset_triple [Fintype V] {D : Digraph V} {R : Set V}
    {x a b c : V} (hsub : outNeighborIn D R x ⊆ {a, b, c}) :
    outDegreeIn D R x ≤ 3 := by
  have h := outDegreeIn_le_ncard_of_subset hsub
  have h1 := Set.ncard_insert_le a ({b, c} : Set V)
  have h2 := Set.ncard_insert_le b ({c} : Set V)
  rw [Set.ncard_singleton] at h2
  omega

lemma outNeighborIn_eq_singleton_of_subset [Fintype V] {D : Digraph V} {R : Set V}
    {x a : V} (hsub : outNeighborIn D R x ⊆ {a}) (hpos : 1 ≤ outDegreeIn D R x) :
    outNeighborIn D R x = {a} ∧ outDegreeIn D R x = 1 ∧ D.Adj x a := by
  have hne : (outNeighborIn D R x).Nonempty := by
    rw [outDegreeIn_def] at hpos
    exact (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  obtain ⟨y, hy⟩ := hne
  have hy_eq : y = a := hsub hy
  subst hy_eq
  have heq : outNeighborIn D R x = {y} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨hy, fun _ hz ↦ hsub hz⟩
  refine ⟨heq, ?_, hy.1⟩
  rw [outDegreeIn_def, heq, Set.ncard_singleton]

private lemma outDegree_z_add_ncard_le_secondOutDegree [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) {r z : V} (hrz : D.Adj r z) {t : ℕ}
    (ht : (D.outNeighborSet z ∩ D.outNeighborSet r).ncard ≤ t)
    {S : Set V} (hS : S ⊆ D.secondOutNeighborSet r) (hdisj : Disjoint S (D.outNeighborSet z)) :
    D.outDegree z + S.ncard ≤ D.secondOutDegree r + t := by
  have hdiff_sub : D.outNeighborSet z \ D.outNeighborSet r ⊆ D.secondOutNeighborSet r :=
    outNeighborCompl_subset_secondOutNeighborSet hD hrz
  have hunion : (D.outNeighborSet z \ D.outNeighborSet r) ∪ S ⊆ D.secondOutNeighborSet r :=
    Set.union_subset hdiff_sub hS
  have hdisj' : Disjoint (D.outNeighborSet z \ D.outNeighborSet r) S :=
    hdisj.symm.mono_left Set.sdiff_subset
  have hnc1 := Set.ncard_le_ncard hunion (Set.toFinite _)
  rw [Set.ncard_union_eq hdisj' (Set.toFinite _) (Set.toFinite _),
    ← D.secondOutDegree_def] at hnc1
  have hpart := Set.ncard_inter_add_ncard_sdiff_eq_ncard
    (D.outNeighborSet z) (D.outNeighborSet r) (Set.toFinite _)
  rw [← D.outDegree_def] at hpart
  omega

lemma isSeymourVertex_of_adj_no_out [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    {r z : V} (hrz : D.Adj r z) (hdeg : D.outDegree r ≤ D.minOutDegree)
    (hno : ∀ w, D.Adj r w → ¬ D.Adj z w) :
    D.IsSeymourVertex r := by
  have hinter : (D.outNeighborSet z ∩ D.outNeighborSet r).ncard ≤ 0 := by
    have h0 : D.outNeighborSet z ∩ D.outNeighborSet r = ∅ := by
      ext w
      simp only [Set.mem_inter_iff, Digraph.mem_outNeighborSet_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hzw hrw
      exact hno w hrw hzw
    rw [h0, Set.ncard_empty]
  have hle := outDegree_z_add_ncard_le_secondOutDegree hD hrz hinter
    (Set.empty_subset _) (Set.disjoint_left.mpr fun _ h _ ↦ h)
  rw [Set.ncard_empty] at hle
  have hz := D.minOutDegree_le z
  rw [Digraph.isSeymourVertex_iff]
  omega

lemma isSeymourVertex_of_adj_singleton_zero [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) {r z w : V} (hrz : D.Adj r z)
    (hdeg : D.outDegree r ≤ D.minOutDegree + 1)
    (hno : ∀ u, D.Adj r u → ¬ D.Adj z u) (hw2 : w ∈ D.secondOutNeighborSet r)
    (hzw : ¬ D.Adj z w) :
    D.IsSeymourVertex r := by
  have hinter : (D.outNeighborSet z ∩ D.outNeighborSet r).ncard ≤ 0 := by
    have h0 : D.outNeighborSet z ∩ D.outNeighborSet r = ∅ := by
      ext u
      simp only [Set.mem_inter_iff, Digraph.mem_outNeighborSet_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hzu hru
      exact hno u hru hzu
    rw [h0, Set.ncard_empty]
  have hle := outDegree_z_add_ncard_le_secondOutDegree hD hrz hinter
    (Set.singleton_subset_iff.mpr hw2) (Set.disjoint_singleton_left.mpr hzw)
  rw [Set.ncard_singleton] at hle
  have hz := D.minOutDegree_le z
  rw [Digraph.isSeymourVertex_iff]
  omega

lemma isSeymourVertex_of_adj_le_one_singleton [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) {r z w : V} (hrz : D.Adj r z)
    (hdeg : D.outDegree r ≤ D.minOutDegree)
    (hle1 : (D.outNeighborSet z ∩ D.outNeighborSet r).ncard ≤ 1)
    (hw2 : w ∈ D.secondOutNeighborSet r) (hzw : ¬ D.Adj z w) :
    D.IsSeymourVertex r := by
  have hle := outDegree_z_add_ncard_le_secondOutDegree hD hrz hle1
    (Set.singleton_subset_iff.mpr hw2) (Set.disjoint_singleton_left.mpr hzw)
  rw [Set.ncard_singleton] at hle
  have hz := D.minOutDegree_le z
  rw [Digraph.isSeymourVertex_iff]
  omega

lemma isSeymourVertex_of_adj_le_one_pair [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) {r z w₁ w₂ : V} (hrz : D.Adj r z)
    (hdeg : D.outDegree r ≤ D.minOutDegree + 1)
    (hle1 : (D.outNeighborSet z ∩ D.outNeighborSet r).ncard ≤ 1)
    (hw₁ : w₁ ∈ D.secondOutNeighborSet r) (hw₂ : w₂ ∈ D.secondOutNeighborSet r)
    (hne : w₁ ≠ w₂) (hzw₁ : ¬ D.Adj z w₁) (hzw₂ : ¬ D.Adj z w₂) :
    D.IsSeymourVertex r := by
  have hS : ({w₁, w₂} : Set V) ⊆ D.secondOutNeighborSet r := Set.pair_subset hw₁ hw₂
  have hdisj : Disjoint ({w₁, w₂} : Set V) (D.outNeighborSet z) := by
    rw [Set.disjoint_left]
    rintro u (rfl | rfl) <;> assumption
  have hle := outDegree_z_add_ncard_le_secondOutDegree hD hrz hle1 hS hdisj
  rw [Set.ncard_pair hne] at hle
  have hz := D.minOutDegree_le z
  rw [Digraph.isSeymourVertex_iff]
  omega

lemma exists_compl_adj_of_inter_ge_two_singleton {D : Digraph V} {R : Set V} {r z a : V}
    (hsub : outNeighborIn D R r ⊆ {a})
    (hgt : ¬ (D.outNeighborSet z ∩ D.outNeighborSet r).ncard ≤ 1) :
    ∃ z' ∈ outNeighborCompl D R r, D.Adj z z' := by
  by_contra hnone
  push Not at hnone
  apply hgt
  have hinter : D.outNeighborSet z ∩ D.outNeighborSet r ⊆ {a} := by
    intro w ⟨hzw, hrw⟩
    by_cases hwR : w ∈ R
    · exact hsub ⟨hrw, hwR⟩
    · exact False.elim (hnone w ⟨hrw, hwR⟩ hzw)
  have hle := Set.ncard_le_ncard hinter (Set.toFinite _)
  rwa [Set.ncard_singleton] at hle

lemma exists_compl_adj_of_inter_ge_one_singleton {D : Digraph V} {R : Set V} {r z a : V}
    (hsub : outNeighborIn D R r ⊆ {a}) (hna : ¬ D.Adj z a)
    (hgt : ¬ ∀ w, D.Adj r w → ¬ D.Adj z w) :
    ∃ z' ∈ outNeighborCompl D R r, D.Adj z z' := by
  push Not at hgt
  obtain ⟨w, hrw, hzw⟩ := hgt
  by_cases hwR : w ∈ R
  · have hwa : w = a := hsub ⟨hrw, hwR⟩
    exact False.elim (hna (hwa ▸ hzw))
  · exact ⟨w, ⟨hrw, hwR⟩, hzw⟩

lemma exists_compl_adj_of_inter_ge_two_pair {D : Digraph V} {R : Set V} {r z a b : V}
    (hsub : outNeighborIn D R r ⊆ {a, b}) (hna : ¬ D.Adj z a)
    (hgt : ¬ (D.outNeighborSet z ∩ D.outNeighborSet r).ncard ≤ 1) :
    ∃ z' ∈ outNeighborCompl D R r, D.Adj z z' := by
  by_contra hnone
  push Not at hnone
  apply hgt
  have hinter : D.outNeighborSet z ∩ D.outNeighborSet r ⊆ {b} := by
    intro w ⟨hzw, hrw⟩
    by_cases hwR : w ∈ R
    · rcases hsub ⟨hrw, hwR⟩ with rfl | rfl
      · exact False.elim (hna hzw)
      · exact Set.mem_singleton _
    · exact False.elim (hnone w ⟨hrw, hwR⟩ hzw)
  have hle := Set.ncard_le_ncard hinter (Set.toFinite _)
  rwa [Set.ncard_singleton] at hle

lemma exists_compl_adj_of_inter_ge_one_pair {D : Digraph V} {R : Set V} {r z a b : V}
    (hsub : outNeighborIn D R r ⊆ {a, b}) (hna : ¬ D.Adj z a) (hnb : ¬ D.Adj z b)
    (hgt : ¬ ∀ w, D.Adj r w → ¬ D.Adj z w) :
    ∃ z' ∈ outNeighborCompl D R r, D.Adj z z' := by
  push Not at hgt
  obtain ⟨w, hrw, hzw⟩ := hgt
  by_cases hwR : w ∈ R
  · rcases hsub ⟨hrw, hwR⟩ with rfl | rfl
    · exact False.elim (hna hzw)
    · exact False.elim (hnb hzw)
  · exact ⟨w, ⟨hrw, hwR⟩, hzw⟩

lemma ncard_inter_le_one_of_subset_singleton {D : Digraph V} {R : Set V} {r z a : V}
    (hsub : outNeighborIn D R r ⊆ {a})
    (hno : ∀ z' ∈ outNeighborCompl D R r, ¬ D.Adj z z') :
    (D.outNeighborSet z ∩ D.outNeighborSet r).ncard ≤ 1 := by
  have hinter : D.outNeighborSet z ∩ D.outNeighborSet r ⊆ {a} := by
    intro w ⟨hzw, hrw⟩
    by_cases hwR : w ∈ R
    · exact hsub ⟨hrw, hwR⟩
    · exact False.elim (hno w ⟨hrw, hwR⟩ hzw)
  have hle := Set.ncard_le_ncard hinter (Set.toFinite _)
  rwa [Set.ncard_singleton] at hle

lemma no_out_of_subset_singleton {D : Digraph V} {R : Set V} {r z a : V}
    (hsub : outNeighborIn D R r ⊆ {a}) (hna : ¬ D.Adj z a)
    (hno : ∀ z' ∈ outNeighborCompl D R r, ¬ D.Adj z z') :
    ∀ w, D.Adj r w → ¬ D.Adj z w := by
  intro w hrw hzw
  by_cases hwR : w ∈ R
  · have hwa : w = a := hsub ⟨hrw, hwR⟩
    exact hna (hwa ▸ hzw)
  · exact hno w ⟨hrw, hwR⟩ hzw

lemma no_out_of_subset_pair {D : Digraph V} {R : Set V} {r z a b : V}
    (hsub : outNeighborIn D R r ⊆ {a, b}) (hna : ¬ D.Adj z a) (hnb : ¬ D.Adj z b)
    (hno : ∀ z' ∈ outNeighborCompl D R r, ¬ D.Adj z z') :
    ∀ w, D.Adj r w → ¬ D.Adj z w := by
  intro w hrw hzw
  by_cases hwR : w ∈ R
  · rcases hsub ⟨hrw, hwR⟩ with rfl | rfl
    · exact hna hzw
    · exact hnb hzw
  · exact hno w ⟨hrw, hwR⟩ hzw

lemma secondOutNeighbor_of_not_adj {D : Digraph V} (hD : D.IsOriented) {r a b : V}
    (hra : D.Adj r a) (hab : D.Adj a b) (hnrb : ¬ D.Adj r b) :
    b ∈ D.secondOutNeighborSet r :=
  (mem_secondOutNeighborSet_iff_of_isOriented hD).mpr ⟨⟨a, hra, hab⟩, hnrb⟩

lemma secondOutNeighbor_of_subset_singleton {D : Digraph V} (hD : D.IsOriented)
    {R : Set V} {r a b : V} (hra : D.Adj r a) (hab : D.Adj a b) (hbR : b ∈ R)
    (hne : b ≠ a) (hsub : outNeighborIn D R r ⊆ {a}) :
    b ∈ D.secondOutNeighborSet r :=
  secondOutNeighbor_of_not_adj hD hra hab fun hrb ↦ hne (hsub ⟨hrb, hbR⟩)

end NeighborhoodAndSeymourHelpers

section PathAndCycleBuilders

variable {V : Type*}

/-- Periodic indexing into a nonempty vertex list `Q`. -/
@[expose] def cycAt (Q : List V) (hQ : Q ≠ []) (i : ℕ) : V :=
  Q[i % Q.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hQ))

/-- Segment of `len` consecutive cyclic vertices of `Q` starting at index `a`. -/
@[expose] def rseg (Q : List V) (hQ : Q ≠ []) (a len : ℕ) : List V :=
  (List.range len).map fun i ↦ cycAt Q hQ (a + i)

/-- Explicit indexing formula for `cycAt`. -/
lemma cycAt_apply (Q : List V) (hQ : Q ≠ []) (i : ℕ) :
    cycAt Q hQ i = Q[i % Q.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hQ)) := rfl

/-- Explicit `List.range` map formula for `rseg`. -/
lemma rseg_apply (Q : List V) (hQ : Q ≠ []) (a len : ℕ) :
    rseg Q hQ a len = (List.range len).map fun i ↦ cycAt Q hQ (a + i) := rfl

@[simp] lemma cycAt_add_length (Q : List V) (hQ : Q ≠ []) (i : ℕ) :
    cycAt Q hQ (i + Q.length) = cycAt Q hQ i := by
  simp [cycAt]

lemma cycAt_mem_Q (Q : List V) (hQ : Q ≠ []) (i : ℕ) : cycAt Q hQ i ∈ Q :=
  List.getElem_mem _

lemma cycAt_mem_R {Q : List V} {R : Set V} (hQ : Q ≠ []) (hQR : ∀ x ∈ Q, x ∈ R) (i : ℕ) :
    cycAt Q hQ i ∈ R :=
  hQR _ (cycAt_mem_Q Q hQ i)

@[simp] lemma rseg_length (Q : List V) (hQ : Q ≠ []) (a len : ℕ) :
    (rseg Q hQ a len).length = len := by
  simp [rseg]

lemma mem_rseg_iff {Q : List V} {hQ : Q ≠ []} {a len : ℕ} {x : V} :
    x ∈ rseg Q hQ a len ↔ ∃ i, a ≤ i ∧ i < a + len ∧ cycAt Q hQ i = x := by
  simp only [rseg, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨a + j, by omega, by omega, rfl⟩
  · rintro ⟨i, hi1, hi2, rfl⟩
    exact ⟨i - a, by omega, by congr 1; omega⟩

lemma mem_Q_of_mem_rseg {Q : List V} {hQ : Q ≠ []} {a len : ℕ} {x : V}
    (hx : x ∈ rseg Q hQ a len) : x ∈ Q := by
  obtain ⟨i, _, _, rfl⟩ := mem_rseg_iff.mp hx
  exact cycAt_mem_Q Q hQ i

lemma mem_R_of_mem_rseg {Q : List V} {R : Set V} {hQ : Q ≠ []} (hQR : ∀ x ∈ Q, x ∈ R)
    {a len : ℕ} {x : V} (hx : x ∈ rseg Q hQ a len) : x ∈ R :=
  hQR _ (mem_Q_of_mem_rseg hx)

lemma cycAt_inj_of_range {Q : List V} (hnd : Q.Nodup) (hQ : Q ≠ []) {a len : ℕ}
    (hlen : len ≤ Q.length) :
    ∀ i j, a ≤ i → i < a + len → a ≤ j → j < a + len →
      cycAt Q hQ i = cycAt Q hQ j → i = j := by
  intro i j hi1 hi2 hj1 hj2 hEq
  have hpos := List.length_pos_iff.mpr hQ
  have hidx : (⟨i % Q.length, Nat.mod_lt _ hpos⟩ : Fin Q.length) =
      ⟨j % Q.length, Nat.mod_lt _ hpos⟩ :=
    (List.nodup_iff_injective_getElem.mp hnd) hEq
  have hmod : i % Q.length = j % Q.length := Fin.mk.inj hidx
  have hi_div := Nat.div_add_mod i Q.length
  have hj_div := Nat.div_add_mod j Q.length
  by_cases hq : i / Q.length = j / Q.length
  · rw [hq, hmod] at hi_div
    omega
  · rcases lt_or_gt_of_ne hq with hlt | hgt
    · have hle : Q.length * (i / Q.length + 1) ≤ Q.length * (j / Q.length) :=
        Nat.mul_le_mul_left Q.length (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hle
      omega
    · have hle : Q.length * (j / Q.length + 1) ≤ Q.length * (i / Q.length) :=
        Nat.mul_le_mul_left Q.length (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hle
      omega

lemma cycAt_ne_of_lt {Q : List V} (hnd : Q.Nodup) (hQ : Q ≠ []) {i j : ℕ}
    (hij : i < j) (hgap : j - i < Q.length) : cycAt Q hQ i ≠ cycAt Q hQ j := by
  intro hEq
  have := cycAt_inj_of_range hnd hQ (a := i) (len := Q.length) le_rfl i j
    le_rfl (by omega) (by omega) (by omega) hEq
  omega

lemma rseg_nodup {Q : List V} (hnd : Q.Nodup) (hQ : Q ≠ []) {a len : ℕ} (hlen : len ≤ Q.length) :
    (rseg Q hQ a len).Nodup := by
  refine (List.nodup_map_iff_inj_on List.nodup_range).mpr fun i hi j hj hEq ↦ ?_
  rw [List.mem_range] at hi hj
  have := cycAt_inj_of_range hnd hQ (a := a) hlen (a + i) (a + j)
    (by omega) (by omega) (by omega) (by omega) hEq
  omega

lemma rseg_disjoint {Q : List V} (hnd : Q.Nodup) (hQ : Q ≠ []) {a₁ len₁ a₂ len₂ : ℕ}
    (h12 : a₁ + len₁ ≤ a₂) (h21 : a₂ + len₂ ≤ a₁ + Q.length) :
    List.Disjoint (rseg Q hQ a₁ len₁) (rseg Q hQ a₂ len₂) := by
  intro x hx1 hx2
  obtain ⟨i, hi1, hi2, rfl⟩ := mem_rseg_iff.mp hx1
  obtain ⟨j, hj1, hj2, hEq⟩ := mem_rseg_iff.mp hx2
  have := cycAt_inj_of_range hnd hQ (a := a₁) (len := Q.length) le_rfl i j
    hi1 (by omega) (by omega) (by omega) hEq.symm
  omega

lemma notMem_rseg_of_hi {Q : List V} (hnd : Q.Nodup) (hQ : Q ≠ []) {a len i : ℕ}
    (hi1 : a + len ≤ i) (hi2 : i < a + Q.length) : cycAt Q hQ i ∉ rseg Q hQ a len := by
  intro hx
  obtain ⟨j, hj1, hj2, hEq⟩ := mem_rseg_iff.mp hx
  have := cycAt_inj_of_range hnd hQ (a := a) (len := Q.length) le_rfl j i
    hj1 (by omega) (by omega) hi2 hEq
  omega

lemma notMem_rseg_of_lo {Q : List V} (hnd : Q.Nodup) (hQ : Q ≠ []) {a len i : ℕ}
    (hi1 : i < a) (hi2 : a + len ≤ i + Q.length) : cycAt Q hQ i ∉ rseg Q hQ a len := by
  intro hx
  obtain ⟨j, hj1, hj2, hEq⟩ := mem_rseg_iff.mp hx
  have := cycAt_inj_of_range hnd hQ (a := i) (len := Q.length) le_rfl i j
    le_rfl (by omega) (by omega) (by omega) hEq.symm
  omega

lemma cycAt_adj_succ_of_path {D : Digraph V} {Q : List V} (hQ : D.IsDirectedPath Q)
    {i : ℕ} (hi : i + 1 < Q.length) :
    D.Adj (cycAt Q hQ.ne_nil i) (cycAt Q hQ.ne_nil (i + 1)) := by
  simp only [cycAt, Nat.mod_eq_of_lt (by omega : i < Q.length), Nat.mod_eq_of_lt hi]
  exact List.isChain_iff_getElem.mp hQ.isChain i hi

lemma cycAt_adj_succ_of_cycle {D : Digraph V} {Q : List V} (hQ : D.IsDirectedPath Q)
    (hclose : D.Adj (Q.getLast hQ.ne_nil) (Q.head hQ.ne_nil)) (i : ℕ) :
    D.Adj (cycAt Q hQ.ne_nil i) (cycAt Q hQ.ne_nil (i + 1)) := by
  have hpos := hQ.length_pos
  by_cases hlast : i % Q.length + 1 < Q.length
  · have h1 : 1 < Q.length := by omega
    have hmod : (i + 1) % Q.length = i % Q.length + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hlast]
    simp only [cycAt, hmod]
    exact List.isChain_iff_getElem.mp hQ.isChain (i % Q.length) hlast
  · have him : i % Q.length = Q.length - 1 := by
      have := Nat.mod_lt i hpos
      omega
    have hmod : (i + 1) % Q.length = 0 := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | h1
      · simp [← h1, Nat.mod_one]
      · rw [Nat.add_mod, him, Nat.mod_eq_of_lt h1,
          show Q.length - 1 + 1 = Q.length by omega, Nat.mod_self]
    have hgl : cycAt Q hQ.ne_nil i = Q.getLast hQ.ne_nil := by
      rw [List.getLast_eq_getElem]
      simp only [cycAt, him]
    have hhd : cycAt Q hQ.ne_nil (i + 1) = Q.head hQ.ne_nil := by
      rw [List.head_eq_getElem_zero]
      simp only [cycAt, hmod]
    rw [hgl, hhd]
    exact hclose

lemma isDirectedPathFromTo_rseg_of_path {D : Digraph V} {Q : List V}
    (hQ : D.IsDirectedPath Q) {a len : ℕ} (hlen : 0 < len) (hub : a + len ≤ Q.length) :
    D.IsDirectedPathFromTo (rseg Q hQ.ne_nil a len)
      (cycAt Q hQ.ne_nil a) (cycAt Q hQ.ne_nil (a + len - 1)) := by
  have hne : rseg Q hQ.ne_nil a len ≠ [] := List.ne_nil_of_length_pos (by simp [hlen])
  refine ⟨⟨hne, rseg_nodup hQ.nodup hQ.ne_nil (by omega), ?_⟩, ?_, ?_⟩
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [rseg, List.length_map, List.length_range] at hi
    simp only [rseg, List.getElem_map, List.getElem_range]
    rw [show a + (i + 1) = a + i + 1 by omega]
    exact cycAt_adj_succ_of_path hQ (by omega)
  · cases len with
    | zero => omega
    | succ l => simp [rseg, List.range_succ_eq_map]
  · rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
    simp only [rseg, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
    congr 2
    omega

lemma isDirectedPathFromTo_rseg_of_cycle {D : Digraph V} {Q : List V}
    (hQ : D.IsDirectedPath Q) (hclose : D.Adj (Q.getLast hQ.ne_nil) (Q.head hQ.ne_nil))
    {a len : ℕ} (hlen : 0 < len) (hub : len ≤ Q.length) :
    D.IsDirectedPathFromTo (rseg Q hQ.ne_nil a len)
      (cycAt Q hQ.ne_nil a) (cycAt Q hQ.ne_nil (a + len - 1)) := by
  have hne : rseg Q hQ.ne_nil a len ≠ [] := List.ne_nil_of_length_pos (by simp [hlen])
  refine ⟨⟨hne, rseg_nodup hQ.nodup hQ.ne_nil hub, ?_⟩, ?_, ?_⟩
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [rseg, List.length_map, List.length_range] at hi
    simp only [rseg, List.getElem_map, List.getElem_range]
    rw [show a + (i + 1) = a + i + 1 by omega]
    exact cycAt_adj_succ_of_cycle hQ hclose _
  · cases len with
    | zero => omega
    | succ l => simp [rseg, List.range_succ_eq_map]
  · rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
    simp only [rseg, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
    congr 2
    omega

lemma isDirectedPathFromTo_singleton (D : Digraph V) (x : V) :
    D.IsDirectedPathFromTo [x] x x :=
  ⟨D.isDirectedPath_singleton x, rfl, rfl⟩

lemma isDirectedPathFromTo_pair {D : Digraph V} (hD : D.IsOriented) {x y : V}
    (hxy : D.Adj x y) : D.IsDirectedPathFromTo [x, y] x y := by
  have hne : x ≠ y := hD.isLoopless.ne_of_adj hxy
  refine ⟨⟨by simp, by simp [hne], ?_⟩, rfl, rfl⟩
  exact List.isChain_cons_cons.mpr ⟨hxy, List.isChain_singleton y⟩

lemma isDirectedPathFromTo_triple {D : Digraph V} (hD : D.IsOriented) {x y z : V}
    (hxy : D.Adj x y) (hyz : D.Adj y z) : D.IsDirectedPathFromTo [x, y, z] x z := by
  have h1 : x ≠ y := hD.isLoopless.ne_of_adj hxy
  have h2 : y ≠ z := hD.isLoopless.ne_of_adj hyz
  have h3 : x ≠ z := fun h ↦ hD hxy (h ▸ hyz)
  refine ⟨⟨by simp, by simp [h1, h2, h3], ?_⟩, rfl, rfl⟩
  exact List.isChain_cons_cons.mpr
    ⟨hxy, List.isChain_cons_cons.mpr ⟨hyz, List.isChain_singleton z⟩⟩

lemma isDirectedPathFromTo_four {D : Digraph V} (hD : D.IsOriented) (hm3 : IsMFree D 3)
    {z₁ z₂ z₃ z₄ : V} (h12 : D.Adj z₁ z₂) (h23 : D.Adj z₂ z₃) (h34 : D.Adj z₃ z₄) :
    D.IsDirectedPathFromTo [z₁, z₂, z₃, z₄] z₁ z₄ := by
  have hne12 : z₁ ≠ z₂ := hD.isLoopless.ne_of_adj h12
  have hne23 : z₂ ≠ z₃ := hD.isLoopless.ne_of_adj h23
  have hne34 : z₃ ≠ z₄ := hD.isLoopless.ne_of_adj h34
  have hne13 : z₁ ≠ z₃ := fun h ↦ hD h12 (h ▸ h23)
  have hne24 : z₂ ≠ z₄ := fun h ↦ hD h23 (h ▸ h34)
  have hne14 : z₁ ≠ z₄ := by
    intro h
    subst h
    have hp := isDirectedPathFromTo_triple hD h12 h23
    exact hm3 ⟨[z₁, z₂, z₃], ⟨hp.1.ne_nil, hp.1.nodup, hp.1.isChain, by simpa using h34⟩, by simp⟩
  refine ⟨⟨by simp, by simp [hne12, hne13, hne14, hne23, hne24, hne34], ?_⟩, rfl, rfl⟩
  exact List.isChain_cons_cons.mpr ⟨h12,
    List.isChain_cons_cons.mpr ⟨h23, List.isChain_cons_cons.mpr ⟨h34, List.isChain_singleton z₄⟩⟩⟩

lemma isDirectedPathFromTo_append {D : Digraph V} {L₁ L₂ : List V} {a b c d : V}
    (h₁ : D.IsDirectedPathFromTo L₁ a b) (h₂ : D.IsDirectedPathFromTo L₂ c d)
    (hbc : D.Adj b c) (hdisj : List.Disjoint L₁ L₂) :
    D.IsDirectedPathFromTo (L₁ ++ L₂) a d := by
  refine ⟨⟨List.append_ne_nil_of_left_ne_nil h₁.1.ne_nil L₂,
    List.nodup_append.mpr ⟨h₁.1.nodup, h₂.1.nodup, List.disjoint_iff_ne.mp hdisj⟩, ?_⟩, ?_, ?_⟩
  · rw [List.isChain_append]
    refine ⟨h₁.1.isChain, h₂.1.isChain, fun x hx y hy ↦ ?_⟩
    have hx' : x = b := by simpa [h₁.2.2] using hx.symm
    have hy' : y = c := by simpa [h₂.2.1] using hy.symm
    rw [hx', hy']
    exact hbc
  · rw [List.head?_append_of_ne_nil _ h₁.1.ne_nil, h₁.2.1]
  · rw [List.getLast?_append_of_ne_nil _ h₂.1.ne_nil, h₂.2.2]

lemma false_of_isDirectedPathFromTo_antiTrans {D : Digraph V} {k : ℕ}
    (hant : IsKAntiTransitive D k) {L : List V} {a b : V}
    (hL : D.IsDirectedPathFromTo L a b) (hlen : L.length = k + 1) (hab : D.Adj a b) :
    False :=
  hant.not_adj_of_path hL hlen hab

lemma false_of_isDirectedPathFromTo_isMFree {D : Digraph V} {m : ℕ}
    (hmfree : IsMFree D m) {L : List V} {a b : V}
    (hL : D.IsDirectedPathFromTo L a b) (hlen : L.length ≤ m) (hba : D.Adj b a) :
    False := by
  have hhead : L.head hL.1.ne_nil = a := by
    simpa [List.head?_eq_some_head hL.1.ne_nil] using hL.2.1
  have hlast : L.getLast hL.1.ne_nil = b := by
    simpa [List.getLast?_eq_some_getLast hL.1.ne_nil] using hL.2.2
  exact hmfree ⟨L, ⟨hL.1.ne_nil, hL.1.nodup, hL.1.isChain, by rwa [hhead, hlast]⟩, hlen⟩

lemma false_of_longer_path_in_R {D : Digraph V} {R : Set V} {n : ℕ}
    (hmax : ∀ Q : List V, D.IsDirectedPath Q → (∀ x ∈ Q, x ∈ R) → Q.length ≤ n)
    {L : List V} {a b : V} (hL : D.IsDirectedPathFromTo L a b)
    (hLR : ∀ x ∈ L, x ∈ R) (hlen : n < L.length) :
    False := by
  have := hmax L hL.1 hLR
  omega

lemma contra_antiTrans_R_Z {D : Digraph V} {k : ℕ} (hant : IsKAntiTransitive D k) {R : Set V}
    {L₁ L₂ : List V} {a b z₁ z₂ : V}
    (h₁ : D.IsDirectedPathFromTo L₁ a b) (h₂ : D.IsDirectedPathFromTo L₂ z₁ z₂)
    (hbz : D.Adj b z₁) (hLR : ∀ x ∈ L₁, x ∈ R) (hZR : ∀ z ∈ L₂, z ∉ R)
    (hlen : L₁.length + L₂.length = k + 1) (haz : D.Adj a z₂) : False := by
  have hL := isDirectedPathFromTo_append h₁ h₂ hbz fun x hx1 hx2 ↦ hZR x hx2 (hLR x hx1)
  exact false_of_isDirectedPathFromTo_antiTrans hant hL (by simpa using hlen) haz

lemma contra_antiTrans_v_Z_R {D : Digraph V} (hD : D.IsOriented) {k : ℕ}
    (hant : IsKAntiTransitive D k) {v : V} {Z L₂ : List V} {z₁ z₂ c d : V}
    (hZ : D.IsDirectedPathFromTo Z z₁ z₂) (h₂ : D.IsDirectedPathFromTo L₂ c d)
    (hvz₁ : D.Adj v z₁) (hzc : D.Adj z₂ c)
    (hZR : ∀ z ∈ Z, z ∉ D.outNeighborSet v)
    (hZv : ∀ z ∈ Z, z ≠ v)
    (hLR : ∀ x ∈ L₂, x ∈ D.outNeighborSet v)
    (hlen : 1 + Z.length + L₂.length = k + 1) (hvd : D.Adj v d) : False := by
  have hvZ := isDirectedPathFromTo_append (isDirectedPathFromTo_singleton D v) hZ hvz₁
    fun x hx1 hx2 ↦ hZv x hx2 (List.mem_singleton.mp hx1)
  have hdisj : List.Disjoint ([v] ++ Z) L₂ := fun x hx1 hx2 ↦ by
    rcases List.mem_append.mp hx1 with hxv | hxZ
    · exact hD.isLoopless.not_adj_self v ((List.mem_singleton.mp hxv) ▸ hLR x hx2)
    · exact hZR x hxZ (hLR x hx2)
  have hL := isDirectedPathFromTo_append hvZ h₂ hzc hdisj
  have hlen' : (([v] ++ Z) ++ L₂).length = k + 1 := by simp; omega
  exact false_of_isDirectedPathFromTo_antiTrans hant hL hlen' hvd

lemma contra_antiTrans_v_R_Z {D : Digraph V} (hD : D.IsOriented) {k : ℕ}
    (hant : IsKAntiTransitive D k) {v : V} {L₁ Z : List V} {a b z₁ z₂ : V}
    (h₁ : D.IsDirectedPathFromTo L₁ a b) (hZ : D.IsDirectedPathFromTo Z z₁ z₂)
    (hva : D.Adj v a) (hbz : D.Adj b z₁)
    (hLR : ∀ x ∈ L₁, x ∈ D.outNeighborSet v)
    (hZR : ∀ z ∈ Z, z ∉ D.outNeighborSet v)
    (hZv : ∀ z ∈ Z, z ≠ v)
    (hlen : 1 + L₁.length + Z.length = k + 1) (hvz₂ : D.Adj v z₂) : False := by
  have hvR := isDirectedPathFromTo_append (isDirectedPathFromTo_singleton D v) h₁ hva
    fun x hx1 hx2 ↦ hD.isLoopless.not_adj_self v ((List.mem_singleton.mp hx1) ▸ hLR x hx2)
  have hdisj : List.Disjoint ([v] ++ L₁) Z := fun x hx1 hx2 ↦ by
    rcases List.mem_append.mp hx1 with hxv | hxR
    · exact hZv x hx2 (List.mem_singleton.mp hxv)
    · exact hZR x hx2 (hLR x hxR)
  have hL := isDirectedPathFromTo_append hvR hZ hbz hdisj
  have hlen' : (([v] ++ L₁) ++ Z).length = k + 1 := by simp; omega
  exact false_of_isDirectedPathFromTo_antiTrans hant hL hlen' hvz₂

lemma contra_antiTrans_v_R_Z_R {D : Digraph V} (hD : D.IsOriented) {k : ℕ}
    (hant : IsKAntiTransitive D k) {v : V} {L₁ Z L₂ : List V} {a b z₁ z₂ c d : V}
    (h₁ : D.IsDirectedPathFromTo L₁ a b) (hZ : D.IsDirectedPathFromTo Z z₁ z₂)
    (h₂ : D.IsDirectedPathFromTo L₂ c d)
    (hva : D.Adj v a) (hbz : D.Adj b z₁) (hzc : D.Adj z₂ c)
    (hLR₁ : ∀ x ∈ L₁, x ∈ D.outNeighborSet v)
    (hLR₂ : ∀ x ∈ L₂, x ∈ D.outNeighborSet v)
    (hZR : ∀ z ∈ Z, z ∉ D.outNeighborSet v)
    (hZv : ∀ z ∈ Z, z ≠ v)
    (hdisj12 : List.Disjoint L₁ L₂)
    (hlen : 1 + L₁.length + Z.length + L₂.length = k + 1) (hvd : D.Adj v d) : False := by
  have hvR := isDirectedPathFromTo_append (isDirectedPathFromTo_singleton D v) h₁ hva
    fun x hx1 hx2 ↦ hD.isLoopless.not_adj_self v ((List.mem_singleton.mp hx1) ▸ hLR₁ x hx2)
  have hvRZ := isDirectedPathFromTo_append hvR hZ hbz fun x hx1 hx2 ↦ by
    rcases List.mem_append.mp hx1 with hxv | hxR
    · exact hZv x hx2 (List.mem_singleton.mp hxv)
    · exact hZR x hx2 (hLR₁ x hxR)
  have hdisj : List.Disjoint (([v] ++ L₁) ++ Z) L₂ := fun x hx1 hx2 ↦ by
    rcases List.mem_append.mp hx1 with hx1' | hxZ
    · rcases List.mem_append.mp hx1' with hxv | hxR
      · exact hD.isLoopless.not_adj_self v ((List.mem_singleton.mp hxv) ▸ hLR₂ x hx2)
      · exact hdisj12 hxR hx2
    · exact hZR x hxZ (hLR₂ x hx2)
  have hL := isDirectedPathFromTo_append hvRZ h₂ hzc hdisj
  have hlen' : ((([v] ++ L₁) ++ Z) ++ L₂).length = k + 1 := by simp; omega
  exact false_of_isDirectedPathFromTo_antiTrans hant hL hlen' hvd

lemma ne_v_of_adj_of_mem_R {D : Digraph V} (hD : D.IsOriented) {v r z : V}
    (hr : r ∈ D.outNeighborSet v) (hrz : D.Adj r z) : z ≠ v :=
  fun h ↦ hD hr (h ▸ hrz)

lemma no_backward_chord_of_isMFree {D : Digraph V} {Q : List V} (hQ : D.IsDirectedPath Q)
    {m : ℕ} (hmfree : IsMFree D m) {i j : ℕ} (hij : i < j) (hj : j < Q.length)
    (hlen : j - i + 1 ≤ m) :
    ¬ D.Adj (cycAt Q hQ.ne_nil j) (cycAt Q hQ.ne_nil i) := by
  intro hadj
  have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := i) (len := j - i + 1)
    (by omega) (by omega)
  rw [show i + (j - i + 1) - 1 = j by omega] at hseg
  exact false_of_isDirectedPathFromTo_isMFree hmfree hseg (by simp [hlen]) hadj

lemma outNeighborIn_last_subset_head_range {D : Digraph V} (hD : D.IsOriented)
    {R : Set V} {Q : List V} (hQ : D.IsDirectedPath Q) (hQR : ∀ x ∈ Q, x ∈ R)
    (hmax : ∀ Q' : List V, D.IsDirectedPath Q' → (∀ x ∈ Q', x ∈ R) → Q'.length ≤ Q.length)
    {m : ℕ} (hmfree : IsMFree D m) (hm : m < Q.length) :
    ∀ w ∈ outNeighborIn D R (cycAt Q hQ.ne_nil (Q.length - 1)),
      ∃ i : ℕ, i < Q.length - m ∧ w = cycAt Q hQ.ne_nil i := by
  intro w ⟨hadj, hwR⟩
  have hgl : Q.getLast hQ.ne_nil = cycAt Q hQ.ne_nil (Q.length - 1) := by
    rw [List.getLast_eq_getElem]
    simp [cycAt, Nat.mod_eq_of_lt (Nat.sub_lt hQ.length_pos one_pos)]
  have hwQ : w ∈ Q := by
    by_contra hw_not
    have hQft : D.IsDirectedPathFromTo Q (Q.head hQ.ne_nil) (Q.getLast hQ.ne_nil) :=
      ⟨hQ, List.head?_eq_some_head hQ.ne_nil, List.getLast?_eq_some_getLast hQ.ne_nil⟩
    have hdisj : List.Disjoint Q [w] := fun x hx1 hx2 ↦ hw_not ((List.mem_singleton.mp hx2) ▸ hx1)
    have hL := isDirectedPathFromTo_append hQft (isDirectedPathFromTo_singleton D w)
      (hgl ▸ hadj) hdisj
    have hLR : ∀ x ∈ Q ++ [w], x ∈ R := fun x hx ↦ by
      rcases List.mem_append.mp hx with hxQ | hxw
      · exact hQR x hxQ
      · exact (List.mem_singleton.mp hxw) ▸ hwR
    exact false_of_longer_path_in_R hmax hL hLR (by simp)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwQ
  have hci : Q[i]'hi = cycAt Q hQ.ne_nil i := by simp [cycAt, Nat.mod_eq_of_lt hi]
  by_cases hil : i = Q.length - 1
  · subst hil
    exact False.elim (hD.isLoopless.not_adj_self _ (hci ▸ hadj))
  · by_cases hrange : i < Q.length - m
    · exact ⟨i, hrange, hci⟩
    · have hij : i < Q.length - 1 := by omega
      have hlen : (Q.length - 1) - i + 1 ≤ m := by omega
      exact False.elim (no_backward_chord_of_isMFree hQ hmfree hij (by omega) hlen (hci ▸ hadj))

lemma outNeighborIn_cycle_subset {D : Digraph V} (hD : D.IsOriented)
    {R : Set V} {Q : List V} (hQ : D.IsDirectedPath Q) (hQR : ∀ x ∈ Q, x ∈ R)
    (hmax : ∀ Q' : List V, D.IsDirectedPath Q' → (∀ x ∈ Q', x ∈ R) → Q'.length ≤ Q.length)
    {m d : ℕ} (hmfree : IsMFree D m) (hm_pos : 0 < m) (hQlen : Q.length = m + d)
    (hclose : D.Adj (Q.getLast hQ.ne_nil) (Q.head hQ.ne_nil)) (i : ℕ) :
    ∀ w ∈ outNeighborIn D R (cycAt Q hQ.ne_nil i),
      ∃ s : ℕ, 1 ≤ s ∧ s ≤ d ∧ w = cycAt Q hQ.ne_nil (i + s) := by
  intro w ⟨hadj, hwR⟩
  have hseg := isDirectedPathFromTo_rseg_of_cycle hQ hclose (a := i + 1) hQ.length_pos le_rfl
  have hr_eq : cycAt Q hQ.ne_nil (i + 1 + Q.length - 1) = cycAt Q hQ.ne_nil i := by
    rw [show i + 1 + Q.length - 1 = i + Q.length by omega, cycAt_add_length]
  rw [hr_eq] at hseg
  have hw_seg : w ∈ rseg Q hQ.ne_nil (i + 1) Q.length := by
    by_contra hw_not
    have hdisj : List.Disjoint (rseg Q hQ.ne_nil (i + 1) Q.length) [w] := fun x hx1 hx2 ↦
      hw_not ((List.mem_singleton.mp hx2) ▸ hx1)
    have hL := isDirectedPathFromTo_append hseg (isDirectedPathFromTo_singleton D w) hadj hdisj
    have hLR : ∀ x ∈ rseg Q hQ.ne_nil (i + 1) Q.length ++ [w], x ∈ R := fun x hx ↦ by
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact mem_R_of_mem_rseg hQR hx1
      · exact (List.mem_singleton.mp hx2) ▸ hwR
    exact false_of_longer_path_in_R hmax hL hLR (by simp)
  obtain ⟨j, hj1, hj2, hj_eq⟩ := mem_rseg_iff.mp hw_seg
  let s : ℕ := j - i
  have hs1 : 1 ≤ s := by omega
  by_cases hsq : s = Q.length
  · have hwi : w = cycAt Q hQ.ne_nil i := by
      rw [← hj_eq, show j = i + Q.length by omega, cycAt_add_length]
    exact False.elim (hD.isLoopless.not_adj_self _ (hwi ▸ hadj))
  · by_cases hsd : s ≤ d
    · refine ⟨s, hs1, hsd, ?_⟩
      rw [← hj_eq, show i + s = j by omega]
    · have hlen_pos : 0 < Q.length - s + 1 := by omega
      have hlen_le : Q.length - s + 1 ≤ Q.length := by omega
      have hlen_m : Q.length - s + 1 ≤ m := by omega
      have hcyc := isDirectedPathFromTo_rseg_of_cycle hQ hclose (a := j) hlen_pos hlen_le
      have hlast_eq : cycAt Q hQ.ne_nil (j + (Q.length - s + 1) - 1) = cycAt Q hQ.ne_nil i := by
        rw [show j + (Q.length - s + 1) - 1 = i + Q.length by omega, cycAt_add_length]
      rw [hj_eq, hlast_eq] at hcyc
      exact False.elim (false_of_isDirectedPathFromTo_isMFree hmfree hcyc (by simp [hlen_m]) hadj)

lemma exists_longest_path_in_R [Finite V] {D : Digraph V} (R : Set V) (hR : R.Nonempty) :
    ∃ Q : List V, D.IsDirectedPath Q ∧ (∀ x ∈ Q, x ∈ R) ∧
      ∀ Q' : List V, D.IsDirectedPath Q' → (∀ x ∈ Q', x ∈ R) → Q'.length ≤ Q.length := by
  have : Nonempty R := hR.to_subtype
  obtain ⟨P, hP, hPmax⟩ := exists_longest_isDirectedPath (D.induce R)
  refine ⟨P.map Subtype.val, hP.map_subtypeVal, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact y.2
  · intro Q' hQ' hQ'R
    let P' : List R := Q'.attach.map fun x ↦ ⟨x.1, hQ'R x.1 x.2⟩
    have hP'_map : P'.map Subtype.val = Q' := by
      simp [P', List.map_attach_eq_pmap]
    have hP'_path : (D.induce R).IsDirectedPath P' := by
      refine ⟨?_, ?_, ?_⟩
      · intro hnil
        have : P'.map Subtype.val = [] := by simp [hnil]
        rw [hP'_map] at this
        exact hQ'.ne_nil this
      · refine List.Nodup.of_map Subtype.val ?_
        rw [hP'_map]
        exact hQ'.nodup
      · have hc := hQ'.isChain
        rw [← hP'_map, List.isChain_map] at hc
        exact hc.imp fun _ _ h ↦ Digraph.induce_adj.mpr h
    have hle := hPmax P' hP'_path
    have hlen : P'.length = Q'.length := by simp [P']
    simpa [hlen] using hle

end PathAndCycleBuilders

section CaseOne

variable {V : Type*}

/-- **Case 1 (`\label{t.main}`, `\ell = m`)**: settles Section 3 when a longest directed path in
`D[N^+(v)]` has length `m`. -/
lemma case_one_seymour [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    {k m : ℕ} (hm3 : 3 ≤ m) (hk : k = m + 4)
    (hant : IsKAntiTransitive D k) (hmfree : IsMFree D m)
    {v : V} (hv : D.outDegree v = D.minOutDegree)
    (hvv : D.secondOutDegree v ≤ D.minOutDegree - 1)
    (hδ : 7 ≤ D.minOutDegree)
    (hsink : ∀ r ∈ D.outNeighborSet v, 1 ≤ outDegreeIn D (D.outNeighborSet v) r)
    {Q : List V} (hQ : D.IsDirectedPath Q) (hQR : ∀ x ∈ Q, x ∈ D.outNeighborSet v)
    (hQmax : ∀ Q' : List V, D.IsDirectedPath Q' → (∀ x ∈ Q', x ∈ D.outNeighborSet v) →
      Q'.length ≤ Q.length)
    (hQlen : Q.length = m + 1) :
    HasSeymourVertex D := by
  let R : Set V := D.outNeighborSet v
  let r : ℕ → V := cycAt Q hQ.ne_nil
  have hrR : ∀ i, r i ∈ R := fun i ↦ cycAt_mem_R hQ.ne_nil hQR i
  have hrm_sub : outNeighborIn D R (r m) ⊆ {r 0} := by
    intro w hw
    have hrm_eq : r m = cycAt Q hQ.ne_nil (Q.length - 1) := by simp [r, hQlen]
    rw [hrm_eq] at hw
    obtain ⟨i, hi, rfl⟩ := outNeighborIn_last_subset_head_range hD hQ hQR hQmax hmfree
      (by omega) w hw
    have hi0 : i = 0 := by omega
    subst hi0
    rfl
  obtain ⟨_, _, hrm_r0⟩ := outNeighborIn_eq_singleton_of_subset hrm_sub (hsink (r m) (hrR m))
  have hclose : D.Adj (Q.getLast hQ.ne_nil) (Q.head hQ.ne_nil) := by
    rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
    have h1 : Q[Q.length - 1]'(Nat.sub_lt hQ.length_pos one_pos) = r m := by
      simp [r, cycAt, hQlen]
    have h2 : Q[0]'hQ.length_pos = r 0 := by simp [r, cycAt]
    rw [h1, h2]
    exact hrm_r0
  have hsub_all : ∀ i, outNeighborIn D R (r i) ⊆ {r (i + 1)} := by
    intro i w hw
    obtain ⟨s, hs1, hs2, hEq⟩ := outNeighborIn_cycle_subset hD hQ hQR hQmax hmfree
      (by omega) hQlen hclose i w hw
    have hs_eq : s = 1 := by omega
    subst hs_eq
    exact hEq
  have hdeg_all : ∀ i, outDegreeIn D R (r i) = 1 := fun i ↦
    (outNeighborIn_eq_singleton_of_subset (hsub_all i) (hsink (r i) (hrR i))).2.1
  have hcompl_eq : ∀ i, outNeighborCompl D R (r i) = D.secondOutNeighborSet v := by
    intro i
    apply Set.eq_of_subset_of_ncard_le
      (outNeighborCompl_subset_secondOutNeighborSet hD (hrR i)) _ (Set.toFinite _)
    have h1 := (outDegree_eq_of_outDegreeIn_eq_one hD hv hvv (hrR i) (hdeg_all i)).2
    rw [outDegreeCompl_def, outNeighborCompl_def] at h1
    rw [← D.secondOutDegree_def]
    omega
  let X : Set V := D.secondOutNeighborSet v
  have hXeq_m : outNeighborCompl D R (r m) = X := hcompl_eq m
  have hXeq_0 : outNeighborCompl D R (r 0) = X := hcompl_eq 0
  have hX_nc : X.ncard = D.minOutDegree - 1 := by
    have h1 := (outDegree_eq_of_outDegreeIn_eq_one hD hv hvv (hrR m) (hdeg_all m)).2
    rw [outDegreeCompl_def] at h1
    rwa [hXeq_m] at h1
  have hX_ne : X.Nonempty := (Set.ncard_pos (Set.toFinite X)).mp (by omega)
  by_cases hsinkX : ∃ z ∈ X, ∀ w ∈ X, ¬ D.Adj z w
  · obtain ⟨z, hzX, hno⟩ := hsinkX
    have hrm_z : D.Adj (r m) z := (hXeq_m.symm ▸ hzX).1
    have hr0_z : D.Adj (r 0) z := (hXeq_0.symm ▸ hzX).1
    have hnot_next : ¬ D.Adj z (r (m + 1)) := by
      have hr_eq : r (m + 1) = r 0 := by
        simpa [r, hQlen] using cycAt_add_length Q hQ.ne_nil 0
      rw [hr_eq]
      exact hD hr0_z
    have hno_all : ∀ w, D.Adj (r m) w → ¬ D.Adj z w :=
      no_out_of_subset_singleton (hsub_all m) hnot_next (by rwa [hXeq_m])
    have hdeg_rm : D.outDegree (r m) ≤ D.minOutDegree :=
      (outDegree_eq_of_outDegreeIn_eq_one hD hv hvv (hrR m) (hdeg_all m)).1.le
    exact ⟨r m, isSeymourVertex_of_adj_no_out hD hrm_z hdeg_rm hno_all⟩
  · push Not at hsinkX
    obtain ⟨z₁, hz₁⟩ := hX_ne
    obtain ⟨z₂, hz₂, h12⟩ := hsinkX z₁ hz₁
    obtain ⟨z₃, hz₃, h23⟩ := hsinkX z₂ hz₂
    obtain ⟨z₄, hz₄, h34⟩ := hsinkX z₃ hz₃
    have hZ := isDirectedPathFromTo_four hD (hmfree.mono (by omega)) h12 h23 h34
    have hB := isDirectedPathFromTo_rseg_of_path hQ (a := 0) (len := m + 1) (by omega) (by omega)
    rw [show 0 + (m + 1) - 1 = m by omega] at hB
    have hZ_notR : ∀ z ∈ [z₁, z₂, z₃, z₄], z ∉ R := fun z hz ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      exacts [(hXeq_m.symm ▸ hz₁).2, (hXeq_m.symm ▸ hz₂).2,
        (hXeq_m.symm ▸ hz₃).2, (hXeq_m.symm ▸ hz₄).2]
    exact False.elim (contra_antiTrans_R_Z hant hB hZ (hXeq_m.symm ▸ hz₁).1
      (fun x hx ↦ mem_R_of_mem_rseg hQR hx) hZ_notR (by simp; omega) (hXeq_0.symm ▸ hz₄).1)

end CaseOne

section CaseTwo

variable {V : Type*}

private lemma case_two_one_seymour [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    {k m : ℕ} (hm3 : 3 ≤ m) (hk : k = m + 4)
    (hant : IsKAntiTransitive D k) (hmfree : IsMFree D m)
    {v : V} (hv : D.outDegree v = D.minOutDegree)
    (hvv : D.secondOutDegree v ≤ D.minOutDegree - 1)
    (hδ : 7 ≤ D.minOutDegree)
    (hsink : ∀ r ∈ D.outNeighborSet v, 1 ≤ outDegreeIn D (D.outNeighborSet v) r)
    {Q : List V} (hQ : D.IsDirectedPath Q) (hQR : ∀ x ∈ Q, x ∈ D.outNeighborSet v)
    (hQmax : ∀ Q' : List V, D.IsDirectedPath Q' → (∀ x ∈ Q', x ∈ D.outNeighborSet v) →
      Q'.length ≤ Q.length)
    (hQlen : Q.length = m + 2)
    (hclose : D.Adj (Q.getLast hQ.ne_nil) (Q.head hQ.ne_nil)) :
    HasSeymourVertex D := by
  let R : Set V := D.outNeighborSet v
  let r₀ : ℕ → V := cycAt Q hQ.ne_nil
  have hr₀R : ∀ i, r₀ i ∈ R := fun i ↦ cycAt_mem_R hQ.ne_nil hQR i
  have hsub₀ : ∀ i, outNeighborIn D R (r₀ i) ⊆ {r₀ (i + 1), r₀ (i + 2)} := by
    intro i w hw
    obtain ⟨s, hs1, hs2, hEq⟩ := outNeighborIn_cycle_subset hD hQ hQR hQmax hmfree
      (by omega) hQlen hclose i w hw
    rcases (by omega : s = 1 ∨ s = 2) with rfl | rfl
    · exact .inl hEq
    · exact .inr hEq
  have hdeg₀ : ∀ i, outDegreeIn D R (r₀ i) ≤ 2 := fun i ↦
    outDegreeIn_le_two_of_subset_pair (hsub₀ i)
  have hex_one : ∃ i < m + 2, outDegreeIn D R (r₀ i) ≤ 1 := by
    by_contra hnone
    push Not at hnone
    have hadj1 : ∀ i, D.Adj (r₀ i) (r₀ (i + 1)) := fun i ↦ cycAt_adj_succ_of_cycle hQ hclose i
    have hadj2 : ∀ i, D.Adj (r₀ i) (r₀ (i + 2)) := fun i ↦ by
      by_contra hnot
      have hsub1 : outNeighborIn D R (r₀ i) ⊆ {r₀ (i + 1)} := fun w hw ↦ by
        rcases hsub₀ i hw with rfl | rfl
        · exact Set.mem_singleton _
        · exact False.elim (hnot hw.1)
      have hle1 := outDegreeIn_le_one_of_subset_singleton hsub1
      have hge2 := hnone (i % (m + 2)) (Nat.mod_lt _ (by omega))
      have hmod_eq : r₀ (i % (m + 2)) = r₀ i := by simp [r₀, cycAt, hQlen]
      rw [hmod_eq] at hge2
      omega
    have hfront := isDirectedPathFromTo_pair hD (hadj2 0)
    have hback := isDirectedPathFromTo_rseg_of_cycle hQ hclose (a := 4) (len := m - 2)
      (by omega) (by omega)
    rw [show 4 + (m - 2) - 1 = m + 1 by omega] at hback
    have hdisj : List.Disjoint [r₀ 0, r₀ 2] (rseg Q hQ.ne_nil 4 (m - 2)) := by
      intro x hx1 hx2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1
      rcases hx1 with rfl | rfl
      · exact notMem_rseg_of_lo hQ.nodup hQ.ne_nil (a := 4) (len := m - 2) (i := 0)
          (by omega) (by omega) hx2
      · exact notMem_rseg_of_lo hQ.nodup hQ.ne_nil (a := 4) (len := m - 2) (i := 2)
          (by omega) (by omega) hx2
    have hcyc := isDirectedPathFromTo_append hfront hback (hadj2 2) hdisj
    have hclose_m : D.Adj (r₀ (m + 1)) (r₀ 0) := by
      have h0_eq : r₀ (m + 1 + 1) = r₀ 0 := by
        simpa [r₀, hQlen] using cycAt_add_length Q hQ.ne_nil 0
      rw [← h0_eq]
      exact hadj1 (m + 1)
    exact false_of_isDirectedPathFromTo_isMFree hmfree hcyc (by simp; omega) hclose_m
  obtain ⟨i₀, hi₀, hi₀_le⟩ := hex_one
  let r : ℕ → V := fun j ↦ r₀ (j + i₀ + 1)
  have hrR : ∀ j, r j ∈ R := fun j ↦ hr₀R _
  have hr_per : ∀ j, r (j + (m + 2)) = r j := fun j ↦ by
    simp [r, r₀, cycAt, hQlen, show j + (m + 2) + i₀ + 1 = j + i₀ + 1 + (m + 2) by omega]
  have hsub_all : ∀ j, outNeighborIn D R (r j) ⊆ {r (j + 1), r (j + 2)} := fun j ↦ by
    have h1 : j + 1 + i₀ + 1 = (j + i₀ + 1) + 1 := by omega
    have h2 : j + 2 + i₀ + 1 = (j + i₀ + 1) + 2 := by omega
    simpa [r, h1, h2] using hsub₀ (j + i₀ + 1)
  have hdeg_all : ∀ j, outDegreeIn D R (r j) ≤ 2 := fun j ↦ hdeg₀ (j + i₀ + 1)
  have hsub_last : outNeighborIn D R (r (m + 1)) ⊆ {r 0} := by
    have hrm1_eq : r (m + 1) = r₀ i₀ := by
      simp [r, r₀, cycAt, hQlen, show m + 1 + i₀ + 1 = i₀ + (m + 2) by omega]
    have hle1 : outDegreeIn D R (r (m + 1)) ≤ 1 := hrm1_eq ▸ hi₀_le
    have hr0_eq : r (m + 1 + 1) = r 0 := by simpa [Nat.add_assoc] using hr_per 0
    have hr2_eq : r (m + 1 + 2) = r 1 := by
      simpa [show m + 1 + 2 = 1 + (m + 2) by omega] using hr_per 1
    have h0 : D.Adj (r (m + 1)) (r 0) := by
      rw [← hr0_eq]
      simpa [r, r₀, show m + 1 + 1 + i₀ + 1 = m + 1 + i₀ + 1 + 1 by omega] using
        cycAt_adj_succ_of_cycle hQ hclose (m + 1 + i₀ + 1)
    intro w hw
    rcases hsub_all (m + 1) hw with h1 | h2
    · exact h1.trans hr0_eq
    · exfalso
      have h12 : ({r 0, r 1} : Set V) ⊆ outNeighborIn D R (r (m + 1)) := by
        intro x hx
        rcases hx with rfl | rfl
        · exact ⟨h0, hrR 0⟩
        · exact ⟨(h2.trans hr2_eq) ▸ hw.1, hrR 1⟩
      have hne : r 0 ≠ r 1 := by
        change r₀ (0 + i₀ + 1) ≠ r₀ (1 + i₀ + 1)
        exact cycAt_ne_of_lt hQ.nodup hQ.ne_nil (i := 0 + i₀ + 1) (j := 1 + i₀ + 1)
          (by omega) (by omega)
      have hnc := Set.ncard_le_ncard h12 (Set.toFinite _)
      rw [Set.ncard_pair hne, ← outDegreeIn_def] at hnc
      omega
  obtain ⟨_, hdeg_in_last, hlast_r0⟩ :=
    outNeighborIn_eq_singleton_of_subset hsub_last (hsink (r (m + 1)) (hrR (m + 1)))
  have hdeg_last : D.outDegree (r (m + 1)) = D.minOutDegree :=
    (outDegree_eq_of_outDegreeIn_eq_one hD hv hvv (hrR (m + 1)) hdeg_in_last).1
  obtain ⟨z₁, hz₁⟩ := exists_commonOutCompl_three hD hv hvv (hrR 1) (hrR m) (hrR (m + 1)) (by
    change outDegreeIn D R (r 1) + outDegreeIn D R (r m) + outDegreeIn D R (r (m + 1)) ≤
      D.minOutDegree + 1
    have h1 := hdeg_all 1
    have h2 := hdeg_all m
    omega)
  have hz₁_1 : z₁ ∈ outNeighborCompl D R (r 1) := hz₁.1.1
  have hz₁_m : z₁ ∈ outNeighborCompl D R (r m) := hz₁.1.2
  have hz₁_last : z₁ ∈ outNeighborCompl D R (r (m + 1)) := hz₁.2
  have hr0_r1 : D.Adj (r 0) (r 1) := by
    have hadj := cycAt_adj_succ_of_cycle hQ hclose (i₀ + 1)
    simpa [r, r₀, show 0 + i₀ + 1 = i₀ + 1 by omega,
      show 1 + i₀ + 1 = i₀ + 1 + 1 by omega] using hadj
  have hne_10 : r 1 ≠ r 0 := (hD.isLoopless.ne_of_adj hr0_r1).symm
  have hr1_2nd : r 1 ∈ D.secondOutNeighborSet (r (m + 1)) :=
    secondOutNeighbor_of_subset_singleton hD hlast_r0 hr0_r1 (hrR 1) hne_10 hsub_last
  by_cases hle1 : (D.outNeighborSet z₁ ∩ D.outNeighborSet (r (m + 1))).ncard ≤ 1
  · exact ⟨r (m + 1), isSeymourVertex_of_adj_le_one_singleton hD hz₁_last.1 hdeg_last.le hle1
      hr1_2nd (hD hz₁_1.1)⟩
  · obtain ⟨z₂, hz₂, h12⟩ := exists_compl_adj_of_inter_ge_two_singleton hsub_last hle1
    have hB : D.IsDirectedPathFromTo (rseg Q hQ.ne_nil (i₀ + 1) (m + 1)) (r 0) (r m) := by
      simpa [r, r₀, show i₀ + 1 + (m + 1) - 1 = m + i₀ + 1 by omega] using
        isDirectedPathFromTo_rseg_of_cycle hQ hclose (a := i₀ + 1) (len := m + 1)
          (by omega) (by omega)
    have hlast_not : r (m + 1) ∉ rseg Q hQ.ne_nil (i₀ + 1) (m + 1) :=
      notMem_rseg_of_hi hQ.nodup hQ.ne_nil (a := i₀ + 1) (len := m + 1)
        (i := m + 1 + i₀ + 1) (by omega) (by omega)
    have hB_mem : ∀ x ∈ rseg Q hQ.ne_nil (i₀ + 1) (m + 1), x ∈ R := fun _ hx ↦
      mem_R_of_mem_rseg hQR hx
    have hz₂_no : ∀ z₃ ∈ outNeighborCompl D R (r (m + 1)), ¬ D.Adj z₂ z₃ := by
      intro z₃ hz₃ h23
      have hRpart := isDirectedPathFromTo_append
        (isDirectedPathFromTo_singleton D (r (m + 1))) hB hlast_r0
        (fun _ hx1 hx2 ↦ hlast_not ((List.mem_singleton.mp hx1) ▸ hx2))
      have hZ := isDirectedPathFromTo_triple hD h12 h23
      have hZ_notR : ∀ z ∈ [z₁, z₂, z₃], z ∉ R := fun z hz ↦ by
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hz₁_last.2
        · rcases List.mem_cons.mp hz' with rfl | hz''
          · exact hz₂.2
          · exact (List.mem_singleton.mp hz'') ▸ hz₃.2
      have hR_mem : ∀ x ∈ [r (m + 1)] ++ rseg Q hQ.ne_nil (i₀ + 1) (m + 1), x ∈ R := fun x hx ↦ by
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact (List.mem_singleton.mp hx1) ▸ hrR (m + 1)
        · exact hB_mem x hx2
      exact contra_antiTrans_R_Z hant hRpart hZ hz₁_m.1 hR_mem hZ_notR
        (by simp; omega) hz₃.1
    have hnot_r0 : ¬ D.Adj z₂ (r 0) := by
      intro h20
      have hZ := isDirectedPathFromTo_pair hD h12
      have hZ_notR : ∀ z ∈ [z₁, z₂], z ∉ R := fun z hz ↦ by
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hz₁_last.2
        · exact (List.mem_singleton.mp hz') ▸ hz₂.2
      have hZ_nev : ∀ z ∈ [z₁, z₂], z ≠ v := fun z hz ↦ by
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact ne_v_of_adj_of_mem_R hD (hrR (m + 1)) hz₁_last.1
        · exact (List.mem_singleton.mp hz') ▸ ne_v_of_adj_of_mem_R hD (hrR (m + 1)) hz₂.1
      have hdisj12 : List.Disjoint [r (m + 1)] (rseg Q hQ.ne_nil (i₀ + 1) (m + 1)) :=
        fun _ hx1 hx2 ↦ hlast_not ((List.mem_singleton.mp hx1) ▸ hx2)
      exact contra_antiTrans_v_R_Z_R hD hant (isDirectedPathFromTo_singleton D (r (m + 1)))
        hZ hB (hrR (m + 1)) hz₁_last.1 h20
        (fun x hx ↦ (List.mem_singleton.mp hx) ▸ hrR (m + 1)) hB_mem hZ_notR hZ_nev
        hdisj12 (by simp; omega) (hrR m)
    exact ⟨r (m + 1), isSeymourVertex_of_adj_no_out hD hz₂.1 hdeg_last.le
      (no_out_of_subset_singleton hsub_last hnot_r0 hz₂_no)⟩

/-- **Claim 3.1**: in Case 2 Subcase 2 (`r_{m+1} ↛ r_0`), if `r_m` has an
out-neighbor `u ∈ R \ Q`, then `r_{m+1}` is a Seymour vertex. -/
lemma claim_three_one [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    {k m : ℕ} (hm3 : 3 ≤ m) (hk : k = m + 4)
    (hant : IsKAntiTransitive D k) (hmfree : IsMFree D m)
    {v : V} (hv : D.outDegree v = D.minOutDegree)
    (hvv : D.secondOutDegree v ≤ D.minOutDegree - 1)
    (hsink : ∀ r ∈ D.outNeighborSet v, 1 ≤ outDegreeIn D (D.outNeighborSet v) r)
    {Q : List V} (hQ : D.IsDirectedPath Q) (hQR : ∀ x ∈ Q, x ∈ D.outNeighborSet v)
    (hQmax : ∀ Q' : List V, D.IsDirectedPath Q' → (∀ x ∈ Q', x ∈ D.outNeighborSet v) →
      Q'.length ≤ Q.length)
    (hQlen : Q.length = m + 2)
    (hsub_last : outNeighborIn D (D.outNeighborSet v) (cycAt Q hQ.ne_nil (m + 1)) ⊆
      {cycAt Q hQ.ne_nil 1})
    (hdeg_in_last : outDegreeIn D (D.outNeighborSet v) (cycAt Q hQ.ne_nil (m + 1)) = 1)
    (hdeg_last : D.outDegree (cycAt Q hQ.ne_nil (m + 1)) = D.minOutDegree)
    {u : V} (huR : u ∈ D.outNeighborSet v) (huQ : u ∉ Q)
    (hmu : D.Adj (cycAt Q hQ.ne_nil m) u) :
    D.IsSeymourVertex (cycAt Q hQ.ne_nil (m + 1)) := by
  let R : Set V := D.outNeighborSet v
  let r : ℕ → V := cycAt Q hQ.ne_nil
  have hrR : ∀ i, r i ∈ R := fun i ↦ cycAt_mem_R hQ.ne_nil hQR i
  have hsub_u : outNeighborIn D R u ⊆ {r 1} := by
    intro w ⟨huw, hwR⟩
    have hwQ : w ∈ Q := by
      by_contra hw_not
      have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := 0) (len := m + 1)
        (by omega) (by omega)
      rw [show 0 + (m + 1) - 1 = m by omega] at hseg
      have hdisj : List.Disjoint (rseg Q hQ.ne_nil 0 (m + 1)) [u, w] := fun x hx1 hx2 ↦ by
        rcases List.mem_cons.mp hx2 with rfl | hx2'
        · exact huQ (mem_Q_of_mem_rseg hx1)
        · exact hw_not ((List.mem_singleton.mp hx2') ▸ mem_Q_of_mem_rseg hx1)
      have hL := isDirectedPathFromTo_append hseg (isDirectedPathFromTo_pair hD huw) hmu hdisj
      have hLR : ∀ x ∈ rseg Q hQ.ne_nil 0 (m + 1) ++ [u, w], x ∈ R := fun x hx ↦ by
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact mem_R_of_mem_rseg hQR hx1
        · rcases List.mem_cons.mp hx2 with rfl | hx2'
          · exact huR
          · exact (List.mem_singleton.mp hx2') ▸ hwR
      exact false_of_longer_path_in_R hQmax hL hLR (by simp; omega)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwQ
    have hci : Q[i]'hi = r i := by simp [r, cycAt, Nat.mod_eq_of_lt hi]
    rw [hci] at huw ⊢
    by_cases hi0 : i = 0
    · subst hi0
      have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := 0) (len := m + 2)
        (by omega) (by omega)
      have hL := isDirectedPathFromTo_append (isDirectedPathFromTo_singleton D u) hseg huw
        fun x hx1 hx2 ↦ huQ ((List.mem_singleton.mp hx1) ▸ mem_Q_of_mem_rseg hx2)
      have hLR : ∀ x ∈ [u] ++ rseg Q hQ.ne_nil 0 (m + 2), x ∈ R := fun x hx ↦ by
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact (List.mem_singleton.mp hx1) ▸ huR
        · exact mem_R_of_mem_rseg hQR hx2
      exact False.elim (false_of_longer_path_in_R hQmax hL hLR (by simp; omega))
    · by_cases him1 : i = m + 1
      · subst him1
        have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := 0) (len := m + 1)
          (by omega) (by omega)
        rw [show 0 + (m + 1) - 1 = m by omega] at hseg
        have hm1_not : r (m + 1) ∉ rseg Q hQ.ne_nil 0 (m + 1) :=
          notMem_rseg_of_hi hQ.nodup hQ.ne_nil (a := 0) (len := m + 1) (i := m + 1)
            (by omega) (by omega)
        have hdisj : List.Disjoint (rseg Q hQ.ne_nil 0 (m + 1)) [u, r (m + 1)] :=
          fun x hx1 hx2 ↦ by
            rcases List.mem_cons.mp hx2 with rfl | hx2'
            · exact huQ (mem_Q_of_mem_rseg hx1)
            · exact hm1_not ((List.mem_singleton.mp hx2') ▸ hx1)
        have hL := isDirectedPathFromTo_append hseg (isDirectedPathFromTo_pair hD huw) hmu hdisj
        have hLR : ∀ x ∈ rseg Q hQ.ne_nil 0 (m + 1) ++ [u, r (m + 1)], x ∈ R := fun x hx ↦ by
          rcases List.mem_append.mp hx with hx1 | hx2
          · exact mem_R_of_mem_rseg hQR hx1
          · rcases List.mem_cons.mp hx2 with rfl | hx2'
            · exact huR
            · exact (List.mem_singleton.mp hx2') ▸ hrR (m + 1)
        exact False.elim (false_of_longer_path_in_R hQmax hL hLR (by simp; omega))
      · by_cases hi1 : i = 1
        · subst hi1; exact Set.mem_singleton _
        · have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := i) (len := m + 1 - i)
            (by omega) (by omega)
          rw [show i + (m + 1 - i) - 1 = m by omega] at hseg
          have hL := isDirectedPathFromTo_append hseg (isDirectedPathFromTo_singleton D u) hmu
            fun x hx1 hx2 ↦ huQ ((List.mem_singleton.mp hx2) ▸ mem_Q_of_mem_rseg hx1)
          exact False.elim (false_of_isDirectedPathFromTo_isMFree hmfree hL (by simp; omega) huw)
  obtain ⟨_, hdeg_in_u, _⟩ := outNeighborIn_eq_singleton_of_subset hsub_u (hsink u huR)
  have hdeg_in_m : outDegreeIn D R (r m) + 2 ≤ D.minOutDegree := by
    have hRcard : R.ncard = D.minOutDegree := by rw [← D.outDegree_def, hv]
    have hne : r (m - 1) ≠ r m :=
      cycAt_ne_of_lt hQ.nodup hQ.ne_nil (i := m - 1) (j := m) (by omega) (by omega)
    have hm1_adj : D.Adj (r (m - 1)) (r m) := by
      have hadj := cycAt_adj_succ_of_path hQ (i := m - 1) (by omega)
      simpa [show m - 1 + 1 = m by omega] using hadj
    have hnot1 : ¬ D.Adj (r m) (r (m - 1)) := hD hm1_adj
    have hnot2 : ¬ D.Adj (r m) (r m) := hD.isLoopless.not_adj_self _
    have hle := outDegreeIn_le_sub_two (hrR (m - 1)) (hrR m) hne hnot1 hnot2
    omega
  obtain ⟨z₁, hz₁⟩ := exists_commonOutCompl_three hD hv hvv (hrR m) (hrR (m + 1)) huR (by
    change outDegreeIn D R (r m) + outDegreeIn D R (r (m + 1)) + outDegreeIn D R u ≤
      D.minOutDegree + 1
    rw [hdeg_in_last, hdeg_in_u]
    omega)
  have hz₁_m : z₁ ∈ outNeighborCompl D R (r m) := hz₁.1.1
  have hz₁_last : z₁ ∈ outNeighborCompl D R (r (m + 1)) := hz₁.1.2
  have hz₁_u : z₁ ∈ outNeighborCompl D R u := hz₁.2
  have hz₁_r2 : ¬ D.Adj z₁ (r 2) := by
    intro h12
    have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := 2) (len := m - 1)
      (by omega) (by omega)
    rw [show 2 + (m - 1) - 1 = m by omega] at hseg
    have hL := isDirectedPathFromTo_append hseg (isDirectedPathFromTo_singleton D z₁) hz₁_m.1
      fun x hx1 hx2 ↦ hz₁_m.2 ((List.mem_singleton.mp hx2) ▸ mem_R_of_mem_rseg hQR hx1)
    exact false_of_isDirectedPathFromTo_isMFree hmfree hL (by simp; omega) h12
  have hlast_r1 : D.Adj (r (m + 1)) (r 1) :=
    (outNeighborIn_eq_singleton_of_subset hsub_last (hsink _ (hrR (m + 1)))).2.2
  have hr1_r2 : D.Adj (r 1) (r 2) := cycAt_adj_succ_of_path hQ (by omega)
  have hne_21 : r 2 ≠ r 1 := (hD.isLoopless.ne_of_adj hr1_r2).symm
  have hr2_2nd : r 2 ∈ D.secondOutNeighborSet (r (m + 1)) :=
    secondOutNeighbor_of_subset_singleton hD hlast_r1 hr1_r2 (hrR 2) hne_21 hsub_last
  by_cases hle1 : (D.outNeighborSet z₁ ∩ D.outNeighborSet (r (m + 1))).ncard ≤ 1
  · exact isSeymourVertex_of_adj_le_one_singleton hD hz₁_last.1 hdeg_last.le hle1 hr2_2nd hz₁_r2
  · obtain ⟨z₂, hz₂, h12⟩ := exists_compl_adj_of_inter_ge_two_singleton hsub_last hle1
    have hz₂_no : ∀ z₃ ∈ outNeighborCompl D R (r (m + 1)), ¬ D.Adj z₂ z₃ := by
      intro z₃ hz₃ h23
      have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := 1) (len := m) (by omega) (by omega)
      rw [show 1 + m - 1 = m by omega] at hseg
      have hm1_not : r (m + 1) ∉ rseg Q hQ.ne_nil 1 m :=
        notMem_rseg_of_hi hQ.nodup hQ.ne_nil (a := 1) (len := m) (i := m + 1)
          (by omega) (by omega)
      have hR1 := isDirectedPathFromTo_append (isDirectedPathFromTo_singleton D (r (m + 1)))
        hseg hlast_r1 (fun _ hx1 hx2 ↦ hm1_not ((List.mem_singleton.mp hx1) ▸ hx2))
      have hu_not : u ∉ [r (m + 1)] ++ rseg Q hQ.ne_nil 1 m := fun hx ↦ by
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact huQ ((List.mem_singleton.mp hx1) ▸ cycAt_mem_Q Q hQ.ne_nil (m + 1))
        · exact huQ (mem_Q_of_mem_rseg hx2)
      have hRpart := isDirectedPathFromTo_append hR1 (isDirectedPathFromTo_singleton D u) hmu
        (fun _ hx1 hx2 ↦ hu_not ((List.mem_singleton.mp hx2) ▸ hx1))
      have hZ := isDirectedPathFromTo_triple hD h12 h23
      have hZ_notR : ∀ z ∈ [z₁, z₂, z₃], z ∉ R := fun z hz ↦ by
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hz₁_last.2
        · rcases List.mem_cons.mp hz' with rfl | hz''
          · exact hz₂.2
          · exact (List.mem_singleton.mp hz'') ▸ hz₃.2
      have hR_mem : ∀ x ∈ ([r (m + 1)] ++ rseg Q hQ.ne_nil 1 m) ++ [u], x ∈ R := fun x hx ↦ by
        rcases List.mem_append.mp hx with hx1 | hx2
        · rcases List.mem_append.mp hx1 with hxa | hxb
          · exact (List.mem_singleton.mp hxa) ▸ hrR (m + 1)
          · exact mem_R_of_mem_rseg hQR hxb
        · exact (List.mem_singleton.mp hx2) ▸ huR
      exact contra_antiTrans_R_Z hant hRpart hZ hz₁_u.1 hR_mem hZ_notR (by simp; omega) hz₃.1
    have hnot_r1 : ¬ D.Adj z₂ (r 1) := by
      intro h21
      have hZ := isDirectedPathFromTo_pair hD h12
      have hZ_notR : ∀ z ∈ [z₁, z₂], z ∉ R := fun z hz ↦ by
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hz₁_last.2
        · exact (List.mem_singleton.mp hz') ▸ hz₂.2
      have hZ_nev : ∀ z ∈ [z₁, z₂], z ≠ v := fun z hz ↦ by
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact ne_v_of_adj_of_mem_R hD (hrR (m + 1)) hz₁_last.1
        · exact (List.mem_singleton.mp hz') ▸ ne_v_of_adj_of_mem_R hD (hrR (m + 1)) hz₂.1
      have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := 1) (len := m + 1)
        (by omega) (by omega)
      rw [show 1 + (m + 1) - 1 = m + 1 by omega] at hseg
      have hdisj12 : List.Disjoint [u] (rseg Q hQ.ne_nil 1 (m + 1)) := fun _ hx1 hx2 ↦
        huQ ((List.mem_singleton.mp hx1) ▸ mem_Q_of_mem_rseg hx2)
      exact contra_antiTrans_v_R_Z_R hD hant (isDirectedPathFromTo_singleton D u) hZ hseg
        huR hz₁_u.1 h21 (fun x hx ↦ (List.mem_singleton.mp hx) ▸ huR)
        (fun x hx ↦ mem_R_of_mem_rseg hQR hx) hZ_notR hZ_nev hdisj12
        (by simp; omega) (hrR (m + 1))
    exact isSeymourVertex_of_adj_no_out hD hz₂.1 hdeg_last.le
      (no_out_of_subset_singleton hsub_last hnot_r1 hz₂_no)

private lemma case_two_two_seymour [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    {k m : ℕ} (hm3 : 3 ≤ m) (hk : k = m + 4)
    (hant : IsKAntiTransitive D k) (hmfree : IsMFree D m)
    {v : V} (hv : D.outDegree v = D.minOutDegree)
    (hvv : D.secondOutDegree v ≤ D.minOutDegree - 1)
    (hsink : ∀ r ∈ D.outNeighborSet v, 1 ≤ outDegreeIn D (D.outNeighborSet v) r)
    {Q : List V} (hQ : D.IsDirectedPath Q) (hQR : ∀ x ∈ Q, x ∈ D.outNeighborSet v)
    (hQmax : ∀ Q' : List V, D.IsDirectedPath Q' → (∀ x ∈ Q', x ∈ D.outNeighborSet v) →
      Q'.length ≤ Q.length)
    (hQlen : Q.length = m + 2)
    (hnot_close : ¬ D.Adj (Q.getLast hQ.ne_nil) (Q.head hQ.ne_nil)) :
    HasSeymourVertex D := by
  let R : Set V := D.outNeighborSet v
  let r : ℕ → V := cycAt Q hQ.ne_nil
  have hrR : ∀ i, r i ∈ R := fun i ↦ cycAt_mem_R hQ.ne_nil hQR i
  have hsub_last : outNeighborIn D R (r (m + 1)) ⊆ {r 1} := by
    intro w hw
    have hrm1_eq : r (m + 1) = cycAt Q hQ.ne_nil (Q.length - 1) := by simp [r, hQlen]
    rw [hrm1_eq] at hw
    obtain ⟨i, hi, hw_eq⟩ := outNeighborIn_last_subset_head_range hD hQ hQR hQmax hmfree
      (by omega) w hw
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exfalso
      rw [List.getLast_eq_getElem, List.head_eq_getElem_zero] at hnot_close
      have h0_eq : cycAt Q hQ.ne_nil 0 = Q[0]'hQ.length_pos := by simp [cycAt]
      have hl_eq : cycAt Q hQ.ne_nil (Q.length - 1) =
          Q[Q.length - 1]'(Nat.sub_lt hQ.length_pos one_pos) := by
        simp [cycAt, Nat.mod_eq_of_lt (Nat.sub_lt hQ.length_pos one_pos)]
      exact hnot_close (hl_eq ▸ h0_eq ▸ hw_eq ▸ hw.1)
    · exact hw_eq
  obtain ⟨_, hdeg_in_last, hlast_r1⟩ :=
    outNeighborIn_eq_singleton_of_subset hsub_last (hsink (r (m + 1)) (hrR (m + 1)))
  have hdeg_last : D.outDegree (r (m + 1)) = D.minOutDegree :=
    (outDegree_eq_of_outDegreeIn_eq_one hD hv hvv (hrR (m + 1)) hdeg_in_last).1
  by_cases hex_u : ∃ u ∈ R, u ∉ Q ∧ D.Adj (r m) u
  · obtain ⟨u, huR, huQ, hmu⟩ := hex_u
    exact ⟨r (m + 1), claim_three_one hD hm3 hk hant hmfree hv hvv hsink hQ hQR hQmax hQlen
      hsub_last hdeg_in_last hdeg_last huR huQ hmu⟩
  · push Not at hex_u
    have hsub_m : outNeighborIn D R (r m) ⊆ {r 0, r (m + 1)} := by
      intro w ⟨hmw, hwR⟩
      have hwQ : w ∈ Q := by by_contra hnot; exact hex_u w hwR hnot hmw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwQ
      have hwi : Q[i]'hi = r i := by simp [r, cycAt, Nat.mod_eq_of_lt hi]
      rw [hwi] at hmw ⊢
      by_cases hi0 : i = 0
      · subst hi0; exact .inl rfl
      · by_cases him1 : i = m + 1
        · subst him1; exact .inr rfl
        · by_cases him : i = m
          · subst him; exact False.elim (hD.isLoopless.not_adj_self _ hmw)
          · exact False.elim (no_backward_chord_of_isMFree hQ hmfree (i := i) (j := m)
              (by omega) (by omega) (by omega) hmw)
    have hdeg_m : outDegreeIn D R (r m) ≤ 2 := outDegreeIn_le_two_of_subset_pair hsub_m
    have hdeg_1 : outDegreeIn D R (r 1) + 3 ≤ D.minOutDegree := by
      have hRcard : R.ncard = D.minOutDegree := by rw [← D.outDegree_def, hv]
      have hne01 : r 0 ≠ r 1 := cycAt_ne_of_lt hQ.nodup hQ.ne_nil (i := 0) (j := 1)
        zero_lt_one (by omega)
      have hne0m : r 0 ≠ r (m + 1) := cycAt_ne_of_lt hQ.nodup hQ.ne_nil (i := 0) (j := m + 1)
        (by omega) (by omega)
      have hne1m : r 1 ≠ r (m + 1) := (hD.isLoopless.ne_of_adj hlast_r1).symm
      have hnot0 : ¬ D.Adj (r 1) (r 0) := hD (cycAt_adj_succ_of_path hQ (i := 0) (by omega))
      have hnot1 : ¬ D.Adj (r 1) (r 1) := hD.isLoopless.not_adj_self _
      have hnotm : ¬ D.Adj (r 1) (r (m + 1)) := hD hlast_r1
      have hle := outDegreeIn_le_sub_three (hrR 0) (hrR 1) (hrR (m + 1))
        hne01 hne0m hne1m hnot0 hnot1 hnotm
      omega
    obtain ⟨z₁, hz₁⟩ := exists_commonOutCompl_three hD hv hvv (hrR 1) (hrR m) (hrR (m + 1)) (by
      change outDegreeIn D R (r 1) + outDegreeIn D R (r m) + outDegreeIn D R (r (m + 1)) ≤
        D.minOutDegree + 1
      rw [hdeg_in_last]
      omega)
    have hz₁_1 : z₁ ∈ outNeighborCompl D R (r 1) := hz₁.1.1
    have hz₁_m : z₁ ∈ outNeighborCompl D R (r m) := hz₁.1.2
    have hz₁_last : z₁ ∈ outNeighborCompl D R (r (m + 1)) := hz₁.2
    have hz₁_r2 : ¬ D.Adj z₁ (r 2) := by
      intro h12
      have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := 2) (len := m - 1)
        (by omega) (by omega)
      rw [show 2 + (m - 1) - 1 = m by omega] at hseg
      have hL := isDirectedPathFromTo_append hseg (isDirectedPathFromTo_singleton D z₁) hz₁_m.1
        fun x hx1 hx2 ↦ hz₁_m.2 ((List.mem_singleton.mp hx2) ▸ mem_R_of_mem_rseg hQR hx1)
      exact false_of_isDirectedPathFromTo_isMFree hmfree hL (by simp; omega) h12
    have hr1_r2 : D.Adj (r 1) (r 2) := cycAt_adj_succ_of_path hQ (i := 1) (by omega)
    have hne_21 : r 2 ≠ r 1 := (hD.isLoopless.ne_of_adj hr1_r2).symm
    have hr2_2nd : r 2 ∈ D.secondOutNeighborSet (r (m + 1)) :=
      secondOutNeighbor_of_subset_singleton hD hlast_r1 hr1_r2 (hrR 2) hne_21 hsub_last
    by_cases hle1 : (D.outNeighborSet z₁ ∩ D.outNeighborSet (r (m + 1))).ncard ≤ 1
    · exact ⟨r (m + 1), isSeymourVertex_of_adj_le_one_singleton hD hz₁_last.1 hdeg_last.le
        hle1 hr2_2nd hz₁_r2⟩
    · obtain ⟨z₂, hz₂, h12⟩ := exists_compl_adj_of_inter_ge_two_singleton hsub_last hle1
      by_cases hno₂ : ∀ w, D.Adj (r (m + 1)) w → ¬ D.Adj z₂ w
      · exact ⟨r (m + 1), isSeymourVertex_of_adj_no_out hD hz₂.1 hdeg_last.le hno₂⟩
      · have hnot_z2_r1 : ¬ D.Adj z₂ (r 1) := by
          intro h21
          have hZ := isDirectedPathFromTo_triple hD hz₁_1.1 h12
          exact false_of_isDirectedPathFromTo_isMFree hmfree hZ (by simp; omega) h21
        obtain ⟨z₃, hz₃, h23⟩ :=
          exists_compl_adj_of_inter_ge_one_singleton hsub_last hnot_z2_r1 hno₂
        have hz₃_no : ∀ z₄ ∈ outNeighborCompl D R (r (m + 1)), ¬ D.Adj z₃ z₄ := by
          intro z₄ hz₄ h34
          have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := 1) (len := m)
            (by omega) (by omega)
          rw [show 1 + m - 1 = m by omega] at hseg
          have hm1_not : r (m + 1) ∉ rseg Q hQ.ne_nil 1 m :=
            notMem_rseg_of_hi hQ.nodup hQ.ne_nil (a := 1) (len := m) (i := m + 1)
              (by omega) (by omega)
          have hRpart := isDirectedPathFromTo_append
            (isDirectedPathFromTo_singleton D (r (m + 1))) hseg hlast_r1
            (fun _ hx1 hx2 ↦ hm1_not ((List.mem_singleton.mp hx1) ▸ hx2))
          have hZ := isDirectedPathFromTo_four hD (hmfree.mono (by omega)) h12 h23 h34
          have hZ_notR : ∀ z ∈ [z₁, z₂, z₃, z₄], z ∉ R := fun z hz ↦ by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hz₁_last.2
            · rcases List.mem_cons.mp hz' with rfl | hz''
              · exact hz₂.2
              · rcases List.mem_cons.mp hz'' with rfl | hz'''
                · exact hz₃.2
                · exact (List.mem_singleton.mp hz''') ▸ hz₄.2
          have hR_mem : ∀ x ∈ [r (m + 1)] ++ rseg Q hQ.ne_nil 1 m, x ∈ R := fun x hx ↦ by
            rcases List.mem_append.mp hx with hx1 | hx2
            · exact (List.mem_singleton.mp hx1) ▸ hrR (m + 1)
            · exact mem_R_of_mem_rseg hQR hx2
          exact contra_antiTrans_R_Z hant hRpart hZ hz₁_m.1 hR_mem hZ_notR
            (by simp; omega) hz₄.1
        have hz₃_r1 : ¬ D.Adj z₃ (r 1) := by
          intro h31
          have hseg := isDirectedPathFromTo_rseg_of_path hQ (a := 2) (len := m)
            (by omega) (by omega)
          rw [show 2 + m - 1 = m + 1 by omega] at hseg
          have hZ := isDirectedPathFromTo_triple hD h12 h23
          have hZ_notR : ∀ z ∈ [z₁, z₂, z₃], z ∉ R := fun z hz ↦ by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hz₁_last.2
            · rcases List.mem_cons.mp hz' with rfl | hz''
              · exact hz₂.2
              · exact (List.mem_singleton.mp hz'') ▸ hz₃.2
          have hZ_nev : ∀ z ∈ [z₁, z₂, z₃], z ≠ v := fun z hz ↦ by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact ne_v_of_adj_of_mem_R hD (hrR (m + 1)) hz₁_last.1
            · rcases List.mem_cons.mp hz' with rfl | hz''
              · exact ne_v_of_adj_of_mem_R hD (hrR (m + 1)) hz₂.1
              · exact (List.mem_singleton.mp hz'') ▸ ne_v_of_adj_of_mem_R hD (hrR (m + 1)) hz₃.1
          have hdisj12 : List.Disjoint (rseg Q hQ.ne_nil 2 m) [r 1] := fun x hx1 hx2 ↦ by
            rw [List.mem_singleton.mp hx2] at hx1
            exact notMem_rseg_of_lo hQ.nodup hQ.ne_nil (a := 2) (len := m) (i := 1)
              (by omega) (by omega) hx1
          exact contra_antiTrans_v_R_Z_R hD hant hseg hZ (isDirectedPathFromTo_singleton D (r 1))
            (hrR 2) hz₁_last.1 h31 (fun x hx ↦ mem_R_of_mem_rseg hQR hx)
            (fun x hx ↦ (List.mem_singleton.mp hx) ▸ hrR 1) hZ_notR hZ_nev hdisj12
            (by simp; omega) (hrR 1)
        exact ⟨r (m + 1), isSeymourVertex_of_adj_no_out hD hz₃.1 hdeg_last.le
          (no_out_of_subset_singleton hsub_last hz₃_r1 hz₃_no)⟩

/-- **Case 2 (`\label{t.main}`, `\ell = m + 1`)**: settles Section 3 when a longest directed path in
`D[N^+(v)]` has length `m + 1`. -/
lemma case_two_seymour [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    {k m : ℕ} (hm3 : 3 ≤ m) (hk : k = m + 4)
    (hant : IsKAntiTransitive D k) (hmfree : IsMFree D m)
    {v : V} (hv : D.outDegree v = D.minOutDegree)
    (hvv : D.secondOutDegree v ≤ D.minOutDegree - 1)
    (hδ : 7 ≤ D.minOutDegree)
    (hsink : ∀ r ∈ D.outNeighborSet v, 1 ≤ outDegreeIn D (D.outNeighborSet v) r)
    {Q : List V} (hQ : D.IsDirectedPath Q) (hQR : ∀ x ∈ Q, x ∈ D.outNeighborSet v)
    (hQmax : ∀ Q' : List V, D.IsDirectedPath Q' → (∀ x ∈ Q', x ∈ D.outNeighborSet v) →
      Q'.length ≤ Q.length)
    (hQlen : Q.length = m + 2) :
    HasSeymourVertex D := by
  by_cases hclose : D.Adj (Q.getLast hQ.ne_nil) (Q.head hQ.ne_nil)
  · exact case_two_one_seymour hD hm3 hk hant hmfree hv hvv hδ hsink hQ hQR hQmax hQlen hclose
  · exact case_two_two_seymour hD hm3 hk hant hmfree hv hvv hsink hQ hQR hQmax hQlen hclose

end CaseTwo

end Papers.arxiv_2405_17797
