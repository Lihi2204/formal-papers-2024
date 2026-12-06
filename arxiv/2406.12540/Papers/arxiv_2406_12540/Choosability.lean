module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Kaufmann, Dominic van der Zypen,
   "Heritability of K\H{o}nig's Property from finite edge sets", arXiv:2406.12540,
   https://arxiv.org/abs/2406.12540. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marc Kaufmann and Dominic van der Zypen,
"Heritability of König's Property from finite edge sets", arXiv:2406.12540 (v1),
https://arxiv.org/abs/2406.12540. Original paper copyright (c) 2024 Marc Kaufmann and Dominic
van der Zypen, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2406.12540/README.md.
-/

public import PaperLib.Topology.SelectionPrinciples.MrowkaIsbell
public import Papers.arxiv_2406_12540.Defs

/-!
# The Choosability Property, Almost Disjoint Families, and Finite Heritability

This module formalizes Section 4 of Kaufmann and van der Zypen (`arXiv:2406.12540v1`) in Lean with
standard axioms: the equivalence of the choosability property `(CP)` and bipartiteness on
`2`-uniform hypergraphs, Zorn extension of almost disjoint families on `ℕ`, an unconditional
construction of an Erdős–Shelah non-bipartite maximal almost disjoint (MAD) family on `ℕ`, failure
of finite heritability of `(CP)` on hypergraphs with infinite hyperedges, and Tychonoff-compactness
finite heritability of `(CP)` on hypergraphs with finite hyperedges.

## Main declarations

- `Hypergraph.IsUniform.hasChoosabilityProperty_iff_isBipartiteHypergraph`: on `2`-uniform
  hypergraphs, the choosability property `(CP)` and hypergraph bipartiteness agree.
- `Hypergraph.ofSetFamilyNat`, `Hypergraph.ofSetFamilyNat_def`,
  `Hypergraph.ofSetFamilyNat_vertexSet`, `Hypergraph.ofSetFamilyNat_edgeSet`,
  `Topology.IsAlmostDisjointFamily.hasNonemptyEdges_ofSetFamilyNat`: hypergraph `(ℕ, E)` on ground
  set `ℕ` associated to a family `E : Set (Set ℕ)`.
- `Topology.IsAlmostDisjointFamily.exists_maximal_superset`,
  `Topology.IsMaximalAlmostDisjointFamily.maximal`: unconditional Zorn extension of any almost
  disjoint family to an inclusion-maximal almost disjoint family, and inclusion-maximality of MAD
  families.
- `Hypergraph.erdosShelahMadFamily`,
  `Hypergraph.isMaximalAlmostDisjointFamily_erdosShelahMadFamily`,
  `Hypergraph.maximal_erdosShelahMadFamily`,
  `Hypergraph.not_isBipartiteHypergraph_erdosShelahMadFamily`,
  `Hypergraph.exists_nonBipartite_madFamily`: explicit diagonalized binary-tree construction of a
  MAD family `E` on `ℕ` whose hypergraph `(ℕ, E)` is not bipartite (Erdős–Shelah, 1972, Theorem
  1.1).
- `Hypergraph.not_hasChoosabilityProperty_erdosShelahMadFamily`,
  `Hypergraph.hasChoosabilityProperty_spanningSub_of_isAlmostDisjointFamily`,
  `Hypergraph.hasChoosabilityProperty_spanningSub_erdosShelahMadFamily`,
  `Hypergraph.exists_not_finitely_inheritable_hasChoosabilityProperty`: every finite subhypergraph
  of an almost disjoint family hypergraph satisfies `(CP)`, whereas `(ℕ, erdosShelahMadFamily)`
  fails `(CP)`.
- `Hypergraph.hasChoosabilityProperty_of_forall_finite_spanningSub`: finite heritability of `(CP)`
  for hypergraphs all of whose hyperedges are finite.
- `Hypergraph.prop44SelectorCounterexample`, `Hypergraph.isUniform_prop44SelectorCounterexample`,
  `Hypergraph.hasNonemptyEdges_prop44SelectorCounterexample`,
  `Hypergraph.hasChoosabilityProperty_prop44SelectorCounterexample`,
  `Hypergraph.exists_ne_mem_of_selector_prop44SelectorCounterexample`,
  `Hypergraph.counterexample_prop44_selector_cover`: concrete `3`-uniform hypergraph on `Fin 4`
  illustrating why selector-space compactness requires allowing shared chosen vertices across
  distinct hyperedges.

## Source correspondence

- `arXiv:2406.12540v1`, Section 4 (`main.tex` line 325):
  `Hypergraph.IsUniform.hasChoosabilityProperty_iff_isBipartiteHypergraph` (alongside
  `SimpleGraph.hasChoosabilityProperty_toHypergraph_iff_isBipartite` in
  `Papers/arxiv-2406.12540/Defs.lean`).
- `arXiv:2406.12540v1`, Definition 4.2 and MAD extension remark (`main.tex` lines 340–349):
  `Topology.IsAlmostDisjointFamily` (imported from
  `PaperLib.Topology.SelectionPrinciples.MrowkaIsbell`),
  `Topology.IsAlmostDisjointFamily.exists_maximal_superset`,
  `Topology.IsMaximalAlmostDisjointFamily.maximal`.
- `arXiv:2406.12540v1`, Example 4.3 (`main.tex` lines 351–370) and Erdős–Shelah Theorem 1.1
  (`main.tex` lines 352–354): `Hypergraph.erdosShelahMadFamily`,
  `Hypergraph.isMaximalAlmostDisjointFamily_erdosShelahMadFamily`,
  `Hypergraph.not_isBipartiteHypergraph_erdosShelahMadFamily`,
  `Hypergraph.exists_nonBipartite_madFamily`,
  `Hypergraph.not_hasChoosabilityProperty_erdosShelahMadFamily`,
  `Hypergraph.hasChoosabilityProperty_spanningSub_of_isAlmostDisjointFamily`,
  `Hypergraph.hasChoosabilityProperty_spanningSub_erdosShelahMadFamily`,
  `Hypergraph.exists_not_finitely_inheritable_hasChoosabilityProperty`.
- `arXiv:2406.12540v1`, Proposition 4.4 (`main.tex` lines 375–397):
  `Hypergraph.hasChoosabilityProperty_of_forall_finite_spanningSub`.

## Formalization notes

- **Proof note on Proposition 4.4 (`arXiv:2406.12540v1`, `main.tex` lines 384–396).**
  The statement of Proposition 4.4
  (`Hypergraph.hasChoosabilityProperty_of_forall_finite_spanningSub`) is mathematically sound
  without modification. In the proof (`main.tex` line 385), for distinct hyperedges `e ≠ e'` in
  `K = ∏_{e ∈ E} e`, the open sets are written literally as `U(e, e') = {f ∈ K : f(e) ∈ e'}`. When
  two hyperedges share a chosen vertex `x ∈ C ∩ e ∩ e'`, a selector `f` setting `f(e) = f(e') = x`
  still witnesses `(CP)` via `C = range(f)` while lying in `U(e, e')`: on the `3`-uniform
  hypergraph `E = {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}}` on `Fin 4`
  (`Hypergraph.prop44SelectorCounterexample`), `C = {0}` witnesses `HasChoosabilityProperty` yet the
  literal sets `U(e, e')` cover `∏_{e ∈ E} e`
  (`Hypergraph.exists_ne_mem_of_selector_prop44SelectorCounterexample`). Requiring
  `f(e) ∈ e' ∧ f(e) ≠ f(e')` in `U(e, e')`, or equivalently applying Tychonoff compactness directly
  to indicator functions in `V → Bool` as done in
  `Hypergraph.hasChoosabilityProperty_of_forall_finite_spanningSub`, avoids this issue.
  Additionally, in lines 348–349 ("every maximal almost disjoint family is contained in a maximal
  almost disjoint (``MAD'') family"), the first occurrence of "maximal" is a minor typographical
  slip for "almost disjoint", formalized as
  `Topology.IsAlmostDisjointFamily.exists_maximal_superset`.
-/

public section

universe u

namespace Hypergraph

section TwoUniformAgreement

variable {V : Type u}

private lemma pair_inter_eq_left_of_notMem {x y : V} {D : Set V} (hx : x ∈ D) (hy : y ∉ D) :
    ({x, y} : Set V) ∩ D = {x} := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun hz ↦ ⟨Or.inl hz, hz ▸ hx⟩⟩
  rintro ⟨rfl | rfl, hzD⟩
  · rfl
  · exact (hy hzD).elim

/-- On any `2`-uniform hypergraph `H`, the choosability property `(CP)` is equivalent to hypergraph
bipartiteness. -/
theorem IsUniform.hasChoosabilityProperty_iff_isBipartiteHypergraph {H : Hypergraph V}
    (hu : H.IsUniform 2) : H.HasChoosabilityProperty ↔ H.IsBipartiteHypergraph := by
  refine ⟨HasChoosabilityProperty.isBipartiteHypergraph, fun h ↦ ?_⟩
  obtain ⟨D, hDV, hD⟩ := isBipartiteHypergraph_iff.mp h
  rw [hasChoosabilityProperty_iff]
  refine ⟨D, hDV, fun e he ↦ ?_⟩
  obtain ⟨x, y, hxy, rfl⟩ := Set.ncard_eq_two.mp (hu.ncard_eq he)
  have hnt : ({x, y} : Set V).Nontrivial := ⟨x, by simp, y, by simp, hxy⟩
  obtain ⟨⟨a, hae, haD⟩, ⟨b, hbe, -, hbD⟩⟩ := hD _ he hnt
  rcases hae with rfl | rfl <;> rcases hbe with rfl | rfl
  · exact (hbD haD).elim
  · rw [pair_inter_eq_left_of_notMem haD hbD, Set.encard_singleton]
  · rw [Set.pair_comm, pair_inter_eq_left_of_notMem haD hbD, Set.encard_singleton]
  · exact (hbD haD).elim

end TwoUniformAgreement

section SetFamilyHypergraphNat

/-- The hypergraph `(ℕ, E)` with vertex set `Set.univ : Set ℕ` and hyperedge family
`E : Set (Set ℕ)`. -/
def ofSetFamilyNat (E : Set (Set ℕ)) : Hypergraph ℕ where
  vertexSet := Set.univ
  edgeSet := E
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `Hypergraph.ofSetFamilyNat`. -/
lemma ofSetFamilyNat_def (E : Set (Set ℕ)) :
    ofSetFamilyNat E = ⟨Set.univ, E, fun _ _ ↦ Set.subset_univ _⟩ := by rfl

@[simp]
theorem ofSetFamilyNat_vertexSet (E : Set (Set ℕ)) :
    V(ofSetFamilyNat E) = Set.univ := by rfl

@[simp]
theorem ofSetFamilyNat_edgeSet (E : Set (Set ℕ)) :
    E(ofSetFamilyNat E) = E := by rfl

end SetFamilyHypergraphNat

end Hypergraph

namespace Topology

open scoped Hypergraph

/-- Every almost disjoint family `E` on `ℕ` yields a hypergraph `Hypergraph.ofSetFamilyNat E` with
nonempty hyperedges. -/
theorem IsAlmostDisjointFamily.hasNonemptyEdges_ofSetFamilyNat {E : Set (Set ℕ)}
    (hE : IsAlmostDisjointFamily E) : (Hypergraph.ofSetFamilyNat E).HasNonemptyEdges := by
  rw [Hypergraph.hasNonemptyEdges_def]
  intro e he
  exact (hE.infinite_of_mem he).nonempty

/-- **Zorn extension for almost disjoint families.** Every (finite or infinite) almost disjoint
family `𝒜` on `ℕ` is contained in an inclusion-maximal almost disjoint family `ℳ`. -/
theorem IsAlmostDisjointFamily.exists_maximal_superset {𝒜 : Set (Set ℕ)}
    (h𝒜 : IsAlmostDisjointFamily 𝒜) :
    ∃ ℳ : Set (Set ℕ), 𝒜 ⊆ ℳ ∧ Maximal IsAlmostDisjointFamily ℳ := by
  let S : Set (Set (Set ℕ)) := {ℬ | 𝒜 ⊆ ℬ ∧ IsAlmostDisjointFamily ℬ}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch ⟨ℬ₀, hℬ₀⟩
    refine ⟨⋃₀ c, ⟨(hc hℬ₀).1.trans (Set.subset_sUnion_of_mem hℬ₀), ?_⟩,
      fun _ hs ↦ Set.subset_sUnion_of_mem hs⟩
    rw [isAlmostDisjointFamily_iff]
    refine ⟨fun A ⟨ℬ, hℬ, hAℬ⟩ ↦ (hc hℬ).2.infinite_of_mem hAℬ,
      fun A ⟨ℬ₁, hℬ₁, hA⟩ B ⟨ℬ₂, hℬ₂, hB⟩ hne ↦ ?_⟩
    rcases hch.total hℬ₁ hℬ₂ with hsub | hsub
    · exact (hc hℬ₂).2.finite_inter (hsub hA) hB hne
    · exact (hc hℬ₁).2.finite_inter hA (hsub hB) hne
  obtain ⟨ℳ, h𝒜ℳ, hmax⟩ := zorn_subset_nonempty S hchain 𝒜 ⟨Set.Subset.rfl, h𝒜⟩
  refine ⟨ℳ, h𝒜ℳ, maximal_subset_iff.mpr ⟨hmax.prop.2, fun ℬ hℬ hsub ↦ ?_⟩⟩
  exact (hmax.eq_of_ge ⟨hmax.prop.1.trans hsub, hℬ⟩ hsub).symm

/-- Every maximal almost disjoint (`IsMaximalAlmostDisjointFamily`) family on `ℕ` is maximal with
respect to set inclusion among almost disjoint families. -/
theorem IsMaximalAlmostDisjointFamily.maximal {ℳ : Set (Set ℕ)}
    (hℳ : IsMaximalAlmostDisjointFamily ℳ) : Maximal IsAlmostDisjointFamily ℳ := by
  rw [maximal_subset_iff]
  refine ⟨hℳ.isAlmostDisjointFamily, fun ℬ hℬ hsub ↦ Set.Subset.antisymm hsub ?_⟩
  intro B hB
  by_contra hBnot
  obtain ⟨A, hAℳ, hinf⟩ := hℳ.exists_infinite_inter (hℬ.infinite_of_mem hB)
  have hne : B ≠ A := fun hEq ↦ hBnot (hEq ▸ hAℳ)
  exact hinf (hℬ.finite_inter hB (hsub hAℳ) hne)

end Topology

namespace Hypergraph

section ErdosShelahMadFamily

private noncomputable def setIndicatorBranch (D : Set ℕ) : Set ℕ :=
  Topology.treeBranchSet (fun n ↦ @decide (n ∈ D) (Classical.propDecidable _))

private lemma setIndicatorBranch_infinite (D : Set ℕ) : (setIndicatorBranch D).Infinite :=
  Topology.treeBranchSet_infinite _

private lemma setIndicatorBranch_inter_finite {D₁ D₂ : Set ℕ} (hne : D₁ ≠ D₂) :
    (setIndicatorBranch D₁ ∩ setIndicatorBranch D₂).Finite := by
  refine Topology.treeBranchSet_inter_finite fun hfun ↦ hne ?_
  ext n
  have hn := congr_fun hfun n
  exact (@decide_eq_decide (n ∈ D₁) (n ∈ D₂)
    (Classical.propDecidable _) (Classical.propDecidable _)).mp hn

private noncomputable def erdosShelahPiece (D : Set ℕ) : Set ℕ :=
  @ite _ (setIndicatorBranch D ∩ D).Infinite (Classical.propDecidable _)
    (setIndicatorBranch D ∩ D) (setIndicatorBranch D \ D)

private lemma erdosShelahPiece_subset (D : Set ℕ) :
    erdosShelahPiece D ⊆ setIndicatorBranch D := by
  dsimp only [erdosShelahPiece]
  split_ifs
  · exact Set.inter_subset_left
  · exact Set.sdiff_subset

private lemma erdosShelahPiece_infinite (D : Set ℕ) : (erdosShelahPiece D).Infinite := by
  dsimp only [erdosShelahPiece]
  split_ifs with hinf
  · exact hinf
  · have hfin : (setIndicatorBranch D ∩ D).Finite := Set.not_infinite.mp hinf
    intro hdiff_fin
    refine setIndicatorBranch_infinite D ((hfin.union hdiff_fin).subset ?_)
    intro x hx
    by_cases hxD : x ∈ D
    · exact Or.inl ⟨hx, hxD⟩
    · exact Or.inr ⟨hx, hxD⟩

private lemma erdosShelahPiece_inter_finite {D₁ D₂ : Set ℕ} (hne : D₁ ≠ D₂) :
    (erdosShelahPiece D₁ ∩ erdosShelahPiece D₂).Finite :=
  (setIndicatorBranch_inter_finite hne).subset
    (Set.inter_subset_inter (erdosShelahPiece_subset D₁) (erdosShelahPiece_subset D₂))

private lemma erdosShelahPiece_injective : Function.Injective erdosShelahPiece := by
  intro D₁ D₂ hEq
  by_contra hne
  have hfin : (erdosShelahPiece D₁).Finite := by
    simpa [hEq] using erdosShelahPiece_inter_finite hne
  exact erdosShelahPiece_infinite D₁ hfin

private lemma erdosShelahPiece_not_both_inter_nonempty (D : Set ℕ) :
    ¬ ((erdosShelahPiece D ∩ D).Nonempty ∧ (erdosShelahPiece D ∩ (Set.univ \ D)).Nonempty) := by
  rintro ⟨⟨x, hxP, hxD⟩, ⟨y, hyP, -, hynotD⟩⟩
  dsimp only [erdosShelahPiece] at hxP hyP
  split_ifs at hxP hyP with hinf
  · exact hynotD hyP.2
  · exact hxP.2 hxD

private noncomputable def erdosShelahBaseFamily : Set (Set ℕ) :=
  Set.range erdosShelahPiece

private lemma isAlmostDisjointFamily_erdosShelahBaseFamily :
    Topology.IsAlmostDisjointFamily erdosShelahBaseFamily := by
  rw [Topology.isAlmostDisjointFamily_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨D, rfl⟩
    exact erdosShelahPiece_infinite D
  · rintro _ ⟨D₁, rfl⟩ _ ⟨D₂, rfl⟩ hne
    exact erdosShelahPiece_inter_finite fun hEq ↦ hne (congrArg erdosShelahPiece hEq)

private lemma infinite_erdosShelahBaseFamily : erdosShelahBaseFamily.Infinite := by
  have hinf_nat : (Set.range (fun n : ℕ ↦ erdosShelahPiece {n})).Infinite := by
    refine Set.infinite_range_of_injective fun m n hmn ↦ ?_
    have hset : ({m} : Set ℕ) = {n} := erdosShelahPiece_injective hmn
    exact Set.singleton_eq_singleton_iff.mp hset
  exact hinf_nat.mono (by rintro _ ⟨n, rfl⟩; exact ⟨{n}, rfl⟩)

/-- **Erdős–Shelah non-bipartite MAD family on `ℕ`.** A maximal almost disjoint family of infinite
subsets of `ℕ` obtained by extending the diagonalized binary-tree family `{erdosShelahPiece D |
D : Set ℕ}` via Zorn's lemma, ensuring that every bipartition candidate `D ⊆ ℕ` leaves at least one
hyperedge monochromatic. -/
noncomputable def erdosShelahMadFamily : Set (Set ℕ) :=
  (Topology.exists_madFamily_superset isAlmostDisjointFamily_erdosShelahBaseFamily
    infinite_erdosShelahBaseFamily).choose

private lemma erdosShelahBaseFamily_subset_erdosShelahMadFamily :
    erdosShelahBaseFamily ⊆ erdosShelahMadFamily :=
  (Topology.exists_madFamily_superset isAlmostDisjointFamily_erdosShelahBaseFamily
    infinite_erdosShelahBaseFamily).choose_spec.1

/-- `erdosShelahMadFamily` is a maximal almost disjoint (`MAD`) family on `ℕ`. -/
theorem isMaximalAlmostDisjointFamily_erdosShelahMadFamily :
    Topology.IsMaximalAlmostDisjointFamily erdosShelahMadFamily :=
  (Topology.exists_madFamily_superset isAlmostDisjointFamily_erdosShelahBaseFamily
    infinite_erdosShelahBaseFamily).choose_spec.2

/-- `erdosShelahMadFamily` is inclusion-maximal among almost disjoint families on `ℕ`. -/
theorem maximal_erdosShelahMadFamily :
    Maximal Topology.IsAlmostDisjointFamily erdosShelahMadFamily :=
  isMaximalAlmostDisjointFamily_erdosShelahMadFamily.maximal

/-- The hypergraph `(ℕ, erdosShelahMadFamily)` is not bipartite. -/
theorem not_isBipartiteHypergraph_erdosShelahMadFamily :
    ¬ (ofSetFamilyNat erdosShelahMadFamily).IsBipartiteHypergraph := by
  rw [isBipartiteHypergraph_iff]
  rintro ⟨D, -, hD⟩
  have he : erdosShelahPiece D ∈ E(ofSetFamilyNat erdosShelahMadFamily) :=
    erdosShelahBaseFamily_subset_erdosShelahMadFamily ⟨D, rfl⟩
  have hnt : (erdosShelahPiece D).Nontrivial := (erdosShelahPiece_infinite D).nontrivial
  exact erdosShelahPiece_not_both_inter_nonempty D (hD _ he hnt)

/-- **Erdős–Shelah Theorem (non-bipartite MAD family existence).** There exists a maximal almost
disjoint family `E` on `ℕ` (both in the MAD sense and under inclusion) whose hypergraph `(ℕ, E)` is
not bipartite. -/
theorem exists_nonBipartite_madFamily :
    ∃ E : Set (Set ℕ),
      Topology.IsMaximalAlmostDisjointFamily E ∧
        Maximal Topology.IsAlmostDisjointFamily E ∧
        ¬ (ofSetFamilyNat E).IsBipartiteHypergraph :=
  ⟨erdosShelahMadFamily, isMaximalAlmostDisjointFamily_erdosShelahMadFamily,
    maximal_erdosShelahMadFamily, not_isBipartiteHypergraph_erdosShelahMadFamily⟩

end ErdosShelahMadFamily

section FiniteHeritabilityOfChoosability

/-- The hypergraph `(ℕ, erdosShelahMadFamily)` does not satisfy the choosability property `(CP)`. -/
theorem not_hasChoosabilityProperty_erdosShelahMadFamily :
    ¬ (ofSetFamilyNat erdosShelahMadFamily).HasChoosabilityProperty :=
  fun h ↦ not_isBipartiteHypergraph_erdosShelahMadFamily h.isBipartiteHypergraph

/-- **Every finite subhypergraph of an almost disjoint family hypergraph has `(CP)`.** If `E` is an
almost disjoint family on `ℕ` and `E₀ ⊆ E` is finite, then the spanning subhypergraph
`(ofSetFamilyNat E).spanningSub E₀` satisfies `HasChoosabilityProperty`. -/
theorem hasChoosabilityProperty_spanningSub_of_isAlmostDisjointFamily {E E₀ : Set (Set ℕ)}
    (hE : Topology.IsAlmostDisjointFamily E) (hsub : E₀ ⊆ E) (hfin : E₀.Finite) :
    ((ofSetFamilyNat E).spanningSub E₀).HasChoosabilityProperty := by
  let P : Set (Set ℕ × Set ℕ) := {p ∈ E₀ ×ˢ E₀ | p.1 ≠ p.2}
  have hPfin : P.Finite := (hfin.prod hfin).subset fun _ hp ↦ hp.1
  let F : Set ℕ := ⋃ p ∈ P, (p.1 ∩ p.2)
  have hFfin : F.Finite := hPfin.biUnion fun p hp ↦
    hE.finite_inter (hsub hp.1.1) (hsub hp.1.2) hp.2
  have hne : ∀ e : E₀, (e.1 \ F).Nonempty :=
    fun e ↦ ((hE.infinite_of_mem (hsub e.2)).sdiff hFfin).nonempty
  let c : E₀ → ℕ := fun e ↦ (hne e).choose
  have hc_mem : ∀ e : E₀, c e ∈ e.1 ∧ c e ∉ F := fun e ↦ (hne e).choose_spec
  rw [hasChoosabilityProperty_iff]
  refine ⟨Set.range c, Set.subset_univ _, fun e he ↦ ?_⟩
  have he₀ : e ∈ E₀ := (mem_spanningSub_edgeSet_iff.mp he).1
  have hinter : e ∩ Set.range c = {c ⟨e, he₀⟩} := by
    refine Set.Subset.antisymm ?_
      (Set.singleton_subset_iff.mpr ⟨(hc_mem ⟨e, he₀⟩).1, ⟨⟨e, he₀⟩, rfl⟩⟩)
    rintro x ⟨hxe, ⟨e', rfl⟩⟩
    have hee' : e = e'.1 := by
      by_contra hne_e
      have hxF : c e' ∈ F := Set.mem_biUnion (x := (e, e'.1)) ⟨⟨he₀, e'.2⟩, hne_e⟩
        ⟨hxe, (hc_mem e').1⟩
      exact (hc_mem e').2 hxF
    have hsub_eq : e' = ⟨e, he₀⟩ := Subtype.ext hee'.symm
    exact Set.mem_singleton_iff.mpr (congrArg c hsub_eq)
  rw [hinter, Set.encard_singleton]

/-- Every finite spanning subhypergraph of `(ℕ, erdosShelahMadFamily)` satisfies
`HasChoosabilityProperty`. -/
theorem hasChoosabilityProperty_spanningSub_erdosShelahMadFamily {E₀ : Set (Set ℕ)}
    (hsub : E₀ ⊆ erdosShelahMadFamily) (hfin : E₀.Finite) :
    ((ofSetFamilyNat erdosShelahMadFamily).spanningSub E₀).HasChoosabilityProperty :=
  hasChoosabilityProperty_spanningSub_of_isAlmostDisjointFamily
    isMaximalAlmostDisjointFamily_erdosShelahMadFamily.isAlmostDisjointFamily hsub hfin

/-- **Failure of finite heritability for `(CP)` on infinite-edge hypergraphs.** There exists a
hypergraph `H` on `ℕ` with nonempty hyperedges whose finite spanning subhypergraphs all satisfy
`HasChoosabilityProperty`, while `H` itself fails both `IsBipartiteHypergraph` and
`HasChoosabilityProperty`. -/
theorem exists_not_finitely_inheritable_hasChoosabilityProperty :
    ∃ H : Hypergraph ℕ,
      H.HasNonemptyEdges ∧
        (∀ E₀ ⊆ E(H), E₀.Finite → (H.spanningSub E₀).HasChoosabilityProperty) ∧
        ¬ H.IsBipartiteHypergraph ∧
        ¬ H.HasChoosabilityProperty :=
  ⟨ofSetFamilyNat erdosShelahMadFamily,
    isMaximalAlmostDisjointFamily_erdosShelahMadFamily.isAlmostDisjointFamily
      |>.hasNonemptyEdges_ofSetFamilyNat,
    fun _ hsub hfin ↦ hasChoosabilityProperty_spanningSub_erdosShelahMadFamily hsub hfin,
    not_isBipartiteHypergraph_erdosShelahMadFamily,
    not_hasChoosabilityProperty_erdosShelahMadFamily⟩

/-- **Finite heritability of `(CP)` for hypergraphs with finite hyperedges.** If every hyperedge of
`H` is finite and `(H.spanningSub E₀)` satisfies `HasChoosabilityProperty` for every finite subset
`E₀ ⊆ E(H)`, then `H` satisfies `HasChoosabilityProperty`. -/
theorem hasChoosabilityProperty_of_forall_finite_spanningSub {V : Type u} {H : Hypergraph V}
    (hfin : ∀ e ∈ E(H), e.Finite)
    (hhered : ∀ E₀ ⊆ E(H), E₀.Finite → (H.spanningSub E₀).HasChoosabilityProperty) :
    H.HasChoosabilityProperty := by
  classical
  let K : E(H) → Set (V → Bool) :=
    fun e ↦ {f : V → Bool | ({v ∈ e.1 | f v = true}).encard = 1}
  have hclosed : ∀ e : E(H), IsClosed (K e) := by
    intro e
    have : Finite e.1 := (hfin e.1 e.2).to_subtype
    let res : (V → Bool) → (e.1 → Bool) := fun f x ↦ f x.1
    have hcont : Continuous res := continuous_pi fun x ↦ continuous_apply x.1
    have hpre : K e = res ⁻¹' {g : e.1 → Bool | ({x : e.1 | g x = true}).encard = 1} := by
      ext f
      simp only [K, Set.mem_ofPred_eq, Set.mem_preimage]
      have himg : {v ∈ e.1 | f v = true} = Subtype.val '' {x : e.1 | res f x = true} := by
        ext v
        simp [res, and_comm]
      rw [himg, Subtype.val_injective.encard_image]
    rw [hpre]
    exact (isClosed_discrete _).preimage hcont
  have hfip : ∀ s : Finset E(H), (⋂ e ∈ s, K e).Nonempty := by
    intro s
    let E₀ : Set (Set V) := Subtype.val '' (s : Set E(H))
    have hE₀sub : E₀ ⊆ E(H) := by
      rintro _ ⟨e, -, rfl⟩
      exact e.2
    have hE₀fin : E₀.Finite := s.finite_toSet.image Subtype.val
    obtain ⟨C₀, -, hC₀⟩ := hasChoosabilityProperty_iff.mp (hhered E₀ hE₀sub hE₀fin)
    refine ⟨fun v ↦ decide (v ∈ C₀), Set.mem_iInter₂.mpr fun e hes ↦ ?_⟩
    have heE₀ : e.1 ∈ E(H.spanningSub E₀) :=
      mem_spanningSub_edgeSet_iff.mpr ⟨⟨e, hes, rfl⟩, e.2⟩
    have heq : {v ∈ e.1 | decide (v ∈ C₀) = true} = e.1 ∩ C₀ := by
      ext v
      simp
    change ({v ∈ e.1 | decide (v ∈ C₀) = true}).encard = 1
    rw [heq]
    exact hC₀ e.1 heE₀
  obtain ⟨f, hf⟩ := CompactSpace.iInter_nonempty hclosed hfip
  rw [hasChoosabilityProperty_iff]
  refine ⟨{v ∈ V(H) | f v = true}, fun _ hv ↦ hv.1, fun e he ↦ ?_⟩
  have heq : e ∩ {v ∈ V(H) | f v = true} = {v ∈ e | f v = true} := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hve, _, hfv⟩ ↦ ⟨hve, hfv⟩,
      fun ⟨hve, hfv⟩ ↦ ⟨hve, H.mem_vertexSet_of_mem_edgeSet he hve, hfv⟩⟩
  rw [heq]
  exact Set.mem_iInter.mp hf ⟨e, he⟩

end FiniteHeritabilityOfChoosability

section SelectorCoverCounterexample

/-- The `3`-uniform hypergraph on `Fin 4` with hyperedges `{{0, 1, 2}, {0, 1, 3}, {0, 2, 3}}`,
serving as a witness that the sets `U(e, e') = {f ∈ ∏ E | f(e) ∈ e'}` (`e ≠ e'`) can cover the full
product `∏ E` even when the hypergraph satisfies `HasChoosabilityProperty` (via `C = {0}`). -/
def prop44SelectorCounterexample : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `Hypergraph.prop44SelectorCounterexample`. -/
lemma prop44SelectorCounterexample_def :
    prop44SelectorCounterexample =
      ⟨Set.univ, {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}}, fun _ _ ↦ Set.subset_univ _⟩ := by rfl

@[simp]
theorem prop44SelectorCounterexample_vertexSet :
    V(prop44SelectorCounterexample) = Set.univ := by rfl

@[simp]
theorem prop44SelectorCounterexample_edgeSet :
    E(prop44SelectorCounterexample) = {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}} := by rfl

/-- `prop44SelectorCounterexample` is `3`-uniform. -/
theorem isUniform_prop44SelectorCounterexample :
    prop44SelectorCounterexample.IsUniform 3 := by
  rw [isUniform_def]
  rintro e (rfl | rfl | rfl)
  · refine ⟨Set.toFinite _, ?_⟩
    rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
  · refine ⟨Set.toFinite _, ?_⟩
    rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
  · refine ⟨Set.toFinite _, ?_⟩
    rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]

/-- `prop44SelectorCounterexample` has nonempty hyperedges. -/
theorem hasNonemptyEdges_prop44SelectorCounterexample :
    prop44SelectorCounterexample.HasNonemptyEdges :=
  isUniform_prop44SelectorCounterexample.hasNonemptyEdges (by decide)

/-- `prop44SelectorCounterexample` satisfies `HasChoosabilityProperty` witnessed by `C = {0}`. -/
theorem hasChoosabilityProperty_prop44SelectorCounterexample :
    prop44SelectorCounterexample.HasChoosabilityProperty := by
  rw [hasChoosabilityProperty_iff]
  refine ⟨{0}, Set.subset_univ _, ?_⟩
  rintro e (rfl | rfl | rfl)
  · have h0 : ({0, 1, 2} : Set (Fin 4)) ∩ {0} = {0} := by ext x; fin_cases x <;> simp
    rw [h0, Set.encard_singleton]
  · have h1 : ({0, 1, 3} : Set (Fin 4)) ∩ {0} = {0} := by ext x; fin_cases x <;> simp
    rw [h1, Set.encard_singleton]
  · have h2 : ({0, 2, 3} : Set (Fin 4)) ∩ {0} = {0} := by ext x; fin_cases x <;> simp
    rw [h2, Set.encard_singleton]

/-- Every hyperedge selector `f : (e : E(prop44SelectorCounterexample)) → e.1` sends some hyperedge
`e₁` into a distinct hyperedge `e₂ ≠ e₁`, showing that the literal family
`{U(e₁, e₂) | e₁ ≠ e₂}` covers the entire product space of selectors despite `(CP)` holding. -/
theorem exists_ne_mem_of_selector_prop44SelectorCounterexample
    (f : (e : E(prop44SelectorCounterexample)) → e.1) :
    ∃ e₁ e₂ : E(prop44SelectorCounterexample),
      e₁ ≠ e₂ ∧ (f e₁ : Fin 4) ∈ (e₂ : Set (Fin 4)) := by
  let e₀₁₂ : E(prop44SelectorCounterexample) := ⟨{0, 1, 2}, by simp⟩
  let e₀₁₃ : E(prop44SelectorCounterexample) := ⟨{0, 1, 3}, by simp⟩
  let e₀₂₃ : E(prop44SelectorCounterexample) := ⟨{0, 2, 3}, by simp⟩
  have hne₁ : e₀₁₂ ≠ e₀₁₃ := by
    intro h
    have heq : ({0, 1, 2} : Set (Fin 4)) = {0, 1, 3} := Subtype.ext_iff.mp h
    have h2 : (2 : Fin 4) ∈ ({0, 1, 3} : Set (Fin 4)) :=
      heq ▸ (by simp : (2 : Fin 4) ∈ ({0, 1, 2} : Set (Fin 4)))
    simp at h2
  have hne₂ : e₀₁₂ ≠ e₀₂₃ := by
    intro h
    have heq : ({0, 1, 2} : Set (Fin 4)) = {0, 2, 3} := Subtype.ext_iff.mp h
    have h1 : (1 : Fin 4) ∈ ({0, 2, 3} : Set (Fin 4)) :=
      heq ▸ (by simp : (1 : Fin 4) ∈ ({0, 1, 2} : Set (Fin 4)))
    simp at h1
  rcases (f e₀₁₂).2 with h0 | h1 | h2
  · exact ⟨e₀₁₂, e₀₁₃, hne₁, h0 ▸ (by simp : (0 : Fin 4) ∈ ({0, 1, 3} : Set (Fin 4)))⟩
  · exact ⟨e₀₁₂, e₀₁₃, hne₁, h1 ▸ (by simp : (1 : Fin 4) ∈ ({0, 1, 3} : Set (Fin 4)))⟩
  · exact ⟨e₀₁₂, e₀₂₃, hne₂, h2 ▸ (by simp : (2 : Fin 4) ∈ ({0, 2, 3} : Set (Fin 4)))⟩

/-- Bundled summary of `prop44SelectorCounterexample`: a `3`-uniform hypergraph on `Fin 4` with
nonempty hyperedges satisfying `HasChoosabilityProperty` for which the literal selector sets
`{f | f(e₁) ∈ e₂}` (`e₁ ≠ e₂`) cover the full Cartesian product of hyperedges. -/
theorem counterexample_prop44_selector_cover :
    prop44SelectorCounterexample.IsUniform 3 ∧
      prop44SelectorCounterexample.HasNonemptyEdges ∧
      prop44SelectorCounterexample.HasChoosabilityProperty ∧
      ∀ f : (e : E(prop44SelectorCounterexample)) → e.1,
        ∃ e₁ e₂ : E(prop44SelectorCounterexample),
          e₁ ≠ e₂ ∧ (f e₁ : Fin 4) ∈ (e₂ : Set (Fin 4)) :=
  ⟨isUniform_prop44SelectorCounterexample, hasNonemptyEdges_prop44SelectorCounterexample,
    hasChoosabilityProperty_prop44SelectorCounterexample,
    exists_ne_mem_of_selector_prop44SelectorCounterexample⟩

end SelectorCoverCounterexample

end Hypergraph
