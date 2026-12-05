module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasuko Matsui, Takeshi Naitoh, Ping Zhan,
   "A first efficient algorithm for enumerating all the extreme points of a bisubmodular
   polyhedron", arXiv:2405.01039, https://arxiv.org/abs/2405.01039. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01039.ExtremePoints

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signed Posets, Birkhoff Duality, Saturation, and Dependence Functions

This module formalizes the signed-poset theory of Section 2.2 and Claim I of Appendix A in
Yasuko Matsui, Takeshi Naitoh, and Ping Zhan, *"A first efficient algorithm for enumerating all
the extreme points of a bisubmodular polyhedron"* (`arXiv:2405.01039`):

## Main results

* `mem_ideals_transitiveClosure_iff`, `claimI_ideals_transitiveClosure_acyclic` (Claim I,
  Appendix A): a signed subset is an ideal of `G` iff it is an ideal of its transitive closure `G̃`.
* `familyBidirectedGraph_ideals_eq_self`, `transitive_eq_of_ideals_eq`: signed Birkhoff Galois
  duality — every transitive bidirected graph `G` (acyclic or not) is uniquely determined by its
  ideal family `ℐ(G)`.
* `mem_satPos_iff_exists_mem_tightFamily`, `mem_satNeg_iff_exists_mem_tightFamily`,
  `depPos_mem_tightFamily`, `depNeg_mem_tightFamily`: characterizations of `sat^{(±)}(x)` and
  `dep(x, ±i)`.
* `transitiveClosure_vertexGraphRaw_eq_vertexSignedPoset`, `isSignedPoset_vertexSignedPoset`,
  `ideals_vertexSignedPoset_eq_tightFamily`, `ideals_vertexGraphRaw_eq_tightFamily`:
  `G(ℱ(x))` generates the signed poset `G(x)` with `ℐ(G(x)) = ℱ(x)`.
-/

public section

namespace Papers.arxiv_2405_01039

open Finset Set

/-! ### Claim I and ideal closure under `⊔`, `⊓` -/

section IdealsAndGalois

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- **Claim I (general form)**: For any bidirected graph `G`, a signed subset `(X, Y) ∈ 3^N` is an
ideal of `G` if and only if it is an ideal of its transitive closure `G̃`. -/
theorem mem_ideals_transitiveClosure_iff {G : BidirectedGraph N} {A : SignedSubset N} :
    A ∈ G.transitiveClosure.ideals ↔ A ∈ G.ideals := by
  simp only [BidirectedGraph.mem_ideals_iff]
  constructor
  · intro h v hv
    exact h v (G.subset_transitiveClosure hv)
  · intro h v hv
    rw [BidirectedGraph.mem_transitiveClosure_iff] at hv
    induction hv with
    | base hmem => exact h _ hmem
    | add _ _ _ _ _ ihv ihw =>
      rw [dotInt_add_left]
      omega
    | @half_selfloops _ _ u _ _ _ h2 ihv ihw =>
      have hmul := dotInt_smul_left 2 u A.charVec
      rw [h2, dotInt_add_left] at hmul
      omega

/-- Ideal equality `ℐ(G̃) = ℐ(G)`. -/
theorem ideals_transitiveClosure (G : BidirectedGraph N) :
    G.transitiveClosure.ideals = G.ideals := by
  ext A
  exact mem_ideals_transitiveClosure_iff

/-- **Claim I (Appendix A)**: For an acyclic bidirected graph `G`, `(X, Y) ∈ 3^N` is an ideal of
`G` if and only if it is an ideal of its transitive closure `G̃`. -/
theorem claimI_ideals_transitiveClosure_acyclic {G : BidirectedGraph N}
    (_hG : G.IsAcyclic) (A : SignedSubset N) :
    A ∈ G.ideals ↔ A ∈ G.transitiveClosure.ideals :=
  mem_ideals_transitiveClosure_iff.symm

/-- `familyBidirectedGraph F` is always transitive. -/
theorem isTransitive_familyBidirectedGraph (F : Set (SignedSubset N)) :
    (familyBidirectedGraph F).IsTransitive := by
  rw [BidirectedGraph.isTransitive_iff]
  refine ⟨?_, ?_⟩
  · intro v hv w hw hns hopp hne
    rw [mem_familyBidirectedGraph_iff] at hv hw ⊢
    refine ⟨IsBidirectedBoundary.add_of_oppositelyIncident hv.1 hw.1 hns hopp hne, fun A hA => ?_⟩
    rw [dotInt_add_left]
    linarith [hv.2 A hA, hw.2 A hA]
  · intro v hv w hw hd
    obtain ⟨i, j, hij, hv', hw'⟩ := diffVertexSelfloops_iff.1 hd
    have hmk : ∀ u : N → ℤ, IsBidirectedBoundary u → 2 • u = v + w →
        ∃ u' ∈ (familyBidirectedGraph F).arcs, 2 • u' = v + w := by
      intro u hu h2
      refine ⟨u, mem_familyBidirectedGraph_iff.2 ⟨hu, fun A hA => ?_⟩, h2⟩
      have hmul := dotInt_smul_left 2 u A.charVec
      rw [h2, dotInt_add_left] at hmul
      have h1 := (mem_familyBidirectedGraph_iff.1 hv).2 A hA
      have h2' := (mem_familyBidirectedGraph_iff.1 hw).2 A hA
      omega
    rcases hv' with rfl | rfl <;> rcases hw' with rfl | rfl
    · exact hmk (arcPos i j) (isBidirectedBoundary_arcPos i j)
        (by funext x; simp [arcPos_apply]; ring)
    · exact hmk (arcDiff i j) (isBidirectedBoundary_arcDiff hij)
        (by funext x; simp [arcPos_apply, arcNeg_apply, arcDiff_apply]; ring)
    · exact hmk (arcDiff j i) (isBidirectedBoundary_arcDiff hij.symm)
        (by funext x; simp [arcPos_apply, arcNeg_apply, arcDiff_apply]; ring)
    · exact hmk (arcNeg i j) (isBidirectedBoundary_arcNeg i j)
        (by funext x; simp [arcNeg_apply]; ring)

/-- For any bidirected graph `G`, `G.ideals` contains `∅` and is closed under `⊔` and `⊓`. -/
theorem empty_mem_ideals (G : BidirectedGraph N) : (∅ : SignedSubset N) ∈ G.ideals := by
  rw [BidirectedGraph.mem_ideals_iff]
  intro v _
  simp [dotInt_eq_sum]

omit [Fintype N] in
private lemma charVec_reducedUnion_eq (A B : SignedSubset N) (k : N) :
    (A.reducedUnion B).charVec k =
      if A.charVec k + B.charVec k > 0 then 1
      else if A.charVec k + B.charVec k < 0 then -1 else 0 := by
  have hA : k ∈ A.pos → k ∉ A.neg := fun h => Finset.disjoint_left.1 A.disjoint h
  have hB : k ∈ B.pos → k ∉ B.neg := fun h => Finset.disjoint_left.1 B.disjoint h
  have hz : ∀ (C : SignedSubset N), k ∉ C.pos → k ∉ C.neg → C.charVec k = 0 := fun C h1 h2 =>
    SignedSubset.charVec_eq_zero_iff.2 ⟨h1, h2⟩
  by_cases hAp : k ∈ A.pos <;> by_cases hAn : k ∈ A.neg <;>
    by_cases hBp : k ∈ B.pos <;> by_cases hBn : k ∈ B.neg
  · exact absurd hAn (hA hAp)
  · exact absurd hAn (hA hAp)
  · exact absurd hAn (hA hAp)
  · exact absurd hAn (hA hAp)
  · exact absurd hBn (hB hBp)
  · have hUp : k ∈ (A.reducedUnion B).pos :=
      SignedSubset.mem_reducedUnion_pos.2 ⟨Or.inl hAp, hAn, hBn⟩
    simp [SignedSubset.charVec_of_mem_pos hAp, SignedSubset.charVec_of_mem_pos hBp,
      SignedSubset.charVec_of_mem_pos hUp]
  · have hUp : k ∉ (A.reducedUnion B).pos := fun h =>
      (SignedSubset.mem_reducedUnion_pos.1 h).2.2 hBn
    have hUn : k ∉ (A.reducedUnion B).neg := fun h =>
      (SignedSubset.mem_reducedUnion_neg.1 h).2.1 hAp
    simp [SignedSubset.charVec_of_mem_pos hAp, SignedSubset.charVec_of_mem_neg hBn, hz _ hUp hUn]
  · have hUp : k ∈ (A.reducedUnion B).pos :=
      SignedSubset.mem_reducedUnion_pos.2 ⟨Or.inl hAp, hAn, hBn⟩
    simp [SignedSubset.charVec_of_mem_pos hAp, hz _ hBp hBn, SignedSubset.charVec_of_mem_pos hUp]
  · exact absurd hBn (hB hBp)
  · have hUp : k ∉ (A.reducedUnion B).pos := fun h =>
      (SignedSubset.mem_reducedUnion_pos.1 h).2.1 hAn
    have hUn : k ∉ (A.reducedUnion B).neg := fun h =>
      (SignedSubset.mem_reducedUnion_neg.1 h).2.2 hBp
    simp [SignedSubset.charVec_of_mem_neg hAn, SignedSubset.charVec_of_mem_pos hBp, hz _ hUp hUn]
  · have hUn : k ∈ (A.reducedUnion B).neg :=
      SignedSubset.mem_reducedUnion_neg.2 ⟨Or.inl hAn, hAp, hBp⟩
    simp [SignedSubset.charVec_of_mem_neg hAn, SignedSubset.charVec_of_mem_neg hBn,
      SignedSubset.charVec_of_mem_neg hUn]
  · have hUn : k ∈ (A.reducedUnion B).neg :=
      SignedSubset.mem_reducedUnion_neg.2 ⟨Or.inl hAn, hAp, hBp⟩
    simp [SignedSubset.charVec_of_mem_neg hAn, hz _ hBp hBn, SignedSubset.charVec_of_mem_neg hUn]
  · exact absurd hBn (hB hBp)
  · have hUp : k ∈ (A.reducedUnion B).pos :=
      SignedSubset.mem_reducedUnion_pos.2 ⟨Or.inr hBp, hAn, hBn⟩
    simp [hz _ hAp hAn, SignedSubset.charVec_of_mem_pos hBp, SignedSubset.charVec_of_mem_pos hUp]
  · have hUn : k ∈ (A.reducedUnion B).neg :=
      SignedSubset.mem_reducedUnion_neg.2 ⟨Or.inr hBn, hAp, hBp⟩
    simp [hz _ hAp hAn, SignedSubset.charVec_of_mem_neg hBn, SignedSubset.charVec_of_mem_neg hUn]
  · have hUp : k ∉ (A.reducedUnion B).pos := fun h =>
      (SignedSubset.mem_reducedUnion_pos.1 h).1.elim hAp hBp
    have hUn : k ∉ (A.reducedUnion B).neg := fun h =>
      (SignedSubset.mem_reducedUnion_neg.1 h).1.elim hAn hBn
    simp [hz _ hAp hAn, hz _ hBp hBn, hz _ hUp hUn]

omit [Fintype N] in
private lemma charVec_reducedInter_eq (A B : SignedSubset N) (k : N) :
    (A.reducedInter B).charVec k =
      if A.charVec k = B.charVec k then A.charVec k else 0 := by
  have hA : k ∈ A.pos → k ∉ A.neg := fun h => Finset.disjoint_left.1 A.disjoint h
  have hB : k ∈ B.pos → k ∉ B.neg := fun h => Finset.disjoint_left.1 B.disjoint h
  have hz : ∀ (C : SignedSubset N), k ∉ C.pos → k ∉ C.neg → C.charVec k = 0 := fun C h1 h2 =>
    SignedSubset.charVec_eq_zero_iff.2 ⟨h1, h2⟩
  by_cases hAp : k ∈ A.pos <;> by_cases hAn : k ∈ A.neg <;>
    by_cases hBp : k ∈ B.pos <;> by_cases hBn : k ∈ B.neg
  · exact absurd hAn (hA hAp)
  · exact absurd hAn (hA hAp)
  · exact absurd hAn (hA hAp)
  · exact absurd hAn (hA hAp)
  · exact absurd hBn (hB hBp)
  · have hIp : k ∈ (A.reducedInter B).pos := SignedSubset.mem_reducedInter_pos.2 ⟨hAp, hBp⟩
    simp [SignedSubset.charVec_of_mem_pos hAp, SignedSubset.charVec_of_mem_pos hBp,
      SignedSubset.charVec_of_mem_pos hIp]
  · have hIp : k ∉ (A.reducedInter B).pos := fun h =>
      hBp (SignedSubset.mem_reducedInter_pos.1 h).2
    have hIn : k ∉ (A.reducedInter B).neg := fun h =>
      hAn (SignedSubset.mem_reducedInter_neg.1 h).1
    simp [SignedSubset.charVec_of_mem_pos hAp, SignedSubset.charVec_of_mem_neg hBn, hz _ hIp hIn]
  · have hIp : k ∉ (A.reducedInter B).pos := fun h =>
      hBp (SignedSubset.mem_reducedInter_pos.1 h).2
    have hIn : k ∉ (A.reducedInter B).neg := fun h =>
      hAn (SignedSubset.mem_reducedInter_neg.1 h).1
    simp [SignedSubset.charVec_of_mem_pos hAp, hz _ hBp hBn, hz _ hIp hIn]
  · exact absurd hBn (hB hBp)
  · have hIp : k ∉ (A.reducedInter B).pos := fun h =>
      hAp (SignedSubset.mem_reducedInter_pos.1 h).1
    have hIn : k ∉ (A.reducedInter B).neg := fun h =>
      hBn (SignedSubset.mem_reducedInter_neg.1 h).2
    simp [SignedSubset.charVec_of_mem_neg hAn, SignedSubset.charVec_of_mem_pos hBp, hz _ hIp hIn]
  · have hIn : k ∈ (A.reducedInter B).neg := SignedSubset.mem_reducedInter_neg.2 ⟨hAn, hBn⟩
    simp [SignedSubset.charVec_of_mem_neg hAn, SignedSubset.charVec_of_mem_neg hBn,
      SignedSubset.charVec_of_mem_neg hIn]
  · have hIp : k ∉ (A.reducedInter B).pos := fun h =>
      hAp (SignedSubset.mem_reducedInter_pos.1 h).1
    have hIn : k ∉ (A.reducedInter B).neg := fun h =>
      hBn (SignedSubset.mem_reducedInter_neg.1 h).2
    simp [SignedSubset.charVec_of_mem_neg hAn, hz _ hBp hBn, hz _ hIp hIn]
  · exact absurd hBn (hB hBp)
  · have hIp : k ∉ (A.reducedInter B).pos := fun h =>
      hAp (SignedSubset.mem_reducedInter_pos.1 h).1
    have hIn : k ∉ (A.reducedInter B).neg := fun h =>
      hAn (SignedSubset.mem_reducedInter_neg.1 h).1
    simp [hz _ hAp hAn, SignedSubset.charVec_of_mem_pos hBp, hz _ hIp hIn]
  · have hIp : k ∉ (A.reducedInter B).pos := fun h =>
      hAp (SignedSubset.mem_reducedInter_pos.1 h).1
    have hIn : k ∉ (A.reducedInter B).neg := fun h =>
      hAn (SignedSubset.mem_reducedInter_neg.1 h).1
    simp [hz _ hAp hAn, SignedSubset.charVec_of_mem_neg hBn, hz _ hIp hIn]
  · have hIp : k ∉ (A.reducedInter B).pos := fun h =>
      hAp (SignedSubset.mem_reducedInter_pos.1 h).1
    have hIn : k ∉ (A.reducedInter B).neg := fun h =>
      hAn (SignedSubset.mem_reducedInter_neg.1 h).1
    simp [hz _ hAp hAn, hz _ hBp hBn, hz _ hIp hIn]

theorem ideals_closed_reducedUnion_reducedInter {G : BidirectedGraph N} {A B : SignedSubset N}
    (hA : A ∈ G.ideals) (hB : B ∈ G.ideals) :
    A.reducedUnion B ∈ G.ideals ∧ A.reducedInter B ∈ G.ideals := by
  have hdot : ∀ v : N → ℤ, IsBidirectedBoundary v →
      dotInt v A.charVec ≤ 0 → dotInt v B.charVec ≤ 0 →
      dotInt v (A.reducedUnion B).charVec ≤ 0 ∧ dotInt v (A.reducedInter B).charVec ≤ 0 := by
    intro v hv hAv hBv
    have h1 : ∀ C : SignedSubset N, ∀ k : N,
        C.charVec k = 1 ∨ C.charVec k = -1 ∨ C.charVec k = 0 :=
      fun C k => SignedSubset.charVec_range C k
    rcases isBidirectedBoundary_iff.1 hv with ⟨i, j, _, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
    · simp only [dotInt_arcDiff, charVec_reducedUnion_eq, charVec_reducedInter_eq] at hAv hBv ⊢
      rcases h1 A i with hAi | hAi | hAi <;> rcases h1 A j with hAj | hAj | hAj <;>
        rcases h1 B i with hBi | hBi | hBi <;> rcases h1 B j with hBj | hBj | hBj <;>
        simp_all
    · simp only [dotInt_arcPos, charVec_reducedUnion_eq, charVec_reducedInter_eq] at hAv hBv ⊢
      rcases h1 A i with hAi | hAi | hAi <;> rcases h1 A j with hAj | hAj | hAj <;>
        rcases h1 B i with hBi | hBi | hBi <;> rcases h1 B j with hBj | hBj | hBj <;>
        simp_all
    · simp only [dotInt_arcNeg, charVec_reducedUnion_eq, charVec_reducedInter_eq] at hAv hBv ⊢
      rcases h1 A i with hAi | hAi | hAi <;> rcases h1 A j with hAj | hAj | hAj <;>
        rcases h1 B i with hBi | hBi | hBi <;> rcases h1 B j with hBj | hBj | hBj <;>
        simp_all
  rw [BidirectedGraph.mem_ideals_iff] at hA hB
  refine ⟨BidirectedGraph.mem_ideals_iff.2 fun v hv =>
      (hdot v (G.valid v hv) (hA v hv) (hB v hv)).1,
    BidirectedGraph.mem_ideals_iff.2 fun v hv =>
      (hdot v (G.valid v hv) (hA v hv) (hB v hv)).2⟩

/-! ### Principal ideals of a transitive bidirected graph and Galois duality -/

omit [Fintype N] in
private lemma add_arcDiff_arcPos_self (i j : N) :
    arcDiff i j + arcPos i j = arcPos i i := by
  funext x; simp [arcDiff_apply, arcPos_apply]

omit [Fintype N] in
private lemma add_arcDiff_arcDiff (i a b : N) :
    arcDiff i a + arcDiff a b = arcDiff i b := by
  funext x; simp [arcDiff_apply]

omit [Fintype N] in
private lemma add_arcPos_arcDiff (i a b : N) :
    arcPos i b + arcDiff a b = arcPos i a := by
  funext x; simp [arcPos_apply, arcDiff_apply]

omit [Fintype N] in
private lemma add_arcDiff_arcPos (i a b : N) :
    arcDiff i a + arcPos a b = arcPos i b := by
  funext x; simp [arcDiff_apply, arcPos_apply]; ring

omit [Fintype N] in
private lemma add_arcPos_arcNeg (i a b : N) :
    arcPos i a + arcNeg a b = arcDiff i b := by
  funext x; simp [arcPos_apply, arcNeg_apply, arcDiff_apply]; ring

omit [Fintype N] in
private lemma add_arcDiff_selfloopPos (i a : N) :
    arcDiff i a + arcPos a a = arcPos i a := by
  funext x; simp [arcDiff_apply, arcPos_apply]

omit [Fintype N] in
private lemma add_arcPos_selfloopNeg (i a : N) :
    arcPos i a + arcNeg a a = arcDiff i a := by
  funext x; simp [arcPos_apply, arcNeg_apply, arcDiff_apply]; ring

omit [Fintype N] in
private lemma not_isSelfloop_arcDiff {i j : N} (hij : i ≠ j) : ¬ IsSelfloop (arcDiff i j) := by
  intro h
  rcases isSelfloop_iff.1 h with ⟨a, h | h⟩
  · have h1 := congrFun h i
    have h2 := congrFun h j
    simp only [arcDiff_apply, arcPos_apply, ↓reduceIte, hij, hij.symm] at h1 h2
    split_ifs at h1 h2 <;> omega
  · have h1 := congrFun h i
    have h2 := congrFun h j
    simp only [arcDiff_apply, arcNeg_apply, ↓reduceIte, hij, hij.symm] at h1 h2
    split_ifs at h1 h2 <;> omega

omit [Fintype N] in
private lemma not_isSelfloop_arcPos {i j : N} (hij : i ≠ j) : ¬ IsSelfloop (arcPos i j) := by
  intro h
  rcases isSelfloop_iff.1 h with ⟨a, h | h⟩
  · have h1 := congrFun h i
    have h2 := congrFun h j
    simp only [arcPos_apply, ↓reduceIte, hij, hij.symm] at h1 h2
    split_ifs at h1 h2 <;> omega
  · have h1 := congrFun h i
    simp only [arcPos_apply, arcNeg_apply, ↓reduceIte, hij] at h1
    split_ifs at h1 <;> omega

omit [Fintype N] in
private lemma not_isSelfloop_arcNeg {i j : N} (hij : i ≠ j) : ¬ IsSelfloop (arcNeg i j) := by
  intro h
  rcases isSelfloop_iff.1 h with ⟨a, h | h⟩
  · have h1 := congrFun h i
    simp only [arcNeg_apply, arcPos_apply, ↓reduceIte, hij] at h1
    split_ifs at h1 <;> omega
  · have h1 := congrFun h i
    have h2 := congrFun h j
    simp only [arcNeg_apply, ↓reduceIte, hij, hij.symm] at h1 h2
    split_ifs at h1 h2 <;> omega

/-- For any transitive bidirected graph `G` and vertex `k` without positive selfloop `2 e_k`,
construct the principal positive ideal `D_G(+k)` and prove `D_G(+k) ∈ G.ideals`. -/
theorem exists_principalPosIdeal_of_notMem {G : BidirectedGraph N} (hG : G.IsTransitive)
    {k : N} (hk : arcPos k k ∉ G.arcs) :
    ∃ D : SignedSubset N, D ∈ G.ideals ∧
      (∀ j : N, j ∈ D.pos ↔ j = k ∨ arcDiff k j ∈ G.arcs) ∧
      (∀ j : N, j ∈ D.neg ↔ arcPos k j ∈ G.arcs) := by
  classical
  have htr := (BidirectedGraph.isTransitive_iff.1 hG).1
  have hdisj : Disjoint
      (Finset.univ.filter fun j => j = k ∨ arcDiff k j ∈ G.arcs)
      (Finset.univ.filter fun j => arcPos k j ∈ G.arcs) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    have hj1 := (Finset.mem_filter.1 h1).2
    have hj2 := (Finset.mem_filter.1 h2).2
    rcases hj1 with rfl | hdiff
    · exact hk hj2
    · have hkj : k ≠ j := by
        rintro rfl
        have h0 : arcDiff k k = 0 := by funext x; simp [arcDiff_apply]
        exact (G.valid _ hdiff).ne_zero h0
      have hopp : OppositelyIncident (arcDiff k j) (arcPos k j) :=
        oppositelyIncident_iff.2 ⟨j, by simp [arcDiff_apply, arcPos_apply, hkj.symm]⟩
      have hsum : arcDiff k j + arcPos k j = arcPos k k := add_arcDiff_arcPos_self k j
      have hne : arcDiff k j + arcPos k j ≠ 0 := by
        rw [hsum]; exact (isBidirectedBoundary_arcPos k k).ne_zero
      exact hk (hsum ▸ htr _ hdiff _ hj2
        (fun h => not_isSelfloop_arcDiff hkj h.1) hopp hne)
  let D : SignedSubset N :=
    { pos := Finset.univ.filter fun j => j = k ∨ arcDiff k j ∈ G.arcs
      neg := Finset.univ.filter fun j => arcPos k j ∈ G.arcs
      disjoint := hdisj }
  have hDp : ∀ j : N, j ∈ D.pos ↔ j = k ∨ arcDiff k j ∈ G.arcs := by
    intro j; simp [D]
  have hDn : ∀ j : N, j ∈ D.neg ↔ arcPos k j ∈ G.arcs := by
    intro j; simp [D]
  have hDmem : D ∈ G.ideals := by
    rw [BidirectedGraph.mem_ideals_iff]
    intro v hv
    have hv_b := G.valid v hv
    -- Helper: if `e_k - e_a ∈ G` and `e_k + e_a ∈ G`, then `2 e_k ∈ G`, contradiction.
    have hcontra_both : ∀ a : N, arcDiff k a ∈ G.arcs → arcPos k a ∈ G.arcs → False := by
      intro a h1 h2
      exact Finset.disjoint_left.1 D.disjoint ((hDp a).2 (Or.inr h1)) ((hDn a).2 h2)
    -- Helper: `a ∈ D.pos` and `2 e_a ∈ G` is impossible.
    have hnot_pos_loop : ∀ a : N, a ∈ D.pos → arcPos a a ∈ G.arcs → False := by
      intro a ha hloop
      rcases (hDp a).1 ha with rfl | hdiff
      · exact hk hloop
      · have hka : k ≠ a := by
          rintro rfl; exact (G.valid _ hdiff).ne_zero (by funext x; simp [arcDiff_apply])
        have hopp : OppositelyIncident (arcDiff k a) (arcPos a a) :=
          oppositelyIncident_iff.2 ⟨a, by simp [arcDiff_apply, arcPos_apply, hka.symm]⟩
        have hsum := add_arcDiff_selfloopPos k a
        have hne : arcDiff k a + arcPos a a ≠ 0 := by
          rw [hsum]; exact (isBidirectedBoundary_arcPos k a).ne_zero
        have hpos_ka : arcPos k a ∈ G.arcs :=
          hsum ▸ htr _ hdiff _ hloop (fun h => not_isSelfloop_arcDiff hka h.1) hopp hne
        exact hcontra_both a hdiff hpos_ka
    -- Helper: `a ∈ D.neg` and `-2 e_a ∈ G` is impossible.
    have hnot_neg_loop : ∀ a : N, a ∈ D.neg → arcNeg a a ∈ G.arcs → False := by
      intro a ha hloop
      have hpos_ka : arcPos k a ∈ G.arcs := (hDn a).1 ha
      have hka : k ≠ a := by rintro rfl; exact hk hpos_ka
      have hopp : OppositelyIncident (arcPos k a) (arcNeg a a) :=
        oppositelyIncident_iff.2 ⟨a, by simp [arcPos_apply, arcNeg_apply, hka.symm]⟩
      have hsum := add_arcPos_selfloopNeg k a
      have hne : arcPos k a + arcNeg a a ≠ 0 := by
        rw [hsum]; exact (isBidirectedBoundary_arcDiff hka).ne_zero
      have hdiff_ka : arcDiff k a ∈ G.arcs :=
        hsum ▸ htr _ hpos_ka _ hloop (fun h => not_isSelfloop_arcPos hka h.1) hopp hne
      exact hcontra_both a hdiff_ka hpos_ka
    rcases isBidirectedBoundary_iff.1 hv_b with ⟨a, b, hab, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
    · -- `v = e_a - e_b` (`a ≠ b`): need `D.charVec a ≤ D.charVec b`.
      rw [dotInt_arcDiff]
      rcases SignedSubset.charVec_range D a with hDa | hDa | hDa
      · have ha : a ∈ D.pos := SignedSubset.charVec_eq_one_iff.1 hDa
        have hb : b ∈ D.pos := by
          rcases (hDp a).1 ha with rfl | hdiff
          · exact (hDp b).2 (Or.inr hv)
          · by_cases hkb : k = b
            · exact (hDp b).2 (Or.inl hkb.symm)
            · have hka : k ≠ a := by
                rintro rfl; exact (G.valid _ hdiff).ne_zero (by funext x; simp [arcDiff_apply])
              have hopp : OppositelyIncident (arcDiff k a) (arcDiff a b) :=
                oppositelyIncident_iff.2 ⟨a, by simp [arcDiff_apply, hka.symm, hab]⟩
              have hsum := add_arcDiff_arcDiff k a b
              have hne : arcDiff k a + arcDiff a b ≠ 0 := by
                rw [hsum]; exact (isBidirectedBoundary_arcDiff hkb).ne_zero
              exact (hDp b).2 (Or.inr (hsum ▸ htr _ hdiff _ hv
                (fun h => not_isSelfloop_arcDiff hka h.1) hopp hne))
        rw [hDa, SignedSubset.charVec_of_mem_pos hb]; omega
      · rcases SignedSubset.charVec_range D b with hDb | hDb | hDb <;> omega
      · rcases SignedSubset.charVec_range D b with hDb | hDb | hDb
        · omega
        · exfalso
          have hb : b ∈ D.neg := SignedSubset.charVec_eq_neg_one_iff.1 hDb
          have hpos_kb : arcPos k b ∈ G.arcs := (hDn b).1 hb
          have hkb : k ≠ b := by rintro rfl; exact hk hpos_kb
          have hopp : OppositelyIncident (arcPos k b) (arcDiff a b) :=
            oppositelyIncident_iff.2 ⟨b, by simp [arcPos_apply, arcDiff_apply, hkb.symm, hab.symm]⟩
          have hsum := add_arcPos_arcDiff k a b
          have hne : arcPos k b + arcDiff a b ≠ 0 := by
            rw [hsum]; exact (isBidirectedBoundary_arcPos k a).ne_zero
          have hpos_ka : arcPos k a ∈ G.arcs :=
            hsum ▸ htr _ hpos_kb _ hv (fun h => not_isSelfloop_arcPos hkb h.1) hopp hne
          have ha_neg : a ∈ D.neg := (hDn a).2 hpos_ka
          have := SignedSubset.charVec_of_mem_neg ha_neg
          omega
        · omega
    · -- `v = e_a + e_b`: need `D.charVec a + D.charVec b ≤ 0`.
      rw [dotInt_arcPos]
      by_cases hab : a = b
      · subst hab
        rcases SignedSubset.charVec_range D a with hDa | hDa | hDa
        · exact absurd hv (hnot_pos_loop a (SignedSubset.charVec_eq_one_iff.1 hDa))
        · omega
        · omega
      · -- Helper: if `u ∈ D.pos` and `arcPos u w ∈ G` (`u ≠ w`), then `w ∈ D.neg`.
        have hstep_pos : ∀ u w : N, u ≠ w → u ∈ D.pos → arcPos u w ∈ G.arcs → w ∈ D.neg := by
          intro u w huw hu hpuw
          rcases (hDp u).1 hu with rfl | hdiff
          · exact (hDn w).2 hpuw
          · have hku : k ≠ u := by
              rintro rfl; exact (G.valid _ hdiff).ne_zero (by funext x; simp [arcDiff_apply])
            have hopp : OppositelyIncident (arcDiff k u) (arcPos u w) :=
              oppositelyIncident_iff.2 ⟨u, by simp [arcDiff_apply, arcPos_apply, hku.symm, huw]⟩
            have hsum := add_arcDiff_arcPos k u w
            have hne : arcDiff k u + arcPos u w ≠ 0 := by
              rw [hsum]; exact (isBidirectedBoundary_arcPos k w).ne_zero
            exact (hDn w).2 (hsum ▸ htr _ hdiff _ hpuw
              (fun h => not_isSelfloop_arcDiff hku h.1) hopp hne)
        rcases SignedSubset.charVec_range D a with hDa | hDa | hDa
        · have hb := hstep_pos a b hab (SignedSubset.charVec_eq_one_iff.1 hDa) hv
          rw [hDa, SignedSubset.charVec_of_mem_neg hb]; omega
        · rcases SignedSubset.charVec_range D b with hDb | hDb | hDb <;> omega
        · rcases SignedSubset.charVec_range D b with hDb | hDb | hDb
          · have ha := hstep_pos b a (Ne.symm hab) (SignedSubset.charVec_eq_one_iff.1 hDb)
              (arcPos_comm a b ▸ hv)
            have := SignedSubset.charVec_of_mem_neg ha; omega
          · omega
          · omega
    · -- `v = -e_a - e_b`: need `-(D.charVec a + D.charVec b) ≤ 0`.
      rw [dotInt_arcNeg]
      by_cases hab : a = b
      · subst hab
        rcases SignedSubset.charVec_range D a with hDa | hDa | hDa
        · omega
        · exact absurd hv (hnot_neg_loop a (SignedSubset.charVec_eq_neg_one_iff.1 hDa))
        · omega
      · have hstep_neg : ∀ u w : N, u ≠ w → u ∈ D.neg → arcNeg u w ∈ G.arcs → w ∈ D.pos := by
          intro u w huw hu hnuw
          have hpos_ku : arcPos k u ∈ G.arcs := (hDn u).1 hu
          have hku : k ≠ u := by rintro rfl; exact hk hpos_ku
          by_cases hkw : k = w
          · exact (hDp w).2 (Or.inl hkw.symm)
          · have hopp : OppositelyIncident (arcPos k u) (arcNeg u w) :=
              oppositelyIncident_iff.2 ⟨u, by simp [arcPos_apply, arcNeg_apply, hku.symm, huw]⟩
            have hsum := add_arcPos_arcNeg k u w
            have hne : arcPos k u + arcNeg u w ≠ 0 := by
              rw [hsum]; exact (isBidirectedBoundary_arcDiff hkw).ne_zero
            exact (hDp w).2 (Or.inr (hsum ▸ htr _ hpos_ku _ hnuw
              (fun h => not_isSelfloop_arcPos hku h.1) hopp hne))
        rcases SignedSubset.charVec_range D a with hDa | hDa | hDa
        · rcases SignedSubset.charVec_range D b with hDb | hDb | hDb <;> omega
        · have hb := hstep_neg a b hab (SignedSubset.charVec_eq_neg_one_iff.1 hDa) hv
          rw [hDa, SignedSubset.charVec_of_mem_pos hb]; omega
        · rcases SignedSubset.charVec_range D b with hDb | hDb | hDb
          · omega
          · have ha := hstep_neg b a (Ne.symm hab) (SignedSubset.charVec_eq_neg_one_iff.1 hDb)
              (arcNeg_comm a b ▸ hv)
            have := SignedSubset.charVec_of_mem_pos ha; omega
          · omega
  exact ⟨D, hDmem, hDp, hDn⟩

omit [Fintype N] in
/-- Negating every arc of a bidirected graph `G` (flipping all signs). -/
def BidirectedGraph.negate (G : BidirectedGraph N) : BidirectedGraph N where
  arcs := {v | -v ∈ G.arcs}
  valid := fun v hv => by
    have h := (G.valid (-v) hv).neg
    simpa using h

omit [Fintype N] in
theorem BidirectedGraph.isTransitive_negate {G : BidirectedGraph N} (hG : G.IsTransitive) :
    G.negate.IsTransitive := by
  rw [BidirectedGraph.isTransitive_iff] at hG ⊢
  refine ⟨?_, ?_⟩
  · intro v hv w hw hns hopp hne
    change -(v + w) ∈ G.arcs
    rw [neg_add]
    have hns' : ¬ (IsSelfloop (-v) ∧ IsSelfloop (-w)) := by
      rintro ⟨h1, h2⟩
      obtain ⟨i, hi⟩ := isSelfloop_iff.1 h1
      obtain ⟨j, hj⟩ := isSelfloop_iff.1 h2
      apply hns
      refine ⟨isSelfloop_iff.2 ⟨i, ?_⟩, isSelfloop_iff.2 ⟨j, ?_⟩⟩
      · rcases hi with h | h
        · right; rw [← neg_neg v, h]; exact neg_arcPos i i
        · left; rw [← neg_neg v, h]; exact neg_arcNeg i i
      · rcases hj with h | h
        · right; rw [← neg_neg w, h]; exact neg_arcPos j j
        · left; rw [← neg_neg w, h]; exact neg_arcNeg j j
    have hopp' : OppositelyIncident (-v) (-w) := by
      obtain ⟨k, hk⟩ := oppositelyIncident_iff.1 hopp
      exact oppositelyIncident_iff.2 ⟨k, by simp [hk]⟩
    have hne' : -v + -w ≠ 0 := by
      intro h; apply hne
      rw [← neg_add, neg_eq_zero] at h; exact h
    exact hG.1 (-v) hv (-w) hw hns' hopp' hne'
  · intro v hv w hw hd
    obtain ⟨i, j, hij, hv', hw'⟩ := diffVertexSelfloops_iff.1 hd
    have hd' : DiffVertexSelfloops (-v) (-w) := by
      refine diffVertexSelfloops_iff.2 ⟨i, j, hij, ?_, ?_⟩
      · rcases hv' with rfl | rfl
        · exact Or.inr (neg_arcPos i i)
        · exact Or.inl (neg_arcNeg i i)
      · rcases hw' with rfl | rfl
        · exact Or.inr (neg_arcPos j j)
        · exact Or.inl (neg_arcNeg j j)
    obtain ⟨u, hu, h2⟩ := hG.2 (-v) hv (-w) hw hd'
    refine ⟨-u, by change -(-u) ∈ G.arcs; simpa using hu, ?_⟩
    funext x
    have hx := congrFun h2 x
    simp only [Pi.smul_apply, nsmul_eq_mul, Pi.add_apply, Pi.neg_apply] at hx ⊢
    omega

/-- Symmetric principal negative ideal `D_G(-k)` for any transitive bidirected graph `G` with
`-2 e_k ∉ G.arcs`. -/
theorem exists_principalNegIdeal_of_notMem {G : BidirectedGraph N} (hG : G.IsTransitive)
    {k : N} (hk : arcNeg k k ∉ G.arcs) :
    ∃ D : SignedSubset N, D ∈ G.ideals ∧
      (∀ j : N, j ∈ D.pos ↔ arcNeg k j ∈ G.arcs) ∧
      (∀ j : N, j ∈ D.neg ↔ j = k ∨ arcDiff j k ∈ G.arcs) := by
  have hk' : arcPos k k ∉ G.negate.arcs := by
    intro h; apply hk; change -arcPos k k ∈ G.arcs at h; simpa using h
  obtain ⟨D, hDmem, hDp, hDn⟩ :=
    exists_principalPosIdeal_of_notMem (BidirectedGraph.isTransitive_negate hG) hk'
  refine ⟨D.flip, ?_, ?_, ?_⟩
  · rw [BidirectedGraph.mem_ideals_iff]
    intro v hv
    have h1 := BidirectedGraph.mem_ideals_iff.1 hDmem (-v)
      (by change -(-v) ∈ G.arcs; simpa using hv)
    have h2 : dotInt v D.flip.charVec = dotInt (-v) D.charVec := by
      simp only [dotInt_eq_sum, Pi.neg_apply, SignedSubset.charVec_flip]
      refine Finset.sum_congr rfl fun i _ => by ring
    omega
  · intro j
    rw [SignedSubset.pos_flip, hDn j]
    change -arcPos k j ∈ G.arcs ↔ arcNeg k j ∈ G.arcs
    simp
  · intro j
    rw [SignedSubset.neg_flip, hDp j]
    change j = k ∨ -arcDiff k j ∈ G.arcs ↔ j = k ∨ arcDiff j k ∈ G.arcs
    simp

/-- **Signed Birkhoff Galois Duality (acyclic or not)**: Every transitive bidirected graph `G` is
uniquely recovered from its ideal family `ℐ(G)` via `familyBidirectedGraph G.ideals = G`. -/
theorem familyBidirectedGraph_ideals_eq_self {G : BidirectedGraph N} (hG : G.IsTransitive) :
    familyBidirectedGraph G.ideals = G := by
  ext v
  rw [mem_familyBidirectedGraph_iff]
  constructor
  · rintro ⟨hv_b, hall⟩
    have htr2 := (BidirectedGraph.isTransitive_iff.1 hG).2
    rcases isBidirectedBoundary_iff.1 hv_b with ⟨i, j, hij, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
    · -- `v = e_i - e_j` (`i ≠ j`)
      by_cases hi : arcPos i i ∈ G.arcs
      · by_cases hj : arcNeg j j ∈ G.arcs
        · obtain ⟨u, hu, h2⟩ := htr2 _ hi _ hj
            (diffVertexSelfloops_iff.2 ⟨i, j, hij, Or.inl rfl, Or.inr rfl⟩)
          have heq : u = arcDiff i j := by
            funext x
            have hx := congrFun h2 x
            simp only [Pi.smul_apply, nsmul_eq_mul, Pi.add_apply, arcPos_apply, arcNeg_apply,
              arcDiff_apply] at hx ⊢
            split_ifs at hx ⊢ <;> omega
          exact heq ▸ hu
        · obtain ⟨D, hDmem, _, hDn⟩ := exists_principalNegIdeal_of_notMem hG hj
          have hle := hall D hDmem
          rw [dotInt_arcDiff] at hle
          have hDj : D.charVec j = -1 := SignedSubset.charVec_of_mem_neg ((hDn j).2 (Or.inl rfl))
          have hDi : D.charVec i = -1 := by
            rcases SignedSubset.charVec_range D i with h | h | h <;> omega
          rcases (hDn i).1 (SignedSubset.charVec_eq_neg_one_iff.1 hDi) with rfl | hmem
          · exact absurd rfl hij
          · exact hmem
      · obtain ⟨D, hDmem, hDp, _⟩ := exists_principalPosIdeal_of_notMem hG hi
        have hle := hall D hDmem
        rw [dotInt_arcDiff] at hle
        have hDi : D.charVec i = 1 := SignedSubset.charVec_of_mem_pos ((hDp i).2 (Or.inl rfl))
        have hDj : D.charVec j = 1 := by
          rcases SignedSubset.charVec_range D j with h | h | h <;> omega
        rcases (hDp j).1 (SignedSubset.charVec_eq_one_iff.1 hDj) with rfl | hmem
        · exact absurd rfl hij
        · exact hmem
    · -- `v = e_i + e_j`
      by_cases hij : i = j
      · subst hij
        by_contra hi
        obtain ⟨D, hDmem, hDp, _⟩ := exists_principalPosIdeal_of_notMem hG hi
        have hle := hall D hDmem
        rw [dotInt_arcPos] at hle
        have hDi : D.charVec i = 1 := SignedSubset.charVec_of_mem_pos ((hDp i).2 (Or.inl rfl))
        omega
      · by_cases hi : arcPos i i ∈ G.arcs
        · by_cases hj : arcPos j j ∈ G.arcs
          · obtain ⟨u, hu, h2⟩ := htr2 _ hi _ hj
              (diffVertexSelfloops_iff.2 ⟨i, j, hij, Or.inl rfl, Or.inl rfl⟩)
            have heq : u = arcPos i j := by
              funext x
              have hx := congrFun h2 x
              simp only [Pi.smul_apply, nsmul_eq_mul, Pi.add_apply, arcPos_apply] at hx ⊢
              split_ifs at hx ⊢ <;> omega
            exact heq ▸ hu
          · obtain ⟨D, hDmem, hDp, hDn⟩ := exists_principalPosIdeal_of_notMem hG hj
            have hle := hall D hDmem
            rw [dotInt_arcPos] at hle
            have hDj : D.charVec j = 1 := SignedSubset.charVec_of_mem_pos ((hDp j).2 (Or.inl rfl))
            have hDi : D.charVec i = -1 := by
              rcases SignedSubset.charVec_range D i with h | h | h <;> omega
            have hmem := (hDn i).1 (SignedSubset.charVec_eq_neg_one_iff.1 hDi)
            exact arcPos_comm j i ▸ hmem
        · obtain ⟨D, hDmem, hDp, hDn⟩ := exists_principalPosIdeal_of_notMem hG hi
          have hle := hall D hDmem
          rw [dotInt_arcPos] at hle
          have hDi : D.charVec i = 1 := SignedSubset.charVec_of_mem_pos ((hDp i).2 (Or.inl rfl))
          have hDj : D.charVec j = -1 := by
            rcases SignedSubset.charVec_range D j with h | h | h <;> omega
          exact (hDn j).1 (SignedSubset.charVec_eq_neg_one_iff.1 hDj)
    · -- `v = -e_i - e_j`
      by_cases hij : i = j
      · subst hij
        by_contra hi
        obtain ⟨D, hDmem, _, hDn⟩ := exists_principalNegIdeal_of_notMem hG hi
        have hle := hall D hDmem
        rw [dotInt_arcNeg] at hle
        have hDi : D.charVec i = -1 := SignedSubset.charVec_of_mem_neg ((hDn i).2 (Or.inl rfl))
        omega
      · by_cases hi : arcNeg i i ∈ G.arcs
        · by_cases hj : arcNeg j j ∈ G.arcs
          · obtain ⟨u, hu, h2⟩ := htr2 _ hi _ hj
              (diffVertexSelfloops_iff.2 ⟨i, j, hij, Or.inr rfl, Or.inr rfl⟩)
            have heq : u = arcNeg i j := by
              funext x
              have hx := congrFun h2 x
              simp only [Pi.smul_apply, nsmul_eq_mul, Pi.add_apply, arcNeg_apply] at hx ⊢
              split_ifs at hx ⊢ <;> omega
            exact heq ▸ hu
          · obtain ⟨D, hDmem, hDp, hDn⟩ := exists_principalNegIdeal_of_notMem hG hj
            have hle := hall D hDmem
            rw [dotInt_arcNeg] at hle
            have hDj : D.charVec j = -1 := SignedSubset.charVec_of_mem_neg ((hDn j).2 (Or.inl rfl))
            have hDi : D.charVec i = 1 := by
              rcases SignedSubset.charVec_range D i with h | h | h <;> omega
            have hmem := (hDp i).1 (SignedSubset.charVec_eq_one_iff.1 hDi)
            exact arcNeg_comm j i ▸ hmem
        · obtain ⟨D, hDmem, hDp, hDn⟩ := exists_principalNegIdeal_of_notMem hG hi
          have hle := hall D hDmem
          rw [dotInt_arcNeg] at hle
          have hDi : D.charVec i = -1 := SignedSubset.charVec_of_mem_neg ((hDn i).2 (Or.inl rfl))
          have hDj : D.charVec j = 1 := by
            rcases SignedSubset.charVec_range D j with h | h | h <;> omega
          exact (hDp j).1 (SignedSubset.charVec_eq_one_iff.1 hDj)
  · intro hv
    exact ⟨G.valid v hv, fun A hA => BidirectedGraph.mem_ideals_iff.1 hA v hv⟩

/-- Two transitive bidirected graphs with the same ideal family are identical. -/
theorem transitive_eq_of_ideals_eq {G₁ G₂ : BidirectedGraph N}
    (h₁ : G₁.IsTransitive) (h₂ : G₂.IsTransitive) (hI : G₁.ideals = G₂.ideals) :
    G₁ = G₂ := by
  rw [← familyBidirectedGraph_ideals_eq_self h₁, ← familyBidirectedGraph_ideals_eq_self h₂, hI]

end IdealsAndGalois

/-! ### Saturation, dependence, and the signed poset `G(x)` of a vertex -/

section SaturationAndDependence

variable {N : Type*} [DecidableEq N]

/-- Characterization of positive saturation: `i ∈ sat^{(+)}(x) ↔ ∃ A ∈ ℱ(x), i ∈ A.pos`. -/
theorem mem_satPos_iff_exists_mem_tightFamily [Finite N] {f : SignedSubset N → ℝ} {x : N → ℝ}
    (hx : x ∈ bisubmodularPolyhedron f) {i : N} :
    i ∈ satPos f x ↔ ∃ A ∈ tightFamily f x, i ∈ A.pos := by
  have := Fintype.ofFinite N
  constructor
  · intro hsat
    by_contra hnone
    push Not at hnone
    rw [bisubmodularPolyhedron_eq_tauCeti_polyhedron] at hx
    obtain ⟨t, ht0, hslack⟩ :=
      TauCeti.exists_pos_forall_add_smul_mem_polyhedron hx (Pi.single i (1 : ℝ))
    have hmem : x + t • Pi.single i (1 : ℝ) ∈ bisubmodularPolyhedron f := by
      rw [bisubmodularPolyhedron_eq_tauCeti_polyhedron]
      refine hslack t (abs_of_pos ht0).le fun A hA => ?_
      rw [TauCeti.mem_activeSet, negEvalSignedDual_apply, neg_inj] at hA
      have hni : i ∉ A.pos := hnone A (mem_tightFamily_iff.2 hA)
      rw [negEvalSignedDual_apply, evalSigned_eq_sum_charVec]
      have hsum : ∑ k : N, (A.charVec k : ℝ) * (Pi.single i (1 : ℝ) : N → ℝ) k =
          (A.charVec i : ℝ) := by
        simp [Pi.single_apply]
      rw [hsum]
      have hle0 : A.charVec i ≤ 0 := by
        rcases SignedSubset.charVec_range A i with h | h | h
        · exact absurd (SignedSubset.charVec_eq_one_iff.1 h) hni
        · omega
        · omega
      have hle0R : (A.charVec i : ℝ) ≤ 0 := by exact_mod_cast hle0
      nlinarith
    exact mem_satPos_iff.1 hsat t ht0 hmem
  · rintro ⟨A, hA, hiA⟩
    rw [mem_satPos_iff]
    intro α hα hmem
    have hle := mem_bisubmodularPolyhedron_iff.1 hmem A
    rw [evalSigned_add, evalSigned_smul, mem_tightFamily_iff.1 hA, evalSigned_eq_sum_charVec] at hle
    have hsum : ∑ k : N, (A.charVec k : ℝ) * (Pi.single i (1 : ℝ) : N → ℝ) k = 1 := by
      simp [Pi.single_apply, SignedSubset.charVec_of_mem_pos hiA]
    rw [hsum] at hle
    linarith

/-- Characterization of negative saturation: `i ∈ sat^{(-)}(x) ↔ ∃ A ∈ ℱ(x), i ∈ A.neg`. -/
theorem mem_satNeg_iff_exists_mem_tightFamily [Finite N] {f : SignedSubset N → ℝ} {x : N → ℝ}
    (hx : x ∈ bisubmodularPolyhedron f) {i : N} :
    i ∈ satNeg f x ↔ ∃ A ∈ tightFamily f x, i ∈ A.neg := by
  have := Fintype.ofFinite N
  constructor
  · intro hsat
    by_contra hnone
    push Not at hnone
    rw [bisubmodularPolyhedron_eq_tauCeti_polyhedron] at hx
    obtain ⟨t, ht0, hslack⟩ :=
      TauCeti.exists_pos_forall_add_smul_mem_polyhedron hx (-Pi.single i (1 : ℝ))
    have hmem : x - t • Pi.single i (1 : ℝ) ∈ bisubmodularPolyhedron f := by
      have hsub : x - t • Pi.single i (1 : ℝ) = x + t • (-Pi.single i (1 : ℝ)) := by
        rw [smul_neg, sub_eq_add_neg]
      rw [hsub, bisubmodularPolyhedron_eq_tauCeti_polyhedron]
      refine hslack t (abs_of_pos ht0).le fun A hA => ?_
      rw [TauCeti.mem_activeSet, negEvalSignedDual_apply, neg_inj] at hA
      have hni : i ∉ A.neg := hnone A (mem_tightFamily_iff.2 hA)
      rw [negEvalSignedDual_apply, evalSigned_eq_sum_charVec]
      have hsum : ∑ k : N, (A.charVec k : ℝ) * (-Pi.single i (1 : ℝ) : N → ℝ) k =
          -(A.charVec i : ℝ) := by
        simp [Pi.single_apply]
      rw [hsum, neg_neg]
      have hge0 : 0 ≤ A.charVec i := by
        rcases SignedSubset.charVec_range A i with h | h | h
        · omega
        · exact absurd (SignedSubset.charVec_eq_neg_one_iff.1 h) hni
        · omega
      have hge0R : (0 : ℝ) ≤ (A.charVec i : ℝ) := by exact_mod_cast hge0
      nlinarith
    exact mem_satNeg_iff.1 hsat t ht0 hmem
  · rintro ⟨A, hA, hiA⟩
    rw [mem_satNeg_iff]
    intro α hα hmem
    have hle := mem_bisubmodularPolyhedron_iff.1 hmem A
    rw [evalSigned_sub, evalSigned_smul, mem_tightFamily_iff.1 hA, evalSigned_eq_sum_charVec] at hle
    have hsum : ∑ k : N, (A.charVec k : ℝ) * (Pi.single i (1 : ℝ) : N → ℝ) k = -1 := by
      simp [Pi.single_apply, SignedSubset.charVec_of_mem_neg hiA]
    rw [hsum] at hle
    linarith

private lemma finset_reducedInter_mem_tightFamily [Finite N] {f : SignedSubset N → ℝ}
    (hf : IsBisubmodular f) {x : N → ℝ} (hx : x ∈ bisubmodularPolyhedron f)
    {S : Finset (SignedSubset N)} (hSne : S.Nonempty) (hS : ∀ A ∈ S, A ∈ tightFamily f x) :
    ∃ M ∈ tightFamily f x,
      (∀ j : N, j ∈ M.pos ↔ ∀ A ∈ S, j ∈ A.pos) ∧
      (∀ j : N, j ∈ M.neg ↔ ∀ A ∈ S, j ∈ A.neg) := by
  induction hSne using Finset.Nonempty.cons_induction with
  | singleton A =>
    exact ⟨A, hS A (Finset.mem_singleton_self A), fun j => by simp, fun j => by simp⟩
  | cons A T hAT hTne ih =>
    obtain ⟨M, hM, hMp, hMn⟩ := ih (fun B hB => hS B (Finset.mem_cons_of_mem hB))
    have hA : A ∈ tightFamily f x := hS A (Finset.mem_cons_self A T)
    refine ⟨A.reducedInter M, (tightFamily_closed_reducedUnion_reducedInter hf hx hA hM).2,
      fun j => ?_, fun j => ?_⟩
    · simp only [SignedSubset.mem_reducedInter_pos, hMp, Finset.mem_cons, forall_eq_or_imp]
    · simp only [SignedSubset.mem_reducedInter_neg, hMn, Finset.mem_cons, forall_eq_or_imp]

variable [Fintype N]

/-- For `i ∈ sat^{(+)}(x)`, `dep(x, +i)` belongs to `ℱ(x)` and is the minimum element of `ℱ(x)`
having `i` in its positive part. -/
theorem depPos_mem_tightFamily {f : SignedSubset N → ℝ} (hf : IsBisubmodular f)
    {x : N → ℝ} (hx : x ∈ bisubmodularPolyhedron f) {i : N} (hi : i ∈ satPos f x) :
    depPos f x i ∈ tightFamily f x ∧ i ∈ (depPos f x i).pos ∧
      ∀ A ∈ tightFamily f x, i ∈ A.pos → depPos f x i ≤ A := by
  classical
  have hex := (mem_satPos_iff_exists_mem_tightFamily hx).1 hi
  let S : Finset (SignedSubset N) := Finset.univ.filter fun A => A ∈ tightFamily f x ∧ i ∈ A.pos
  have hSne : S.Nonempty := by
    obtain ⟨A₀, hA₀, hi₀⟩ := hex
    exact ⟨A₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hA₀, hi₀⟩⟩
  obtain ⟨M, hM, hMp, hMn⟩ := finset_reducedInter_mem_tightFamily hf hx hSne
    (fun A hA => (Finset.mem_filter.1 hA).2.1)
  have heq : depPos f x i = M := by
    ext j
    · rw [mem_depPos_pos_iff hex, hMp]
      simp [S]
    · rw [mem_depPos_neg_iff hex, hMn]
      simp [S]
  refine ⟨heq ▸ hM, (mem_depPos_pos_iff hex).2 fun _ _ h => h, fun A hA hiA => ?_⟩
  exact ⟨fun j hj => (mem_depPos_pos_iff hex).1 hj A hA hiA,
    fun j hj => (mem_depPos_neg_iff hex).1 hj A hA hiA⟩

/-- For `i ∈ sat^{(-)}(x)`, `dep(x, -i)` belongs to `ℱ(x)` and is the minimum element of `ℱ(x)`
having `i` in its negative part. -/
theorem depNeg_mem_tightFamily {f : SignedSubset N → ℝ} (hf : IsBisubmodular f)
    {x : N → ℝ} (hx : x ∈ bisubmodularPolyhedron f) {i : N} (hi : i ∈ satNeg f x) :
    depNeg f x i ∈ tightFamily f x ∧ i ∈ (depNeg f x i).neg ∧
      ∀ A ∈ tightFamily f x, i ∈ A.neg → depNeg f x i ≤ A := by
  classical
  have hex := (mem_satNeg_iff_exists_mem_tightFamily hx).1 hi
  let S : Finset (SignedSubset N) := Finset.univ.filter fun A => A ∈ tightFamily f x ∧ i ∈ A.neg
  have hSne : S.Nonempty := by
    obtain ⟨A₀, hA₀, hi₀⟩ := hex
    exact ⟨A₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hA₀, hi₀⟩⟩
  obtain ⟨M, hM, hMp, hMn⟩ := finset_reducedInter_mem_tightFamily hf hx hSne
    (fun A hA => (Finset.mem_filter.1 hA).2.1)
  have heq : depNeg f x i = M := by
    ext j
    · rw [mem_depNeg_pos_iff hex, hMp]
      simp [S]
    · rw [mem_depNeg_neg_iff hex, hMn]
      simp [S]
  refine ⟨heq ▸ hM, (mem_depNeg_neg_iff hex).2 fun _ _ h => h, fun A hA hiA => ?_⟩
  exact ⟨fun j hj => (mem_depNeg_pos_iff hex).1 hj A hA hiA,
    fun j hj => (mem_depNeg_neg_iff hex).1 hj A hA hiA⟩

/-- Symmetry of signed dependence for `(2a)`: when `i ∈ sat^{(+)}(x)` and `j ∈ sat^{(-)}(x)`,
`j ∈ dep(x, +i)^+ ↔ i ∈ dep(x, -j)^-`. -/
theorem mem_depPos_pos_iff_mem_depNeg_neg {f : SignedSubset N → ℝ} (hf : IsBisubmodular f)
    {x : N → ℝ} (hx : x ∈ bisubmodularPolyhedron f) {i j : N}
    (hi : i ∈ satPos f x) (hj : j ∈ satNeg f x) :
    j ∈ (depPos f x i).pos ↔ i ∈ (depNeg f x j).neg := by
  have ⟨hDi, hii, hDi_min⟩ := depPos_mem_tightFamily hf hx hi
  have ⟨hDj, hjj, hDj_min⟩ := depNeg_mem_tightFamily hf hx hj
  constructor
  · intro hjDi
    by_contra hiDj
    have hU := (tightFamily_closed_reducedUnion_reducedInter hf hx hDi hDj).1
    have hiU : i ∈ ((depPos f x i).reducedUnion (depNeg f x j)).pos :=
      SignedSubset.mem_reducedUnion_pos.2
        ⟨Or.inl hii, Finset.disjoint_left.1 (depPos f x i).disjoint hii, hiDj⟩
    have hj_not : j ∉ ((depPos f x i).reducedUnion (depNeg f x j)).pos := fun h =>
      (SignedSubset.mem_reducedUnion_pos.1 h).2.2 hjj
    exact hj_not ((hDi_min _ hU hiU).1 hjDi)
  · intro hiDj
    by_contra hjDi
    have hU := (tightFamily_closed_reducedUnion_reducedInter hf hx hDj hDi).1
    have hjU : j ∈ ((depNeg f x j).reducedUnion (depPos f x i)).neg :=
      SignedSubset.mem_reducedUnion_neg.2
        ⟨Or.inl hjj, Finset.disjoint_right.1 (depNeg f x j).disjoint hjj, hjDi⟩
    have hi_not : i ∉ ((depNeg f x j).reducedUnion (depPos f x i)).neg := fun h =>
      (SignedSubset.mem_reducedUnion_neg.1 h).2.2 hii
    exact hi_not ((hDj_min _ hU hjU).2 hiDj)

/-- Symmetry of signed dependence for `(2b)` (also used in the "Furthermore" part of
Lemma `capacity`): when `i, j ∈ sat^{(+)}(x)`, `j ∈ dep(x, +i)^- ↔ i ∈ dep(x, +j)^-`. -/
theorem mem_depPos_neg_iff_symm {f : SignedSubset N → ℝ} (hf : IsBisubmodular f)
    {x : N → ℝ} (hx : x ∈ bisubmodularPolyhedron f) {i j : N}
    (hi : i ∈ satPos f x) (hj : j ∈ satPos f x) :
    j ∈ (depPos f x i).neg ↔ i ∈ (depPos f x j).neg := by
  have haux : ∀ a b : N, a ∈ satPos f x → b ∈ satPos f x →
      b ∈ (depPos f x a).neg → a ∈ (depPos f x b).neg := by
    intro a b ha hb hba
    have ⟨hDa, haa, hDa_min⟩ := depPos_mem_tightFamily hf hx ha
    have ⟨hDb, hbb, _⟩ := depPos_mem_tightFamily hf hx hb
    by_contra hab
    have hU := (tightFamily_closed_reducedUnion_reducedInter hf hx hDa hDb).1
    have haU : a ∈ ((depPos f x a).reducedUnion (depPos f x b)).pos :=
      SignedSubset.mem_reducedUnion_pos.2
        ⟨Or.inl haa, Finset.disjoint_left.1 (depPos f x a).disjoint haa, hab⟩
    have hb_not : b ∉ ((depPos f x a).reducedUnion (depPos f x b)).neg := fun h =>
      (SignedSubset.mem_reducedUnion_neg.1 h).2.2 hbb
    exact hb_not ((hDa_min _ hU haU).2 hba)
  exact ⟨haux i j hi hj, haux j i hj hi⟩

/-- Symmetry of signed dependence for `(2c)`: when `i, j ∈ sat^{(-)}(x)`,
`j ∈ dep(x, -i)^+ ↔ i ∈ dep(x, -j)^+`. -/
theorem mem_depNeg_pos_iff_symm {f : SignedSubset N → ℝ} (hf : IsBisubmodular f)
    {x : N → ℝ} (hx : x ∈ bisubmodularPolyhedron f) {i j : N}
    (hi : i ∈ satNeg f x) (hj : j ∈ satNeg f x) :
    j ∈ (depNeg f x i).pos ↔ i ∈ (depNeg f x j).pos := by
  have haux : ∀ a b : N, a ∈ satNeg f x → b ∈ satNeg f x →
      b ∈ (depNeg f x a).pos → a ∈ (depNeg f x b).pos := by
    intro a b ha hb hba
    have ⟨hDa, haa, hDa_min⟩ := depNeg_mem_tightFamily hf hx ha
    have ⟨hDb, hbb, _⟩ := depNeg_mem_tightFamily hf hx hb
    by_contra hab
    have hU := (tightFamily_closed_reducedUnion_reducedInter hf hx hDa hDb).1
    have haU : a ∈ ((depNeg f x a).reducedUnion (depNeg f x b)).neg :=
      SignedSubset.mem_reducedUnion_neg.2
        ⟨Or.inl haa, Finset.disjoint_right.1 (depNeg f x a).disjoint haa, hab⟩
    have hb_not : b ∉ ((depNeg f x a).reducedUnion (depNeg f x b)).pos := fun h =>
      (SignedSubset.mem_reducedUnion_pos.1 h).2.2 hbb
    exact hb_not ((hDa_min _ hU haU).1 hba)
  exact ⟨haux i j hi hj, haux j i hj hi⟩

/-- Membership characterizations for each of the five arc types in `vertexSignedPoset f x`. -/
theorem arcPos_self_mem_vertexSignedPoset_iff {f : SignedSubset N → ℝ} {x : N → ℝ}
    (hx : x ∈ bisubmodularPolyhedron f) {i : N} :
    arcPos i i ∈ (vertexSignedPoset f x).arcs ↔ i ∉ satPos f x := by
  rw [mem_vertexSignedPoset_iff, mem_satPos_iff_exists_mem_tightFamily hx]
  push Not
  refine ⟨fun h A hA hi => ?_, fun h => ⟨isBidirectedBoundary_arcPos i i, fun A hA => ?_⟩⟩
  · have hle := h.2 A hA
    rw [dotInt_arcPos, SignedSubset.charVec_of_mem_pos hi] at hle
    omega
  · rw [dotInt_arcPos]
    rcases SignedSubset.charVec_range A i with h1 | h1 | h1
    · exact absurd (SignedSubset.charVec_eq_one_iff.1 h1) (h A hA)
    · omega
    · omega

theorem arcNeg_self_mem_vertexSignedPoset_iff {f : SignedSubset N → ℝ} {x : N → ℝ}
    (hx : x ∈ bisubmodularPolyhedron f) {i : N} :
    arcNeg i i ∈ (vertexSignedPoset f x).arcs ↔ i ∉ satNeg f x := by
  rw [mem_vertexSignedPoset_iff, mem_satNeg_iff_exists_mem_tightFamily hx]
  push Not
  refine ⟨fun h A hA hi => ?_, fun h => ⟨isBidirectedBoundary_arcNeg i i, fun A hA => ?_⟩⟩
  · have hle := h.2 A hA
    rw [dotInt_arcNeg, SignedSubset.charVec_of_mem_neg hi] at hle
    omega
  · rw [dotInt_arcNeg]
    rcases SignedSubset.charVec_range A i with h1 | h1 | h1
    · omega
    · exact absurd (SignedSubset.charVec_eq_neg_one_iff.1 h1) (h A hA)
    · omega

/-- The transitive closure of `G(ℱ(x))` (defined by conditions (1a)–(2c) of Section 2.2) equals
`vertexSignedPoset f x`. -/
theorem transitiveClosure_vertexGraphRaw_eq_vertexSignedPoset {f : SignedSubset N → ℝ}
    (hf : IsBisubmodular f) {x : N → ℝ} (hx : x ∈ bisubmodularPolyhedron f) :
    (vertexGraphRaw f x).transitiveClosure = vertexSignedPoset f x := by
  have htr : (vertexSignedPoset f x).IsTransitive := by
    rw [vertexSignedPoset_eq_familyBidirectedGraph]
    exact isTransitive_familyBidirectedGraph (tightFamily f x)
  have hsub : (vertexGraphRaw f x).arcs ⊆ (vertexSignedPoset f x).arcs := by
    intro v hv
    rcases (mem_vertexGraphRaw_iff.1 hv) with
      ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, j, hij, hcond, rfl⟩ |
      ⟨i, j, hij, hcond, rfl⟩ | ⟨i, j, hij, hcond, rfl⟩
    · exact (arcPos_self_mem_vertexSignedPoset_iff hx).2 hi
    · exact (arcNeg_self_mem_vertexSignedPoset_iff hx).2 hi
    · rw [mem_vertexSignedPoset_iff]
      refine ⟨isBidirectedBoundary_arcDiff hij, fun A hA => ?_⟩
      rw [dotInt_arcDiff]
      rcases hcond with ⟨hi, hjDi⟩ | ⟨hj, hiDj⟩
      · have h1 : i ∈ A.pos → j ∈ A.pos := fun hiA =>
          (depPos_mem_tightFamily hf hx hi).2.2 A hA hiA |>.1 hjDi
        have h2 : j ∈ A.neg → i ∈ A.neg := fun hjA => by
          have hj : j ∈ satNeg f x := (mem_satNeg_iff_exists_mem_tightFamily hx).2 ⟨A, hA, hjA⟩
          have hiDj := (mem_depPos_pos_iff_mem_depNeg_neg hf hx hi hj).1 hjDi
          exact (depNeg_mem_tightFamily hf hx hj).2.2 A hA hjA |>.2 hiDj
        rcases SignedSubset.charVec_range A i with hAi | hAi | hAi <;>
          rcases SignedSubset.charVec_range A j with hAj | hAj | hAj
        · omega
        · have := h1 (SignedSubset.charVec_eq_one_iff.1 hAi)
          have := SignedSubset.charVec_of_mem_pos this; omega
        · have := h1 (SignedSubset.charVec_eq_one_iff.1 hAi)
          have := SignedSubset.charVec_of_mem_pos this; omega
        · omega
        · omega
        · omega
        · omega
        · have := h2 (SignedSubset.charVec_eq_neg_one_iff.1 hAj)
          have := SignedSubset.charVec_of_mem_neg this; omega
        · omega
      · have h2 : j ∈ A.neg → i ∈ A.neg := fun hjA =>
          (depNeg_mem_tightFamily hf hx hj).2.2 A hA hjA |>.2 hiDj
        have h1 : i ∈ A.pos → j ∈ A.pos := fun hiA => by
          have hi : i ∈ satPos f x := (mem_satPos_iff_exists_mem_tightFamily hx).2 ⟨A, hA, hiA⟩
          have hjDi := (mem_depPos_pos_iff_mem_depNeg_neg hf hx hi hj).2 hiDj
          exact (depPos_mem_tightFamily hf hx hi).2.2 A hA hiA |>.1 hjDi
        rcases SignedSubset.charVec_range A i with hAi | hAi | hAi <;>
          rcases SignedSubset.charVec_range A j with hAj | hAj | hAj
        · omega
        · have := h1 (SignedSubset.charVec_eq_one_iff.1 hAi)
          have := SignedSubset.charVec_of_mem_pos this; omega
        · have := h1 (SignedSubset.charVec_eq_one_iff.1 hAi)
          have := SignedSubset.charVec_of_mem_pos this; omega
        · omega
        · omega
        · omega
        · omega
        · have := h2 (SignedSubset.charVec_eq_neg_one_iff.1 hAj)
          have := SignedSubset.charVec_of_mem_neg this; omega
        · omega
    · rw [mem_vertexSignedPoset_iff]
      refine ⟨isBidirectedBoundary_arcPos i j, fun A hA => ?_⟩
      rw [dotInt_arcPos]
      have haux : ∀ a b : N, a ∈ satPos f x → b ∈ (depPos f x a).neg →
          A.charVec a + A.charVec b ≤ 0 := by
        intro a b ha hba
        have h1 : a ∈ A.pos → b ∈ A.neg := fun haA =>
          (depPos_mem_tightFamily hf hx ha).2.2 A hA haA |>.2 hba
        have h2 : b ∈ A.pos → a ∈ A.neg := fun hbA => by
          have hb : b ∈ satPos f x := (mem_satPos_iff_exists_mem_tightFamily hx).2 ⟨A, hA, hbA⟩
          have hab := (mem_depPos_neg_iff_symm hf hx ha hb).1 hba
          exact (depPos_mem_tightFamily hf hx hb).2.2 A hA hbA |>.2 hab
        rcases SignedSubset.charVec_range A a with hAa | hAa | hAa <;>
          rcases SignedSubset.charVec_range A b with hAb | hAb | hAb
        · have := SignedSubset.charVec_of_mem_neg (h1 (SignedSubset.charVec_eq_one_iff.1 hAa))
          omega
        · omega
        · have := SignedSubset.charVec_of_mem_neg (h1 (SignedSubset.charVec_eq_one_iff.1 hAa))
          omega
        · omega
        · omega
        · omega
        · have := SignedSubset.charVec_of_mem_neg (h2 (SignedSubset.charVec_eq_one_iff.1 hAb))
          omega
        · omega
        · omega
      rcases hcond with ⟨hi, hji⟩ | ⟨hj, hij'⟩
      · exact haux i j hi hji
      · linarith [haux j i hj hij']
    · rw [mem_vertexSignedPoset_iff]
      refine ⟨isBidirectedBoundary_arcNeg i j, fun A hA => ?_⟩
      rw [dotInt_arcNeg]
      have haux : ∀ a b : N, a ∈ satNeg f x → b ∈ (depNeg f x a).pos →
          -(A.charVec a + A.charVec b) ≤ 0 := by
        intro a b ha hba
        have h1 : a ∈ A.neg → b ∈ A.pos := fun haA =>
          (depNeg_mem_tightFamily hf hx ha).2.2 A hA haA |>.1 hba
        have h2 : b ∈ A.neg → a ∈ A.pos := fun hbA => by
          have hb : b ∈ satNeg f x := (mem_satNeg_iff_exists_mem_tightFamily hx).2 ⟨A, hA, hbA⟩
          have hab := (mem_depNeg_pos_iff_symm hf hx ha hb).1 hba
          exact (depNeg_mem_tightFamily hf hx hb).2.2 A hA hbA |>.1 hab
        rcases SignedSubset.charVec_range A a with hAa | hAa | hAa <;>
          rcases SignedSubset.charVec_range A b with hAb | hAb | hAb
        · omega
        · omega
        · omega
        · omega
        · have := SignedSubset.charVec_of_mem_pos (h1 (SignedSubset.charVec_eq_neg_one_iff.1 hAa))
          omega
        · have := SignedSubset.charVec_of_mem_pos (h1 (SignedSubset.charVec_eq_neg_one_iff.1 hAa))
          omega
        · omega
        · have := SignedSubset.charVec_of_mem_pos (h2 (SignedSubset.charVec_eq_neg_one_iff.1 hAb))
          omega
        · omega
      rcases hcond with ⟨hi, hji⟩ | ⟨hj, hij'⟩
      · exact haux i j hi hji
      · linarith [haux j i hj hij']
  -- Reverse inclusion: every arc of `vertexSignedPoset f x` is in `(vertexGraphRaw f x).tc`.
  apply BidirectedGraph.ext
  refine Subset.antisymm ((vertexGraphRaw f x).transitiveClosure_subset hsub htr) ?_
  intro v hv
  obtain ⟨hv_b, hall⟩ := mem_vertexSignedPoset_iff.1 hv
  have htr_raw := (BidirectedGraph.isTransitive_iff.1
    (vertexGraphRaw f x).isTransitive_transitiveClosure).2
  rcases isBidirectedBoundary_iff.1 hv_b with ⟨i, j, hij, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
  · by_cases hi : i ∈ satPos f x
    · refine (vertexGraphRaw f x).subset_transitiveClosure ?_
      refine mem_vertexGraphRaw_iff.2 (Or.inr (Or.inr (Or.inl ⟨i, j, hij, Or.inl ⟨hi, ?_⟩, rfl⟩)))
      rw [mem_depPos_pos_iff ((mem_satPos_iff_exists_mem_tightFamily hx).1 hi)]
      intro A hA hiA
      have hle := hall A hA
      rw [dotInt_arcDiff, SignedSubset.charVec_of_mem_pos hiA] at hle
      exact SignedSubset.charVec_eq_one_iff.1
        (by rcases SignedSubset.charVec_range A j with h | h | h <;> omega)
    · by_cases hj : j ∈ satNeg f x
      · refine (vertexGraphRaw f x).subset_transitiveClosure ?_
        refine mem_vertexGraphRaw_iff.2
          (Or.inr (Or.inr (Or.inl ⟨i, j, hij, Or.inr ⟨hj, ?_⟩, rfl⟩)))
        rw [mem_depNeg_neg_iff ((mem_satNeg_iff_exists_mem_tightFamily hx).1 hj)]
        intro A hA hjA
        have hle := hall A hA
        rw [dotInt_arcDiff, SignedSubset.charVec_of_mem_neg hjA] at hle
        exact SignedSubset.charVec_eq_neg_one_iff.1
          (by rcases SignedSubset.charVec_range A i with h | h | h <;> omega)
      · have hli : arcPos i i ∈ (vertexGraphRaw f x).transitiveClosure.arcs :=
          (vertexGraphRaw f x).subset_transitiveClosure
            (mem_vertexGraphRaw_iff.2 (Or.inl ⟨i, hi, rfl⟩))
        have hlj : arcNeg j j ∈ (vertexGraphRaw f x).transitiveClosure.arcs :=
          (vertexGraphRaw f x).subset_transitiveClosure
            (mem_vertexGraphRaw_iff.2 (Or.inr (Or.inl ⟨j, hj, rfl⟩)))
        obtain ⟨u, hu, h2⟩ := htr_raw _ hli _ hlj
          (diffVertexSelfloops_iff.2 ⟨i, j, hij, Or.inl rfl, Or.inr rfl⟩)
        have heq : u = arcDiff i j := by
          funext k
          have hk := congrFun h2 k
          simp only [Pi.smul_apply, nsmul_eq_mul, Pi.add_apply, arcPos_apply, arcNeg_apply,
            arcDiff_apply] at hk ⊢
          split_ifs at hk ⊢ <;> omega
        exact heq ▸ hu
  · by_cases hij : i = j
    · subst hij
      refine (vertexGraphRaw f x).subset_transitiveClosure ?_
      exact mem_vertexGraphRaw_iff.2
        (Or.inl ⟨i, (arcPos_self_mem_vertexSignedPoset_iff hx).1 hv, rfl⟩)
    · by_cases hi : i ∈ satPos f x
      · refine (vertexGraphRaw f x).subset_transitiveClosure ?_
        refine mem_vertexGraphRaw_iff.2
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, Or.inl ⟨hi, ?_⟩, rfl⟩))))
        rw [mem_depPos_neg_iff ((mem_satPos_iff_exists_mem_tightFamily hx).1 hi)]
        intro A hA hiA
        have hle := hall A hA
        rw [dotInt_arcPos, SignedSubset.charVec_of_mem_pos hiA] at hle
        exact SignedSubset.charVec_eq_neg_one_iff.1
          (by rcases SignedSubset.charVec_range A j with h | h | h <;> omega)
      · by_cases hj : j ∈ satPos f x
        · refine (vertexGraphRaw f x).subset_transitiveClosure ?_
          refine mem_vertexGraphRaw_iff.2
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, Or.inr ⟨hj, ?_⟩, rfl⟩))))
          rw [mem_depPos_neg_iff ((mem_satPos_iff_exists_mem_tightFamily hx).1 hj)]
          intro A hA hjA
          have hle := hall A hA
          rw [dotInt_arcPos, SignedSubset.charVec_of_mem_pos hjA] at hle
          exact SignedSubset.charVec_eq_neg_one_iff.1
            (by rcases SignedSubset.charVec_range A i with h | h | h <;> omega)
        · have hli : arcPos i i ∈ (vertexGraphRaw f x).transitiveClosure.arcs :=
            (vertexGraphRaw f x).subset_transitiveClosure
              (mem_vertexGraphRaw_iff.2 (Or.inl ⟨i, hi, rfl⟩))
          have hlj : arcPos j j ∈ (vertexGraphRaw f x).transitiveClosure.arcs :=
            (vertexGraphRaw f x).subset_transitiveClosure
              (mem_vertexGraphRaw_iff.2 (Or.inl ⟨j, hj, rfl⟩))
          obtain ⟨u, hu, h2⟩ := htr_raw _ hli _ hlj
            (diffVertexSelfloops_iff.2 ⟨i, j, hij, Or.inl rfl, Or.inl rfl⟩)
          have heq : u = arcPos i j := by
            funext k
            have hk := congrFun h2 k
            simp only [Pi.smul_apply, nsmul_eq_mul, Pi.add_apply, arcPos_apply] at hk ⊢
            split_ifs at hk ⊢ <;> omega
          exact heq ▸ hu
  · by_cases hij : i = j
    · subst hij
      refine (vertexGraphRaw f x).subset_transitiveClosure ?_
      exact mem_vertexGraphRaw_iff.2
        (Or.inr (Or.inl ⟨i, (arcNeg_self_mem_vertexSignedPoset_iff hx).1 hv, rfl⟩))
    · by_cases hi : i ∈ satNeg f x
      · refine (vertexGraphRaw f x).subset_transitiveClosure ?_
        refine mem_vertexGraphRaw_iff.2
          (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, hij, Or.inl ⟨hi, ?_⟩, rfl⟩))))
        rw [mem_depNeg_pos_iff ((mem_satNeg_iff_exists_mem_tightFamily hx).1 hi)]
        intro A hA hiA
        have hle := hall A hA
        rw [dotInt_arcNeg, SignedSubset.charVec_of_mem_neg hiA] at hle
        exact SignedSubset.charVec_eq_one_iff.1
          (by rcases SignedSubset.charVec_range A j with h | h | h <;> omega)
      · by_cases hj : j ∈ satNeg f x
        · refine (vertexGraphRaw f x).subset_transitiveClosure ?_
          refine mem_vertexGraphRaw_iff.2
            (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, hij, Or.inr ⟨hj, ?_⟩, rfl⟩))))
          rw [mem_depNeg_pos_iff ((mem_satNeg_iff_exists_mem_tightFamily hx).1 hj)]
          intro A hA hjA
          have hle := hall A hA
          rw [dotInt_arcNeg, SignedSubset.charVec_of_mem_neg hjA] at hle
          exact SignedSubset.charVec_eq_one_iff.1
            (by rcases SignedSubset.charVec_range A i with h | h | h <;> omega)
        · have hli : arcNeg i i ∈ (vertexGraphRaw f x).transitiveClosure.arcs :=
            (vertexGraphRaw f x).subset_transitiveClosure
              (mem_vertexGraphRaw_iff.2 (Or.inr (Or.inl ⟨i, hi, rfl⟩)))
          have hlj : arcNeg j j ∈ (vertexGraphRaw f x).transitiveClosure.arcs :=
            (vertexGraphRaw f x).subset_transitiveClosure
              (mem_vertexGraphRaw_iff.2 (Or.inr (Or.inl ⟨j, hj, rfl⟩)))
          obtain ⟨u, hu, h2⟩ := htr_raw _ hli _ hlj
            (diffVertexSelfloops_iff.2 ⟨i, j, hij, Or.inr rfl, Or.inr rfl⟩)
          have heq : u = arcNeg i j := by
            funext k
            have hk := congrFun h2 k
            simp only [Pi.smul_apply, nsmul_eq_mul, Pi.add_apply, arcNeg_apply] at hk ⊢
            split_ifs at hk ⊢ <;> omega
          exact heq ▸ hu

/-- For every extreme point `x` of `P_*(f)`, `vertexSignedPoset f x` is a signed poset. -/
theorem isSignedPoset_vertexSignedPoset {f : SignedSubset N → ℝ} {x : N → ℝ}
    (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f)) :
    (vertexSignedPoset f x).IsSignedPoset := by
  rw [BidirectedGraph.isSignedPoset_iff]
  refine ⟨?_, ?_⟩
  · rw [BidirectedGraph.noOpposingArcs_iff]
    intro v hv hnv
    obtain ⟨hv_b, h1⟩ := mem_vertexSignedPoset_iff.1 hv
    obtain ⟨_, h2⟩ := mem_vertexSignedPoset_iff.1 hnv
    have hker := (mem_extremePoints_bisubmodularPolyhedron_iff_ker.1 hx).2 (fun i => (v i : ℝ))
    have hzero : ∀ A ∈ tightFamily f x, evalSigned (fun i => (v i : ℝ)) A = 0 := by
      intro A hA
      rw [evalSigned_castInt_eq_dotInt]
      have ha := h1 A hA
      have hb := h2 A hA
      rw [dotInt_neg_left] at hb
      have hdot0 : dotInt v A.charVec = 0 := by omega
      simp [hdot0]
    have hv0 : (fun i => (v i : ℝ)) = 0 := hker hzero
    apply hv_b.ne_zero
    funext i
    have hi := congrFun hv0 i
    simp only [Pi.zero_apply] at hi ⊢
    exact_mod_cast hi
  · rw [vertexSignedPoset_eq_familyBidirectedGraph]
    exact isTransitive_familyBidirectedGraph _

/-- **Signed Birkhoff theorem for `G(x)` (Section 2.2)**:
For `x ∈ P_*(f)` of a bisubmodular system `(3^N, f)`, `ℐ(G(x)) = ℱ(x)`. -/
theorem ideals_vertexSignedPoset_eq_tightFamily {f : SignedSubset N → ℝ}
    (hf : IsBisubmodularSystem f) {x : N → ℝ} (hx : x ∈ bisubmodularPolyhedron f) :
    (vertexSignedPoset f x).ideals = tightFamily f x := by
  ext A
  constructor
  · intro hA
    have hA' := BidirectedGraph.mem_ideals_iff.1 hA
    -- Every `i ∈ A.pos` gives `dep(x, +i) ≤ A` and every `i ∈ A.neg` gives `dep(x, -i) ≤ A`.
    have hpos_le : ∀ i ∈ A.pos, i ∈ satPos f x ∧ depPos f x i ≤ A := by
      intro i hiA
      have hsat : i ∈ satPos f x := by
        by_contra hns
        have hloop := (arcPos_self_mem_vertexSignedPoset_iff hx).2 hns
        have hle := hA' (arcPos i i) hloop
        rw [dotInt_arcPos, SignedSubset.charVec_of_mem_pos hiA] at hle
        omega
      refine ⟨hsat, ⟨fun j hj => ?_, fun j hj => ?_⟩⟩
      · by_cases hij : i = j
        · exact hij ▸ hiA
        · have harc : arcDiff i j ∈ (vertexSignedPoset f x).arcs := by
            rw [← transitiveClosure_vertexGraphRaw_eq_vertexSignedPoset hf.isBisubmodular hx]
            exact (vertexGraphRaw f x).subset_transitiveClosure
              (mem_vertexGraphRaw_iff.2
                (Or.inr (Or.inr (Or.inl ⟨i, j, hij, Or.inl ⟨hsat, hj⟩, rfl⟩))))
          have hle := hA' _ harc
          rw [dotInt_arcDiff, SignedSubset.charVec_of_mem_pos hiA] at hle
          exact SignedSubset.charVec_eq_one_iff.1
            (by rcases SignedSubset.charVec_range A j with h | h | h <;> omega)
      · have hij : i ≠ j := fun h =>
          Finset.disjoint_left.1 (depPos f x i).disjoint
            (depPos_mem_tightFamily hf.isBisubmodular hx hsat).2.1 (h ▸ hj)
        have harc : arcPos i j ∈ (vertexSignedPoset f x).arcs := by
          rw [← transitiveClosure_vertexGraphRaw_eq_vertexSignedPoset hf.isBisubmodular hx]
          exact (vertexGraphRaw f x).subset_transitiveClosure
            (mem_vertexGraphRaw_iff.2
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, Or.inl ⟨hsat, hj⟩, rfl⟩)))))
        have hle := hA' _ harc
        rw [dotInt_arcPos, SignedSubset.charVec_of_mem_pos hiA] at hle
        exact SignedSubset.charVec_eq_neg_one_iff.1
          (by rcases SignedSubset.charVec_range A j with h | h | h <;> omega)
    have hneg_le : ∀ i ∈ A.neg, i ∈ satNeg f x ∧ depNeg f x i ≤ A := by
      intro i hiA
      have hsat : i ∈ satNeg f x := by
        by_contra hns
        have hloop := (arcNeg_self_mem_vertexSignedPoset_iff hx).2 hns
        have hle := hA' (arcNeg i i) hloop
        rw [dotInt_arcNeg, SignedSubset.charVec_of_mem_neg hiA] at hle
        omega
      refine ⟨hsat, ⟨fun j hj => ?_, fun j hj => ?_⟩⟩
      · have hij : i ≠ j := fun h =>
          Finset.disjoint_right.1 (depNeg f x i).disjoint
            (depNeg_mem_tightFamily hf.isBisubmodular hx hsat).2.1 (h ▸ hj)
        have harc : arcNeg i j ∈ (vertexSignedPoset f x).arcs := by
          rw [← transitiveClosure_vertexGraphRaw_eq_vertexSignedPoset hf.isBisubmodular hx]
          exact (vertexGraphRaw f x).subset_transitiveClosure
            (mem_vertexGraphRaw_iff.2
              (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, hij, Or.inl ⟨hsat, hj⟩, rfl⟩)))))
        have hle := hA' _ harc
        rw [dotInt_arcNeg, SignedSubset.charVec_of_mem_neg hiA] at hle
        exact SignedSubset.charVec_eq_one_iff.1
          (by rcases SignedSubset.charVec_range A j with h | h | h <;> omega)
      · by_cases hij : i = j
        · exact hij ▸ hiA
        · have harc : arcDiff j i ∈ (vertexSignedPoset f x).arcs := by
            rw [← transitiveClosure_vertexGraphRaw_eq_vertexSignedPoset hf.isBisubmodular hx]
            exact (vertexGraphRaw f x).subset_transitiveClosure
              (mem_vertexGraphRaw_iff.2
                (Or.inr (Or.inr (Or.inl ⟨j, i, Ne.symm hij, Or.inr ⟨hsat, hj⟩, rfl⟩))))
          have hle := hA' _ harc
          rw [dotInt_arcDiff, SignedSubset.charVec_of_mem_neg hiA] at hle
          exact SignedSubset.charVec_eq_neg_one_iff.1
            (by rcases SignedSubset.charVec_range A j with h | h | h <;> omega)
    -- Build `A` as a finite reduced union of elements `≤ A` in `ℱ(x)`.
    have hunion_le : ∀ {B C : SignedSubset N}, B ≤ A → C ≤ A →
        B.reducedUnion C ≤ A ∧ (B.reducedUnion C).pos = B.pos ∪ C.pos ∧
        (B.reducedUnion C).neg = B.neg ∪ C.neg := by
      intro B C hBA hCA
      have hp : (B.reducedUnion C).pos = B.pos ∪ C.pos := by
        ext k
        simp only [SignedSubset.mem_reducedUnion_pos, Finset.mem_union]
        exact ⟨fun h => h.1, fun h =>
          ⟨h,
           fun hBn => Finset.disjoint_left.1 A.disjoint
             (h.elim (fun z => hBA.1 z) (fun z => hCA.1 z)) (hBA.2 hBn),
           fun hCn => Finset.disjoint_left.1 A.disjoint
             (h.elim (fun z => hBA.1 z) (fun z => hCA.1 z)) (hCA.2 hCn)⟩⟩
      have hn : (B.reducedUnion C).neg = B.neg ∪ C.neg := by
        ext k
        simp only [SignedSubset.mem_reducedUnion_neg, Finset.mem_union]
        exact ⟨fun h => h.1, fun h =>
          ⟨h,
           fun hBp => Finset.disjoint_right.1 A.disjoint
             (h.elim (fun z => hBA.2 z) (fun z => hCA.2 z)) (hBA.1 hBp),
           fun hCp => Finset.disjoint_right.1 A.disjoint
             (h.elim (fun z => hBA.2 z) (fun z => hCA.2 z)) (hCA.1 hCp)⟩⟩
      exact ⟨⟨hp ▸ Finset.union_subset hBA.1 hCA.1, hn ▸ Finset.union_subset hBA.2 hCA.2⟩, hp, hn⟩
    have hbuild_pos : ∀ S : Finset N, S ⊆ A.pos →
        ∃ B ∈ tightFamily f x, B ≤ A ∧ S ⊆ B.pos := by
      intro S
      induction S using Finset.induction with
      | empty =>
        intro _
        exact ⟨∅, empty_mem_tightFamily hf.map_empty x, SignedSubset.empty_le A,
          Finset.empty_subset _⟩
      | insert a T haT ih =>
        intro hsub
        have haA : a ∈ A.pos := hsub (Finset.mem_insert_self a T)
        obtain ⟨B, hB, hBA, hTB⟩ := ih ((Finset.subset_insert a T).trans hsub)
        obtain ⟨hsat, hDaA⟩ := hpos_le a haA
        have hDa := depPos_mem_tightFamily hf.isBisubmodular hx hsat
        have hU := hunion_le hBA hDaA
        refine ⟨B.reducedUnion (depPos f x a),
          (tightFamily_closed_reducedUnion_reducedInter hf.isBisubmodular hx hB hDa.1).1,
          hU.1, ?_⟩
        rw [hU.2.1]
        exact Finset.insert_subset (Finset.mem_union_right _ hDa.2.1)
          (hTB.trans Finset.subset_union_left)
    have hbuild_neg : ∀ S : Finset N, S ⊆ A.neg →
        ∃ B ∈ tightFamily f x, B ≤ A ∧ S ⊆ B.neg := by
      intro S
      induction S using Finset.induction with
      | empty =>
        intro _
        exact ⟨∅, empty_mem_tightFamily hf.map_empty x, SignedSubset.empty_le A,
          Finset.empty_subset _⟩
      | insert a T haT ih =>
        intro hsub
        have haA : a ∈ A.neg := hsub (Finset.mem_insert_self a T)
        obtain ⟨B, hB, hBA, hTB⟩ := ih ((Finset.subset_insert a T).trans hsub)
        obtain ⟨hsat, hDaA⟩ := hneg_le a haA
        have hDa := depNeg_mem_tightFamily hf.isBisubmodular hx hsat
        have hU := hunion_le hBA hDaA
        refine ⟨B.reducedUnion (depNeg f x a),
          (tightFamily_closed_reducedUnion_reducedInter hf.isBisubmodular hx hB hDa.1).1,
          hU.1, ?_⟩
        rw [hU.2.2]
        exact Finset.insert_subset (Finset.mem_union_right _ hDa.2.1)
          (hTB.trans Finset.subset_union_left)
    obtain ⟨Bp, hBp, hBpA, hApBp⟩ := hbuild_pos A.pos Finset.Subset.rfl
    obtain ⟨Bn, hBn, hBnA, hAnBn⟩ := hbuild_neg A.neg Finset.Subset.rfl
    have hU := hunion_le hBpA hBnA
    have heq : Bp.reducedUnion Bn = A :=
      le_antisymm hU.1 ⟨hU.2.1 ▸ hApBp.trans Finset.subset_union_left,
        hU.2.2 ▸ hAnBn.trans Finset.subset_union_right⟩
    exact heq ▸ (tightFamily_closed_reducedUnion_reducedInter hf.isBisubmodular hx hBp hBn).1
  · intro hA
    rw [BidirectedGraph.mem_ideals_iff]
    intro v hv
    exact (mem_vertexSignedPoset_iff.1 hv).2 A hA

/-- `ℐ(G(ℱ(x))) = ℱ(x)` for the raw graph `vertexGraphRaw f x`. -/
theorem ideals_vertexGraphRaw_eq_tightFamily {f : SignedSubset N → ℝ}
    (hf : IsBisubmodularSystem f) {x : N → ℝ} (hx : x ∈ bisubmodularPolyhedron f) :
    (vertexGraphRaw f x).ideals = tightFamily f x := by
  rw [← ideals_transitiveClosure,
    transitiveClosure_vertexGraphRaw_eq_vertexSignedPoset hf.isBisubmodular hx,
    ideals_vertexSignedPoset_eq_tightFamily hf hx]

end SaturationAndDependence

end Papers.arxiv_2405_01039
