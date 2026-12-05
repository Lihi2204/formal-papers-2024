module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung Nguyen, Alex Scott, Paul Seymour,
   "Distant digraph domination", arXiv:2409.05039v1, https://arxiv.org/abs/2409.05039v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05039.SplitPrelim

/-!
# Small `2`-Kernels in Split Digraphs

This module completes the formalization of Section 2 (*Split digraphs*) of Tung Nguyen, Alex Scott,
and Paul Seymour, *"Distant digraph domination"* (`main.tex`,
lines 128–136, 238–246, and 318–704), proving the Erdős–Székely small quasi-kernel conjecture for
all finite split digraphs:

1. **Main theorem for splits `(S, T)` with `S` nonempty and sourceless**:
   - `Digraph.IsSplit.exists_isStepKernel_two_two_mul_ncard_le` and
     `Digraph.IsSplit.exists_isStepKernel_two_ncard_le_half` prove that if `(S, T)` is a split of a
     digraph `D` on a finite vertex type `V` such that `S` is nonempty and no vertex of `S` is a
     source of `D`, then `D` admits a `2`-kernel `K` of cardinality at most `Nat.card V / 2`.
2. **Main theorem for globally sourceless split digraphs**:
   - `Digraph.IsSplitDigraph.exists_isStepKernel_two_two_mul_ncard_le` and
     `Digraph.IsSplitDigraph.exists_isStepKernel_two_ncard_le_half` deduce that every finite split
     digraph with no source admits a `2`-kernel `K` of cardinality at most `Nat.card V / 2`
     (combining the nonempty-`S` theorem with Maurer's king theorem when `S = ∅`).
3. **Sharpness of sourcelessness and joint intended-domain non-vacuity**:
   - `Digraph.splitDigraph_source_fin_one_counterexample` establishes sharpness of the sourceless
     hypothesis on `(⊥ : Digraph (Fin 1))`;
   - `Digraph.sourcelessSplitFinSix` and
     `Digraph.exists_fin_six_joint_witness_split_small_twoKernel` exhibit a non-degenerate
     `6`-vertex globally sourceless split digraph with bidirectional arcs between `S` and `T`
     satisfying all hypotheses of both main theorems simultaneously.

## Main declarations

- `Digraph.IsSplit.exists_isStepKernel_two_two_mul_ncard_le`,
  `Digraph.IsSplit.exists_isStepKernel_two_ncard_le_half`
- `Digraph.IsSplitDigraph.exists_isStepKernel_two_two_mul_ncard_le`,
  `Digraph.IsSplitDigraph.exists_isStepKernel_two_ncard_le_half`
- `Digraph.splitDigraph_source_fin_one_counterexample`,
  `Digraph.sourcelessSplitFinSix`,
  `Digraph.exists_fin_six_joint_witness_split_small_twoKernel`

## Source correspondence

- `main.tex`:
  - `\label{mainthm1}` (lines 133–135):
    `Digraph.IsSplitDigraph.exists_isStepKernel_two_ncard_le_half`,
    `Digraph.IsSplitDigraph.exists_isStepKernel_two_two_mul_ncard_le`,
    `Digraph.splitDigraph_source_fin_one_counterexample`.
  - `\label{mainthm2}` and `\label{mainthm3}` (lines 242–245, 319–703):
    `Digraph.IsSplit.exists_isStepKernel_two_ncard_le_half`,
    `Digraph.IsSplit.exists_isStepKernel_two_two_mul_ncard_le`,
    `Digraph.exists_fin_six_joint_witness_split_small_twoKernel`.
-/

@[expose] public section

open Finset Function Digraph

namespace Papers.arxiv_2409_05039

/-! ### 1. Auxiliary Fiber Partition, Oriented Graph `H`, and Doubled Score Balance -/

section SplitAuxSetup
variable {V : Type*}

private lemma ncard_le_half_iff {K : Set V} :
    (K.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2 ↔ 2 * K.ncard ≤ Nat.card V := by
  constructor <;> intro h
  · exact_mod_cast (show 2 * (K.ncard : ℝ) ≤ (Nat.card V : ℝ) by linarith)
  · have hcast : 2 * (K.ncard : ℝ) ≤ (Nat.card V : ℝ) := by exact_mod_cast h
    linarith

private lemma ncard_sdiff_add_ncard_inter [Finite V] (E D : Set V) :
    (E \ D).ncard + (E ∩ D).ncard = E.ncard := by
  rw [← Set.ncard_union_eq Set.disjoint_sdiff_inter (Set.toFinite _) (Set.toFinite _),
    Set.sdiff_union_inter]

private lemma stepCovers_two_singleton_of_adj (G : Digraph V) {x y : V} (hxy : G.Adj x y) :
    G.StepCovers 2 {x} {y} :=
  stepCovers_two_iff.mpr fun _ hy ↦
    (Set.mem_singleton_iff.mp hy) ▸ .inr (.inl ⟨x, Set.mem_singleton x, hxy⟩)

private lemma stepCovers_two_singleton_of_adj_adj (G : Digraph V) {x u y : V}
    (hxu : G.Adj x u) (huy : G.Adj u y) : G.StepCovers 2 {x} {y} :=
  stepCovers_two_iff.mpr fun _ hy ↦
    (Set.mem_singleton_iff.mp hy) ▸ .inr (.inr ⟨x, Set.mem_singleton x, u, hxu, huy⟩)

/-- Tournament vertices `b ∈ T` admitting at least one split problem in `S`. -/
private def probSet (G : Digraph V) (S T : Set V) : Set V :=
  {b ∈ T | ∃ z, IsSplitProblem G S b z}

/-- Totalized selector picking a split problem `z_b ∈ S` for each `b ∈ probSet G S T`. -/
private noncomputable def probChoice (G : Digraph V) (S : Set V) (b : V) : V :=
  @dite V (∃ z, IsSplitProblem G S b z) (Classical.dec _) (fun h ↦ h.choose) (fun _ ↦ b)

private lemma isSplitProblem_probChoice {G : Digraph V} {S T : Set V} {b : V}
    (hb : b ∈ probSet G S T) : IsSplitProblem G S b (probChoice G S b) := by
  dsimp only [probChoice]
  rw [dite_eq_left hb.2]
  exact hb.2.choose_spec

/-- The set `Z = {z_b | b ∈ B} ⊆ S` of chosen split problems. -/
private noncomputable def chosenProbs (G : Digraph V) (S T : Set V) : Set V :=
  probChoice G S '' probSet G S T

private lemma chosenProbs_subset {G : Digraph V} {S T : Set V} :
    chosenProbs G S T ⊆ S := by
  rintro _ ⟨b, hb, rfl⟩
  exact (isSplitProblem_probChoice hb).mem

private lemma probChoice_mem_chosenProbs {G : Digraph V} {S T : Set V} {b : V}
    (hb : b ∈ probSet G S T) : probChoice G S b ∈ chosenProbs G S T :=
  ⟨b, hb, rfl⟩

private lemma ncard_chosenProbs_le [Finite V] (G : Digraph V) (S T : Set V) :
    (chosenProbs G S T).ncard ≤ (probSet G S T).ncard :=
  Set.ncard_image_le (Set.toFinite _)

/-- The subset `Q = {q ∈ S \ Z | N⁻_G(q) ⊆ B}`. -/
private noncomputable def qSet (G : Digraph V) (S T : Set V) : Set V :=
  {q ∈ S \ chosenProbs G S T | G.inNeighborSet q ⊆ probSet G S T}

private lemma disjoint_qSet_chosenProbs {G : Digraph V} {S T : Set V} :
    Disjoint (qSet G S T) (chosenProbs G S T) :=
  Set.disjoint_left.mpr fun _ hq hz ↦ hq.1.2 hz

/-- Totalized selector picking an in-neighbor `b_q ∈ B` for each `q ∈ Q`. -/
private noncomputable def qInChoice (G : Digraph V) (S T : Set V) (q : V) : V :=
  @dite V (∃ b ∈ probSet G S T, G.Adj b q) (Classical.dec _) (fun h ↦ h.choose) (fun _ ↦ q)

private lemma qInChoice_spec {G : Digraph V} {S T : Set V}
    (hnsrc : ∀ s ∈ S, ¬ G.IsSource s) {q : V} (hq : q ∈ qSet G S T) :
    qInChoice G S T q ∈ probSet G S T ∧ G.Adj (qInChoice G S T q) q := by
  have hex : ∃ b ∈ probSet G S T, G.Adj b q := by
    have hnot := hnsrc q hq.1.1
    rw [isSource_iff] at hnot
    push Not at hnot
    obtain ⟨b, hbq⟩ := hnot
    exact ⟨b, hq.2 (mem_inNeighborSet_iff.mpr hbq), hbq⟩
  dsimp only [qInChoice]
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- Totalized selector picking an in-neighbor `t_s ∈ T \ B` for `s ∈ S \ (Q ∪ Z)`. -/
private noncomputable def remTChoice (G : Digraph V) (S T : Set V) (s : V) : V :=
  @dite V (∃ t ∈ T \ probSet G S T, G.Adj t s) (Classical.dec _) (fun h ↦ h.choose) (fun _ ↦ s)

private lemma remTChoice_spec {G : Digraph V} {S T : Set V} (hST : IsSplit G S T) {s : V}
    (hs : s ∈ S \ (qSet G S T ∪ chosenProbs G S T)) :
    remTChoice G S T s ∈ T \ probSet G S T ∧ G.Adj (remTChoice G S T s) s := by
  have hex : ∃ t ∈ T \ probSet G S T, G.Adj t s := by
    have hs_notZ : s ∉ chosenProbs G S T := fun hz ↦ hs.2 (.inr hz)
    have hs_notQ : s ∉ qSet G S T := fun hq ↦ hs.2 (.inl hq)
    have hnsub : ¬ G.inNeighborSet s ⊆ probSet G S T :=
      fun hsub ↦ hs_notQ ⟨⟨hs.1, hs_notZ⟩, hsub⟩
    obtain ⟨t, hts, htB⟩ := Set.not_subset.mp hnsub
    rw [mem_inNeighborSet_iff] at hts
    exact ⟨t, ⟨hST.mem_right_of_adj_of_mem_left hs.1 hts, htB⟩, hts⟩
  dsimp only [remTChoice]
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- The auxiliary vertex set `V(H) = (T \ B) ∪ Z`. -/
private noncomputable def auxVerts (G : Digraph V) (S T : Set V) : Set V :=
  (T \ probSet G S T) ∪ chosenProbs G S T

private lemma disjoint_sdiff_probSet_chosenProbs {G : Digraph V} {S T : Set V}
    (hST : IsSplit G S T) : Disjoint (T \ probSet G S T) (chosenProbs G S T) :=
  hST.disjoint.symm.mono Set.sdiff_subset chosenProbs_subset

/-- The fiber `Φ(u)` associated to each `u ∈ V(H)`. -/
private noncomputable def splitFiber (G : Digraph V) (S T : Set V) (u : V) : Set V :=
  {x : V | (u ∈ chosenProbs G S T ∧ x ∈ qSet G S T ∧ probChoice G S (qInChoice G S T x) = u) ∨
    (u ∈ T \ probSet G S T ∧
      (x = u ∨ (x ∈ S \ (qSet G S T ∪ chosenProbs G S T) ∧ remTChoice G S T x = u)))}

private lemma mem_splitFiber_self {G : Digraph V} {S T : Set V} {u : V}
    (hu : u ∈ T \ probSet G S T) : u ∈ splitFiber G S T u :=
  .inr ⟨hu, .inl rfl⟩

private lemma splitFiber_of_mem_chosenProbs {G : Digraph V} {S T : Set V}
    (hST : IsSplit G S T) {u : V} (hu : u ∈ chosenProbs G S T) :
    splitFiber G S T u = {q ∈ qSet G S T | probChoice G S (qInChoice G S T q) = u} := by
  have hu_notTB : u ∉ T \ probSet G S T :=
    Set.disjoint_right.mp (disjoint_sdiff_probSet_chosenProbs hST) hu
  ext x
  simp only [splitFiber, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.elim (fun ⟨_, hx⟩ ↦ hx) (fun ⟨hTB, _⟩ ↦ (hu_notTB hTB).elim),
    fun hx ↦ .inl ⟨hu, hx⟩⟩

private lemma disjoint_splitFiber {G : Digraph V} {S T : Set V} (hST : IsSplit G S T)
    {u₁ u₂ : V} (hne : u₁ ≠ u₂) : Disjoint (splitFiber G S T u₁) (splitFiber G S T u₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  rcases hx₁ with ⟨-, hxQ₁, heq₁⟩ | ⟨hu₁, rfl | ⟨hxR₁, heq₁⟩⟩ <;>
    rcases hx₂ with ⟨-, hxQ₂, heq₂⟩ | ⟨hu₂, rfl | ⟨hxR₂, heq₂⟩⟩
  exacts [heq₁.symm.trans heq₂, (hST.notMem_of_mem_left hxQ₁.1.1 hu₂.1).elim,
    (hxR₂.2 (.inl hxQ₁)).elim, (hST.notMem_of_mem_left hxQ₂.1.1 hu₁.1).elim, rfl,
    (hST.notMem_of_mem_right hu₁.1 hxR₂.1).elim, (hxR₁.2 (.inl hxQ₂)).elim,
    (hST.notMem_of_mem_right hu₂.1 hxR₁.1).elim, heq₁.symm.trans heq₂]

private lemma biUnion_splitFiber_chosenProbs {G : Digraph V} {S T : Set V}
    (hST : IsSplit G S T) (hnsrc : ∀ s ∈ S, ¬ G.IsSource s) :
    (⋃ z ∈ chosenProbs G S T, splitFiber G S T z) = qSet G S T := by
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨z, hz, hx⟩ ↦ ?_, fun hxQ ↦ ?_⟩
  · rw [splitFiber_of_mem_chosenProbs hST hz] at hx
    exact hx.1
  · have hz := probChoice_mem_chosenProbs (qInChoice_spec hnsrc hxQ).1
    exact ⟨_, hz, .inl ⟨hz, hxQ, rfl⟩⟩

private lemma biUnion_splitFiber_auxVerts {G : Digraph V} {S T : Set V}
    (hST : IsSplit G S T) (hnsrc : ∀ s ∈ S, ¬ G.IsSource s) :
    (⋃ u ∈ auxVerts G S T, splitFiber G S T u) = (probSet G S T ∪ chosenProbs G S T)ᶜ := by
  ext x
  simp only [Set.mem_iUnion, exists_prop, Set.mem_compl_iff, Set.mem_union, not_or]
  refine ⟨fun ⟨_, _, hx⟩ ↦ ?_, fun ⟨hxB, hxZ⟩ ↦ ?_⟩
  · rcases hx with ⟨-, hxQ, -⟩ | ⟨hu, rfl | ⟨hxR, -⟩⟩
    · exact ⟨fun hB ↦ hST.notMem_of_mem_left hxQ.1.1 hB.1, hxQ.1.2⟩
    · exact ⟨hu.2, fun hZ ↦ hST.notMem_of_mem_right hu.1 (chosenProbs_subset hZ)⟩
    · exact ⟨fun hB ↦ hST.notMem_of_mem_left hxR.1 hB.1, fun hZ ↦ hxR.2 (.inr hZ)⟩
  · rcases hST.mem_or_mem x with hxS | hxT
    · by_cases hxQ : x ∈ qSet G S T
      · have hz := probChoice_mem_chosenProbs (qInChoice_spec hnsrc hxQ).1
        exact ⟨_, .inr hz, .inl ⟨hz, hxQ, rfl⟩⟩
      · have hxR : x ∈ S \ (qSet G S T ∪ chosenProbs G S T) := ⟨hxS, fun h ↦ h.elim hxQ hxZ⟩
        have ht := (remTChoice_spec hST hxR).1
        exact ⟨_, .inl ht, .inr ⟨ht, .inr ⟨hxR, rfl⟩⟩⟩
    · exact ⟨x, .inl ⟨hxT, hxB⟩, .inr ⟨⟨hxT, hxB⟩, .inl rfl⟩⟩

/-- Auxiliary oriented digraph `H` on `V` supported on `auxVerts G S T = (T \ B) ∪ Z`. -/
private noncomputable def auxDigraph (G : Digraph V) (S T : Set V) : Digraph V where
  Adj x y :=
    (x ∈ T \ probSet G S T ∧ y ∈ T \ probSet G S T ∧ G.Adj x y) ∨
      (x ∈ chosenProbs G S T ∧ y ∈ T \ probSet G S T ∧ G.Adj x y) ∨
      (x ∈ T \ probSet G S T ∧ y ∈ chosenProbs G S T ∧ ¬ G.Adj y x)

private lemma auxDigraph_adj_mem {G : Digraph V} {S T : Set V} {x y : V}
    (h : (auxDigraph G S T).Adj x y) :
    x ∈ auxVerts G S T ∧ y ∈ auxVerts G S T := by
  rcases h with ⟨hx, hy, -⟩ | ⟨hx, hy, -⟩ | ⟨hx, hy, -⟩
  exacts [⟨.inl hx, .inl hy⟩, ⟨.inr hx, .inl hy⟩, ⟨.inl hx, .inr hy⟩]

private lemma isOriented_auxDigraph {G : Digraph V} {S T : Set V} (hST : IsSplit G S T) :
    (auxDigraph G S T).IsOriented := by
  have hdisj := disjoint_sdiff_probSet_chosenProbs hST
  rw [isOriented_iff]
  rintro x y (⟨hx, hy, hxy⟩ | ⟨hx, hy, hxy⟩ | ⟨hx, hy, hnxy⟩)
    (⟨hy', hx', hyx⟩ | ⟨hy', hx', hyx⟩ | ⟨hy', hx', hnyx⟩)
  exacts [hST.isOriented.not_adj_symm hxy hyx, Set.disjoint_left.mp hdisj hy hy',
    Set.disjoint_left.mp hdisj hx hx', Set.disjoint_left.mp hdisj hx' hx,
    Set.disjoint_left.mp hdisj hy hy', hnyx hxy, Set.disjoint_left.mp hdisj hy' hy,
    hnxy hyx, Set.disjoint_left.mp hdisj hx hx']

private lemma inNeighborSet_auxDigraph_of_mem_chosenProbs {G : Digraph V} {S T : Set V}
    (hST : IsSplit G S T) {v : V} (hv : v ∈ chosenProbs G S T) :
    (auxDigraph G S T).inNeighborSet v = (T \ probSet G S T) \ G.outNeighborSet v := by
  have hv_notTB : v ∉ T \ probSet G S T :=
    Set.disjoint_right.mp (disjoint_sdiff_probSet_chosenProbs hST) hv
  ext u
  simp only [mem_inNeighborSet_iff, auxDigraph, Set.mem_sdiff, mem_outNeighborSet_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨_, h', _⟩ ↦ (hv_notTB h').elim)
      (fun h ↦ h.elim (fun ⟨_, h', _⟩ ↦ (hv_notTB h').elim) fun ⟨hu, _, hnv⟩ ↦ ⟨hu, hnv⟩),
    fun ⟨hu, hnv⟩ ↦ .inr (.inr ⟨hu, hv, hnv⟩)⟩

private lemma inNeighborSet_auxDigraph_of_mem_sdiff_probSet {G : Digraph V} {S T : Set V}
    (hST : IsSplit G S T) {v : V} (hv : v ∈ T \ probSet G S T) :
    (auxDigraph G S T).inNeighborSet v = auxVerts G S T ∩ G.inNeighborSet v := by
  have hv_notZ : v ∉ chosenProbs G S T :=
    Set.disjoint_left.mp (disjoint_sdiff_probSet_chosenProbs hST) hv
  ext u
  simp only [mem_inNeighborSet_iff, auxDigraph, auxVerts, Set.mem_inter_iff, Set.mem_union]
  refine ⟨fun h ↦ ?_, fun ⟨hu, huv⟩ ↦ hu.elim (fun h ↦ .inl ⟨h, hv, huv⟩)
    (fun h ↦ .inr (.inl ⟨h, hv, huv⟩))⟩
  rcases h with ⟨hu, -, huv⟩ | ⟨hu, -, huv⟩ | ⟨-, hvZ, -⟩
  exacts [⟨.inl hu, huv⟩, ⟨.inr hu, huv⟩, (hv_notZ hvZ).elim]

/-- Non-neighbors `N⁰_H(v)` of `v` inside `auxVerts G S T`. -/
private noncomputable def auxNonNeigh (G : Digraph V) (S T : Set V) (v : V) : Set V :=
  {u ∈ auxVerts G S T | ¬ (auxDigraph G S T).Adj v u ∧ ¬ (auxDigraph G S T).Adj u v}

private lemma auxNonNeigh_of_mem_chosenProbs {G : Digraph V} {S T : Set V}
    (hST : IsSplit G S T) {v : V} (hv : v ∈ chosenProbs G S T) :
    auxNonNeigh G S T v = chosenProbs G S T := by
  have hv_notTB : v ∉ T \ probSet G S T :=
    Set.disjoint_right.mp (disjoint_sdiff_probSet_chosenProbs hST) hv
  ext u
  simp only [auxNonNeigh, Set.mem_ofPred_eq, auxVerts, Set.mem_union]
  refine ⟨fun ⟨hu, hnvu, hnuv⟩ ↦ hu.resolve_left fun huTB ↦ ?_, fun huZ ↦ ⟨.inr huZ, ?_, ?_⟩⟩
  · by_cases hvu : G.Adj v u
    exacts [hnvu (.inr (.inl ⟨hv, huTB, hvu⟩)), hnuv (.inr (.inr ⟨huTB, hv, hvu⟩))]
  · have hu_notTB : u ∉ T \ probSet G S T :=
      Set.disjoint_right.mp (disjoint_sdiff_probSet_chosenProbs hST) huZ
    rintro (⟨h1, -⟩ | ⟨-, h2, -⟩ | ⟨h1, -⟩)
    exacts [hv_notTB h1, hu_notTB h2, hv_notTB h1]
  · have hu_notTB : u ∉ T \ probSet G S T :=
      Set.disjoint_right.mp (disjoint_sdiff_probSet_chosenProbs hST) huZ
    rintro (⟨h1, -⟩ | ⟨-, h2, -⟩ | ⟨h1, -⟩)
    exacts [hu_notTB h1, hv_notTB h2, hu_notTB h1]

private lemma auxNonNeigh_of_mem_sdiff_probSet {G : Digraph V} {S T : Set V}
    (hST : IsSplit G S T) {v : V} (hv : v ∈ T \ probSet G S T) :
    auxNonNeigh G S T v = {v} := by
  have hor := isOriented_auxDigraph hST
  ext u
  simp only [auxNonNeigh, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨hu, hnvu, hnuv⟩ ↦ ?_, ?_⟩
  · rcases hu with huTB | huZ
    · by_contra hne
      rcases hST.adj_or_adj_of_mem_right hv.1 huTB.1 (Ne.symm hne) with hvu | huv
      exacts [hnvu (.inl ⟨hv, huTB, hvu⟩), hnuv (.inl ⟨huTB, hv, huv⟩)]
    · by_cases huv : G.Adj u v
      exacts [(hnuv (.inr (.inl ⟨huZ, hv, huv⟩))).elim,
        (hnvu (.inr (.inr ⟨hv, huZ, huv⟩))).elim]
  · rintro rfl
    exact ⟨.inl hv, hor.isLoopless u, hor.isLoopless u⟩

/-- Weighted out-, in-, and non-neighborhood sums `φ⁺(v), φ⁻(v), φ⁰(v)` and doubled score
`score2(v) = 2 * φ⁻(v) + φ⁰(v)`. -/
private noncomputable def phiPlus (G : Digraph V) (S T : Set V) (v : V) : ℕ :=
  (⋃ u ∈ (auxDigraph G S T).outNeighborSet v, splitFiber G S T u).ncard

private noncomputable def phiMinus (G : Digraph V) (S T : Set V) (v : V) : ℕ :=
  (⋃ u ∈ (auxDigraph G S T).inNeighborSet v, splitFiber G S T u).ncard

private noncomputable def phiZero (G : Digraph V) (S T : Set V) (v : V) : ℕ :=
  (⋃ u ∈ auxNonNeigh G S T v, splitFiber G S T u).ncard

private noncomputable def score2 (G : Digraph V) (S T : Set V) (v : V) : ℕ :=
  2 * phiMinus G S T v + phiZero G S T v

private lemma phiZero_of_mem_chosenProbs {G : Digraph V} {S T : Set V}
    (hST : IsSplit G S T) (hnsrc : ∀ s ∈ S, ¬ G.IsSource s) {v : V}
    (hv : v ∈ chosenProbs G S T) :
    phiZero G S T v = (qSet G S T).ncard := by
  dsimp only [phiZero]
  rw [auxNonNeigh_of_mem_chosenProbs hST hv, biUnion_splitFiber_chosenProbs hST hnsrc]

private lemma phiZero_of_mem_sdiff_probSet {G : Digraph V} {S T : Set V}
    (hST : IsSplit G S T) {v : V} (hv : v ∈ T \ probSet G S T) :
    phiZero G S T v = (splitFiber G S T v).ncard := by
  dsimp only [phiZero]
  rw [auxNonNeigh_of_mem_sdiff_probSet hST hv, Set.biUnion_singleton]

private lemma ncard_splitFiber_add_phiMinus_le {G : Digraph V} {S T : Set V} [Finite V]
    (hST : IsSplit G S T) {w v : V}
    (hw_in : w ∈ (auxDigraph G S T).inNeighborSet v)
    (hsub : (auxDigraph G S T).inNeighborSet w ⊆ (auxDigraph G S T).inNeighborSet v) :
    (splitFiber G S T w).ncard + phiMinus G S T w ≤ phiMinus G S T v := by
  have hw_not_in : w ∉ (auxDigraph G S T).inNeighborSet w :=
    (isOriented_auxDigraph hST).isLoopless w
  have hdisj : Disjoint (splitFiber G S T w)
      (⋃ u ∈ (auxDigraph G S T).inNeighborSet w, splitFiber G S T u) := by
    rw [Set.disjoint_iUnion₂_right]
    exact fun u hu ↦ disjoint_splitFiber hST fun heq ↦ hw_not_in (heq ▸ hu)
  have hunion_sub : splitFiber G S T w ∪
      (⋃ u ∈ (auxDigraph G S T).inNeighborSet w, splitFiber G S T u) ⊆
      ⋃ u ∈ (auxDigraph G S T).inNeighborSet v, splitFiber G S T u :=
    Set.union_subset (Set.subset_biUnion_of_mem hw_in) (Set.biUnion_mono hsub fun _ _ ↦ le_rfl)
  dsimp only [phiMinus]
  rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  exact Set.ncard_le_ncard hunion_sub (Set.toFinite _)

private lemma phi_sum_eq_card [Finite V] {G : Digraph V} {S T : Set V}
    (hST : IsSplit G S T) (hnsrc : ∀ s ∈ S, ¬ G.IsSource s) (v : V) :
    phiPlus G S T v + phiMinus G S T v + phiZero G S T v +
      (probSet G S T).ncard + (chosenProbs G S T).ncard = Nat.card V := by
  let H := auxDigraph G S T
  have hor := isOriented_auxDigraph hST
  have hpart : H.outNeighborSet v ∪ H.inNeighborSet v ∪ auxNonNeigh G S T v =
      auxVerts G S T := by
    ext u
    simp only [Set.mem_union, mem_outNeighborSet_iff, mem_inNeighborSet_iff, auxNonNeigh,
      Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun hu ↦ ?_⟩
    · rcases h with (hvu | huv) | ⟨hu, -⟩
      exacts [(auxDigraph_adj_mem hvu).2, (auxDigraph_adj_mem huv).1, hu]
    · by_cases hvu : H.Adj v u
      · exact .inl (.inl hvu)
      · by_cases huv : H.Adj u v
        exacts [.inl (.inr huv), .inr ⟨hu, hvu, huv⟩]
  have hd_oi : Disjoint (H.outNeighborSet v) (H.inNeighborSet v) :=
    Set.disjoint_left.mpr fun _ hvu huv ↦ hor.not_adj_symm hvu huv
  have hd_on : Disjoint (H.outNeighborSet v ∪ H.inNeighborSet v) (auxNonNeigh G S T v) :=
    Set.disjoint_left.mpr fun _ h ⟨_, hnvu, hnuv⟩ ↦ h.elim hnvu hnuv
  have hd_fib : ∀ {A B : Set V}, Disjoint A B →
      Disjoint (⋃ u ∈ A, splitFiber G S T u) (⋃ u ∈ B, splitFiber G S T u) := by
    intro A B hAB
    rw [Set.disjoint_iUnion₂_left]
    intro a ha
    rw [Set.disjoint_iUnion₂_right]
    exact fun b hb ↦ disjoint_splitFiber hST fun heq ↦ Set.disjoint_left.mp hAB ha (heq ▸ hb)
  have hbi : (⋃ u ∈ auxVerts G S T, splitFiber G S T u).ncard =
      phiPlus G S T v + phiMinus G S T v + phiZero G S T v := by
    rw [← hpart, Set.biUnion_union,
      Set.ncard_union_eq (hd_fib hd_on) (Set.toFinite _) (Set.toFinite _),
      Set.biUnion_union, Set.ncard_union_eq (hd_fib hd_oi) (Set.toFinite _) (Set.toFinite _)]
    rfl
  have hd_BZ : Disjoint (probSet G S T) (chosenProbs G S T) :=
    hST.disjoint.symm.mono (fun _ hb ↦ hb.1) chosenProbs_subset
  have hcompl := Set.ncard_add_ncard_compl (probSet G S T ∪ chosenProbs G S T)
  rw [Set.ncard_union_eq hd_BZ (Set.toFinite _) (Set.toFinite _)] at hcompl
  rw [← hbi, biUnion_splitFiber_auxVerts hST hnsrc]
  omega

private lemma ncard_biUnion_splitFiber_finset [Finite V]
    {G : Digraph V} {S T : Set V} (hST : IsSplit G S T) (U : Finset V) :
    (⋃ u ∈ (U : Set V), splitFiber G S T u).ncard =
      ∑ u ∈ U, (splitFiber G S T u).ncard := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj : Disjoint (splitFiber G S T a) (⋃ u ∈ (s : Set V), splitFiber G S T u) := by
      rw [Set.disjoint_iUnion₂_right]
      exact fun u hu ↦ disjoint_splitFiber hST fun heq ↦ ha (heq ▸ hu)
    rw [Finset.coe_insert, Set.biUnion_insert,
      Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), Finset.sum_insert ha, ih]

private lemma sum_ncard_mul_phiPlus_eq_phiMinus [Finite V]
    {G : Digraph V} {S T : Set V} (hST : IsSplit G S T) (V_fin : Finset V)
    (hV_fin : (V_fin : Set V) = auxVerts G S T) :
    ∑ u ∈ V_fin, (splitFiber G S T u).ncard * phiPlus G S T u =
      ∑ w ∈ V_fin, (splitFiber G S T w).ncard * phiMinus G S T w := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let H := auxDigraph G S T
  have hmem_V : ∀ {x : V}, x ∈ auxVerts G S T → x ∈ V_fin :=
    fun hx ↦ Finset.mem_coe.mp (hV_fin.symm ▸ hx)
  have hout_eq : ∀ u : V, phiPlus G S T u =
      ∑ w ∈ V_fin, if H.Adj u w then (splitFiber G S T w).ncard else 0 := by
    intro u
    have hsub : (H.outNeighborSet u).toFinset ⊆ V_fin :=
      fun w hw ↦ hmem_V (auxDigraph_adj_mem (Set.mem_toFinset.mp hw)).2
    have hcoe : ((H.outNeighborSet u).toFinset : Set V) = H.outNeighborSet u :=
      Set.coe_toFinset _
    dsimp only [phiPlus]
    rw [← hcoe, ncard_biUnion_splitFiber_finset hST, ← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun w hw ↦ ?_
      exact (ite_eq_left (mem_outNeighborSet_iff.mp (Set.mem_toFinset.mp hw))).symm
    · intro w _ hnw
      exact ite_eq_right fun hadj ↦ hnw (Set.mem_toFinset.mpr hadj)
  have hin_eq : ∀ w : V, phiMinus G S T w =
      ∑ u ∈ V_fin, if H.Adj u w then (splitFiber G S T u).ncard else 0 := by
    intro w
    have hsub : (H.inNeighborSet w).toFinset ⊆ V_fin :=
      fun u hu ↦ hmem_V (auxDigraph_adj_mem (Set.mem_toFinset.mp hu)).1
    have hcoe : ((H.inNeighborSet w).toFinset : Set V) = H.inNeighborSet w :=
      Set.coe_toFinset _
    dsimp only [phiMinus]
    rw [← hcoe, ncard_biUnion_splitFiber_finset hST, ← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun u hu ↦ ?_
      exact (ite_eq_left (mem_inNeighborSet_iff.mp (Set.mem_toFinset.mp hu))).symm
    · intro u _ hnu
      exact ite_eq_right fun hadj ↦ hnu (Set.mem_toFinset.mpr hadj)
  have hL : ∑ u ∈ V_fin, (splitFiber G S T u).ncard * phiPlus G S T u =
      ∑ u ∈ V_fin, ∑ w ∈ V_fin,
        if H.Adj u w then (splitFiber G S T u).ncard * (splitFiber G S T w).ncard else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hout_eq u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hadj : H.Adj u w <;> simp [hadj]
  have hR : ∑ w ∈ V_fin, (splitFiber G S T w).ncard * phiMinus G S T w =
      ∑ w ∈ V_fin, ∑ u ∈ V_fin,
        if H.Adj u w then (splitFiber G S T u).ncard * (splitFiber G S T w).ncard else 0 := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hin_eq w, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hadj : H.Adj u w <;> simp [hadj, Nat.mul_comm]
  rw [hL, hR, Finset.sum_comm]

private lemma auxVerts_nonempty {G : Digraph V} {S T : Set V}
    (hST : IsSplit G S T) (hS : S.Nonempty) (hnsrc : ∀ s ∈ S, ¬ G.IsSource s) :
    (auxVerts G S T).Nonempty := by
  obtain ⟨s, hs⟩ := hS
  have hnot := hnsrc s hs
  rw [isSource_iff] at hnot
  push Not at hnot
  obtain ⟨t, hts⟩ := hnot
  have htT : t ∈ T := hST.mem_right_of_adj_of_mem_left hs hts
  by_cases htB : t ∈ probSet G S T
  exacts [⟨probChoice G S t, .inr (probChoice_mem_chosenProbs htB)⟩, ⟨t, .inl ⟨htT, htB⟩⟩]

private lemma exists_phiMinus_le_phiPlus [Finite V] {G : Digraph V} {S T : Set V}
    (hST : IsSplit G S T) (hS : S.Nonempty) (hnsrc : ∀ s ∈ S, ¬ G.IsSource s) :
    ∃ u ∈ auxVerts G S T, phiMinus G S T u ≤ phiPlus G S T u := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let V_fin := (auxVerts G S T).toFinset
  have hV_coe : (V_fin : Set V) = auxVerts G S T := Set.coe_toFinset _
  by_contra hno
  push Not at hno
  by_cases hex_pos : ∃ u ∈ V_fin, 0 < (splitFiber G S T u).ncard
  · obtain ⟨u₀, hu₀, hpos⟩ := hex_pos
    have hlt_u₀ : (splitFiber G S T u₀).ncard * phiPlus G S T u₀ <
        (splitFiber G S T u₀).ncard * phiMinus G S T u₀ :=
      Nat.mul_lt_mul_of_pos_left (hno u₀ (Set.mem_toFinset.mp hu₀)) hpos
    have hle_all : ∀ u ∈ V_fin, (splitFiber G S T u).ncard * phiPlus G S T u ≤
        (splitFiber G S T u).ncard * phiMinus G S T u :=
      fun u hu ↦ Nat.mul_le_mul_left _ (hno u (Set.mem_toFinset.mp hu)).le
    exact Nat.ne_of_lt (Finset.sum_lt_sum hle_all ⟨u₀, hu₀, hlt_u₀⟩)
      (sum_ncard_mul_phiPlus_eq_phiMinus hST V_fin hV_coe)
  · push Not at hex_pos
    obtain ⟨u₀, hu₀⟩ := auxVerts_nonempty hST hS hnsrc
    have hzero : phiMinus G S T u₀ = 0 := by
      have hsub : ((auxDigraph G S T).inNeighborSet u₀).toFinset ⊆ V_fin :=
        fun w hw ↦ Set.mem_toFinset.mpr (auxDigraph_adj_mem (Set.mem_toFinset.mp hw)).1
      have hcoe : (((auxDigraph G S T).inNeighborSet u₀).toFinset : Set V) =
          (auxDigraph G S T).inNeighborSet u₀ := Set.coe_toFinset _
      dsimp only [phiMinus]
      rw [← hcoe, ncard_biUnion_splitFiber_finset hST]
      exact Finset.sum_eq_zero fun w hw ↦ Nat.le_zero.mp (hex_pos w (hsub hw))
    exact Nat.not_lt_zero _ (hzero ▸ hno u₀ hu₀)

private lemma ncard_eq_zero_or_phiPlus_eq_phiMinus [Finite V] {G : Digraph V} {S T : Set V}
    (hST : IsSplit G S T)
    (hle : ∀ u ∈ auxVerts G S T, phiPlus G S T u ≤ phiMinus G S T u) :
    ∀ u ∈ auxVerts G S T,
      (splitFiber G S T u).ncard = 0 ∨ phiPlus G S T u = phiMinus G S T u := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let V_fin := (auxVerts G S T).toFinset
  have hV_coe : (V_fin : Set V) = auxVerts G S T := Set.coe_toFinset _
  intro u₀ hu₀
  by_cases h0 : (splitFiber G S T u₀).ncard = 0
  · exact .inl h0
  · refine .inr (Nat.le_antisymm (hle u₀ hu₀) ?_)
    by_contra hnot
    have hlt_u₀ : (splitFiber G S T u₀).ncard * phiPlus G S T u₀ <
        (splitFiber G S T u₀).ncard * phiMinus G S T u₀ :=
      Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge hnot) (Nat.pos_of_ne_zero h0)
    have hle_all : ∀ u ∈ V_fin, (splitFiber G S T u).ncard * phiPlus G S T u ≤
        (splitFiber G S T u).ncard * phiMinus G S T u :=
      fun u hu ↦ Nat.mul_le_mul_left _ (hle u (Set.mem_toFinset.mp hu))
    exact Nat.ne_of_lt (Finset.sum_lt_sum hle_all ⟨u₀, Set.mem_toFinset.mpr hu₀, hlt_u₀⟩)
      (sum_ncard_mul_phiPlus_eq_phiMinus hST V_fin hV_coe)

end SplitAuxSetup

/-! ### 2. Refutation of a Smallest Split Counterexample -/

section SmallestCounterexampleRefutation
universe u

private lemma not_small_two_kernel_of_min {V : Type u} {G : Digraph V}
    {S T K : Set V} (hmin : IsSmallestSplitCounterexample G S T)
    (hK : G.IsStepKernel 2 K) (hcard : 2 * K.ncard ≤ Nat.card V) : False :=
  hmin.not_exists_isStepKernel_two_ncard_le_half ⟨K, hK, ncard_le_half_iff.mpr hcard⟩

/-- Residual `S = Z` subcase of Step (1) (`main.tex`, lines 450–465). -/
private lemma step_one_eq_chosenProbs_absurd {V : Type u} [Finite V] {G : Digraph V}
    {S T : Set V} (hmin : IsSmallestSplitCounterexample G S T)
    (hSZ : S = chosenProbs G S T)
    (hBZ : (probSet G S T).ncard = (chosenProbs G S T).ncard) : False := by
  have hST := hmin.isSplit
  have hB_sub_T : probSet G S T ⊆ T := Set.sep_subset _ _
  have hT_card : (probSet G S T).ncard + (T \ probSet G S T).ncard = T.ncard := by
    have h := ncard_sdiff_add_ncard_inter T (probSet G S T)
    rw [Set.inter_eq_self_of_subset_right hB_sub_T] at h
    omega
  have hV_card : Nat.card V = 2 * S.ncard + (T \ probSet G S T).ncard := by
    have h := hST.ncard_add_ncard
    have hBS : (probSet G S T).ncard = S.ncard := hBZ.trans (congrArg Set.ncard hSZ.symm)
    omega
  have hnot_cov_S : ¬ G.StepCovers 2 S T := fun hcovT ↦
    not_small_two_kernel_of_min hmin
      ⟨hST.isStableSet, (hST.stepCovers_univ_iff).mpr ⟨stepCovers_self G 2 S, hcovT⟩⟩ (by omega)
  rw [stepCovers_iff] at hnot_cov_S
  push Not at hnot_cov_S
  obtain ⟨p₀, hp₀T, hp₀_dist⟩ := hnot_cov_S
  have hp₀_not_cov : ¬ G.StepCovers 2 S {p₀} := fun hcov ↦ by
    obtain ⟨x, hx, hle⟩ := hcov (Set.mem_singleton p₀)
    exact lt_irrefl _ ((hp₀_dist x hx).trans_le' hle)
  let P : Set V := {q ∈ T | IsPureUp G S q}
  have hP_sub_TB : P ⊆ T \ probSet G S T := fun x ⟨hxT, hxP⟩ ↦
    ⟨hxT, fun hxB ↦ (isSplitProblem_probChoice hxB).not_isPureUp hxP⟩
  have hp₀P : p₀ ∈ P := ⟨hp₀T, fun s hs hsp₀ ↦ hp₀_not_cov
    ((stepCovers_two_singleton_of_adj G hsp₀).mono_left (Set.singleton_subset_iff.mpr hs))⟩
  obtain ⟨p, hpP, hp_covP⟩ :=
    hST.exists_mem_stepCovers_two_of_subset_right (Set.sep_subset _ _) ⟨p₀, hp₀P⟩
  let S' : Set V := {s ∈ S | ¬ G.Adj p s}
  let K₁ : Set V := insert p S'
  have hstK₁ : G.IsStableSet K₁ := by
    intro a ha b hb hab
    rcases ha with rfl | ⟨haS, -⟩ <;> rcases hb with rfl | ⟨hbS, hnpb⟩
    exacts [hST.isLoopless.not_adj_self _ hab, hnpb hab, hpP.2 haS hab,
      hST.isStableSet haS hbS hab]
  have hcovK₁_S : G.StepCovers 2 K₁ S := by
    rw [stepCovers_two_iff]
    intro s hs
    by_cases hps : G.Adj p s
    exacts [.inr (.inl ⟨p, Set.mem_insert p S', hps⟩),
      .inl (Set.mem_insert_of_mem p (show s ∈ S' from ⟨hs, hps⟩))]
  have hcovK₁_T : G.StepCovers 2 K₁ T := by
    intro t htT
    by_cases hex : ∃ s ∈ S, G.Adj s t
    · obtain ⟨s, hsS, hst⟩ := hex
      by_cases hps : G.Adj p s
      · exact ((stepCovers_two_singleton_of_adj_adj G hps hst).mono_left
          (Set.singleton_subset_iff.mpr (Set.mem_insert p S'))) (Set.mem_singleton t)
      · exact ((stepCovers_two_singleton_of_adj G hst).mono_left
          (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem p (show s ∈ S' from ⟨hsS, hps⟩))))
          (Set.mem_singleton t)
    · push Not at hex
      exact (hp_covP.mono_left (Set.singleton_subset_iff.mpr (Set.mem_insert p S')))
        (show t ∈ P from ⟨htT, hex⟩)
  have hK₁_ker : G.IsStepKernel 2 K₁ :=
    ⟨hstK₁, (hST.stepCovers_univ_iff).mpr ⟨hcovK₁_S, hcovK₁_T⟩⟩
  have hK₁_gt : Nat.card V < 2 * K₁.ncard := by
    by_contra hle
    exact not_small_two_kernel_of_min hmin hK₁_ker (by omega)
  have hK₁_le : K₁.ncard ≤ S.ncard + 1 :=
    (Set.ncard_insert_le p S').trans
      (Nat.add_le_add_right (Set.ncard_le_ncard (Set.sep_subset _ _) (Set.toFinite _)) 1)
  have hTB_eq : ∀ t ∈ T \ probSet G S T, t = p := by
    intro t htTB
    by_contra hne
    have hpair : ({t, p} : Set V) ⊆ T \ probSet G S T := by
      rintro x (rfl | rfl)
      exacts [htTB, hP_sub_TB hpP]
    have h2 : 2 ≤ (T \ probSet G S T).ncard := by
      rw [← Set.ncard_pair hne]
      exact Set.ncard_le_ncard hpair (Set.toFinite _)
    omega
  have hp₀_eq : p₀ = p := hTB_eq p₀ (hP_sub_TB hp₀P)
  have hp_not_cov : ¬ G.StepCovers 2 S {p} := hp₀_eq ▸ hp₀_not_cov
  have hp_adj_B : ∀ b ∈ probSet G S T, G.Adj p b := by
    intro b hbB
    have hpb_ne : p ≠ b := fun heq ↦ (hP_sub_TB hpP).2 (heq ▸ hbB)
    refine (hST.adj_or_adj_of_mem_right hpP.1 hbB.1 hpb_ne).resolve_right fun hbp ↦ ?_
    have hzB := isSplitProblem_probChoice hbB
    exact hp_not_cov ((stepCovers_two_singleton_of_adj_adj G hzB.adj hbp).mono_left
      (Set.singleton_subset_iff.mpr hzB.mem))
  have hp_ker : G.IsStepKernel 2 {p} := by
    refine ⟨hST.isLoopless.isStableSet_singleton p,
      (hST.stepCovers_univ_iff).mpr ⟨stepCovers_two_iff.mpr fun s hs ↦ ?_,
        stepCovers_two_iff.mpr fun t htT ↦ ?_⟩⟩
    · have hnot := hmin.not_isSource_of_mem_left hs
      rw [isSource_iff] at hnot
      push Not at hnot
      obtain ⟨u, hus⟩ := hnot
      have huT : u ∈ T := hST.mem_right_of_adj_of_mem_left hs hus
      by_cases huB : u ∈ probSet G S T
      · exact .inr (.inr ⟨p, Set.mem_singleton p, u, hp_adj_B u huB, hus⟩)
      · exact .inr (.inl ⟨p, Set.mem_singleton p, (hTB_eq u ⟨huT, huB⟩) ▸ hus⟩)
    · by_cases htB : t ∈ probSet G S T
      · exact .inr (.inl ⟨p, Set.mem_singleton p, hp_adj_B t htB⟩)
      · exact .inl (Set.mem_singleton_iff.mpr (hTB_eq t ⟨htT, htB⟩))
  have hS_pos : 1 ≤ S.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hmin.nonempty_left
  have hTB_pos : 1 ≤ (T \ probSet G S T).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨p, hP_sub_TB hpP⟩
  have hp_ncard : ({p} : Set V).ncard = 1 := Set.ncard_singleton p
  exact not_small_two_kernel_of_min hmin hp_ker (by omega)

/-- Step (1) (`main.tex`, lines 438–465): there exists a `score2`-minimizer `v ∈ V(H)` satisfying
`score2(v) + 2 |Z| < |V|`, `v ∈ Z ∧ Φ(v) ≠ ∅`, or `2 ≤ |Φ(v)|`. -/
private lemma exists_good_score_minimizer {V : Type u} [Finite V] {G : Digraph V}
    {S T : Set V} (hmin : IsSmallestSplitCounterexample G S T) :
    ∃ v ∈ auxVerts G S T,
      (∀ u ∈ auxVerts G S T, score2 G S T v ≤ score2 G S T u) ∧
      score2 G S T v + 2 * (chosenProbs G S T).ncard ≤ Nat.card V ∧
      (score2 G S T v + 2 * (chosenProbs G S T).ncard < Nat.card V ∨
        (v ∈ chosenProbs G S T ∧ (splitFiber G S T v).Nonempty) ∨
        2 ≤ (splitFiber G S T v).ncard) := by
  have hST := hmin.isSplit
  have hnsrc : ∀ s ∈ S, ¬ G.IsSource s := fun _ hs ↦ hmin.not_isSource_of_mem_left hs
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let V_fin := (auxVerts G S T).toFinset
  have hV_ne : V_fin.Nonempty := by
    obtain ⟨x, hx⟩ := auxVerts_nonempty hST hmin.nonempty_left hnsrc
    exact ⟨x, Set.mem_toFinset.mpr hx⟩
  obtain ⟨v₀, hv₀_fin, hv₀_min⟩ := Finset.exists_min_image V_fin (score2 G S T) hV_ne
  have hv₀ : v₀ ∈ auxVerts G S T := Set.mem_toFinset.mp hv₀_fin
  have hmin_all : ∀ u ∈ auxVerts G S T, score2 G S T v₀ ≤ score2 G S T u :=
    fun u hu ↦ hv₀_min u (Set.mem_toFinset.mpr hu)
  obtain ⟨u₀, hu₀, hu₀_le⟩ := exists_phiMinus_le_phiPlus hST hmin.nonempty_left hnsrc
  have hu₀_sum := phi_sum_eq_card hST hnsrc u₀
  have hZB_le := ncard_chosenProbs_le G S T
  have hv₀_u₀ := hmin_all u₀ hu₀
  have hv₀_bound_BZ : score2 G S T v₀ + (probSet G S T).ncard + (chosenProbs G S T).ncard ≤
      Nat.card V := by
    dsimp only [score2] at hv₀_u₀ ⊢
    omega
  have hv₀_bound : score2 G S T v₀ + 2 * (chosenProbs G S T).ncard ≤ Nat.card V := by omega
  by_cases hlt : score2 G S T v₀ + 2 * (chosenProbs G S T).ncard < Nat.card V
  · exact ⟨v₀, hv₀, hmin_all, hv₀_bound, .inl hlt⟩
  have heq_card : score2 G S T v₀ + 2 * (chosenProbs G S T).ncard = Nat.card V := by omega
  have hBZ_eq : (probSet G S T).ncard = (chosenProbs G S T).ncard := by omega
  have hphi_le : ∀ u ∈ auxVerts G S T, phiPlus G S T u ≤ phiMinus G S T u := by
    intro u hu
    have hsum := phi_sum_eq_card hST hnsrc u
    have hsc := hmin_all u hu
    dsimp only [score2] at hsc heq_card
    omega
  have hscore_eq_of_phi_eq : ∀ {u : V},
      phiPlus G S T u = phiMinus G S T u → score2 G S T u = score2 G S T v₀ := by
    intro u heq
    have hsum := phi_sum_eq_card hST hnsrc u
    dsimp only [score2] at heq_card ⊢
    omega
  have hrig := ncard_eq_zero_or_phiPlus_eq_phiMinus hST hphi_le
  by_cases hexZ : ∃ u ∈ chosenProbs G S T, (splitFiber G S T u).Nonempty
  · obtain ⟨u, huZ, hu_ne⟩ := hexZ
    have hu_pos : 0 < (splitFiber G S T u).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hu_ne
    have hphi_eq := (hrig u (.inr huZ)).resolve_left (Nat.ne_of_gt hu_pos)
    have hsc_eq := hscore_eq_of_phi_eq hphi_eq
    exact ⟨u, .inr huZ, fun w hw ↦ hsc_eq ▸ hmin_all w hw, hsc_eq ▸ hv₀_bound,
      .inr (.inl ⟨huZ, hu_ne⟩)⟩
  by_cases hexTB : ∃ u ∈ T \ probSet G S T, 2 ≤ (splitFiber G S T u).ncard
  · obtain ⟨u, huTB, hu2⟩ := hexTB
    have hphi_eq := (hrig u (.inl huTB)).resolve_left (by omega)
    have hsc_eq := hscore_eq_of_phi_eq hphi_eq
    exact ⟨u, .inl huTB, fun w hw ↦ hsc_eq ▸ hmin_all w hw, hsc_eq ▸ hv₀_bound,
      .inr (.inr hu2)⟩
  push Not at hexZ hexTB
  have hQ_empty : qSet G S T = ∅ := by
    rw [← biUnion_splitFiber_chosenProbs hST hnsrc, Set.eq_empty_iff_forall_notMem]
    rintro x hx
    rw [Set.mem_iUnion₂] at hx
    obtain ⟨u, huZ, hxu⟩ := hx
    exact Set.notMem_empty x (hexZ u huZ ▸ hxu)
  have hR_empty : S \ (qSet G S T ∪ chosenProbs G S T) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro s hsR
    let u := remTChoice G S T s
    have huTB : u ∈ T \ probSet G S T := (remTChoice_spec hST hsR).1
    have hsu_ne : s ≠ u := hST.ne_of_mem_left_of_mem_right hsR.1 huTB.1
    have hsub : ({s, u} : Set V) ⊆ splitFiber G S T u := by
      rintro x (rfl | rfl)
      exacts [.inr ⟨huTB, .inr ⟨hsR, rfl⟩⟩, mem_splitFiber_self huTB]
    have h2 : 2 ≤ (splitFiber G S T u).ncard := by
      rw [← Set.ncard_pair hsu_ne]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    have hlt2 := hexTB u huTB
    omega
  have hSZ : S = chosenProbs G S T := by
    refine Set.Subset.antisymm (fun s hs ↦ ?_) chosenProbs_subset
    by_contra hsZ
    by_cases hsQ : s ∈ qSet G S T
    · rw [hQ_empty] at hsQ; exact hsQ
    · have hsR : s ∈ S \ (qSet G S T ∪ chosenProbs G S T) := ⟨hs, fun h ↦ h.elim hsQ hsZ⟩
      rw [hR_empty] at hsR; exact hsR
  exact (step_one_eq_chosenProbs_absurd hmin hSZ hBZ_eq).elim

/-- Step (2) (`main.tex`, lines 468–499): no `score2`-minimizer lies in `Z`. -/
private lemma not_mem_chosenProbs_of_score_minimizer {V : Type u} [Finite V] {G : Digraph V}
    {S T : Set V} (hmin : IsSmallestSplitCounterexample G S T) {v : V}
    (hvZ : v ∈ chosenProbs G S T)
    (hmin_all : ∀ u ∈ auxVerts G S T, score2 G S T v ≤ score2 G S T u)
    (hbound : score2 G S T v + 2 * (chosenProbs G S T).ncard ≤ Nat.card V) : False := by
  have hST := hmin.isSplit
  have hnsrc : ∀ s ∈ S, ¬ G.IsSource s := fun _ hs ↦ hmin.not_isSource_of_mem_left hs
  let F : Set V := (T \ probSet G S T) \ G.outNeighborSet v
  let J : Set V := {s ∈ S \ chosenProbs G S T | G.StepCovers 2 {v} {s}}
  let A : Set V := S \ (J ∪ qSet G S T ∪ chosenProbs G S T)
  have hin_eq : (auxDigraph G S T).inNeighborSet v = F :=
    inNeighborSet_auxDigraph_of_mem_chosenProbs hST hvZ
  have hFA_sub : F ∪ A ⊆ ⋃ u ∈ F, splitFiber G S T u := by
    rintro x (hxF | hxA)
    · exact Set.mem_biUnion hxF (mem_splitFiber_self hxF.1)
    · have hxR : x ∈ S \ (qSet G S T ∪ chosenProbs G S T) :=
        ⟨hxA.1, fun h ↦ hxA.2 (h.elim (fun hQ ↦ .inl (.inr hQ)) .inr)⟩
      obtain ⟨htTB, htx⟩ := remTChoice_spec hST hxR
      have hnvt : ¬ G.Adj v (remTChoice G S T x) := fun hvt ↦
        hxA.2 (.inl (.inl ⟨⟨hxA.1, fun hZ ↦ hxA.2 (.inr hZ)⟩,
          stepCovers_two_singleton_of_adj_adj G hvt htx⟩))
      exact Set.mem_biUnion ⟨htTB, hnvt⟩ (.inr ⟨htTB, .inr ⟨hxR, rfl⟩⟩)
  have hd_FA : Disjoint F A := hST.disjoint.symm.mono (fun _ h ↦ h.1.1) (Set.sdiff_subset)
  have hFA_le : F.ncard + A.ncard ≤ phiMinus G S T v := by
    dsimp only [phiMinus]
    rw [hin_eq, ← Set.ncard_union_eq hd_FA (Set.toFinite _) (Set.toFinite _)]
    exact Set.ncard_le_ncard hFA_sub (Set.toFinite _)
  have hphi0 : phiZero G S T v = (qSet G S T).ncard := phiZero_of_mem_chosenProbs hST hnsrc hvZ
  let F_np : Set V := {t ∈ F | ¬ IsPureUp G S t}
  let inSChoice : V → V := fun t ↦
    @dite V (∃ x ∈ S, G.Adj x t) (Classical.dec _) (fun h ↦ h.choose) (fun _ ↦ t)
  have hinS_spec : ∀ {t : V}, t ∈ F_np → inSChoice t ∈ S ∧ G.Adj (inSChoice t) t := by
    intro t ht
    have hex : ∃ x ∈ S, G.Adj x t := by
      have hnp := ht.2; rw [isPureUp_iff] at hnp; push Not at hnp; exact hnp
    dsimp only [inSChoice]
    rw [dite_eq_left hex]
    exact hex.choose_spec
  let X : Set V := inSChoice '' F_np
  let K : Set V := A ∪ chosenProbs G S T ∪ X
  have hZ_sub_K : chosenProbs G S T ⊆ K := fun _ hz ↦ Or.inl (Or.inr hz)
  have hA_sub_K : A ⊆ K := fun _ ha ↦ Or.inl (Or.inl ha)
  have hK_sub_S : K ⊆ S := by
    rintro x ((hxA | hxZ) | ⟨t, ht, rfl⟩)
    exacts [hxA.1, chosenProbs_subset hxZ, (hinS_spec ht).1]
  have hK_one_nonpure : ∀ {u : V}, u ∈ T → ¬ IsPureUp G S u → ∃ k ∈ K, G.Adj k u := by
    intro u huT hnp
    by_cases huB : u ∈ probSet G S T
    · exact ⟨probChoice G S u, hZ_sub_K (probChoice_mem_chosenProbs huB),
        (isSplitProblem_probChoice huB).adj⟩
    · by_cases hvu : G.Adj v u
      · exact ⟨v, hZ_sub_K hvZ, hvu⟩
      · have huF : u ∈ F_np := ⟨⟨⟨huT, huB⟩, hvu⟩, hnp⟩
        exact ⟨inSChoice u, Or.inr ⟨u, huF, rfl⟩, (hinS_spec huF).2⟩
  have hcov_S : G.StepCovers 2 K S := by
    intro s hs
    by_cases hsZ : s ∈ chosenProbs G S T
    · exact (stepCovers_self G 2 K).mono_right (Set.singleton_subset_iff.mpr (hZ_sub_K hsZ))
        (Set.mem_singleton s)
    by_cases hsQ : s ∈ qSet G S T
    · obtain ⟨hbB, hbs⟩ := qInChoice_spec hnsrc hsQ
      have hcov_bs := stepCovers_two_singleton_of_adj_adj G (isSplitProblem_probChoice hbB).adj hbs
      exact (hcov_bs.mono_left
        (Set.singleton_subset_iff.mpr (hZ_sub_K (probChoice_mem_chosenProbs hbB))))
        (Set.mem_singleton s)
    by_cases hsJ : s ∈ J
    · exact (hsJ.2.mono_left (Set.singleton_subset_iff.mpr (hZ_sub_K hvZ))) (Set.mem_singleton s)
    · have hsA : s ∈ A := ⟨hs, fun h ↦ h.elim (fun hJQ ↦ hJQ.elim hsJ hsQ) hsZ⟩
      exact (stepCovers_self G 2 K).mono_right (Set.singleton_subset_iff.mpr (hA_sub_K hsA))
        (Set.mem_singleton s)
  have hcov_T : G.StepCovers 2 K T := by
    by_contra hnotT
    rw [stepCovers_iff] at hnotT; push Not at hnotT
    obtain ⟨p, hpT, hp_dist⟩ := hnotT
    have hp_not_cov : ¬ G.StepCovers 2 K {p} := fun hcov ↦ by
      obtain ⟨x, hx, hle⟩ := hcov (Set.mem_singleton p)
      exact lt_irrefl _ ((hp_dist x hx).trans_le' hle)
    have hp_pure : IsPureUp G S p := by
      by_contra hnp
      obtain ⟨k, hkK, hkp⟩ := hK_one_nonpure hpT hnp
      exact hp_not_cov ((stepCovers_two_singleton_of_adj G hkp).mono_left
        (Set.singleton_subset_iff.mpr hkK))
    have hpTB : p ∈ T \ probSet G S T :=
      ⟨hpT, fun hpB ↦ (isSplitProblem_probChoice hpB).not_isPureUp hp_pure⟩
    have hp_adj_nonpure : ∀ {u : V}, u ∈ T → ¬ IsPureUp G S u → G.Adj p u := by
      intro u huT hnp
      have hpu_ne : p ≠ u := fun heq ↦ hnp (heq ▸ hp_pure)
      obtain ⟨k, hkK, hku⟩ := hK_one_nonpure huT hnp
      refine (hST.adj_or_adj_of_mem_right hpT huT hpu_ne).resolve_right fun hup ↦
        hp_not_cov ((stepCovers_two_singleton_of_adj_adj G hku hup).mono_left
          (Set.singleton_subset_iff.mpr hkK))
    have hp_in_v : p ∈ (auxDigraph G S T).inNeighborSet v :=
      hin_eq ▸ ⟨hpTB, hp_pure (chosenProbs_subset hvZ)⟩
    have hsub_in : (auxDigraph G S T).inNeighborSet p ⊆ (auxDigraph G S T).inNeighborSet v := by
      intro u hu
      rw [inNeighborSet_auxDigraph_of_mem_sdiff_probSet hST hpTB] at hu
      rcases hu with ⟨huTB | huZ, hup⟩
      · have hu_pure : IsPureUp G S u := by
          by_contra hnp
          exact hST.isOriented.not_adj_symm hup (hp_adj_nonpure huTB.1 hnp)
        exact hin_eq ▸ ⟨huTB, hu_pure (chosenProbs_subset hvZ)⟩
      · exact (hp_pure (chosenProbs_subset huZ) hup).elim
    have hle_minus := ncard_splitFiber_add_phiMinus_le hST hp_in_v hsub_in
    have hp_phi0 := phiZero_of_mem_sdiff_probSet hST hpTB
    have hp_pos : 1 ≤ (splitFiber G S T p).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨p, mem_splitFiber_self hpTB⟩
    have hp_min := hmin_all p (.inl hpTB)
    dsimp only [score2] at hp_min
    omega
  have hX_le : X.ncard ≤ F.ncard :=
    (Set.ncard_image_le (Set.toFinite _)).trans
      (Set.ncard_le_ncard (Set.sep_subset _ _) (Set.toFinite _))
  have hK_le : K.ncard ≤ A.ncard + (chosenProbs G S T).ncard + F.ncard := by
    calc
      (A ∪ chosenProbs G S T ∪ X).ncard ≤ (A ∪ chosenProbs G S T).ncard + X.ncard :=
        Set.ncard_union_le _ _
      _ ≤ A.ncard + (chosenProbs G S T).ncard + X.ncard :=
        Nat.add_le_add_right (Set.ncard_union_le A _) _
      _ ≤ A.ncard + (chosenProbs G S T).ncard + F.ncard := Nat.add_le_add_left hX_le _
  have h2K : 2 * K.ncard ≤ Nat.card V := by
    dsimp only [score2] at hbound
    omega
  exact not_small_two_kernel_of_min hmin
    ⟨hST.isStableSet.subset hK_sub_S, (hST.stepCovers_univ_iff).mpr ⟨hcov_S, hcov_T⟩⟩ h2K

/-- Step (3) (`main.tex`, lines 505–518): a `score2`-minimizer `v ∈ T \ B` extends to a strong
`2`-kernel. -/
private lemma exists_isStrongTwoKernel_of_score_minimizer {V : Type u} [Finite V] {G : Digraph V}
    {S T : Set V} (hmin : IsSmallestSplitCounterexample G S T) {v : V}
    (hvTB : v ∈ T \ probSet G S T)
    (hmin_all : ∀ u ∈ auxVerts G S T, score2 G S T v ≤ score2 G S T u) :
    ∃ K_str : Set V, v ∈ K_str ∧ IsStrongTwoKernel G T K_str := by
  have hST := hmin.isSplit
  by_contra hno
  push Not at hno
  obtain ⟨w, -, hwv, hin, hcases⟩ :=
    hST.exists_adj_inNeighborSet_subset_of_not_isStrongTwoKernel hvTB.1 hno
  have hwT : w ∈ T := hcases.resolve_left fun ⟨_, hprob⟩ ↦ hvTB.2 ⟨hvTB.1, w, hprob⟩
  have hwTB : w ∈ T \ probSet G S T :=
    ⟨hwT, fun ⟨_, z, hzprob⟩ ↦ hmin.not_isSplitProblem hvTB.1 hwT hwv hin z hzprob.mem hzprob⟩
  have hw_in_v : w ∈ (auxDigraph G S T).inNeighborSet v := by
    rw [inNeighborSet_auxDigraph_of_mem_sdiff_probSet hST hvTB]
    exact ⟨.inl hwTB, hwv⟩
  have hsub_in : (auxDigraph G S T).inNeighborSet w ⊆ (auxDigraph G S T).inNeighborSet v := by
    rw [inNeighborSet_auxDigraph_of_mem_sdiff_probSet hST hwTB,
      inNeighborSet_auxDigraph_of_mem_sdiff_probSet hST hvTB]
    exact Set.inter_subset_inter_right _ hin
  have hle_minus := ncard_splitFiber_add_phiMinus_le hST hw_in_v hsub_in
  have hw_phi0 := phiZero_of_mem_sdiff_probSet hST hwTB
  have hv_phi0 := phiZero_of_mem_sdiff_probSet hST hvTB
  have hv_pos : 1 ≤ (splitFiber G S T v).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, mem_splitFiber_self hvTB⟩
  have hw_min := hmin_all w (.inl hwTB)
  dsimp only [score2] at hw_min
  omega

/-- Pure set-cardinality bound isolating lines 686–702 of `main.tex`. -/
private lemma step_five_ncard_bound {V : Type u} [Finite V]
    {S Q Q' Q'' J Z D_in N_v : Set V}
    (hD_sub_N : D_in ⊆ N_v) (hD_sub_S : D_in ⊆ S)
    (hQ_union : Q' ∪ Q'' = Q) (hQ''_sub_Q : Q'' ⊆ Q) (hd_QZ : Disjoint Q Z) :
    (Z \ N_v).ncard + (S \ (Q ∪ J ∪ Z ∪ D_in)).ncard + (D_in \ (J ∪ Q')).ncard +
        (Q'' \ D_in).ncard ≤
      (S \ (Q ∪ J ∪ Z)).ncard + Q''.ncard + Z.ncard := by
  have hZN : (Z \ N_v).ncard ≤ (Z \ D_in).ncard :=
    Set.ncard_le_ncard (Set.sdiff_subset_sdiff_right hD_sub_N) (Set.toFinite _)
  have hR_diff : (S \ (Q ∪ J ∪ Z)) \ D_in = S \ (Q ∪ J ∪ Z ∪ D_in) := by
    ext x; simp only [Set.mem_sdiff, Set.mem_union]; tauto
  have hZ_split := ncard_sdiff_add_ncard_inter Z D_in
  have hQ''_split := ncard_sdiff_add_ncard_inter Q'' D_in
  have hR_split := ncard_sdiff_add_ncard_inter (S \ (Q ∪ J ∪ Z)) D_in
  rw [hR_diff] at hR_split
  have hd_RQ'' : Disjoint ((S \ (Q ∪ J ∪ Z)) ∩ D_in) (Q'' ∩ D_in) :=
    Set.disjoint_left.mpr fun _ ⟨⟨_, hxR⟩, _⟩ ⟨hxQ'', _⟩ ↦
      hxR (.inl (.inl (hQ''_sub_Q hxQ'')))
  have hd_RQ''_Z : Disjoint (((S \ (Q ∪ J ∪ Z)) ∩ D_in) ∪ (Q'' ∩ D_in)) (Z ∩ D_in) := by
    rw [Set.disjoint_left]
    rintro x (⟨⟨-, hxR⟩, -⟩ | ⟨hxQ'', -⟩) ⟨hxZ, -⟩
    exacts [hxR (.inr hxZ), Set.disjoint_left.mp hd_QZ (hQ''_sub_Q hxQ'') hxZ]
  have hD_sub_inter : D_in \ (J ∪ Q') ⊆
      (((S \ (Q ∪ J ∪ Z)) ∩ D_in) ∪ (Q'' ∩ D_in)) ∪ (Z ∩ D_in) := by
    intro x ⟨hxD, hxJQ'⟩
    have hxS : x ∈ S := hD_sub_S hxD
    have hxJ : x ∉ J := fun h ↦ hxJQ' (.inl h)
    have hxQ' : x ∉ Q' := fun h ↦ hxJQ' (.inr h)
    by_cases hxZ : x ∈ Z
    · exact .inr ⟨hxZ, hxD⟩
    by_cases hxQ : x ∈ Q
    · rw [← hQ_union] at hxQ
      exact .inl (.inr ⟨hxQ.resolve_left hxQ', hxD⟩)
    · exact .inl (.inl ⟨⟨hxS, fun h ↦ h.elim (fun hQJ ↦ hQJ.elim hxQ hxJ) hxZ⟩, hxD⟩)
  have hinter_le : (D_in \ (J ∪ Q')).ncard ≤
      ((S \ (Q ∪ J ∪ Z)) ∩ D_in).ncard + (Q'' ∩ D_in).ncard + (Z ∩ D_in).ncard := by
    rw [← Set.ncard_union_eq hd_RQ'' (Set.toFinite _) (Set.toFinite _),
      ← Set.ncard_union_eq hd_RQ''_Z (Set.toFinite _) (Set.toFinite _)]
    exact Set.ncard_le_ncard hD_sub_inter (Set.toFinite _)
  omega

/-- Step (5) helper (`main.tex`, lines 663–674): covering `t ∈ B` when `G.Adj t v`. -/
private lemma step_five_mem_probSet_covered {V : Type u} {G : Digraph V} {S T K : Set V}
    (hST : IsSplit G S T) {v t : V} (hvTB : v ∈ T \ probSet G S T) (htB : t ∈ probSet G S T)
    (htv : G.Adj t v) (hvK : v ∈ K)
    (hZN : chosenProbs G S T \ (G.outNeighborSet v ∪ G.inNeighborSet v) ⊆ K)
    (hD : ∀ z ∈ chosenProbs G S T, G.Adj z v → ¬ G.StepCovers 2 {v} {z} →
      ∃ y ∈ K, y ∈ S \ (G.outNeighborSet v ∪ G.inNeighborSet v) ∧ G.StepCovers 2 {y} {z}) :
    G.StepCovers 2 K {t} := by
  let z := probChoice G S t
  have hzZ : z ∈ chosenProbs G S T := probChoice_mem_chosenProbs htB
  have hzprob := isSplitProblem_probChoice htB
  have hnvz : ¬ G.Adj v z := fun hvz ↦
    hzprob.not_stepCovers_singleton (stepCovers_two_singleton_of_adj_adj G htv hvz)
  by_cases hzv : G.Adj z v
  · have hex_two : ∃ x ∈ K, ∃ u : V, G.Adj x u ∧ G.Adj u z := by
      by_cases hv_cov_z : G.StepCovers 2 {v} {z}
      · rcases stepCovers_two_iff.mp hv_cov_z z (Set.mem_singleton z) with
          hzv_eq | ⟨x, hx, hxz⟩ | ⟨x, hx, u, hxu, huz⟩
        · exact (hST.ne_of_mem_left_of_mem_right hzprob.mem hvTB.1
            (Set.mem_singleton_iff.mp hzv_eq)).elim
        · exact (hnvz ((Set.mem_singleton_iff.mp hx) ▸ hxz)).elim
        · exact ⟨v, hvK, u, (Set.mem_singleton_iff.mp hx) ▸ hxu, huz⟩
      · obtain ⟨y, hyK, hySN, hy_cov⟩ := hD z hzZ hzv hv_cov_z
        rcases stepCovers_two_iff.mp hy_cov z (Set.mem_singleton z) with
          hzy_eq | ⟨x, hx, hxz⟩ | ⟨x, hx, u, hxu, huz⟩
        · exact (hySN.2 (.inr ((Set.mem_singleton_iff.mp hzy_eq) ▸ hzv))).elim
        · exact (hST.isStableSet hySN.1 hzprob.mem ((Set.mem_singleton_iff.mp hx) ▸ hxz)).elim
        · exact ⟨y, hyK, u, (Set.mem_singleton_iff.mp hx) ▸ hxu, huz⟩
    obtain ⟨x, hxK, u, hxu, huz⟩ := hex_two
    have huT : u ∈ T := hST.mem_right_of_adj_of_mem_left hzprob.mem huz
    have hut_ne : u ≠ t := by rintro rfl; exact hST.isOriented.not_adj_symm hzprob.adj huz
    have hut : G.Adj u t :=
      (hST.adj_or_adj_of_mem_right huT htB.1 hut_ne).resolve_right fun htu ↦
        hzprob.not_stepCovers_singleton (stepCovers_two_singleton_of_adj_adj G htu huz)
    exact (stepCovers_two_singleton_of_adj_adj G hxu hut).mono_left
      (Set.singleton_subset_iff.mpr hxK)
  · exact (stepCovers_two_singleton_of_adj G hzprob.adj).mono_left
      (Set.singleton_subset_iff.mpr (hZN ⟨hzZ, fun hN ↦ hN.elim hnvz hzv⟩))

/-- Steps (4)–(5) (`main.tex`, lines 632–678): given `v ∈ T \ B` extending to a strong `2`-kernel
`K_str`, construct a `2`-kernel `K` containing `v` with the structural size bound. -/
private lemma exists_kernel_of_strongTwoKernel {V : Type u} [Finite V] {G : Digraph V}
    {S T : Set V} (hST : IsSplit G S T) (hnsrc : ∀ s ∈ S, ¬ G.IsSource s) {v : V}
    (hvTB : v ∈ T \ probSet G S T) {K_str : Set V} (hvK_str : v ∈ K_str)
    (hK_str : IsStrongTwoKernel G T K_str) :
    let B := probSet G S T
    let Z := chosenProbs G S T
    let Q := qSet G S T
    let N_v := G.outNeighborSet v ∪ G.inNeighborSet v
    let D_in := S ∩ G.inNeighborSet v
    let F := (T \ B) ∩ G.inNeighborSet v
    let Q' := {q ∈ Q | probChoice G S (qInChoice G S T q) ∉ G.inNeighborSet v}
    let Q'' := {q ∈ Q | probChoice G S (qInChoice G S T q) ∈ G.inNeighborSet v}
    let J := {s ∈ S \ Q | G.Adj v s ∨ ∃ u, u ∉ B ∧ G.Adj v u ∧ G.Adj u s}
    ∃ K : Set V, G.IsStepKernel 2 K ∧
      K.ncard ≤ 1 + (Z \ N_v).ncard + (S \ (Q ∪ J ∪ Z ∪ D_in)).ncard +
        F.ncard + (D_in \ (J ∪ Q')).ncard + (Q'' \ D_in).ncard := by
  intro B Z Q N_v D_in F Q' Q'' J
  have hJ_cov : ∀ {s : V}, s ∈ J → G.StepCovers 2 {v} {s} := by
    rintro s ⟨-, hvs | ⟨u, -, hvu, hus⟩⟩
    exacts [stepCovers_two_singleton_of_adj G hvs, stepCovers_two_singleton_of_adj_adj G hvu hus]
  have hnot_out_of_not_J : ∀ {s : V}, s ∈ S → s ∉ J → ¬ G.Adj v s :=
    fun hsS hsJ hvs ↦ hsJ ⟨⟨hsS, fun hsQ ↦ hvTB.2 (hsQ.2 hvs)⟩, .inl hvs⟩
  have hK_str_inter : K_str ∩ T = {v} :=
    hST.inter_right_eq_singleton_of_isStableSet hK_str.isStableSet hvTB.1 hvK_str
  have hK_str_sub : K_str \ {v} ⊆ S \ N_v := fun x ⟨hxK, hxv⟩ ↦ by
    obtain ⟨hxS, hnvx, hnxv⟩ :=
      hST.mem_left_and_not_adj_of_mem_isStableSet_of_ne hK_str.isStableSet hvTB.1 hvK_str hxK hxv
    exact ⟨hxS, fun h ↦ h.elim hnvx hnxv⟩
  let F₀ : Set V := {u ∈ F | ¬ G.StepCovers 2 {v} {u}}
  let xChoice : V → V := fun u ↦
    @dite V (∃ x ∈ S \ N_v, G.Adj x u) (Classical.dec _) (fun h ↦ h.choose) (fun _ ↦ u)
  have hxChoice_spec : ∀ {u : V}, u ∈ F₀ → xChoice u ∈ S \ N_v ∧ G.Adj (xChoice u) u := by
    rintro u ⟨⟨⟨huT, -⟩, -⟩, hnu⟩
    have hex : ∃ x ∈ S \ N_v, G.Adj x u := by
      rcases (isStrongTwoKernel_iff.mp hK_str).2 huT with h1 | h2
      · rcases mem_closedOutImage_iff.mp (stepCovers_one_iff.mp h1 (Set.mem_singleton u)) with
          huK | ⟨x, hxK, hxu⟩
        · have huv : u = v := Set.mem_singleton_iff.mp (hK_str_inter ▸ ⟨huK, huT⟩)
          exact (hnu (huv ▸ stepCovers_self G 2 {u})).elim
        · exact ⟨x, hK_str_sub ⟨hxK, fun heq ↦
            hnu (heq ▸ stepCovers_two_singleton_of_adj G hxu)⟩, hxu⟩
      · rw [hK_str_inter] at h2; exact (hnu h2).elim
    dsimp only [xChoice]; rw [dite_eq_left hex]; exact hex.choose_spec
  let X : Set V := xChoice '' F₀
  let D₀ : Set V := {u ∈ D_in \ (J ∪ Q') | ¬ G.StepCovers 2 {v} {u}}
  let yChoice : V → V := fun u ↦
    @dite V (∃ y ∈ S \ N_v, G.StepCovers 2 {y} {u}) (Classical.dec _)
      (fun h ↦ h.choose) (fun _ ↦ u)
  have hyChoice_spec : ∀ {u : V}, u ∈ D₀ →
      yChoice u ∈ S \ N_v ∧ G.StepCovers 2 {yChoice u} {u} := by
    rintro u ⟨-, hnu⟩
    have hex : ∃ y ∈ S \ N_v, G.StepCovers 2 {y} {u} := by
      obtain ⟨y, hyK, hle⟩ := hK_str.stepCovers (Set.mem_univ u)
      have hy_cov : G.StepCovers 2 {y} {u} :=
        fun _ hw ↦ ⟨y, Set.mem_singleton y, (Set.mem_singleton_iff.mp hw) ▸ hle⟩
      exact ⟨y, hK_str_sub ⟨hyK, fun heq ↦ hnu (heq ▸ hy_cov)⟩, hy_cov⟩
    dsimp only [yChoice]; rw [dite_eq_left hex]; exact hex.choose_spec
  let Y : Set V := yChoice '' D₀
  let K_S : Set V := (Z \ N_v) ∪ (S \ (Q ∪ J ∪ Z ∪ D_in)) ∪ X ∪ Y ∪ (Q'' \ D_in)
  let K : Set V := insert v K_S
  have hv_mem_K : v ∈ K := Set.mem_insert v K_S
  have hZN_sub_K : Z \ N_v ⊆ K := fun _ hx ↦ Set.mem_insert_of_mem v (.inl (.inl (.inl (.inl hx))))
  have hKS_sub : K_S ⊆ S \ N_v := by
    rintro x ((((hxZ | hxR) | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩) | hxQ'')
    · exact ⟨chosenProbs_subset hxZ.1, hxZ.2⟩
    · refine ⟨hxR.1, fun hN ↦ hN.elim
        (hnot_out_of_not_J hxR.1 (fun hJ ↦ hxR.2 (.inl (.inl (.inr hJ)))))
        (fun hxv ↦ hxR.2 (.inr ⟨hxR.1, hxv⟩))⟩
    · exact (hxChoice_spec hu).1
    · exact (hyChoice_spec hu).1
    · refine ⟨hxQ''.1.1.1.1, fun hN ↦ hN.elim
        (hnot_out_of_not_J hxQ''.1.1.1.1 (fun hJ ↦ hJ.1.2 hxQ''.1.1))
        (fun hxv ↦ hxQ''.2 ⟨hxQ''.1.1.1.1, hxv⟩)⟩
  have hstK : G.IsStableSet K := by
    intro a ha b hb hab
    rcases ha with rfl | haS <;> rcases hb with rfl | hbS
    exacts [hST.isLoopless.not_adj_self _ hab, (hKS_sub hbS).2 (.inl hab),
      (hKS_sub haS).2 (.inr hab), hST.isStableSet (hKS_sub haS).1 (hKS_sub hbS).1 hab]
  have hcov_S : G.StepCovers 2 K S := by
    intro s hs
    by_cases hsJ : s ∈ J
    · exact ((hJ_cov hsJ).mono_left (Set.singleton_subset_iff.mpr hv_mem_K)) (Set.mem_singleton s)
    by_cases hsQ' : s ∈ Q'
    · obtain ⟨hbB, hbs⟩ := qInChoice_spec hnsrc hsQ'.1
      let z := probChoice G S (qInChoice G S T s)
      have hzZ : z ∈ Z := probChoice_mem_chosenProbs hbB
      have hzprob := isSplitProblem_probChoice hbB
      by_cases hvz : G.Adj v z
      · have hvb : G.Adj v (qInChoice G S T s) :=
          (hST.adj_or_adj_of_mem_right hvTB.1 hbB.1 (fun heq ↦ hvTB.2 (heq ▸ hbB))).resolve_right
            fun hbv ↦ hzprob.not_stepCovers_singleton
              (stepCovers_two_singleton_of_adj_adj G hbv hvz)
        exact ((stepCovers_two_singleton_of_adj_adj G hvb hbs).mono_left
          (Set.singleton_subset_iff.mpr hv_mem_K)) (Set.mem_singleton s)
      · exact ((stepCovers_two_singleton_of_adj_adj G hzprob.adj hbs).mono_left
          (Set.singleton_subset_iff.mpr (hZN_sub_K ⟨hzZ, fun hN ↦ hN.elim hvz hsQ'.2⟩)))
          (Set.mem_singleton s)
    by_cases hsD : s ∈ D_in
    · by_cases hsv : G.StepCovers 2 {v} {s}
      · exact (hsv.mono_left (Set.singleton_subset_iff.mpr hv_mem_K)) (Set.mem_singleton s)
      · have hsD₀ : s ∈ D₀ := ⟨⟨hsD, fun h ↦ h.elim hsJ hsQ'⟩, hsv⟩
        have hyK : yChoice s ∈ K := Set.mem_insert_of_mem v (.inl (.inr ⟨s, hsD₀, rfl⟩))
        exact ((hyChoice_spec hsD₀).2.mono_left (Set.singleton_subset_iff.mpr hyK))
          (Set.mem_singleton s)
    · have hsK : s ∈ K := by
        by_cases hsQ : s ∈ Q
        · have hsQ'' : s ∈ Q'' := ⟨hsQ, Classical.not_not.mp fun hnin ↦ hsQ' ⟨hsQ, hnin⟩⟩
          exact Set.mem_insert_of_mem v (.inr ⟨hsQ'', hsD⟩)
        · by_cases hsZ : s ∈ Z
          · exact hZN_sub_K ⟨hsZ, fun hN ↦ hN.elim (hnot_out_of_not_J hs hsJ)
              (fun hsv ↦ hsD ⟨hs, hsv⟩)⟩
          · exact Set.mem_insert_of_mem v (.inl (.inl (.inl (.inr ⟨hs, fun h ↦ by
              rcases h with ((hQ | hJ) | hZ) | hD
              exacts [hsQ hQ, hsJ hJ, hsZ hZ, hsD hD]⟩))))
      exact (stepCovers_self G 2 K).mono_right (Set.singleton_subset_iff.mpr hsK)
        (Set.mem_singleton s)
  have hcov_T : G.StepCovers 2 K T := by
    intro t htT
    by_cases htv_eq : t = v
    · exact (stepCovers_self G 2 K).mono_right
        (Set.singleton_subset_iff.mpr (htv_eq ▸ hv_mem_K)) (Set.mem_singleton t)
    by_cases hvt : G.Adj v t
    · exact ((stepCovers_two_singleton_of_adj G hvt).mono_left
        (Set.singleton_subset_iff.mpr hv_mem_K)) (Set.mem_singleton t)
    have htv : G.Adj t v := (hST.adj_or_adj_of_mem_right htT hvTB.1 htv_eq).resolve_right hvt
    by_cases htB : t ∈ B
    · refine step_five_mem_probSet_covered hST hvTB htB htv hv_mem_K hZN_sub_K
        (fun z hzZ hzv hv_cov_z ↦ ?_) (Set.mem_singleton t)
      have hz_notQ' : z ∉ Q' :=
        fun hzQ' ↦ Set.disjoint_left.mp disjoint_qSet_chosenProbs hzQ'.1 hzZ
      have hzD₀ : z ∈ D₀ :=
        ⟨⟨⟨chosenProbs_subset hzZ, hzv⟩,
          fun h ↦ h.elim (fun hzJ ↦ hv_cov_z (hJ_cov hzJ)) hz_notQ'⟩, hv_cov_z⟩
      exact ⟨yChoice z, Set.mem_insert_of_mem v (.inl (.inr ⟨z, hzD₀, rfl⟩)),
        (hyChoice_spec hzD₀).1, (hyChoice_spec hzD₀).2⟩
    · by_cases hv_cov_t : G.StepCovers 2 {v} {t}
      · exact (hv_cov_t.mono_left (Set.singleton_subset_iff.mpr hv_mem_K)) (Set.mem_singleton t)
      · have htF₀ : t ∈ F₀ := ⟨⟨⟨htT, htB⟩, htv⟩, hv_cov_t⟩
        have hxK : xChoice t ∈ K := Set.mem_insert_of_mem v (.inl (.inl (.inr ⟨t, htF₀, rfl⟩)))
        exact ((stepCovers_two_singleton_of_adj G (hxChoice_spec htF₀).2).mono_left
          (Set.singleton_subset_iff.mpr hxK)) (Set.mem_singleton t)
  have hX_le : X.ncard ≤ F.ncard :=
    (Set.ncard_image_le (Set.toFinite _)).trans
      (Set.ncard_le_ncard (Set.sep_subset _ _) (Set.toFinite _))
  have hY_le : Y.ncard ≤ (D_in \ (J ∪ Q')).ncard :=
    (Set.ncard_image_le (Set.toFinite _)).trans
      (Set.ncard_le_ncard (Set.sep_subset _ _) (Set.toFinite _))
  have hK_le : K.ncard ≤ 1 + (Z \ N_v).ncard + (S \ (Q ∪ J ∪ Z ∪ D_in)).ncard +
      F.ncard + (D_in \ (J ∪ Q')).ncard + (Q'' \ D_in).ncard := by
    have hins := Set.ncard_insert_le v K_S
    dsimp only [K, K_S] at hins ⊢
    have u1 := Set.ncard_union_le
      ((Z \ N_v) ∪ (S \ (Q ∪ J ∪ Z ∪ D_in)) ∪ X ∪ Y) (Q'' \ D_in)
    have u2 := Set.ncard_union_le ((Z \ N_v) ∪ (S \ (Q ∪ J ∪ Z ∪ D_in)) ∪ X) Y
    have u3 := Set.ncard_union_le ((Z \ N_v) ∪ (S \ (Q ∪ J ∪ Z ∪ D_in))) X
    have u4 := Set.ncard_union_le (Z \ N_v) (S \ (Q ∪ J ∪ Z ∪ D_in))
    omega
  exact ⟨K, ⟨hstK, (hST.stepCovers_univ_iff).mpr ⟨hcov_S, hcov_T⟩⟩, hK_le⟩

/-- Final cardinality contradiction refuting `G.IsSmallestSplitCounterexample S T`
(`main.tex`, lines 618–703). -/
private lemma not_isSmallestSplitCounterexample {V : Type u} [Finite V] {G : Digraph V}
    {S T : Set V} (hmin : IsSmallestSplitCounterexample G S T) : False := by
  have hST := hmin.isSplit
  have hnsrc : ∀ s ∈ S, ¬ G.IsSource s := fun _ hs ↦ hmin.not_isSource_of_mem_left hs
  obtain ⟨v, hv_aux, hmin_all, hbound, hcases_v⟩ := exists_good_score_minimizer hmin
  have hv_notZ : v ∉ chosenProbs G S T := fun hvZ ↦
    not_mem_chosenProbs_of_score_minimizer hmin hvZ hmin_all hbound
  have hvTB : v ∈ T \ probSet G S T := hv_aux.resolve_right hv_notZ
  have hstrict_or_two : score2 G S T v + 2 * (chosenProbs G S T).ncard < Nat.card V ∨
      2 ≤ (splitFiber G S T v).ncard :=
    hcases_v.imp_right fun h ↦ h.resolve_left fun ⟨hvZ, _⟩ ↦ hv_notZ hvZ
  obtain ⟨K_str, hvK_str, hK_str⟩ :=
    exists_isStrongTwoKernel_of_score_minimizer hmin hvTB hmin_all
  obtain ⟨K, hK_ker, hK_le⟩ :=
    exists_kernel_of_strongTwoKernel hST hnsrc hvTB hvK_str hK_str
  let B := probSet G S T
  let Z := chosenProbs G S T
  let Q := qSet G S T
  let N_v := G.outNeighborSet v ∪ G.inNeighborSet v
  let D_in := S ∩ G.inNeighborSet v
  let F := (T \ B) ∩ G.inNeighborSet v
  let Q' := {q ∈ Q | probChoice G S (qInChoice G S T q) ∉ G.inNeighborSet v}
  let Q'' := {q ∈ Q | probChoice G S (qInChoice G S T q) ∈ G.inNeighborSet v}
  let J := {s ∈ S \ Q | G.Adj v s ∨ ∃ u, u ∉ B ∧ G.Adj v u ∧ G.Adj u s}
  have hin_H : (auxDigraph G S T).inNeighborSet v = F ∪ (Z ∩ G.inNeighborSet v) := by
    rw [inNeighborSet_auxDigraph_of_mem_sdiff_probSet hST hvTB]
    ext u; simp only [auxVerts, F, Set.mem_inter_iff, Set.mem_union]; tauto
  have hFRQ''_sub : (F ∪ (S \ (Q ∪ J ∪ Z))) ∪ Q'' ⊆
      ⋃ u ∈ (auxDigraph G S T).inNeighborSet v, splitFiber G S T u := by
    rw [hin_H]
    rintro x ((hxF | hxR) | hxQ'')
    · exact Set.mem_biUnion (.inl hxF) (mem_splitFiber_self hxF.1)
    · have hxR₀ : x ∈ S \ (Q ∪ Z) :=
        ⟨hxR.1, fun h ↦ hxR.2 (h.elim (fun hQ ↦ .inl (.inl hQ)) .inr)⟩
      obtain ⟨htTB, htx⟩ := remTChoice_spec hST hxR₀
      have htv_ne : remTChoice G S T x ≠ v := fun heq ↦
        hxR.2 (.inl (.inr ⟨⟨hxR.1, fun hQ ↦ hxR.2 (.inl (.inl hQ))⟩, .inl (heq ▸ htx)⟩))
      have htv : G.Adj (remTChoice G S T x) v :=
        (hST.adj_or_adj_of_mem_right htTB.1 hvTB.1 htv_ne).resolve_right fun hvt ↦
          hxR.2 (.inl (.inr ⟨⟨hxR.1, fun hQ ↦ hxR.2 (.inl (.inl hQ))⟩,
            .inr ⟨remTChoice G S T x, htTB.2, hvt, htx⟩⟩))
      exact Set.mem_biUnion (.inl ⟨htTB, htv⟩) (.inr ⟨htTB, .inr ⟨hxR₀, rfl⟩⟩)
    · have hzZ : probChoice G S (qInChoice G S T x) ∈ Z :=
        probChoice_mem_chosenProbs (qInChoice_spec hnsrc hxQ''.1).1
      exact Set.mem_biUnion (.inr ⟨hzZ, hxQ''.2⟩) (.inl ⟨hzZ, hxQ''.1, rfl⟩)
  have hd_FR : Disjoint F (S \ (Q ∪ J ∪ Z)) :=
    hST.disjoint.symm.mono (fun _ h ↦ h.1.1) Set.sdiff_subset
  have hd_FR_Q'' : Disjoint (F ∪ (S \ (Q ∪ J ∪ Z))) Q'' := by
    rw [Set.disjoint_left]
    rintro x (hxF | hxR) hxQ''
    exacts [hST.notMem_of_mem_right hxF.1.1 hxQ''.1.1.1, hxR.2 (.inl (.inl hxQ''.1))]
  have hFRQ''_le : F.ncard + (S \ (Q ∪ J ∪ Z)).ncard + Q''.ncard ≤ phiMinus G S T v := by
    dsimp only [phiMinus]
    rw [← Set.ncard_union_eq hd_FR (Set.toFinite _) (Set.toFinite _),
      ← Set.ncard_union_eq hd_FR_Q'' (Set.toFinite _) (Set.toFinite _)]
    exact Set.ncard_le_ncard hFRQ''_sub (Set.toFinite _)
  have hv_phi0 := phiZero_of_mem_sdiff_probSet hST hvTB
  have hv_pos : 1 ≤ (splitFiber G S T v).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, mem_splitFiber_self hvTB⟩
  change score2 G S T v + 2 * Z.ncard ≤ Nat.card V at hbound
  change score2 G S T v + 2 * Z.ncard < Nat.card V ∨ 2 ≤ (splitFiber G S T v).ncard
    at hstrict_or_two
  have h2_sum_le :
      2 * (1 + F.ncard + (S \ (Q ∪ J ∪ Z)).ncard + Q''.ncard + Z.ncard) ≤ Nat.card V := by
    dsimp only [score2] at hbound hstrict_or_two
    rcases hstrict_or_two with hlt | h2 <;> omega
  have hQ_union : Q' ∪ Q'' = Q := by
    ext x
    simp only [Q', Q'', Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hxQ ↦ (Classical.em (probChoice G S (qInChoice G S T x) ∈ G.inNeighborSet v)).symm.imp
        (fun h ↦ ⟨hxQ, h⟩) (fun h ↦ ⟨hxQ, h⟩)⟩
  have hS_bound := step_five_ncard_bound (S := S) (Q := Q) (Q' := Q') (Q'' := Q'') (J := J)
    (Z := Z) (D_in := D_in) (N_v := N_v) (fun _ h ↦ .inr h.2) Set.inter_subset_left hQ_union
    (Set.sep_subset _ _) disjoint_qSet_chosenProbs
  change K.ncard ≤ 1 + (Z \ N_v).ncard + (S \ (Q ∪ J ∪ Z ∪ D_in)).ncard +
    F.ncard + (D_in \ (J ∪ Q')).ncard + (Q'' \ D_in).ncard at hK_le
  exact not_small_two_kernel_of_min hmin hK_ker (by omega)

end SmallestCounterexampleRefutation

/-! ### 3. Main Small `2`-Kernel Theorems for Splits and Split Digraphs -/

section MainSplitTheorems
universe u

/-- If `(S, T)` is a split of a digraph `D` on a finite vertex type `V` such that `S` is nonempty
and no vertex in `S` is a source of `D`, then `D` admits a `2`-kernel `K` of cardinality at most
`(Nat.card V : ℝ) / 2`. -/
theorem IsSplit.exists_isStepKernel_two_ncard_le_half {V : Type u} [Finite V]
    {D : Digraph V} {S T : Set V} (hST : IsSplit D S T) (hS : S.Nonempty)
    (hnsrc : ∀ s ∈ S, ¬ D.IsSource s) :
    ∃ K : Set V, D.IsStepKernel 2 K ∧ (K.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2 := by
  suffices hmain : ∀ (n : ℕ) (W : Type u) [Finite W] (G : Digraph W) (S' T' : Set W),
      Nat.card W = n → IsSplit G S' T' → S'.Nonempty → (∀ s ∈ S', ¬ G.IsSource s) →
        ∃ K : Set W, G.IsStepKernel 2 K ∧ (K.ncard : ℝ) ≤ (Nat.card W : ℝ) / 2 from
    hmain (Nat.card V) V D S T rfl hST hS hnsrc
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ G S' T' hn hGW hSW hnsrcW
    by_contra hno
    exact not_isSmallestSplitCounterexample <| isSmallestSplitCounterexample_iff.mpr
      ⟨hGW, hSW, hnsrcW, hno, fun U _ G' S'' T'' hlt ↦ ih (Nat.card U) (hn ▸ hlt) U G' S'' T'' rfl⟩

/-- Natural-number companion to `IsSplit.exists_isStepKernel_two_ncard_le_half`: if `(S, T)` is a
split of `D` on a finite vertex type `V` with `S` nonempty and sourceless in `D`, then `D` admits a
`2`-kernel `K` satisfying `2 * K.ncard ≤ Nat.card V`. -/
theorem IsSplit.exists_isStepKernel_two_two_mul_ncard_le {V : Type u} [Finite V]
    {D : Digraph V} {S T : Set V} (hST : IsSplit D S T) (hS : S.Nonempty)
    (hnsrc : ∀ s ∈ S, ¬ D.IsSource s) :
    ∃ K : Set V, D.IsStepKernel 2 K ∧ 2 * K.ncard ≤ Nat.card V := by
  obtain ⟨K, hK, hle⟩ := hST.exists_isStepKernel_two_ncard_le_half hS hnsrc
  exact ⟨K, hK, ncard_le_half_iff.mp hle⟩

/-- Natural-number form of the split small quasi-kernel theorem: every split digraph `D` on a
finite vertex type `V` with no source admits a `2`-kernel `K` satisfying
`2 * K.ncard ≤ Nat.card V`. -/
theorem IsSplitDigraph.exists_isStepKernel_two_two_mul_ncard_le {V : Type u} [Finite V]
    {D : Digraph V} (hsplit : IsSplitDigraph D) (hnsrc : ∀ v : V, ¬ D.IsSource v) :
    ∃ K : Set V, D.IsStepKernel 2 K ∧ 2 * K.ncard ≤ Nat.card V := by
  obtain ⟨S, T, hST⟩ := isSplitDigraph_iff.mp hsplit
  by_cases hS : S.Nonempty
  · exact hST.exists_isStepKernel_two_two_mul_ncard_le hS fun s _ ↦ hnsrc s
  · have hS_empty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
    have hT_univ : T = Set.univ := by simpa only [hS_empty, Set.empty_union] using hST.union_eq_univ
    by_cases hV : Nonempty V
    · obtain ⟨a⟩ := id hV
      have hex_in : ∀ x : V, ∃ y : V, D.Adj y x := fun x ↦ by
        have hnot := hnsrc x; rw [isSource_iff] at hnot; push Not at hnot; exact hnot
      obtain ⟨b, hba⟩ := hex_in a
      obtain ⟨c, hcb⟩ := hex_in b
      have hba_ne : b ≠ a := hST.isLoopless.ne_of_adj hba
      have hcb_ne : c ≠ b := hST.isLoopless.ne_of_adj hcb
      have hca_ne : c ≠ a := fun hca ↦ hST.isOriented.not_adj_symm hba (hca ▸ hcb)
      have h3 : 3 ≤ Nat.card V := by
        have hmem_a : a ∉ ({b, c} : Set V) := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨hba_ne.symm, hca_ne.symm⟩
        have hcard3 : ({a, b, c} : Set V).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem hmem_a (Set.toFinite _), Set.ncard_pair hcb_ne.symm]
        rw [← Set.ncard_univ, ← hcard3]
        exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
      have hD_tourn : D.IsTournament :=
        isTournament_iff_isLoopless_and_forall_ne.mpr
          ⟨hST.isLoopless, fun u v hne ↦
            hST.adj_iff_not_adj_of_mem_right (hT_univ ▸ Set.mem_univ u)
              (hT_univ ▸ Set.mem_univ v) hne⟩
      obtain ⟨v, hv⟩ := hD_tourn.exists_isKing
      have hv_ker : D.IsStepKernel 2 {v} := by
        refine ⟨hST.isLoopless.isStableSet_singleton v, stepCovers_two_iff.mpr fun w _ ↦ ?_⟩
        rcases isKing_iff.mp hv w with rfl | hvw | ⟨u, hvu, huw⟩
        exacts [.inl (Set.mem_singleton w), .inr (.inl ⟨v, Set.mem_singleton v, hvw⟩),
          .inr (.inr ⟨v, Set.mem_singleton v, u, hvu, huw⟩)]
      exact ⟨{v}, hv_ker, by rw [Set.ncard_singleton]; omega⟩
    · have : IsEmpty V := not_nonempty_iff.mp hV
      exact ⟨∅, ⟨isStableSet_empty D, fun y _ ↦ isEmptyElim y⟩, by simp⟩

/-- **Small quasi-kernel theorem for split digraphs**: every split digraph `D` on a finite vertex
type `V` with no source admits a `2`-kernel `K` of cardinality at most `(Nat.card V : ℝ) / 2`. -/
theorem IsSplitDigraph.exists_isStepKernel_two_ncard_le_half {V : Type u} [Finite V]
    {D : Digraph V} (hsplit : IsSplitDigraph D) (hnsrc : ∀ v : V, ¬ D.IsSource v) :
    ∃ K : Set V, D.IsStepKernel 2 K ∧ (K.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2 := by
  obtain ⟨K, hK, hle⟩ := hsplit.exists_isStepKernel_two_two_mul_ncard_le hnsrc
  exact ⟨K, hK, ncard_le_half_iff.mpr hle⟩

end MainSplitTheorems

/-! ### 4. Sharpness of Sourcelessness and Joint Intended-Domain Non-Vacuity Witness -/

section SharpnessAndWitnesses

/-- **Sharpness of sourcelessness in `IsSplitDigraph.exists_isStepKernel_two_ncard_le_half`**: on
`Fin 1`, the empty digraph `⊥` is a split digraph possessing a source (`0`), and every `2`-kernel
`K` of `⊥` satisfies `(1 : ℝ) / 2 < (K.ncard : ℝ)`. -/
theorem splitDigraph_source_fin_one_counterexample :
    IsSplitDigraph (⊥ : Digraph (Fin 1)) ∧
      (∃ v : Fin 1, (⊥ : Digraph (Fin 1)).IsSource v) ∧
      ∀ K : Set (Fin 1),
        (⊥ : Digraph (Fin 1)).IsStepKernel 2 K → (1 : ℝ) / 2 < (K.ncard : ℝ) :=
  ⟨isSplitDigraph_bot, ⟨0, isSource_bot 0⟩, half_lt_ncard_of_isStepKernel_two_bot_fin_one.2.2⟩

/-- Non-degenerate `6`-vertex sourceless split digraph on `Fin 6` with induced `3`-cycle tournament
`T = {0, 1, 2}` (`0 → 1 → 2 → 0`), `3`-vertex stable set `S = {3, 4, 5}`, and bidirectional cross
arcs `0 → 3 → 1 → 4 → 2 → 5 → 0`. -/
def sourcelessSplitFinSix : Digraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
      (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 4) ∨
      (u = 4 ∧ v = 2) ∨ (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 0)

/-- Definitional unfolding of `Digraph.sourcelessSplitFinSix`. -/
lemma sourcelessSplitFinSix_def :
    sourcelessSplitFinSix =
      ⟨fun u v ↦
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
          (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 4) ∨
          (u = 4 ∧ v = 2) ∨ (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 0)⟩ := rfl

/-- Adjacency characterization of `Digraph.sourcelessSplitFinSix`. -/
@[simp, grind =] theorem sourcelessSplitFinSix_adj (u v : Fin 6) :
    sourcelessSplitFinSix.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
        (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 4) ∨
        (u = 4 ∧ v = 2) ∨ (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 0) := .rfl

/-- Joint intended-domain non-vacuity witness on `Fin 6`: `sourcelessSplitFinSix` admits the
nontrivial split `(S, T) = ({3, 4, 5}, {0, 1, 2})` with both parts nonempty, arcs directed both
from `T` to `S` and from `S` to `T`, and no sources anywhere in `Fin 6`, simultaneously satisfying
all hypotheses of `IsSplit.exists_isStepKernel_two_ncard_le_half` and
`IsSplitDigraph.exists_isStepKernel_two_ncard_le_half` and admitting a `2`-kernel of size at most
`3`. -/
theorem exists_fin_six_joint_witness_split_small_twoKernel :
    ∃ (S T : Set (Fin 6)),
      IsSplit sourcelessSplitFinSix S T ∧
      IsSplitDigraph sourcelessSplitFinSix ∧
      S.Nonempty ∧ T.Nonempty ∧
      (∃ t ∈ T, ∃ s ∈ S, sourcelessSplitFinSix.Adj t s) ∧
      (∃ s ∈ S, ∃ t ∈ T, sourcelessSplitFinSix.Adj s t) ∧
      (∀ v : Fin 6, ¬ sourcelessSplitFinSix.IsSource v) ∧
      ∃ K : Set (Fin 6),
        sourcelessSplitFinSix.IsStepKernel 2 K ∧ (K.ncard : ℝ) ≤ (Nat.card (Fin 6) : ℝ) / 2 := by
  let S : Set (Fin 6) := {3, 4, 5}
  let T : Set (Fin 6) := {0, 1, 2}
  have hST : IsSplit sourcelessSplitFinSix S T := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [isOriented_iff]
      intro u v
      fin_cases u <;> fin_cases v <;> simp
    · ext x; fin_cases x <;> simp [S, T]
    · rw [Set.disjoint_left]; intro x; fin_cases x <;> simp [S, T]
    · rw [isStableSet_iff]
      intro u hu v hv
      fin_cases u <;> fin_cases v <;> simp_all [S]
    · rw [isTournament_iff_isLoopless_and_forall_ne]
      refine ⟨?_, ?_⟩
      · rw [isLoopless_iff]
        rintro ⟨u, hu⟩
        fin_cases u <;> simp [induce_adj]
      · rintro ⟨u, hu | hu | hu⟩ ⟨v, hv | hv | hv⟩ hne <;> subst u <;> subst v <;>
          simp_all [Subtype.ext_iff, induce_adj]
  have hnsrc : ∀ v : Fin 6, ¬ sourcelessSplitFinSix.IsSource v := by
    intro v hv
    rw [isSource_iff] at hv
    fin_cases v
    exacts [hv 2 (by simp), hv 0 (by simp), hv 1 (by simp), hv 0 (by simp),
      hv 1 (by simp), hv 2 (by simp)]
  exact ⟨S, T, hST, hST.isSplitDigraph, ⟨3, by simp [S]⟩, ⟨0, by simp [T]⟩,
    ⟨0, by simp [T], 3, by simp [S], by simp⟩,
    ⟨3, by simp [S], 1, by simp [T], by simp⟩,
    hnsrc, hST.exists_isStepKernel_two_ncard_le_half ⟨3, by simp [S]⟩ fun s _ ↦ hnsrc s⟩

end SharpnessAndWitnesses

end Papers.arxiv_2409_05039
