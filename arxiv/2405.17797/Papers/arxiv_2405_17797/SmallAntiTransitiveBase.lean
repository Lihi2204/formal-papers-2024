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

/-!
# Shared Structural Helpers for Small Anti-Transitive Digraphs (`1 ≤ k ≤ 6`)

This auxiliary module provides restricted out-degree bounds, longest induced-path and cycle setup
lemmas in `D[N^+(v)]`, path-obstruction helpers under `k`-anti-transitivity (`k ∈ {4, 5, 6}`),
and 3-step Seymour-vertex verification templates used in `SmallAntiTransitiveSix` and
`SmallAntiTransitive`.

## Source correspondence

- `main.tex` (Section 1 and Section 3 opening, `1 ≤ k ≤ 6`).
-/

public section

namespace Papers.arxiv_2405_17797

namespace SmallAntiTransitive

variable {V : Type*}

lemma ne_of_adj₂ {D : Digraph V} (hD : D.IsOriented) {a b c : V}
    (hab : D.Adj a b) (hbc : D.Adj b c) : a ≠ b ∧ a ≠ c ∧ b ≠ c :=
  ⟨hD.isLoopless.ne_of_adj hab, fun h ↦ hD hab (h ▸ hbc), hD.isLoopless.ne_of_adj hbc⟩

lemma not_adj_of_path5 {D : Digraph V} (hant : IsKAntiTransitive D 4)
    {a b c d e : V} (hnd : [a, b, c, d, e].Nodup)
    (h1 : D.Adj a b) (h2 : D.Adj b c) (h3 : D.Adj c d) (h4 : D.Adj d e) :
    ¬ D.Adj a e :=
  hant.not_adj_of_path
    ⟨⟨by simp, hnd, by simp [List.isChain_cons_cons, h1, h2, h3, h4]⟩, rfl, rfl⟩ rfl

lemma not_adj_of_path6 {D : Digraph V} (hant : IsKAntiTransitive D 5)
    {a b c d e f : V} (hnd : [a, b, c, d, e, f].Nodup)
    (h1 : D.Adj a b) (h2 : D.Adj b c) (h3 : D.Adj c d) (h4 : D.Adj d e) (h5 : D.Adj e f) :
    ¬ D.Adj a f :=
  hant.not_adj_of_path
    ⟨⟨by simp, hnd, by simp [List.isChain_cons_cons, h1, h2, h3, h4, h5]⟩, rfl, rfl⟩ rfl

lemma not_adj_of_path7 {D : Digraph V} (hant : IsKAntiTransitive D 6)
    {a b c d e f g : V} (hnd : [a, b, c, d, e, f, g].Nodup)
    (h1 : D.Adj a b) (h2 : D.Adj b c) (h3 : D.Adj c d)
    (h4 : D.Adj d e) (h5 : D.Adj e f) (h6 : D.Adj f g) :
    ¬ D.Adj a g :=
  hant.not_adj_of_path
    ⟨⟨by simp, hnd, by simp [List.isChain_cons_cons, h1, h2, h3, h4, h5, h6]⟩, rfl, rfl⟩ rfl

private lemma minOutDegree_add_ncard_le_secondOutDegree_add_outDegreeIn [Fintype V]
    {D : Digraph V} (hD : D.IsOriented) {u z : V} (huz : D.Adj u z) {S : Set V}
    (hS2 : S ⊆ D.secondOutNeighborSet u) (hSz : ∀ w ∈ S, ¬ D.Adj z w) :
    D.minOutDegree + S.ncard ≤
      D.secondOutDegree u + outDegreeIn D (D.outNeighborSet u) z := by
  have hcompl : outNeighborCompl D (D.outNeighborSet u) z ⊆ D.secondOutNeighborSet u :=
    outNeighborCompl_subset_secondOutNeighborSet hD huz
  have hdisj : Disjoint S (outNeighborCompl D (D.outNeighborSet u) z) :=
    Set.disjoint_left.mpr fun w hwS hwC ↦ hSz w hwS hwC.1
  have hsub : S ∪ outNeighborCompl D (D.outNeighborSet u) z ⊆ D.secondOutNeighborSet u :=
    Set.union_subset hS2 hcompl
  have hnc := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    ← outDegreeCompl_def, ← D.secondOutDegree_def] at hnc
  have hpart := outDegreeIn_add_outDegreeCompl D (D.outNeighborSet u) z
  have hmin := D.minOutDegree_le z
  omega

lemma seymour_of_zero [Fintype V] {D : Digraph V} (hD : D.IsOriented) {u z : V}
    (hu : D.outDegree u = D.minOutDegree) (huz : D.Adj u z)
    (hz : outDegreeIn D (D.outNeighborSet u) z = 0) : D.IsSeymourVertex u := by
  have h := minOutDegree_add_ncard_le_secondOutDegree_add_outDegreeIn hD huz
    (Set.empty_subset _) (fun _ hw ↦ hw.elim)
  rw [Set.ncard_empty, hz] at h
  rw [Digraph.isSeymourVertex_iff]
  omega

lemma seymour_of_one [Fintype V] {D : Digraph V} (hD : D.IsOriented) {u z w : V}
    (hdeg : D.outDegree u + outDegreeIn D (D.outNeighborSet u) z ≤ D.minOutDegree + 1)
    (huz : D.Adj u z) (hw2 : w ∈ D.secondOutNeighborSet u) (hwz : ¬ D.Adj z w) :
    D.IsSeymourVertex u := by
  have h := minOutDegree_add_ncard_le_secondOutDegree_add_outDegreeIn hD huz
    (Set.singleton_subset_iff.mpr hw2) (fun y hy ↦ (Set.mem_singleton_iff.mp hy) ▸ hwz)
  rw [Set.ncard_singleton] at h
  rw [Digraph.isSeymourVertex_iff]
  omega

private lemma seymour_of_two [Fintype V] {D : Digraph V} (hD : D.IsOriented) {u z w₁ w₂ : V}
    (hdeg : D.outDegree u + outDegreeIn D (D.outNeighborSet u) z ≤ D.minOutDegree + 2)
    (huz : D.Adj u z) (hne : w₁ ≠ w₂)
    (hw₁2 : w₁ ∈ D.secondOutNeighborSet u) (hw₂2 : w₂ ∈ D.secondOutNeighborSet u)
    (hw₁z : ¬ D.Adj z w₁) (hw₂z : ¬ D.Adj z w₂) :
    D.IsSeymourVertex u := by
  have hsub : ({w₁, w₂} : Set V) ⊆ D.secondOutNeighborSet u := Set.pair_subset hw₁2 hw₂2
  have h := minOutDegree_add_ncard_le_secondOutDegree_add_outDegreeIn hD huz hsub
    (fun y hy ↦ by rcases hy with rfl | rfl <;> assumption)
  rw [Set.ncard_pair hne] at h
  rw [Digraph.isSeymourVertex_iff]
  omega

lemma outDegree_le_minOutDegree_sub_one_add_outDegreeIn [Fintype V]
    {D : Digraph V} (hD : D.IsOriented) {v u : V}
    (hvv : D.secondOutDegree v ≤ D.minOutDegree - 1) (hu : u ∈ D.outNeighborSet v) :
    D.outDegree u ≤ D.minOutDegree - 1 + outDegreeIn D (D.outNeighborSet v) u := by
  have hpart := outDegreeIn_add_outDegreeCompl D (D.outNeighborSet v) u
  have hsub : outNeighborCompl D (D.outNeighborSet v) u ⊆ D.secondOutNeighborSet v :=
    outNeighborCompl_subset_secondOutNeighborSet hD hu
  have hnc : outDegreeCompl D (D.outNeighborSet v) u ≤ D.secondOutDegree v := by
    rw [outDegreeCompl_def, D.secondOutDegree_def]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

lemma outDegreeIn_eq_zero_of_forall_not_adj [Fintype V] {D : Digraph V} {U : Set V}
    {z : V} (hz : ∀ w ∈ U, ¬ D.Adj z w) : outDegreeIn D U z = 0 := by
  rw [outDegreeIn_def, Set.ncard_eq_zero]
  ext w
  simp only [mem_outNeighborIn_iff, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun hzw hwU ↦ hz w hwU hzw

lemma outDegreeIn_le_one_of_subset_singleton [Fintype V] {D : Digraph V} {U : Set V}
    {z a : V} (hsub : outNeighborIn D U z ⊆ {a}) : outDegreeIn D U z ≤ 1 := by
  rw [outDegreeIn_def]
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by rw [Set.ncard_singleton])

private lemma outDegreeIn_add_ncard_le_ncard [Fintype V] {D : Digraph V} {R T : Set V} {u : V}
    (hT : T ⊆ R) (hdisj : ∀ w ∈ T, ¬ D.Adj u w) :
    outDegreeIn D R u + T.ncard ≤ R.ncard := by
  have hsub : outNeighborIn D R u ⊆ R \ T :=
    fun w ⟨huw, hwR⟩ ↦ ⟨hwR, fun hwT ↦ hdisj w hwT huw⟩
  have hnc := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard R T (Set.toFinite _)
  rw [Set.inter_eq_right.mpr hT] at hsplit
  rw [outDegreeIn_def]
  omega

lemma outDegreeIn_le_sub_two [Fintype V] {D : Digraph V} {R : Set V} {u a b : V}
    (ha : a ∈ R) (hb : b ∈ R) (hab : a ≠ b) (hna : ¬ D.Adj u a) (hnb : ¬ D.Adj u b) :
    outDegreeIn D R u ≤ R.ncard - 2 := by
  have h := outDegreeIn_add_ncard_le_ncard (D := D) (u := u)
    (Set.pair_subset ha hb) (fun w hw ↦ by rcases hw with rfl | rfl <;> assumption)
  rw [Set.ncard_pair hab] at h
  omega

lemma outDegreeIn_le_sub_three [Fintype V] {D : Digraph V} {R : Set V} {u a b c : V}
    (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hna : ¬ D.Adj u a) (hnb : ¬ D.Adj u b) (hnc : ¬ D.Adj u c) :
    outDegreeIn D R u ≤ R.ncard - 3 := by
  have hT : ({a, b, c} : Set V) ⊆ R := by
    intro w hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have h := outDegreeIn_add_ncard_le_ncard (D := D) (u := u) hT
    (fun w hw ↦ by rcases hw with rfl | rfl | rfl <;> assumption)
  have hcard : ({a, b, c} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac]) (Set.toFinite _), Set.ncard_pair hbc]
  omega

lemma outDegreeIn_le_sub_four [Fintype V] {D : Digraph V} {R : Set V} {u a b c d : V}
    (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) (hd : d ∈ R)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hna : ¬ D.Adj u a) (hnb : ¬ D.Adj u b) (hnc : ¬ D.Adj u c) (hnd : ¬ D.Adj u d) :
    outDegreeIn D R u ≤ R.ncard - 4 := by
  have hT : ({a, b, c, d} : Set V) ⊆ R := by
    intro w hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  have h := outDegreeIn_add_ncard_le_ncard (D := D) (u := u) hT
    (fun w hw ↦ by rcases hw with rfl | rfl | rfl | rfl <;> assumption)
  have hcard3 : ({b, c, d} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hbc, hbd]) (Set.toFinite _), Set.ncard_pair hcd]
  have hcard : ({a, b, c, d} : Set V).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac, had]) (Set.toFinite _), hcard3]
  omega

lemma exists_adj_of_two_le_outDegreeIn [Fintype V] {D : Digraph V} {U A : Set V}
    {a z : V} (hsub : outNeighborIn D U z ⊆ insert a A) (h2 : 2 ≤ outDegreeIn D U z) :
    ∃ w ∈ A, D.Adj z w := by
  by_contra hnone
  push Not at hnone
  have hsub_a : outNeighborIn D U z ⊆ {a} := by
    intro w hw
    rcases hsub hw with rfl | hwA
    · exact Set.mem_singleton w
    · exact absurd hw.1 (hnone w hwA)
  have hle := Set.ncard_le_ncard hsub_a (Set.toFinite _)
  rw [← outDegreeIn_def, Set.ncard_singleton] at hle
  omega

lemma exists_adj_of_one_le_outDegreeIn [Fintype V] {D : Digraph V} {U A : Set V}
    {z : V} (hsub : outNeighborIn D U z ⊆ A) (h1 : 1 ≤ outDegreeIn D U z) :
    ∃ w ∈ A, D.Adj z w := by
  have hpos : (outNeighborIn D U z).Nonempty :=
    (Set.ncard_pos (Set.toFinite _)).mp (by rw [← outDegreeIn_def]; omega)
  obtain ⟨w, hw⟩ := hpos
  exact ⟨w, hsub hw, hw.1⟩

lemma mem_of_longest_isDirectedPath_adj {D : Digraph V} {R : Set V}
    {P : List R} (hP : (D.induce R).IsDirectedPath P)
    (hmax : ∀ Q : List R, (D.induce R).IsDirectedPath Q → Q.length ≤ P.length)
    {w : R} (hadj : (D.induce R).Adj (P.getLast hP.ne_nil) w) : w ∈ P := by
  by_contra hwP
  let Q : List R := P ++ [w]
  have hQne : Q ≠ [] := by simp [Q]
  have hQnd : Q.Nodup := by
    rw [List.nodup_append]
    exact ⟨hP.nodup, List.nodup_singleton w, fun a ha b hb ↦ by
      rw [List.mem_singleton] at hb; subst hb; exact fun h ↦ hwP (h ▸ ha)⟩
  have hQchain : Q.IsChain (D.induce R).Adj := by
    rw [List.isChain_append]
    refine ⟨hP.isChain, List.isChain_singleton w, fun a ha b hb ↦ ?_⟩
    have hb' : w = b := by simpa using hb
    subst hb'
    have ha' : P.getLast hP.ne_nil = a := by
      simpa [List.getLast?_eq_some_getLast hP.ne_nil] using ha
    rw [← ha']
    exact hadj
  have hle := hmax Q ⟨hQne, hQnd, hQchain⟩
  simp only [Q, List.length_append, List.length_singleton] at hle
  omega

lemma unpack_longest_path_four {D : Digraph V} {v : V}
    {P : List (D.outNeighborSet v)} (hP : (D.induce (D.outNeighborSet v)).IsDirectedPath P)
    (hmax : ∀ Q : List (D.outNeighborSet v),
      (D.induce (D.outNeighborSet v)).IsDirectedPath Q → Q.length ≤ P.length)
    (hlen4 : P.length = 4) :
    ∃ x₀ x₁ x₂ x₃ : D.outNeighborSet v,
      x₀.1 ≠ x₁.1 ∧ x₀.1 ≠ x₂.1 ∧ x₀.1 ≠ x₃.1 ∧ x₁.1 ≠ x₂.1 ∧ x₁.1 ≠ x₃.1 ∧ x₂.1 ≠ x₃.1 ∧
      D.Adj x₀.1 x₁.1 ∧ D.Adj x₁.1 x₂.1 ∧ D.Adj x₂.1 x₃.1 ∧
      (∀ Q : List (D.outNeighborSet v),
        (D.induce (D.outNeighborSet v)).IsDirectedPath Q → Q.length ≤ 4) ∧
      ∀ y : D.outNeighborSet v, (D.induce (D.outNeighborSet v)).Adj x₃ y →
        y.1 = x₀.1 ∨ y.1 = x₁.1 ∨ y.1 = x₂.1 ∨ y.1 = x₃.1 := by
  rcases P with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, t⟩⟩⟩⟩⟩
  all_goals try (simp at hlen4; done)
  have hndP := hP.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or,
    not_false_eq_true, and_true, or_false, Subtype.ext_iff] at hndP
  obtain ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23⟩ := hndP
  have hchP := hP.isChain
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true,
    Digraph.induce_adj] at hchP
  obtain ⟨ha01, ha12, ha23⟩ := hchP
  refine ⟨x₀, x₁, x₂, x₃, h01, h02, h03, h12, h13, h23, ha01, ha12, ha23,
    fun Q hQ ↦ (hmax Q hQ).trans (by simp), fun y hy ↦ ?_⟩
  simpa only [List.mem_cons, List.not_mem_nil, or_false, Subtype.ext_iff] using
    mem_of_longest_isDirectedPath_adj hP hmax (by simpa using hy)

lemma mem_cycle_of_longest_isDirectedPath_adj {D : Digraph V} {R : Set V}
    {P C : List R} (hmax : ∀ Q : List R, (D.induce R).IsDirectedPath Q → Q.length ≤ P.length)
    (hC : (D.induce R).IsDirectedCycle C) (hClen : C.length = P.length)
    {x w : R} (hxC : x ∈ C) (hadj : (D.induce R).Adj x w) : w ∈ C := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hxC
  let C' : List R := B ++ (A ++ [x])
  have hrot : A ++ x :: B ~r C' := by
    have h1 : A ++ x :: B = (A ++ [x]) ++ B := by simp [List.append_assoc]
    rw [h1]
    exact List.isRotated_append
  have hC' : (D.induce R).IsDirectedCycle C' := hC.of_isRotated hrot
  have hC'len : C'.length = P.length := by
    have := hrot.perm.length_eq
    omega
  have hx_last : C'.getLast hC'.ne_nil = x := by
    simp only [C', ← List.append_assoc, List.getLast_concat]
  have hwC' := mem_of_longest_isDirectedPath_adj hC'.isDirectedPath
    (fun Q hQ ↦ hC'len.symm ▸ hmax Q hQ) (hx_last ▸ hadj)
  exact hrot.mem_iff.mpr hwC'

lemma outNeighborSet_eq_insert_compl {D : Digraph V} {v u a : V}
    (ha : a ∈ D.outNeighborSet v) (hadj : D.Adj u a)
    (hin : outNeighborIn D (D.outNeighborSet v) u = {a}) :
    D.outNeighborSet u = insert a (outNeighborCompl D (D.outNeighborSet v) u) := by
  ext w
  by_cases hwR : w ∈ D.outNeighborSet v
  · have hnw : w ∉ outNeighborCompl D (D.outNeighborSet v) u := fun hw ↦ hw.2 hwR
    simp only [Digraph.mem_outNeighborSet_iff, Set.mem_insert_iff, hnw, or_false]
    exact ⟨fun h ↦ Set.mem_singleton_iff.mp (hin ▸ ⟨h, hwR⟩), fun h ↦ h ▸ hadj⟩
  · have hne : w ≠ a := fun h ↦ hwR (h ▸ ha)
    simp only [Digraph.mem_outNeighborSet_iff, Set.mem_insert_iff, hne, false_or,
      mem_outNeighborCompl_iff]
    exact ⟨fun h ↦ ⟨h, hwR⟩, fun h ↦ h.1⟩

lemma outNeighborSet_subset_insert_insert_compl {D : Digraph V} {v u a b : V}
    (hin : outNeighborIn D (D.outNeighborSet v) u ⊆ {a, b}) :
    D.outNeighborSet u ⊆ insert a (insert b (outNeighborCompl D (D.outNeighborSet v) u)) := by
  intro w hw
  by_cases hwR : w ∈ D.outNeighborSet v
  · exact (hin ⟨hw, hwR⟩).elim Or.inl (Or.inr ∘ Or.inl)
  · exact Or.inr (Or.inr ⟨hw, hwR⟩)

lemma outDegreeIn_le_two_of_subset_pair [Fintype V] {D : Digraph V} {U : Set V}
    {z a b : V} (hab : a ≠ b) (hsub : outNeighborIn D U z ⊆ {a, b}) : outDegreeIn D U z ≤ 2 := by
  rw [outDegreeIn_def]
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_pair hab).le

lemma outDegreeIn_le_three_of_subset_triple [Fintype V] {D : Digraph V} {U : Set V}
    {z a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hsub : outNeighborIn D U z ⊆ {a, b, c}) : outDegreeIn D U z ≤ 3 := by
  rw [outDegreeIn_def]
  refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
  rw [Set.ncard_insert_of_notMem (by simp [hab, hac]) (Set.toFinite _), Set.ncard_pair hbc]

lemma three_cycle_setup_of_longest_length_three [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) {v : V} (hv : D.outDegree v = D.minOutDegree)
    (hvv : D.secondOutDegree v ≤ D.minOutDegree - 1)
    (hnosink : ∀ r ∈ D.outNeighborSet v, 1 ≤ outDegreeIn D (D.outNeighborSet v) r)
    {P : List (D.outNeighborSet v)} (hP : (D.induce (D.outNeighborSet v)).IsDirectedPath P)
    (hmax : ∀ Q : List (D.outNeighborSet v),
      (D.induce (D.outNeighborSet v)).IsDirectedPath Q → Q.length ≤ P.length)
    (hlen3 : P.length = 3) :
    ∃ r₀ r₁ r₂ : V, r₀ ∈ D.outNeighborSet v ∧ r₁ ∈ D.outNeighborSet v ∧
      r₂ ∈ D.outNeighborSet v ∧ r₀ ≠ r₁ ∧ r₀ ≠ r₂ ∧ r₁ ≠ r₂ ∧
      D.Adj r₀ r₁ ∧ D.Adj r₁ r₂ ∧ D.Adj r₂ r₀ ∧ D.outDegree r₂ = D.minOutDegree ∧
      D.outNeighborSet r₂ = insert r₀ (D.secondOutNeighborSet v) ∧
      outNeighborCompl D (D.outNeighborSet v) r₀ = D.secondOutNeighborSet v ∧
      outNeighborCompl D (D.outNeighborSet v) r₁ = D.secondOutNeighborSet v ∧
      outNeighborCompl D (D.outNeighborSet v) r₂ = D.secondOutNeighborSet v ∧
      (D.secondOutNeighborSet v).ncard = D.minOutDegree - 1 := by
  let R := D.outNeighborSet v; let X := D.secondOutNeighborSet v
  rcases P with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, t⟩⟩⟩⟩
  all_goals try (simp at hlen3; done)
  have hndP := hP.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or,
    not_false_eq_true, and_true, or_false, Subtype.ext_iff] at hndP
  obtain ⟨⟨h01, h02⟩, h12⟩ := hndP
  have hx₀₁ : D.Adj x₀.1 x₁.1 := Digraph.induce_adj.mp (List.isChain_cons_cons.mp hP.isChain).1
  have hx₁₂ : D.Adj x₁.1 x₂.1 := Digraph.induce_adj.mp
    (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hP.isChain).2).1
  have hx₂_out_sub : outNeighborIn D R x₂.1 ⊆ {x₀.1} := fun w ⟨hx₂w, hwR⟩ ↦ by
    have hm := mem_of_longest_isDirectedPath_adj hP hmax
      (w := ⟨w, hwR⟩) (Digraph.induce_adj.mpr hx₂w)
    simp only [List.mem_cons, List.not_mem_nil, or_false, Subtype.ext_iff] at hm
    rcases hm with h0 | h1 | h2
    · exact h0
    · exact absurd (h1 ▸ hx₂w) (hD hx₁₂)
    · exact absurd (h2 ▸ hx₂w) (hD.isLoopless.not_adj_self _)
  obtain ⟨w, hw, hx₂₀⟩ := exists_adj_of_one_le_outDegreeIn hx₂_out_sub (hnosink x₂.1 x₂.2)
  rw [Set.mem_singleton_iff.mp hw] at hx₂₀
  have hx₂_in_eq : outNeighborIn D R x₂.1 = {x₀.1} :=
    Set.ext fun y ↦ ⟨fun hy ↦ hx₂_out_sub hy, fun hy ↦ hy ▸ ⟨hx₂₀, x₀.2⟩⟩
  have hC : (D.induce R).IsDirectedCycle [x₀, x₁, x₂] :=
    ⟨by simp, hP.nodup, hP.isChain, Digraph.induce_adj.mpr hx₂₀⟩
  have hmemC : ∀ a : R, a ∈ [x₀, x₁, x₂] → ∀ y ∈ outNeighborIn D R a.1,
      y = x₀.1 ∨ y = x₁.1 ∨ y = x₂.1 := fun a ha y ⟨hay, hyR⟩ ↦ by
    simpa only [List.mem_cons, List.not_mem_nil, or_false, Subtype.ext_iff] using
      mem_cycle_of_longest_isDirectedPath_adj hmax hC rfl ha
        (w := ⟨y, hyR⟩) (Digraph.induce_adj.mpr hay)
  have hdeg0 : outDegreeIn D (D.outNeighborSet v) x₀.1 = 1 := by
    refine le_antisymm (outDegreeIn_le_one_of_subset_singleton (a := x₁.1) fun y hy ↦ ?_)
      (hnosink x₀.1 x₀.2)
    rcases hmemC x₀ (by simp) y hy with h0 | h1 | h2
    · exact absurd (h0 ▸ hy.1) (hD.isLoopless.not_adj_self _)
    · exact h1
    · exact absurd (h2 ▸ hy.1) (hD hx₂₀)
  have hdeg1 : outDegreeIn D (D.outNeighborSet v) x₁.1 = 1 := by
    refine le_antisymm (outDegreeIn_le_one_of_subset_singleton (a := x₂.1) fun y hy ↦ ?_)
      (hnosink x₁.1 x₁.2)
    rcases hmemC x₁ (by simp) y hy with h0 | h1 | h2
    · exact absurd (h0 ▸ hy.1) (hD hx₀₁)
    · exact absurd (h1 ▸ hy.1) (hD.isLoopless.not_adj_self _)
    · exact h2
  have hdeg2 : outDegreeIn D (D.outNeighborSet v) x₂.1 = 1 := by
    rw [outDegreeIn_def, hx₂_in_eq, Set.ncard_singleton]
  have hδ_pos : 1 ≤ D.minOutDegree :=
    hv ▸ Nat.succ_le_of_lt (D.outDegree_pos_iff.mpr ⟨x₀.1, x₀.2⟩)
  have hX_le : (D.secondOutNeighborSet v).ncard ≤ D.minOutDegree - 1 := by
    rwa [← D.secondOutDegree_def]
  have hcompl_of_one : ∀ u ∈ R, outDegreeIn D (D.outNeighborSet v) u = 1 →
      outNeighborCompl D (D.outNeighborSet v) u = D.secondOutNeighborSet v ∧
      D.outDegree u = D.minOutDegree := fun u hu h1 ↦ by
    have hsub : outNeighborCompl D (D.outNeighborSet v) u ⊆ D.secondOutNeighborSet v :=
      outNeighborCompl_subset_secondOutNeighborSet hD hu
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    have hpart := outDegreeIn_add_outDegreeCompl D (D.outNeighborSet v) u
    rw [h1, outDegreeCompl_def] at hpart
    have hmin := D.minOutDegree_le u
    exact ⟨Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _), by omega⟩
  obtain ⟨hc0, _⟩ := hcompl_of_one x₀.1 x₀.2 hdeg0
  obtain ⟨hc1, _⟩ := hcompl_of_one x₁.1 x₁.2 hdeg1
  obtain ⟨hc2, hd2⟩ := hcompl_of_one x₂.1 x₂.2 hdeg2
  have hpart2 := outDegreeIn_add_outDegreeCompl D (D.outNeighborSet v) x₂.1
  rw [hdeg2, outDegreeCompl_def, hc2, hd2] at hpart2
  exact ⟨x₀.1, x₁.1, x₂.1, x₀.2, x₁.2, x₂.2, h01, h02, h12, hx₀₁, hx₁₂, hx₂₀, hd2,
    (outNeighborSet_eq_insert_compl x₀.2 hx₂₀ hx₂_in_eq).trans (by rw [hc2]),
    hc0, hc1, hc2, by omega⟩

lemma four_cycle_setup [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    (hδ : 1 ≤ D.minOutDegree) {v r₀ r₁ r₂ r₃ : V} (hvv : D.secondOutDegree v ≤ D.minOutDegree - 1)
    (hr₀ : r₀ ∈ D.outNeighborSet v) (hr₁ : r₁ ∈ D.outNeighborSet v)
    (hr₂ : r₂ ∈ D.outNeighborSet v) (hr₃ : r₃ ∈ D.outNeighborSet v)
    (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h03 : r₀ ≠ r₃) (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    (ha01 : D.Adj r₀ r₁) (ha12 : D.Adj r₁ r₂) (ha23 : D.Adj r₂ r₃) (ha30 : D.Adj r₃ r₀)
    (hmax4 : ∀ Q : List (D.outNeighborSet v),
      (D.induce (D.outNeighborSet v)).IsDirectedPath Q → Q.length ≤ 4) :
    ∃ a₀ a₁ a₂ a₃ : V, a₀ ∈ D.outNeighborSet v ∧ a₁ ∈ D.outNeighborSet v ∧
      a₂ ∈ D.outNeighborSet v ∧ a₃ ∈ D.outNeighborSet v ∧
      a₀ ≠ a₁ ∧ a₀ ≠ a₂ ∧ a₀ ≠ a₃ ∧ a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧
      D.Adj a₀ a₁ ∧ D.Adj a₁ a₂ ∧ D.Adj a₂ a₃ ∧ D.Adj a₃ a₀ ∧
      outNeighborIn D (D.outNeighborSet v) a₃ = {a₀} ∧
      outDegreeIn D (D.outNeighborSet v) a₃ = 1 ∧ D.outDegree a₃ = D.minOutDegree ∧
      outDegreeIn D (D.outNeighborSet v) a₁ ≤ 2 ∧ outDegreeIn D (D.outNeighborSet v) a₂ ≤ 2 := by
  let R := D.outNeighborSet v
  let C : List R := [⟨r₀, hr₀⟩, ⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩, ⟨r₃, hr₃⟩]
  have hC : (D.induce R).IsDirectedCycle C :=
    ⟨by simp [C], by simp [C, h01, h02, h03, h12, h13, h23],
      by simp [C, List.isChain_cons_cons, Digraph.induce_adj, ha01, ha12, ha23],
      Digraph.induce_adj.mpr (by simpa [C] using ha30)⟩
  have hmem_all : ∀ x ∈ C, ∀ w ∈ outNeighborIn D R x.1,
      w = r₀ ∨ w = r₁ ∨ w = r₂ ∨ w = r₃ := fun x hx w ⟨hxw, hwR⟩ ↦ by
    simpa [C, Subtype.ext_iff] using mem_cycle_of_longest_isDirectedPath_adj (P := C) hmax4 hC rfl
      hx (w := ⟨w, hwR⟩) (Digraph.induce_adj.mpr hxw)
  have hdeg0 : outDegreeIn D (D.outNeighborSet v) r₀ ≤ 2 :=
    outDegreeIn_le_two_of_subset_pair h12 fun w hw ↦ by
      rcases hmem_all ⟨r₀, hr₀⟩ (by simp [C]) w hw with h | h | h | h
      · exact absurd (h ▸ hw.1) (hD.isLoopless.not_adj_self _)
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (h ▸ hw.1) (hD ha30)
  have hdeg1_le : outDegreeIn D (D.outNeighborSet v) r₁ ≤ 2 :=
    outDegreeIn_le_two_of_subset_pair h23 fun w hw ↦ by
      rcases hmem_all ⟨r₁, hr₁⟩ (by simp [C]) w hw with h | h | h | h
      · exact absurd (h ▸ hw.1) (hD ha01)
      · exact absurd (h ▸ hw.1) (hD.isLoopless.not_adj_self _)
      · exact Or.inl h
      · exact Or.inr h
  have hdeg2_le : outDegreeIn D (D.outNeighborSet v) r₂ ≤ 2 :=
    outDegreeIn_le_two_of_subset_pair h03.symm fun w hw ↦ by
      rcases hmem_all ⟨r₂, hr₂⟩ (by simp [C]) w hw with h | h | h | h
      · exact Or.inr h
      · exact absurd (h ▸ hw.1) (hD ha12)
      · exact absurd (h ▸ hw.1) (hD.isLoopless.not_adj_self _)
      · exact Or.inl h
  have hdeg3_le : outDegreeIn D (D.outNeighborSet v) r₃ ≤ 2 :=
    outDegreeIn_le_two_of_subset_pair h01 fun w hw ↦ by
      rcases hmem_all ⟨r₃, hr₃⟩ (by simp [C]) w hw with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (h ▸ hw.1) (hD ha23)
      · exact absurd (h ▸ hw.1) (hD.isLoopless.not_adj_self _)
  by_cases h31 : D.Adj r₃ r₁
  · have hsub1 : outNeighborIn D R r₁ = {r₂} := by
      ext w; refine ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ ⟨ha12, hr₂⟩⟩
      rcases hmem_all ⟨r₁, hr₁⟩ (by simp [C]) w hw with h | h | h | h
      · exact absurd (h ▸ hw.1) (hD ha01)
      · exact absurd (h ▸ hw.1) (hD.isLoopless.not_adj_self _)
      · exact h
      · exact absurd (h ▸ hw.1) (hD h31)
    have hdeg1 : outDegreeIn D (D.outNeighborSet v) r₁ = 1 := by
      rw [outDegreeIn_def, hsub1, Set.ncard_singleton]
    have hle1 := outDegree_le_minOutDegree_sub_one_add_outDegreeIn hD hvv hr₁
    have hmin1 := D.minOutDegree_le r₁
    exact ⟨r₂, r₃, r₀, r₁, hr₂, hr₃, hr₀, hr₁, h23, h02.symm, h12.symm, h03.symm, h13.symm, h01,
      ha23, ha30, ha01, ha12, hsub1, hdeg1, by omega, hdeg3_le, hdeg0⟩
  · have hsub3 : outNeighborIn D R r₃ = {r₀} := by
      ext w; refine ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ ⟨ha30, hr₀⟩⟩
      rcases hmem_all ⟨r₃, hr₃⟩ (by simp [C]) w hw with h | h | h | h
      · exact h
      · exact absurd (h ▸ hw.1) h31
      · exact absurd (h ▸ hw.1) (hD ha23)
      · exact absurd (h ▸ hw.1) (hD.isLoopless.not_adj_self _)
    have hdeg3 : outDegreeIn D (D.outNeighborSet v) r₃ = 1 := by
      rw [outDegreeIn_def, hsub3, Set.ncard_singleton]
    have hle3 := outDegree_le_minOutDegree_sub_one_add_outDegreeIn hD hvv hr₃
    have hmin3 := D.minOutDegree_le r₃
    exact ⟨r₀, r₁, r₂, r₃, hr₀, hr₁, hr₂, hr₃, h01, h02, h03, h12, h13, h23,
      ha01, ha12, ha23, ha30, hsub3, hdeg3, by omega, hdeg1_le, hdeg2_le⟩

lemma four_path_noncycle_setup [Fintype V] {D : Digraph V} (hD : D.IsOriented) {v : V}
    (hδ_pos : 1 ≤ D.minOutDegree) (hvv : D.secondOutDegree v ≤ D.minOutDegree - 1)
    (hnosink : ∀ r ∈ D.outNeighborSet v, 1 ≤ outDegreeIn D (D.outNeighborSet v) r)
    {x₀ x₁ x₂ x₃ : D.outNeighborSet v}
    (ha12 : D.Adj x₁.1 x₂.1) (ha23 : D.Adj x₂.1 x₃.1) (hna30 : ¬ D.Adj x₃.1 x₀.1)
    (hmem3 : ∀ y : D.outNeighborSet v, (D.induce (D.outNeighborSet v)).Adj x₃ y →
      y.1 = x₀.1 ∨ y.1 = x₁.1 ∨ y.1 = x₂.1 ∨ y.1 = x₃.1) :
    D.Adj x₃.1 x₁.1 ∧ outDegreeIn D (D.outNeighborSet v) x₃.1 = 1 ∧
      D.outDegree x₃.1 = D.minOutDegree ∧
      D.outNeighborSet x₃.1 = insert x₁.1 (outNeighborCompl D (D.outNeighborSet v) x₃.1) ∧
      x₂.1 ∈ D.secondOutNeighborSet x₃.1 := by
  let R := D.outNeighborSet v
  have hx₃_sub : outNeighborIn D R x₃.1 ⊆ {x₁.1} := by
    intro w ⟨hx₃w, hwR⟩
    rcases hmem3 ⟨w, hwR⟩ (Digraph.induce_adj.mpr hx₃w) with h0 | h1 | h2 | h3'
    · exact absurd (h0 ▸ hx₃w) hna30
    · exact Set.mem_singleton_iff.mpr h1
    · exact absurd (h2 ▸ hx₃w) (hD ha23)
    · exact absurd (h3' ▸ hx₃w) (hD.isLoopless.not_adj_self _)
  obtain ⟨w, hw, hadj⟩ := exists_adj_of_one_le_outDegreeIn hx₃_sub (hnosink x₃.1 x₃.2)
  have hx₃₁ : D.Adj x₃.1 x₁.1 := (Set.mem_singleton_iff.mp hw) ▸ hadj
  have hx₃_in : outNeighborIn D R x₃.1 = {x₁.1} :=
    Set.ext fun w ↦ ⟨fun hw ↦ hx₃_sub hw, fun hw ↦ hw ▸ ⟨hx₃₁, x₁.2⟩⟩
  have hx₃_deg1 : outDegreeIn D (D.outNeighborSet v) x₃.1 = 1 := by
    rw [outDegreeIn_def, hx₃_in, Set.ncard_singleton]
  have hle := outDegree_le_minOutDegree_sub_one_add_outDegreeIn hD hvv x₃.2
  have hmin := D.minOutDegree_le x₃.1
  exact ⟨hx₃₁, hx₃_deg1, by omega, outNeighborSet_eq_insert_compl x₁.2 hx₃₁ hx₃_in,
    (mem_secondOutNeighborSet_iff_of_isOriented hD).mpr ⟨⟨x₁.1, hx₃₁, ha12⟩, hD ha23⟩⟩

private lemma mem_out_ne_mem_second {D : Digraph V} (hD : D.IsOriented) {v r z : V}
    (hr : r ∈ D.outNeighborSet v) (hz : z ∈ D.secondOutNeighborSet v) : r ≠ z :=
  fun h ↦ Set.disjoint_left.mp (secondOutNeighborSet_disjoint_of_isOriented hD v)
    hz (h ▸ hr)

lemma nodup_RX {D : Digraph V} (hD : D.IsOriented) {v : V}
    {A Z : List V} (hAR : A.Forall (· ∈ D.outNeighborSet v))
    (hZX : Z.Forall (· ∈ D.secondOutNeighborSet v))
    (hA : A.Nodup) (hZ : Z.Nodup) : (A ++ Z).Nodup :=
  List.nodup_append.mpr ⟨hA, hZ, fun r hr z hz ↦
    mem_out_ne_mem_second hD (List.forall_iff_forall_mem.mp hAR r hr)
      (List.forall_iff_forall_mem.mp hZX z hz)⟩

lemma nodup_v_split {D : Digraph V} (hD : D.IsOriented) {v : V}
    {A Z B : List V} (hAR : A.Forall (· ∈ D.outNeighborSet v))
    (hBR : B.Forall (· ∈ D.outNeighborSet v))
    (hZX : Z.Forall (· ∈ D.secondOutNeighborSet v))
    (hAB : (A ++ B).Nodup) (hZ : Z.Nodup) : (v :: (A ++ Z ++ B)).Nodup := by
  have hAR' := List.forall_iff_forall_mem.mp hAR
  have hBR' := List.forall_iff_forall_mem.mp hBR
  have hZX' := List.forall_iff_forall_mem.mp hZX
  have hAB' := List.nodup_append.mp hAB
  refine List.nodup_cons.mpr ⟨fun hvmem ↦ ?_, List.nodup_append.mpr
    ⟨nodup_RX hD hAR hZX hAB'.1 hZ, hAB'.2.1, fun x hx b hb ↦
      (List.mem_append.mp hx).elim (fun hxA ↦ hAB'.2.2 x hxA b hb)
        fun hxZ ↦ (mem_out_ne_mem_second hD (hBR' b hb) (hZX' x hxZ)).symm⟩⟩
  rcases List.mem_append.mp hvmem with hvAZ | hvB
  · rcases List.mem_append.mp hvAZ with hvA | hvZ
    · exact hD.isLoopless.not_adj_self v (hAR' v hvA)
    · exact not_mem_secondOutNeighborSet_self_of_isOriented hD v (hZX' v hvZ)
  · exact hD.isLoopless.not_adj_self v (hBR' v hvB)

lemma nodup_z3 {D : Digraph V} (hD : D.IsOriented) {z₁ z₂ z₃ : V}
    (h12 : D.Adj z₁ z₂) (h23 : D.Adj z₂ z₃) : [z₁, z₂, z₃].Nodup := by
  have ⟨a, b, c⟩ := ne_of_adj₂ hD h12 h23; simp [a, b, c]

lemma nodup_z4 {D : Digraph V} (hD : D.IsOriented) {z₁ z₂ z₃ z₄ : V}
    (h12 : D.Adj z₁ z₂) (h23 : D.Adj z₂ z₃) (h34 : D.Adj z₃ z₄) (h41 : z₄ ≠ z₁) :
    [z₁, z₂, z₃, z₄].Nodup := by
  have ⟨a, b, c⟩ := ne_of_adj₂ hD h12 h23; have ⟨_, d, e⟩ := ne_of_adj₂ hD h23 h34
  simp [a, b, c, d, e, h41.symm]

lemma not_adj_v_split7 {D : Digraph V} (hD : D.IsOriented) (hant : IsKAntiTransitive D 6)
    {v g : V} {A Z B : List V} (hAR : A.Forall (· ∈ D.outNeighborSet v))
    (hBR : B.Forall (· ∈ D.outNeighborSet v)) (hZX : Z.Forall (· ∈ D.secondOutNeighborSet v))
    (hAB : (A ++ B).Nodup) (hZ : Z.Nodup) (hch : (v :: (A ++ Z ++ B)).IsChain D.Adj)
    (hvg : D.Adj v g) (hlast : (v :: (A ++ Z ++ B)).getLast? = some g := by rfl)
    (hlen : (v :: (A ++ Z ++ B)).length = 6 + 1 := by rfl) : False :=
  hant.not_adj_of_path ⟨⟨by simp, nodup_v_split hD hAR hBR hZX hAB hZ, hch⟩, rfl, hlast⟩ hlen hvg

lemma not_adj_RX7 {D : Digraph V} (hD : D.IsOriented) (hant : IsKAntiTransitive D 6)
    {v a g : V} {A Z : List V} (hAR : A.Forall (· ∈ D.outNeighborSet v))
    (hZX : Z.Forall (· ∈ D.secondOutNeighborSet v)) (hA : A.Nodup) (hZ : Z.Nodup)
    (hch : (A ++ Z).IsChain D.Adj) (hag : D.Adj a g)
    (hhead : (A ++ Z).head? = some a := by rfl) (hlast : (A ++ Z).getLast? = some g := by rfl)
    (hlen : (A ++ Z).length = 6 + 1 := by rfl) : False :=
  hant.not_adj_of_path ⟨⟨List.ne_nil_of_length_pos (by omega),
    nodup_RX hD hAR hZX hA hZ, hch⟩, hhead, hlast⟩ hlen hag

lemma seymour_three_step_one [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    {v u a w z₁ : V} (hu_deg : D.outDegree u = D.minOutDegree) (hw : w ∈ D.secondOutNeighborSet u)
    (hu_set : D.outNeighborSet u = insert a (outNeighborCompl D (D.outNeighborSet v) u))
    (hz₁C : z₁ ∈ outNeighborCompl D (D.outNeighborSet v) u) (hnz₁w : ¬ D.Adj z₁ w)
    (hz₂ : ∀ z₂ ∈ outNeighborCompl D (D.outNeighborSet v) u, D.Adj z₁ z₂ →
      ¬ D.Adj z₂ a ∨ ¬ D.Adj z₂ w)
    (hz₃ : ∀ z₂ z₃, z₂ ∈ outNeighborCompl D (D.outNeighborSet v) u →
      z₃ ∈ outNeighborCompl D (D.outNeighborSet v) u → D.Adj z₁ z₂ → D.Adj z₂ z₃ →
      ¬ D.Adj z₃ a ∧ ¬ D.Adj z₃ w ∧
      ∀ y ∈ outNeighborCompl D (D.outNeighborSet v) u, y ≠ z₁ → ¬ D.Adj z₃ y) :
    D.IsSeymourVertex u := by
  let R := D.outNeighborSet v
  have hsub : ∀ z, outNeighborIn D (D.outNeighborSet u) z ⊆ insert a (outNeighborCompl D R u) :=
    fun z _ ⟨_, hy⟩ ↦ hu_set ▸ hy
  by_cases hz₁_le : outDegreeIn D (D.outNeighborSet u) z₁ ≤ 1
  · exact seymour_of_one hD (by omega) hz₁C.1 hw hnz₁w
  · obtain ⟨z₂, hz₂C, hz₁₂⟩ := exists_adj_of_two_le_outDegreeIn (hsub z₁) (by omega)
    have hstep3 : ∀ z₃ ∈ outNeighborCompl D R u, D.Adj z₂ z₃ → D.IsSeymourVertex u :=
      fun z₃ hz₃C hz₂₃ ↦ by
        obtain ⟨hnz₃a, hnz₃w, hnz₃y⟩ := hz₃ z₂ z₃ hz₂C hz₃C hz₁₂ hz₂₃
        have hz₃_le1 : outDegreeIn D (D.outNeighborSet u) z₃ ≤ 1 :=
          outDegreeIn_le_one_of_subset_singleton (a := z₁) fun y ⟨hy, hyu⟩ ↦ by
            rcases hu_set ▸ hyu with rfl | hyC
            · exact absurd hy hnz₃a
            · by_contra hyz₁; exact hnz₃y y hyC (Set.mem_singleton_iff.not.mp hyz₁) hy
        exact seymour_of_one hD (by omega) hz₃C.1 hw hnz₃w
    rcases hz₂ z₂ hz₂C hz₁₂ with hnz₂a | hnz₂w
    · by_cases hz₂0 : outDegreeIn D (D.outNeighborSet u) z₂ = 0
      · exact seymour_of_zero hD hu_deg hz₂C.1 hz₂0
      · have hsub₂ : outNeighborIn D (D.outNeighborSet u) z₂ ⊆ outNeighborCompl D R u :=
          fun y ⟨hy, hyu⟩ ↦ (hu_set ▸ hyu).elim (fun h ↦ absurd (h ▸ hy) hnz₂a) id
        obtain ⟨z₃, hz₃C, hz₂₃⟩ := exists_adj_of_one_le_outDegreeIn hsub₂ (by omega)
        exact hstep3 z₃ hz₃C hz₂₃
    · by_cases hz₂_le : outDegreeIn D (D.outNeighborSet u) z₂ ≤ 1
      · exact seymour_of_one hD (by omega) hz₂C.1 hw hnz₂w
      · obtain ⟨z₃, hz₃C, hz₂₃⟩ := exists_adj_of_two_le_outDegreeIn (hsub z₂) (by omega)
        exact hstep3 z₃ hz₃C hz₂₃

lemma seymour_three_step_two [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    {v u a b w₁ w₂ z₁ : V} (hu_deg : D.outDegree u ≤ D.minOutDegree + 1) (hw_ne : w₁ ≠ w₂)
    (hw₁ : w₁ ∈ D.secondOutNeighborSet u) (hw₂ : w₂ ∈ D.secondOutNeighborSet u)
    (hu_set : D.outNeighborSet u ⊆ insert a (insert b (outNeighborCompl D (D.outNeighborSet v) u)))
    (hz₁C : z₁ ∈ outNeighborCompl D (D.outNeighborSet v) u)
    (hnz₁w₁ : ¬ D.Adj z₁ w₁) (hnz₁w₂ : ¬ D.Adj z₁ w₂)
    (hz₁_sub : outNeighborIn D (D.outNeighborSet u) z₁ ⊆
      insert b (outNeighborCompl D (D.outNeighborSet v) u))
    (hz₂ : ∀ z₂ ∈ outNeighborCompl D (D.outNeighborSet v) u, D.Adj z₁ z₂ →
      ¬ D.Adj z₂ a ∧ ¬ D.Adj z₂ b ∧ (¬ D.Adj z₂ w₁ ∨ ¬ D.Adj z₂ w₂))
    (hz₃ : ∀ z₂ z₃, z₂ ∈ outNeighborCompl D (D.outNeighborSet v) u →
      z₃ ∈ outNeighborCompl D (D.outNeighborSet v) u → D.Adj z₁ z₂ → D.Adj z₂ z₃ →
      ¬ D.Adj z₃ a ∧ ¬ D.Adj z₃ b ∧ ¬ D.Adj z₃ w₁ ∧ ¬ D.Adj z₃ w₂ ∧
      ∀ y ∈ outNeighborCompl D (D.outNeighborSet v) u, y ≠ z₁ → ¬ D.Adj z₃ y) :
    D.IsSeymourVertex u := by
  let R := D.outNeighborSet v
  by_cases hz₁_le : outDegreeIn D (D.outNeighborSet u) z₁ ≤ 1
  · exact seymour_of_two hD (by omega) hz₁C.1 hw_ne hw₁ hw₂ hnz₁w₁ hnz₁w₂
  · obtain ⟨z₂, hz₂C, hz₁₂⟩ := exists_adj_of_two_le_outDegreeIn hz₁_sub (by omega)
    obtain ⟨hnz₂a, hnz₂b, hnz₂w⟩ := hz₂ z₂ hz₂C hz₁₂
    by_cases hz₂_zero : outDegreeIn D (D.outNeighborSet u) z₂ = 0
    · rcases hnz₂w with h1 | h2
      · exact seymour_of_one hD (by omega) hz₂C.1 hw₁ h1
      · exact seymour_of_one hD (by omega) hz₂C.1 hw₂ h2
    · have hsub₂ : outNeighborIn D (D.outNeighborSet u) z₂ ⊆ outNeighborCompl D R u := by
        intro y ⟨hy, hyu⟩
        rcases hu_set hyu with rfl | rfl | hyC
        · exact absurd hy hnz₂a
        · exact absurd hy hnz₂b
        · exact hyC
      obtain ⟨z₃, hz₃C, hz₂₃⟩ := exists_adj_of_one_le_outDegreeIn hsub₂ (by omega)
      obtain ⟨hnz₃a, hnz₃b, hnz₃w₁, hnz₃w₂, hnz₃y⟩ := hz₃ z₂ z₃ hz₂C hz₃C hz₁₂ hz₂₃
      have hz₃_le1 : outDegreeIn D (D.outNeighborSet u) z₃ ≤ 1 :=
        outDegreeIn_le_one_of_subset_singleton (a := z₁) fun y ⟨hy, hyu⟩ ↦ by
          rcases hu_set hyu with rfl | rfl | hyC
          · exact absurd hy hnz₃a
          · exact absurd hy hnz₃b
          · by_contra hyz₁; exact hnz₃y y hyC (Set.mem_singleton_iff.not.mp hyz₁) hy
      exact seymour_of_two hD (by omega) hz₃C.1 hw_ne hw₁ hw₂ hnz₃w₁ hnz₃w₂

lemma outNeighborIn_ext_eq_x₁ [Fintype V] {D : Digraph V} (hD : D.IsOriented) {v : V}
    (hnosink : ∀ r ∈ D.outNeighborSet v, 1 ≤ outDegreeIn D (D.outNeighborSet v) r)
    {x₀ x₁ x₂ x₃ : D.outNeighborSet v}
    (h01 : x₀.1 ≠ x₁.1) (h02 : x₀.1 ≠ x₂.1) (h03 : x₀.1 ≠ x₃.1)
    (h12 : x₁.1 ≠ x₂.1) (h13 : x₁.1 ≠ x₃.1) (h23 : x₂.1 ≠ x₃.1)
    (ha01 : D.Adj x₀.1 x₁.1) (ha12 : D.Adj x₁.1 x₂.1) (ha23 : D.Adj x₂.1 x₃.1)
    (hmax : ∀ Q : List (D.outNeighborSet v),
      (D.induce (D.outNeighborSet v)).IsDirectedPath Q → Q.length ≤ 4)
    {r₄ : V} (hr₄ : r₄ ∈ D.outNeighborSet v)
    (h40 : r₄ ≠ x₀.1) (h41 : r₄ ≠ x₁.1) (h42 : r₄ ≠ x₂.1) (h43 : r₄ ≠ x₃.1)
    (ha24 : D.Adj x₂.1 r₄) :
    outNeighborIn D (D.outNeighborSet v) r₄ = {x₁.1} ∧
      outDegreeIn D (D.outNeighborSet v) r₄ = 1 := by
  let R := D.outNeighborSet v
  have hr₄_mem : ∀ y : R, (D.induce R).Adj ⟨r₄, hr₄⟩ y →
      y.1 = x₀.1 ∨ y.1 = x₁.1 ∨ y.1 = x₂.1 ∨ y.1 = x₃.1 ∨ y.1 = r₄ := by
    intro y hy; by_contra hy_not; push Not at hy_not
    have hQle := hmax [x₀, x₁, x₂, ⟨r₄, hr₄⟩, y] ⟨by simp, by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        not_or, not_false_eq_true, and_true, or_false, Subtype.ext_iff]
      exact ⟨⟨h01, h02, h40.symm, Ne.symm hy_not.1⟩, ⟨h12, h41.symm, Ne.symm hy_not.2.1⟩,
        ⟨h42.symm, Ne.symm hy_not.2.2.1⟩, Ne.symm hy_not.2.2.2.2⟩,
      List.isChain_cons_cons.mpr ⟨Digraph.induce_adj.mpr ha01,
        List.isChain_cons_cons.mpr ⟨Digraph.induce_adj.mpr ha12,
          List.isChain_cons_cons.mpr ⟨Digraph.induce_adj.mpr ha24,
            List.isChain_cons_cons.mpr ⟨hy, List.isChain_singleton _⟩⟩⟩⟩⟩
    simp at hQle
  have hr₄_sub : outNeighborIn D R r₄ ⊆ {x₁.1} := by
    intro w ⟨h4w, hwR⟩
    rcases hr₄_mem ⟨w, hwR⟩ (Digraph.induce_adj.mpr h4w) with rfl | rfl | rfl | rfl | rfl
    · have hQle := hmax [⟨r₄, hr₄⟩, x₀, x₁, x₂, x₃] ⟨by simp, by
        simp [Subtype.ext_iff, h40, h41, h42, h43, h01, h02, h03, h12, h13, h23],
        List.isChain_cons_cons.mpr ⟨Digraph.induce_adj.mpr h4w,
          List.isChain_cons_cons.mpr ⟨Digraph.induce_adj.mpr ha01,
            List.isChain_cons_cons.mpr ⟨Digraph.induce_adj.mpr ha12,
              List.isChain_cons_cons.mpr ⟨Digraph.induce_adj.mpr ha23,
                List.isChain_singleton _⟩⟩⟩⟩⟩
      simp at hQle
    · exact rfl
    · exact absurd h4w (hD ha24)
    · have hQle := hmax [x₀, x₁, x₂, ⟨r₄, hr₄⟩, x₃] ⟨by simp, by
        simp [Subtype.ext_iff, h01, h02, h40.symm, h03, h12, h41.symm, h13, h42.symm, h23, h43],
        List.isChain_cons_cons.mpr ⟨Digraph.induce_adj.mpr ha01,
          List.isChain_cons_cons.mpr ⟨Digraph.induce_adj.mpr ha12,
            List.isChain_cons_cons.mpr ⟨Digraph.induce_adj.mpr ha24,
              List.isChain_cons_cons.mpr ⟨Digraph.induce_adj.mpr h4w,
                List.isChain_singleton _⟩⟩⟩⟩⟩
      simp at hQle
    · exact absurd h4w (hD.isLoopless.not_adj_self _)
  have hr₄_deg1 : outDegreeIn D (D.outNeighborSet v) r₄ = 1 := by
    have hle1 := outDegreeIn_le_one_of_subset_singleton hr₄_sub
    have hpos1 := hnosink r₄ hr₄
    dsimp only [R] at hle1; omega
  obtain ⟨w, hw, hadj⟩ := exists_adj_of_one_le_outDegreeIn hr₄_sub (hnosink r₄ hr₄)
  rw [Set.mem_singleton_iff.mp hw] at hadj
  exact ⟨Set.ext fun w' ↦ ⟨fun hw' ↦ hr₄_sub hw', fun hw' ↦ hw' ▸ ⟨hadj, x₁.2⟩⟩, hr₄_deg1⟩

lemma exists_longest_in_outNeighborSet_of_no_seymour [Fintype V] [Nonempty V]
    {D : Digraph V} (hD : D.IsOriented) (hδ : 7 ≤ D.minOutDegree)
    (hno : ¬ HasSeymourVertex D) :
    ∃ (v : V) (P : List (D.outNeighborSet v)),
      D.outDegree v = D.minOutDegree ∧ D.secondOutDegree v ≤ D.minOutDegree - 1 ∧
      (∀ r ∈ D.outNeighborSet v, 1 ≤ outDegreeIn D (D.outNeighborSet v) r) ∧
      (D.outNeighborSet v).ncard = D.minOutDegree ∧
      (D.induce (D.outNeighborSet v)).IsDirectedPath P ∧
      (∀ Q : List (D.outNeighborSet v),
        (D.induce (D.outNeighborSet v)).IsDirectedPath Q → Q.length ≤ P.length) ∧
      3 ≤ P.length := by
  classical
  obtain ⟨v, hv⟩ := Nat.sInf_mem (Set.range_nonempty D.outDegree)
  rw [← Digraph.minOutDegree_def] at hv
  let R := D.outNeighborSet v
  have hR_ncard : R.ncard = D.minOutDegree := by rw [← D.outDegree_def, hv]
  have hvv : D.secondOutDegree v ≤ D.minOutDegree - 1 := by
    have hv_not : ¬ D.IsSeymourVertex v := fun h ↦ hno ⟨v, h⟩
    rw [Digraph.isSeymourVertex_iff, hv] at hv_not
    omega
  have hnosink : ∀ r ∈ R, 1 ≤ outDegreeIn D R r := by
    intro r hr
    by_contra h0
    have hz : outDegreeIn D R r = 0 := by omega
    rw [← outDegree_induce_eq_outDegreeIn (D := D) (R := R) ⟨r, hr⟩] at hz
    exact hno ⟨v, seymourVertex_of_outDegree_induce_eq_zero hD hv hz⟩
  have hR_ne : Nonempty R := ((Set.ncard_pos (Set.toFinite R)).mp (by omega)).to_subtype
  obtain ⟨P, hP, hmax⟩ := exists_longest_isDirectedPath (D.induce R)
  obtain ⟨C, hC⟩ := exists_isDirectedCycle_of_forall_adj (D := D.induce R) fun x ↦ by
    have hpos : 0 < (D.induce R).outDegree x := by
      rw [outDegree_induce_eq_outDegreeIn]
      exact hnosink x.1 x.2
    obtain ⟨y, hy⟩ := (D.induce R).outDegree_pos_iff.mp hpos
    exact ⟨y, hy⟩
  have h2free : IsMFree (D.induce R) 2 := isMFree_two_of_isOriented (hD.induce R)
  have hClen : 3 ≤ C.length := h2free.lt_length_of_cycle hC
  have hP3 : 3 ≤ P.length := hClen.trans (hmax C hC.isDirectedPath)
  exact ⟨v, P, hv, hvv, hnosink, hR_ncard, hP, hmax, hP3⟩

end SmallAntiTransitive

end Papers.arxiv_2405_17797
