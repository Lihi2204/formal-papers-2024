module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung Nguyen, Alex Scott, Paul Seymour, "A
   counterexample to the coarse Menger conjecture", arXiv:2401.06685,
   https://arxiv.org/abs/2401.06685. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06685.RawSubtree

/-!
# Disjoint Paths and Non-`Z` Short Walks in `rawCounterGraph k` (`arxiv-2401.06685`)

This module formalizes the recursive disjoint-paths dichotomy (`\label{counterbetter}`) on the
unsubdivided counterexample graphs `SimpleGraph.rawCounterGraph k` (`2 ≤ k`) from Section 2 of
Nguyen, Scott, and Seymour (`arxiv-2401.06685`):

1. **Non-`Z` short-walk predicate `HasNonZShortWalk`**:
   defines `SimpleGraph.HasNonZShortWalk k P Q`, asserting that some vertex of `P` and some vertex
   of `Q` are joined by a walk of length at most `2` none of whose edges meet `rawCounterZ k`,
   together with symmetry, reversal, support-subset monotonicity, endpoint-copy invariance,
   `rawGraphFlip` invariance, `rawSubtreeEmbed` pullback, and the bridge theorem
   `SimpleGraph.HasNonZShortWalk.exists_nonZ_adj_or_two_step` matching
   `SimpleGraph.zSubdiv_edist_le_two_of_nonZ`.
2. **Mutual induction `(PropA k ∧ PropB k)` for `2 ≤ k`**:
   proves the `s₁`–`t₂` disjoint-paths dichotomy together with the `s₁`–`r` rooted-branch property
   via the depth-`1` subtree embeddings `rawSubtreeEmbed k 1 _ 0` and `1` and horizontal reflection
   `rawGraphFlip k`.
3. **Main theorem and non-vacuity witnesses**:
   exports `SimpleGraph.rawCounterGraph_disjoint_paths_or_nonZ_shortWalk` and concrete
   `[Nontrivial]` positive and negative witnesses at `k = 2` (`rawTreeSpine 2` vs
   `rawS2 2`–`rawT1 2`) and `k = 3` (length-`2` non-`Z` walk `a₁ — r — a₂`).

## Main declarations

* `SimpleGraph.HasNonZShortWalk`, `SimpleGraph.hasNonZShortWalk_def`,
  `SimpleGraph.hasNonZShortWalk_iff`, `SimpleGraph.HasNonZShortWalk.symm`,
  `SimpleGraph.HasNonZShortWalk.reverse_left`, `SimpleGraph.HasNonZShortWalk.reverse_right`,
  `SimpleGraph.HasNonZShortWalk.of_support_subset_left`,
  `SimpleGraph.HasNonZShortWalk.of_support_subset_right`,
  `SimpleGraph.HasNonZShortWalk.copy_left`, `SimpleGraph.HasNonZShortWalk.copy_right`,
  `SimpleGraph.HasNonZShortWalk.copy`, `SimpleGraph.hasNonZShortWalk_copy_left`,
  `SimpleGraph.hasNonZShortWalk_copy_right`, `SimpleGraph.HasNonZShortWalk.map_flip`,
  `SimpleGraph.HasNonZShortWalk.of_map_flip`, `SimpleGraph.hasNonZShortWalk_map_flip_iff`,
  `SimpleGraph.HasNonZShortWalk.map_rawSubtreeEmbed`,
  `SimpleGraph.HasNonZShortWalk.of_map_rawSubtreeEmbed`,
  `SimpleGraph.hasNonZShortWalk_map_rawSubtreeEmbed_iff`,
  `SimpleGraph.HasNonZShortWalk.exists_nonZ_adj_or_two_step`.
* `SimpleGraph.rawCounterGraph_disjoint_paths_or_nonZ_shortWalk`.
* `SimpleGraph.rawCounterGraph_disjoint_paths_witness_two`,
  `SimpleGraph.rawCounterGraph_hasNonZShortWalk_witness_three`.

## Source correspondence

Corresponds to Theorem `\label{counterbetter}` in Section 2 of
`main.tex` (lines 485–507).
-/

@[expose] public section

namespace Papers.arxiv_2401_06685

open SimpleGraph

/-! ### 1. Non-`Z` Short Walks (`HasNonZShortWalk`) and Bridge API -/

section NonZShortWalk

/-- Two walks `P` and `Q` in `rawCounterGraph k` admit a short non-`Z` connection if some
`p ∈ P.support` and `q ∈ Q.support` are joined by a walk of length at most `2` whose edges avoid
`rawCounterZ k`. -/
def HasNonZShortWalk (k : ℕ) {a b c d : RawCounterVertex k}
    (P : (rawCounterGraph k).Walk a b) (Q : (rawCounterGraph k).Walk c d) : Prop :=
  ∃ p ∈ P.support, ∃ q ∈ Q.support,
    ∃ w : (rawCounterGraph k).Walk p q,
      w.length ≤ 2 ∧ ∀ e ∈ w.edges, ∀ z ∈ e, z ∉ rawCounterZ k

/-- Definitional expansion of `SimpleGraph.HasNonZShortWalk`. -/
lemma hasNonZShortWalk_def (k : ℕ) {a b c d : RawCounterVertex k}
    (P : (rawCounterGraph k).Walk a b) (Q : (rawCounterGraph k).Walk c d) :
    HasNonZShortWalk k P Q =
      ∃ p ∈ P.support, ∃ q ∈ Q.support,
        ∃ w : (rawCounterGraph k).Walk p q,
          w.length ≤ 2 ∧ ∀ e ∈ w.edges, ∀ z ∈ e, z ∉ rawCounterZ k :=
  rfl

/-- Characterization of `SimpleGraph.HasNonZShortWalk`. -/
@[simp, grind =]
lemma hasNonZShortWalk_iff (k : ℕ) {a b c d : RawCounterVertex k}
    (P : (rawCounterGraph k).Walk a b) (Q : (rawCounterGraph k).Walk c d) :
    HasNonZShortWalk k P Q ↔
      ∃ p ∈ P.support, ∃ q ∈ Q.support,
        ∃ w : (rawCounterGraph k).Walk p q,
          w.length ≤ 2 ∧ ∀ e ∈ w.edges, ∀ z ∈ e, z ∉ rawCounterZ k :=
  Iff.rfl

/-- Symmetry of `HasNonZShortWalk` between the two walks. -/
lemma HasNonZShortWalk.symm {k : ℕ} {a b c d : RawCounterVertex k}
    {P : (rawCounterGraph k).Walk a b} {Q : (rawCounterGraph k).Walk c d}
    (h : HasNonZShortWalk k P Q) : HasNonZShortWalk k Q P := by
  rw [hasNonZShortWalk_iff] at h ⊢
  obtain ⟨p, hp, q, hq, w, hwlen, hwe⟩ := h
  refine ⟨q, hq, p, hp, w.reverse, by simpa using hwlen, fun e he z hz ↦ ?_⟩
  rw [Walk.edges_reverse, List.mem_reverse] at he
  exact hwe e he z hz

/-- Support monotonicity in the left walk for `HasNonZShortWalk`. -/
lemma HasNonZShortWalk.of_support_subset_left {k : ℕ} {a b a' b' c d : RawCounterVertex k}
    {P : (rawCounterGraph k).Walk a b} {P' : (rawCounterGraph k).Walk a' b'}
    {Q : (rawCounterGraph k).Walk c d}
    (h : HasNonZShortWalk k P Q) (hsub : P.support ⊆ P'.support) :
    HasNonZShortWalk k P' Q := by
  rw [hasNonZShortWalk_iff] at h ⊢
  obtain ⟨p, hp, q, hq, w, hw⟩ := h
  exact ⟨p, hsub hp, q, hq, w, hw⟩

/-- Support monotonicity in the right walk for `HasNonZShortWalk`. -/
lemma HasNonZShortWalk.of_support_subset_right {k : ℕ} {a b c d c' d' : RawCounterVertex k}
    {P : (rawCounterGraph k).Walk a b} {Q : (rawCounterGraph k).Walk c d}
    {Q' : (rawCounterGraph k).Walk c' d'}
    (h : HasNonZShortWalk k P Q) (hsub : Q.support ⊆ Q'.support) :
    HasNonZShortWalk k P Q' :=
  (h.symm.of_support_subset_left hsub).symm

/-- Reversing the left walk preserves `HasNonZShortWalk`. -/
lemma HasNonZShortWalk.reverse_left {k : ℕ} {a b c d : RawCounterVertex k}
    {P : (rawCounterGraph k).Walk a b} {Q : (rawCounterGraph k).Walk c d}
    (h : HasNonZShortWalk k P Q) : HasNonZShortWalk k P.reverse Q :=
  h.of_support_subset_left (by simp)

/-- Reversing the right walk preserves `HasNonZShortWalk`. -/
lemma HasNonZShortWalk.reverse_right {k : ℕ} {a b c d : RawCounterVertex k}
    {P : (rawCounterGraph k).Walk a b} {Q : (rawCounterGraph k).Walk c d}
    (h : HasNonZShortWalk k P Q) : HasNonZShortWalk k P Q.reverse :=
  h.of_support_subset_right (by simp)

/-- Endpoint-copy invariance in the left walk for `HasNonZShortWalk`. -/
lemma HasNonZShortWalk.copy_left {k : ℕ} {a b a' b' c d : RawCounterVertex k}
    {P : (rawCounterGraph k).Walk a b} {Q : (rawCounterGraph k).Walk c d}
    (h : HasNonZShortWalk k P Q) (ha : a = a') (hb : b = b') :
    HasNonZShortWalk k (P.copy ha hb) Q :=
  h.of_support_subset_left (by simp)

/-- Endpoint-copy invariance in the right walk for `HasNonZShortWalk`. -/
lemma HasNonZShortWalk.copy_right {k : ℕ} {a b c d c' d' : RawCounterVertex k}
    {P : (rawCounterGraph k).Walk a b} {Q : (rawCounterGraph k).Walk c d}
    (h : HasNonZShortWalk k P Q) (hc : c = c') (hd : d = d') :
    HasNonZShortWalk k P (Q.copy hc hd) :=
  h.of_support_subset_right (by simp)

/-- Simultaneous endpoint-copy invariance for `HasNonZShortWalk`. -/
lemma HasNonZShortWalk.copy {k : ℕ} {a b a' b' c d c' d' : RawCounterVertex k}
    {P : (rawCounterGraph k).Walk a b} {Q : (rawCounterGraph k).Walk c d}
    (h : HasNonZShortWalk k P Q) (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') :
    HasNonZShortWalk k (P.copy ha hb) (Q.copy hc hd) :=
  (h.copy_left ha hb).copy_right hc hd

/-- Equivalence form of left endpoint-copy invariance for `HasNonZShortWalk`. -/
lemma hasNonZShortWalk_copy_left {k : ℕ} {a b a' b' c d : RawCounterVertex k}
    (P : (rawCounterGraph k).Walk a b) (Q : (rawCounterGraph k).Walk c d)
    (ha : a = a') (hb : b = b') :
    HasNonZShortWalk k (P.copy ha hb) Q ↔ HasNonZShortWalk k P Q :=
  ⟨fun h ↦ h.of_support_subset_left (by simp), fun h ↦ h.copy_left ha hb⟩

/-- Equivalence form of right endpoint-copy invariance for `HasNonZShortWalk`. -/
lemma hasNonZShortWalk_copy_right {k : ℕ} {a b c d c' d' : RawCounterVertex k}
    (P : (rawCounterGraph k).Walk a b) (Q : (rawCounterGraph k).Walk c d)
    (hc : c = c') (hd : d = d') :
    HasNonZShortWalk k P (Q.copy hc hd) ↔ HasNonZShortWalk k P Q :=
  ⟨fun h ↦ h.of_support_subset_right (by simp), fun h ↦ h.copy_right hc hd⟩

private lemma hasNonZShortWalk_map_of_notMem_Z {k₁ k₂ : ℕ}
    (f : rawCounterGraph k₁ →g rawCounterGraph k₂)
    (hfZ : ∀ x, x ∉ rawCounterZ k₁ → f x ∉ rawCounterZ k₂)
    {a b c d : RawCounterVertex k₁}
    {P : (rawCounterGraph k₁).Walk a b} {Q : (rawCounterGraph k₁).Walk c d}
    (h : HasNonZShortWalk k₁ P Q) :
    HasNonZShortWalk k₂ (P.map f) (Q.map f) := by
  rw [hasNonZShortWalk_iff] at h ⊢
  obtain ⟨p, hp, q, hq, w, hwlen, hwe⟩ := h
  refine ⟨f p, by simpa using List.mem_map_of_mem hp, f q, by simpa using List.mem_map_of_mem hq,
    w.map f, by simpa using hwlen, fun e he z hz ↦ ?_⟩
  rw [Walk.edges_map, List.mem_map] at he
  obtain ⟨e₀, he₀, rfl⟩ := he
  rw [Sym2.mem_map] at hz
  obtain ⟨z₀, hz₀, rfl⟩ := hz
  exact hfZ z₀ (hwe e₀ he₀ z₀ hz₀)

/-- Mapping both walks along `rawGraphFlip k` preserves `HasNonZShortWalk`. -/
lemma HasNonZShortWalk.map_flip {k : ℕ} {a b c d : RawCounterVertex k}
    {P : (rawCounterGraph k).Walk a b} {Q : (rawCounterGraph k).Walk c d}
    (h : HasNonZShortWalk k P Q) :
    HasNonZShortWalk k (P.map (rawGraphFlip k).toHom) (Q.map (rawGraphFlip k).toHom) :=
  hasNonZShortWalk_map_of_notMem_Z (rawGraphFlip k).toHom
    (fun x hx ↦ by simpa [rawGraphFlip_mem_Z_iff] using hx) h

/-- Pulling back `HasNonZShortWalk` along `rawGraphFlip k`. -/
lemma HasNonZShortWalk.of_map_flip {k : ℕ} {a b c d : RawCounterVertex k}
    {P : (rawCounterGraph k).Walk a b} {Q : (rawCounterGraph k).Walk c d}
    (h : HasNonZShortWalk k (P.map (rawGraphFlip k).toHom) (Q.map (rawGraphFlip k).toHom)) :
    HasNonZShortWalk k P Q := by
  have hsub : ∀ {u v : RawCounterVertex k} (W : (rawCounterGraph k).Walk u v),
      ((W.map (rawGraphFlip k).toHom).map (rawGraphFlip k).toHom).support ⊆ W.support := by
    intro u v W x hx
    rw [Walk.support_map, Walk.support_map, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [List.mem_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    simpa [rawGraphFlip_involutive] using hz
  exact (h.map_flip.of_support_subset_left (hsub P)).of_support_subset_right (hsub Q)

/-- Horizontal reflection `rawGraphFlip k` preserves `HasNonZShortWalk`. -/
lemma hasNonZShortWalk_map_flip_iff {k : ℕ} {a b c d : RawCounterVertex k}
    (P : (rawCounterGraph k).Walk a b) (Q : (rawCounterGraph k).Walk c d) :
    HasNonZShortWalk k (P.map (rawGraphFlip k).toHom) (Q.map (rawGraphFlip k).toHom) ↔
      HasNonZShortWalk k P Q :=
  ⟨HasNonZShortWalk.of_map_flip, HasNonZShortWalk.map_flip⟩

/-- Pushing `HasNonZShortWalk` forward along a subtree embedding `rawSubtreeEmbed`. -/
lemma HasNonZShortWalk.map_rawSubtreeEmbed {k d : ℕ} (hd : d ≤ k - 2) (p : Fin (2 ^ d))
    {a b c d' : RawCounterVertex (k - d)}
    {P : (rawCounterGraph (k - d)).Walk a b} {Q : (rawCounterGraph (k - d)).Walk c d'}
    (h : HasNonZShortWalk (k - d) P Q) :
    HasNonZShortWalk k (P.map (rawSubtreeEmbed k d hd p).toHom)
      (Q.map (rawSubtreeEmbed k d hd p).toHom) :=
  hasNonZShortWalk_map_of_notMem_Z (rawSubtreeEmbed k d hd p).toHom
    (fun x hx ↦ by simpa using hx) h

private lemma mem_range_rawSubtreeEmbed_zero {k : ℕ} (hd : 0 ≤ k - 2) (p : Fin (2 ^ 0))
    (z : RawCounterVertex k) : z ∈ Set.range (rawSubtreeEmbed k 0 hd p) := by
  have hp0 : p.1 = 0 := by have := p.isLt; omega
  rcases z with ⟨⟨e, he⟩, ⟨q, hq⟩⟩ | ⟨z', hz'⟩
  · refine ⟨Sum.inl ⟨⟨e, by omega⟩, ⟨q, hq⟩⟩, ?_⟩
    rw [rawSubtreeEmbed_apply]
    apply congrArg Sum.inl
    refine Sigma.ext (Fin.ext (by simp)) ((Fin.heq_ext_iff (by simp)).mpr ?_)
    dsimp only
    rw [hp0, Nat.mul_zero, Nat.zero_add]
  · refine ⟨Sum.inr ⟨z', by omega⟩, ?_⟩
    rw [rawSubtreeEmbed_apply]
    refine congrArg Sum.inr (Fin.ext ?_)
    dsimp only
    rw [hp0, Nat.mul_zero, Nat.zero_add]

/-- Pulling back `HasNonZShortWalk` along a subtree embedding `rawSubtreeEmbed`. -/
lemma HasNonZShortWalk.of_map_rawSubtreeEmbed {k d : ℕ} (hd : d ≤ k - 2) (p : Fin (2 ^ d))
    {a b c d' : RawCounterVertex (k - d)}
    {P : (rawCounterGraph (k - d)).Walk a b} {Q : (rawCounterGraph (k - d)).Walk c d'}
    (h : HasNonZShortWalk k (P.map (rawSubtreeEmbed k d hd p).toHom)
      (Q.map (rawSubtreeEmbed k d hd p).toHom)) :
    HasNonZShortWalk (k - d) P Q := by
  let emb := rawSubtreeEmbed k d hd p
  rw [hasNonZShortWalk_iff] at h ⊢
  obtain ⟨u', hu', v', hv', w, hwlen, hwe⟩ := h
  rw [Walk.support_map, List.mem_map] at hu' hv'
  obtain ⟨u, hu, hu_eq⟩ := hu'
  obtain ⟨v, hv, hv_eq⟩ := hv'
  rcases w with _ | ⟨h1, w1⟩
  · have huv : u = v := emb.injective (hu_eq.trans hv_eq.symm)
    subst huv
    exact ⟨u, hu, u, hv, Walk.nil, by simp, fun _ he ↦ by simp at he⟩
  · rcases w1 with _ | ⟨h2, w2⟩
    · subst hu_eq hv_eq
      have hadj : (rawCounterGraph (k - d)).Adj u v := emb.map_rel_iff.mp h1
      have h1_mem : s(emb u, emb v) ∈ (Walk.cons h1 Walk.nil).edges :=
        Walk.edges_cons h1 Walk.nil ▸ List.Mem.head _
      have huZ : u ∉ rawCounterZ (k - d) := by
        simpa [emb] using hwe _ h1_mem (emb u) (Sym2.mem_mk_left _ _)
      have hvZ : v ∉ rawCounterZ (k - d) := by
        simpa [emb] using hwe _ h1_mem (emb v) (Sym2.mem_mk_right _ _)
      refine ⟨u, hu, v, hv, hadj.toWalk, by simp, fun e he z hz ↦ ?_⟩
      simp only [Adj.edges_toWalk, List.mem_singleton] at he
      subst he; rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption
    · rcases w2 with _ | ⟨_, _⟩
      · rename_i z
        subst hu_eq hv_eq
        have he1 : s(emb u, z) ∈ (Walk.cons h1 (Walk.cons h2 Walk.nil)).edges :=
          Walk.edges_cons h1 _ ▸ List.Mem.head _
        have he2 : s(z, emb v) ∈ (Walk.cons h1 (Walk.cons h2 Walk.nil)).edges :=
          Walk.edges_cons h1 _ ▸ List.Mem.tail _ (Walk.edges_cons h2 Walk.nil ▸ List.Mem.head _)
        have huZ : emb u ∉ rawCounterZ k := hwe _ he1 _ (Sym2.mem_mk_left _ _)
        have hzZ : z ∉ rawCounterZ k := hwe _ he1 _ (Sym2.mem_mk_right _ _)
        have hvZ : emb v ∉ rawCounterZ k := hwe _ he2 _ (Sym2.mem_mk_right _ _)
        by_cases hz_mem : z ∈ Set.range emb
        · obtain ⟨m, rfl⟩ := hz_mem
          have hmZ : m ∉ rawCounterZ (k - d) := by simpa [emb] using hzZ
          have huZ' : u ∉ rawCounterZ (k - d) := by simpa [emb] using huZ
          have hvZ' : v ∉ rawCounterZ (k - d) := by simpa [emb] using hvZ
          refine ⟨u, hu, v, hv,
            Walk.cons (emb.map_rel_iff.mp h1) (Walk.cons (emb.map_rel_iff.mp h2) Walk.nil),
            by simp, fun e he x hx ↦ ?_⟩
          simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
            or_false] at he
          rcases he with rfl | rfl <;> rw [Sym2.mem_iff] at hx <;>
            rcases hx with rfl | rfl <;> assumption
        · have hd0 : d ≠ 0 := fun hd0 ↦ by
            subst hd0; exact hz_mem (mem_range_rawSubtreeEmbed_zero hd p z)
          have hd1 : 1 ≤ d := by omega
          have hroot_of : ∀ {x : RawCounterVertex (k - d)},
              emb x ∉ rawCounterZ k → (rawCounterGraph k).Adj (emb x) z →
              x = rawRoot (k - d) (by omega) := fun {x} hxZ hxz ↦ by
            rcases rawSubtreeEmbed_adj_outside hd1 hd p hz_mem hxz with
              ⟨hx, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact hx
            all_goals exact False.elim (hxZ (by simp [emb]))
          have huv : u = v := (hroot_of huZ h1).trans (hroot_of hvZ h2.symm).symm
          subst huv
          exact ⟨u, hu, u, hv, Walk.nil, by simp, fun _ he ↦ by simp at he⟩
      · simp only [Walk.length_cons] at hwlen; omega

/-- Equivalence form of `rawSubtreeEmbed` invariance for `HasNonZShortWalk`. -/
lemma hasNonZShortWalk_map_rawSubtreeEmbed_iff {k d : ℕ} (hd : d ≤ k - 2) (p : Fin (2 ^ d))
    {a b c d' : RawCounterVertex (k - d)}
    (P : (rawCounterGraph (k - d)).Walk a b) (Q : (rawCounterGraph (k - d)).Walk c d') :
    HasNonZShortWalk k (P.map (rawSubtreeEmbed k d hd p).toHom)
      (Q.map (rawSubtreeEmbed k d hd p).toHom) ↔ HasNonZShortWalk (k - d) P Q :=
  ⟨HasNonZShortWalk.of_map_rawSubtreeEmbed hd p, HasNonZShortWalk.map_rawSubtreeEmbed hd p⟩

/-- Bridge from `HasNonZShortWalk` (for vertex-disjoint walks) to the `1`- or `2`-step non-`Z`
condition of `SimpleGraph.zSubdiv_edist_le_two_of_nonZ`. -/
theorem HasNonZShortWalk.exists_nonZ_adj_or_two_step {k : ℕ} {a b c d : RawCounterVertex k}
    {P : (rawCounterGraph k).Walk a b} {Q : (rawCounterGraph k).Walk c d}
    (h : HasNonZShortWalk k P Q) (hdisj : P.support.Disjoint Q.support) :
    ∃ p ∈ P.support, ∃ q ∈ Q.support,
      ((rawCounterGraph k).Adj p q ∧ p ∉ rawCounterZ k ∧ q ∉ rawCounterZ k) ∨
        ∃ z : RawCounterVertex k,
          (rawCounterGraph k).Adj p z ∧ (rawCounterGraph k).Adj z q ∧
            p ∉ rawCounterZ k ∧ z ∉ rawCounterZ k ∧ q ∉ rawCounterZ k := by
  rw [hasNonZShortWalk_iff] at h
  obtain ⟨p, hp, q, hq, w, hwlen, hwe⟩ := h
  rcases w with _ | ⟨h1, w1⟩
  · exact False.elim (hdisj hp hq)
  · rcases w1 with _ | ⟨h2, w2⟩
    · have he : s(p, q) ∈ (Walk.cons h1 Walk.nil).edges := by simp
      exact ⟨p, hp, q, hq, Or.inl ⟨h1, hwe _ he _ (Sym2.mem_mk_left _ _),
        hwe _ he _ (Sym2.mem_mk_right _ _)⟩⟩
    · rcases w2 with _ | ⟨_, _⟩
      · rename_i z
        have he1 : s(p, z) ∈ (Walk.cons h1 (Walk.cons h2 Walk.nil)).edges := by simp
        have he2 : s(z, q) ∈ (Walk.cons h1 (Walk.cons h2 Walk.nil)).edges := by simp
        exact ⟨p, hp, q, hq, Or.inr ⟨z, h1, h2, hwe _ he1 _ (Sym2.mem_mk_left _ _),
          hwe _ he1 _ (Sym2.mem_mk_right _ _), hwe _ he2 _ (Sym2.mem_mk_right _ _)⟩⟩
      · simp only [Walk.length_cons] at hwlen; omega

end NonZShortWalk

/-! ### 2. Walk Crossings and Subtree Pullback Helpers -/

section WalkHelpers

private lemma walk_cons_of_ne {α : Type*} {H : SimpleGraph α} {u v : α} (hne : u ≠ v)
    (w : H.Walk u v) : ∃ y : α, ∃ (h : H.Adj u y) (r : H.Walk y v), w = Walk.cons h r := by
  cases w with
  | nil => exact absurd rfl hne
  | cons h r => exact ⟨_, h, r, rfl⟩

private lemma walk_first_crossing {α : Type*} {H : SimpleGraph α} (P : α → Prop) :
    ∀ {u v : α} (p : H.Walk u v), P u → ¬ P v →
      ∃ (a b : α) (q₁ : H.Walk u a) (hadj : H.Adj a b) (q₂ : H.Walk b v),
        p = q₁.append (Walk.cons hadj q₂) ∧ P a ∧ ¬ P b ∧ ∀ z ∈ q₁.support, P z
  | u, _, Walk.nil, hu, hv => False.elim (hv hu)
  | u, _, @Walk.cons _ _ _ w _ h p', hu, hv => by
    classical
    by_cases hx : P w
    · obtain ⟨a, b, q₁, hadj, q₂, hde, ha, hb, hq₁⟩ := walk_first_crossing P p' hx hv
      refine ⟨a, b, Walk.cons h q₁, hadj, q₂, ?_, ha, hb, fun z hz ↦ ?_⟩
      · rw [hde, Walk.cons_append]
      · simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact hu
        · exact hq₁ z hz'
    · exact ⟨u, w, Walk.nil, h, p', rfl, hu, hx, fun z hz ↦ by
        have hzu : z = u := by simpa using hz
        exact hzu ▸ hu⟩

private lemma walk_last_crossing {α : Type*} {H : SimpleGraph α} (P : α → Prop) {u v : α}
    (p : H.Walk u v) (hu : ¬ P u) (hv : P v) :
    ∃ (a b : α) (q₁ : H.Walk u a) (hadj : H.Adj a b) (q₂ : H.Walk b v),
      p = q₁.append (Walk.cons hadj q₂) ∧ ¬ P a ∧ P b ∧ ∀ z ∈ q₂.support, P z := by
  obtain ⟨b, a, r₁, hadj, r₂, hde, hb, ha, hr₁⟩ := walk_first_crossing P p.reverse hv hu
  refine ⟨a, b, r₂.reverse, hadj.symm, r₁.reverse, ?_, ha, hb, fun z hz ↦ ?_⟩
  · have hrev := congrArg Walk.reverse hde
    simp only [Walk.reverse_reverse, Walk.reverse_append, Walk.reverse_cons] at hrev
    rw [← Walk.append_assoc, Walk.cons_append, Walk.nil_append] at hrev
    exact hrev
  · rw [Walk.support_reverse, List.mem_reverse] at hz
    exact hr₁ z hz

private lemma exists_walk_map_eq_of_embedding {α β : Type*} {H : SimpleGraph α}
    {G : SimpleGraph β} (e : H ↪g G) :
    ∀ {u v : β} (w : G.Walk u v), (∀ z ∈ w.support, z ∈ Set.range e) →
      ∀ {a b : α} (ha : e a = u) (hb : e b = v),
        ∃ w' : H.Walk a b, w'.map e.toHom = w.copy ha.symm hb.symm
  | u, _, Walk.nil, _, a, b, ha, hb => by
    subst ha
    have hab : b = a := e.injective hb
    subst hab
    exact ⟨Walk.nil, rfl⟩
  | u, v, @Walk.cons _ _ _ m _ hadj r, hsup, a, b, ha, hb => by
    obtain ⟨c, hc⟩ := hsup m (by simp)
    obtain ⟨r', hr'⟩ := exists_walk_map_eq_of_embedding e r
      (fun z hz ↦ hsup z (by simp [hz])) hc hb
    subst ha hc hb
    exact ⟨Walk.cons (e.map_rel_iff.mp hadj) r', by simpa using congrArg (Walk.cons hadj) hr'⟩

private lemma notMem_of_pair {α : Type*} {x y u v : α} {S : α → Prop}
    (hx : x ∈ ({u, v} : Set α)) (hy : y ∈ ({u, v} : Set α)) (hne : x ≠ y)
    (hxS : ¬ S x) (hyS : ¬ S y) : ¬ S u ∧ ¬ S v := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hne
  · exact ⟨hxS, hyS⟩
  · exact ⟨hyS, hxS⟩
  · exact absurd rfl hne

private lemma disjoint_mono {α : Type*} {l₁ l₂ l₁' l₂' : List α}
    (h₁ : l₁ ⊆ l₁') (h₂ : l₂ ⊆ l₂') (h : l₁'.Disjoint l₂') : l₁.Disjoint l₂ :=
  fun _ ha hb ↦ h (h₁ ha) (h₂ hb)

private lemma support_rawLeftSpineFrom_embed (m : ℕ) :
    ∀ (n d : ℕ) (hdn : d + n + 2 = m + 2) (hdn' : (d + 1) + n + 2 = m + 3),
      (rawLeftSpineFrom (k := m + 3) (by omega) (d + 1) n hdn').support =
        (rawLeftSpineFrom (k := m + 2) (by omega) d n hdn).support.map
          (rawSubtreeEmbed (m + 3) 1 (by omega) 0)
  | 0, d, hdn, hdn' => by
    have h0v : (0 : Fin (2 ^ 1)).1 = 0 := rfl
    rw [rawLeftSpineFrom_zero, rawLeftSpineFrom_zero]
    simp only [Walk.support_cons, Walk.support_nil, List.map_cons, List.map_nil,
      List.cons.injEq, and_true]
    refine ⟨?_, ?_⟩
    · rw [rawSubtreeEmbed_apply]
      apply congrArg Sum.inl
      refine Sigma.ext (Fin.ext (by dsimp; omega))
        ((Fin.heq_ext_iff (by dsimp; rw [Nat.add_comm])).mpr ?_)
      dsimp only; rw [h0v, Nat.mul_zero, Nat.zero_add]
    · rw [rawSubtreeEmbed_apply]
      refine congrArg Sum.inr (Fin.ext ?_)
      dsimp only; rw [h0v, Nat.mul_zero, Nat.zero_add]
  | n + 1, d, hdn, hdn' => by
    have h0v : (0 : Fin (2 ^ 1)).1 = 0 := rfl
    rw [rawLeftSpineFrom_succ, rawLeftSpineFrom_succ, Walk.support_cons, Walk.support_cons,
      List.map_cons]
    refine congrArg₂ (· :: ·) ?_ (support_rawLeftSpineFrom_embed m n (d + 1) (by omega) (by omega))
    rw [rawSubtreeEmbed_apply]
    apply congrArg Sum.inl
    refine Sigma.ext (Fin.ext (by dsimp; omega))
      ((Fin.heq_ext_iff (by dsimp; rw [Nat.add_comm])).mpr ?_)
    dsimp only; rw [h0v, Nat.mul_zero, Nat.zero_add]

private lemma support_rawLeftPath_succ {k : ℕ} (hk : 2 ≤ k) :
    (rawLeftPath (k + 1) (by omega)).support =
      rawRoot (k + 1) (by omega) ::
        (rawLeftPath k hk).support.map (rawSubtreeEmbed (k + 1) 1 (by omega) 0) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
  rw [rawLeftPath_def, Walk.support_copy]
  change (rawLeftSpineFrom (k := m + 3) (by omega) 0 (m + 1) (by omega)).support = _
  rw [rawLeftSpineFrom_succ (k := m + 3) (by omega) 0 m (by omega), Walk.support_cons,
    support_rawLeftSpineFrom_embed m m 0 (by omega) (by omega),
    rawLeftPath_def, Walk.support_copy, rawRoot_def]
  rfl

private lemma eq_rawRightPath_of_flipped_copy {k : ℕ} (hk : 2 ≤ k)
    {b : RawCounterVertex k} (hb : rawGraphFlip k b = rawS1 k)
    {Q : (rawCounterGraph k).Walk (rawRoot k hk) b}
    (hQ : ((Q.reverse.map (rawGraphFlip k).toHom).copy rfl (rawGraphFlip_root hk)).copy
      hb rfl = (rawLeftPath k hk).reverse) :
    ∃ hb2 : b = rawT2 k, Q.copy rfl hb2 = rawRightPath k hk := by
  have hb2 : b = rawT2 k := by
    rw [← rawGraphFlip_involutive k b, hb, rawGraphFlip_s1]
  refine ⟨hb2, ?_⟩
  subst hb2
  apply Walk.ext_support
  have hsup := congrArg Walk.support hQ
  simp only [Walk.support_copy, Walk.support_map, Walk.support_reverse] at hsup
  have hmap := congrArg (fun l ↦ (l.map (rawGraphFlip k)).reverse) hsup
  simp only [List.map_reverse, List.reverse_reverse, List.map_map] at hmap
  have hid : (rawGraphFlip k : RawCounterVertex k → RawCounterVertex k) ∘
      (rawGraphFlip k).toHom = id := funext (rawGraphFlip_involutive k)
  rw [hid, List.map_id] at hmap
  rw [Walk.support_copy, hmap, rawRightPath_def, Walk.support_copy, Walk.support_map]
  rfl

private lemma inr_mem_range_left_iff {k : ℕ} (hk : 3 ≤ k) {z : Fin (2 ^ (k - 1) + 2)} :
    Sum.inr z ∈ Set.range (rawSubtreeEmbed k 1 (by omega) 0) ↔ z.1 ≤ 2 ^ (k - 2) + 1 := by
  have hkd : k - 1 - 1 = k - 2 := by omega
  have h0 : (0 : Fin (2 ^ 1)).1 = 0 := rfl
  have hpow : 2 ^ (k - 1) = 2 ^ (k - 2) + 2 ^ (k - 2) := by
    have hk1 : k - 1 = (k - 2) + 1 := by omega
    rw [hk1, Nat.pow_succ, Nat.mul_two]
  constructor
  · rintro ⟨x, hx⟩
    rcases x with ⟨_, _⟩ | ⟨z', hz'⟩
    · rw [rawSubtreeEmbed_apply] at hx; cases hx
    · rw [rawSubtreeEmbed_apply] at hx
      have hze := Fin.mk.inj (Sum.inr.inj hx)
      dsimp only at hze
      rw [hkd, h0, Nat.mul_zero, Nat.zero_add] at hze
      rw [hkd] at hz'
      omega
  · intro hle
    refine ⟨Sum.inr ⟨z.1, hkd ▸ (by omega : z.1 < 2 ^ (k - 2) + 2)⟩, ?_⟩
    rw [rawSubtreeEmbed_apply]
    refine congrArg Sum.inr (Fin.ext ?_)
    dsimp only; rw [h0, Nat.mul_zero, Nat.zero_add]

private lemma inr_mem_range_right_iff {k : ℕ} (hk : 3 ≤ k) {z : Fin (2 ^ (k - 1) + 2)} :
    Sum.inr z ∈ Set.range (rawSubtreeEmbed k 1 (by omega) 1) ↔ 2 ^ (k - 2) ≤ z.1 := by
  have hkd : k - 1 - 1 = k - 2 := by omega
  have h1 : (1 : Fin (2 ^ 1)).1 = 1 := rfl
  have hpow : 2 ^ (k - 1) = 2 ^ (k - 2) + 2 ^ (k - 2) := by
    have hk1 : k - 1 = (k - 2) + 1 := by omega
    rw [hk1, Nat.pow_succ, Nat.mul_two]
  constructor
  · rintro ⟨x, hx⟩
    rcases x with ⟨_, _⟩ | ⟨z', hz'⟩
    · rw [rawSubtreeEmbed_apply] at hx; cases hx
    · rw [rawSubtreeEmbed_apply] at hx
      have hze := Fin.mk.inj (Sum.inr.inj hx)
      dsimp only at hze
      rw [hkd, h1, Nat.mul_one] at hze
      rw [hkd] at hz'
      omega
  · intro hge
    have hzlt := z.isLt
    refine ⟨Sum.inr ⟨z.1 - 2 ^ (k - 2),
      hkd ▸ (by omega : z.1 - 2 ^ (k - 2) < 2 ^ (k - 2) + 2)⟩, ?_⟩
    rw [rawSubtreeEmbed_apply]
    refine congrArg Sum.inr (Fin.ext ?_)
    dsimp only; rw [hkd, h1, Nat.mul_one]; omega

private lemma mem_range_left_of_S {k : ℕ} (hk : 3 ≤ k) {x : RawCounterVertex k}
    (hx : x ∈ ({rawS1 k, rawS2 k} : Set (RawCounterVertex k))) :
    x ∈ Set.range (rawSubtreeEmbed k 1 (by omega) 0) := by
  rcases hx with rfl | rfl
  · exact ⟨rawS1 (k - 1), rawSubtreeEmbed_left_s1 hk⟩
  · exact ⟨rawS2 (k - 1), rawSubtreeEmbed_left_s2 hk⟩

private lemma notMem_range_left_of_T {k : ℕ} (hk : 3 ≤ k) {x : RawCounterVertex k}
    (hx : x ∈ ({rawT1 k, rawT2 k} : Set (RawCounterVertex k))) :
    x ∉ Set.range (rawSubtreeEmbed k 1 (by omega) 0) := by
  have h2 : 2 ≤ 2 ^ (k - 2) :=
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    have hk1 : k - 1 = (k - 2) + 1 := by omega
    rw [hk1, Nat.pow_succ, Nat.mul_comm]
  rcases hx with rfl | rfl <;>
    [rw [rawT1_def, inr_mem_range_left_iff hk]; rw [rawT2_def, inr_mem_range_left_iff hk]] <;>
    exact by dsimp only; omega

private lemma notMem_range_right_of_S {k : ℕ} (hk : 3 ≤ k) {x : RawCounterVertex k}
    (hx : x ∈ ({rawS1 k, rawS2 k} : Set (RawCounterVertex k))) :
    x ∉ Set.range (rawSubtreeEmbed k 1 (by omega) 1) := by
  have h2 : 2 ≤ 2 ^ (k - 2) :=
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  rcases hx with rfl | rfl <;>
    [rw [rawS1_def, inr_mem_range_right_iff hk]; rw [rawS2_def, inr_mem_range_right_iff hk]] <;>
    exact by dsimp only; omega

private lemma mem_range_right_of_T {k : ℕ} (hk : 3 ≤ k) {x : RawCounterVertex k}
    (hx : x ∈ ({rawT1 k, rawT2 k} : Set (RawCounterVertex k))) :
    x ∈ Set.range (rawSubtreeEmbed k 1 (by omega) 1) := by
  rcases hx with rfl | rfl
  · exact ⟨rawT1 (k - 1), rawSubtreeEmbed_right_t1 hk⟩
  · exact ⟨rawT2 (k - 1), rawSubtreeEmbed_right_t2 hk⟩

private lemma rawA2_notMem_range_left {k : ℕ} (hk : 3 ≤ k) :
    rawA2 k hk ∉ Set.range (rawSubtreeEmbed k 1 (by omega) 0) := by
  rintro ⟨x, hx⟩
  rcases x with ⟨⟨e, he⟩, ⟨q, hq⟩⟩ | z
  · rw [rawSubtreeEmbed_apply, rawA2_def] at hx
    have hinj := Sum.inl.inj hx
    have hde : 1 + e = 1 := Fin.mk.inj (Sigma.ext_iff.mp hinj).1
    have he0 : e = 0 := by omega
    subst he0
    have hq_lt : q < 1 := by simpa using hq
    have hval := Fin.mk.inj (eq_of_heq (Sigma.ext_iff.mp hinj).2)
    have h0 : (0 : Fin (2 ^ 1)).1 = 0 := rfl
    dsimp only at hval
    rw [h0] at hval
    omega
  · rw [rawSubtreeEmbed_apply, rawA2_def] at hx
    cases hx

private lemma rawSubtreeEmbed_left_adj_outside {k : ℕ} (hk : 3 ≤ k)
    {x : RawCounterVertex (k - 1)} {y : RawCounterVertex k}
    (hy : y ∉ Set.range (rawSubtreeEmbed k 1 (by omega) 0))
    (hy_root : y ≠ rawRoot k (by omega))
    (hadj : (rawCounterGraph k).Adj (rawSubtreeEmbed k 1 (by omega) 0 x) y) :
    rawSubtreeEmbed k 1 (by omega) 0 x ∈ ({rawQ1 k, rawQ2 k} : Set (RawCounterVertex k)) := by
  rcases rawSubtreeEmbed_adj_outside (k := k) (d := 1) le_rfl (by omega) 0 hy hadj with
    ⟨_, hy_eq⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exfalso; apply hy_root
    rw [hy_eq, rawRoot_def]
    exact congrArg Sum.inl (Sigma.ext (Fin.ext (by simp)) (heq_of_eq (Fin.ext (by simp))))
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)
  · rw [rawSubtreeEmbed_left_t1 hk]; exact Or.inl rfl
  · rw [rawSubtreeEmbed_left_t2 hk]; exact Or.inr rfl

private lemma rawSubtreeEmbed_right_adj_outside {k : ℕ} (hk : 3 ≤ k)
    {x : RawCounterVertex (k - 1)} {y : RawCounterVertex k}
    (hy : y ∉ Set.range (rawSubtreeEmbed k 1 (by omega) 1))
    (hy_root : y ≠ rawRoot k (by omega))
    (hadj : (rawCounterGraph k).Adj (rawSubtreeEmbed k 1 (by omega) 1 x) y) :
    rawSubtreeEmbed k 1 (by omega) 1 x ∈ ({rawQ1 k, rawQ2 k} : Set (RawCounterVertex k)) := by
  have h1 : (1 : Fin (2 ^ 1)).1 = 1 := rfl
  rcases rawSubtreeEmbed_adj_outside (k := k) (d := 1) le_rfl (by omega) 1 hy hadj with
    ⟨_, hy_eq⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, hlt, _⟩ | ⟨_, hlt, _⟩
  · exfalso; apply hy_root
    rw [hy_eq, rawRoot_def]
    exact congrArg Sum.inl (Sigma.ext (Fin.ext (by simp)) (heq_of_eq (Fin.ext (by simp))))
  · rw [rawSubtreeEmbed_right_s1 hk]; exact Or.inl rfl
  · rw [rawSubtreeEmbed_right_s2 hk]; exact Or.inr rfl
  · omega
  · omega

private lemma first_crossing_rawSubtreeEmbed_left {k : ℕ} (hk : 3 ≤ k)
    {u v : RawCounterVertex k} (w : (rawCounterGraph k).Walk u v)
    (hu : u ∈ Set.range (rawSubtreeEmbed k 1 (by omega) 0))
    (hv : v ∉ Set.range (rawSubtreeEmbed k 1 (by omega) 0))
    (hroot : rawRoot k (by omega) ∉ w.support) :
    ∃ x ∈ ({rawQ1 k, rawQ2 k} : Set (RawCounterVertex k)),
      ∃ w₁ : (rawCounterGraph k).Walk u x,
        w₁.IsSubwalk w ∧ ∀ z ∈ w₁.support, z ∈ Set.range (rawSubtreeEmbed k 1 (by omega) 0) := by
  obtain ⟨a, b, q₁, hadj, q₂, hde, ha, hb, hq₁⟩ :=
    walk_first_crossing (· ∈ Set.range (rawSubtreeEmbed k 1 (by omega) 0)) w hu hv
  obtain ⟨a₀, rfl⟩ := ha
  have hb_sup : b ∈ w.support := by rw [hde, Walk.mem_support_append_iff]; exact Or.inr (by simp)
  exact ⟨_, rawSubtreeEmbed_left_adj_outside hk hb (fun h ↦ hroot (h ▸ hb_sup)) hadj,
    q₁, Walk.isSubwalk_of_append_left hde, hq₁⟩

private lemma last_crossing_rawSubtreeEmbed_right {k : ℕ} (hk : 3 ≤ k)
    {u v : RawCounterVertex k} (w : (rawCounterGraph k).Walk u v)
    (hu : u ∉ Set.range (rawSubtreeEmbed k 1 (by omega) 1))
    (hv : v ∈ Set.range (rawSubtreeEmbed k 1 (by omega) 1))
    (hroot : rawRoot k (by omega) ∉ w.support) :
    ∃ x ∈ ({rawQ1 k, rawQ2 k} : Set (RawCounterVertex k)),
      ∃ w₂ : (rawCounterGraph k).Walk x v,
        w₂.IsSubwalk w ∧ ∀ z ∈ w₂.support, z ∈ Set.range (rawSubtreeEmbed k 1 (by omega) 1) := by
  obtain ⟨a, b, q₁, hadj, q₂, hde, ha, hb, hq₂⟩ :=
    walk_last_crossing (· ∈ Set.range (rawSubtreeEmbed k 1 (by omega) 1)) w hu hv
  obtain ⟨b₀, rfl⟩ := hb
  have ha_sup : a ∈ w.support := by
    rw [hde, Walk.mem_support_append_iff]; exact Or.inl (Walk.end_mem_support _)
  exact ⟨_, rawSubtreeEmbed_right_adj_outside hk ha (fun h ↦ hroot (h ▸ ha_sup)) hadj.symm,
    q₂, ⟨q₁.concat hadj, Walk.nil, by rw [hde, Walk.append_nil, Walk.concat_append]⟩, hq₂⟩

private lemma mem_left_pullback_start {k : ℕ} (hk : 2 ≤ k) {a : RawCounterVertex (k + 1)}
    (ha : a ∈ ({rawS1 (k + 1), rawS2 (k + 1)} : Set (RawCounterVertex (k + 1)))) :
    ∃ a' ∈ ({rawS1 k, rawS2 k} : Set (RawCounterVertex k)),
      rawSubtreeEmbed (k + 1) 1 (by omega) 0 a' = a := by
  rcases ha with rfl | rfl
  · exact ⟨rawS1 k, Or.inl rfl, rawSubtreeEmbed_left_s1 (by omega)⟩
  · exact ⟨rawS2 k, Or.inr rfl, rawSubtreeEmbed_left_s2 (by omega)⟩

private lemma mem_left_pullback_end {k : ℕ} (hk : 2 ≤ k) {b : RawCounterVertex (k + 1)}
    (hb : b ∈ ({rawQ1 (k + 1), rawQ2 (k + 1)} : Set (RawCounterVertex (k + 1)))) :
    ∃ b' ∈ ({rawT1 k, rawT2 k} : Set (RawCounterVertex k)),
      rawSubtreeEmbed (k + 1) 1 (by omega) 0 b' = b := by
  rcases hb with rfl | rfl
  · exact ⟨rawT1 k, Or.inl rfl, rawSubtreeEmbed_left_t1 (by omega)⟩
  · exact ⟨rawT2 k, Or.inr rfl, rawSubtreeEmbed_left_t2 (by omega)⟩

private lemma mem_right_pullback_start {k : ℕ} (hk : 2 ≤ k) {a : RawCounterVertex (k + 1)}
    (ha : a ∈ ({rawQ1 (k + 1), rawQ2 (k + 1)} : Set (RawCounterVertex (k + 1)))) :
    ∃ a' ∈ ({rawS1 k, rawS2 k} : Set (RawCounterVertex k)),
      rawSubtreeEmbed (k + 1) 1 (by omega) 1 a' = a := by
  rcases ha with rfl | rfl
  · exact ⟨rawS1 k, Or.inl rfl, rawSubtreeEmbed_right_s1 (by omega)⟩
  · exact ⟨rawS2 k, Or.inr rfl, rawSubtreeEmbed_right_s2 (by omega)⟩

private lemma mem_right_pullback_end {k : ℕ} (hk : 2 ≤ k) {b : RawCounterVertex (k + 1)}
    (hb : b ∈ ({rawT1 (k + 1), rawT2 (k + 1)} : Set (RawCounterVertex (k + 1)))) :
    ∃ b' ∈ ({rawT1 k, rawT2 k} : Set (RawCounterVertex k)),
      rawSubtreeEmbed (k + 1) 1 (by omega) 1 b' = b := by
  rcases hb with rfl | rfl
  · exact ⟨rawT1 k, Or.inl rfl, rawSubtreeEmbed_right_t1 (by omega)⟩
  · exact ⟨rawT2 k, Or.inr rfl, rawSubtreeEmbed_right_t2 (by omega)⟩

private lemma pullback_disjoint_pair {k : ℕ} (hk : 2 ≤ k) (p : Fin (2 ^ 1))
    {u v w y : RawCounterVertex (k + 1)} {u' v' w' y' : RawCounterVertex k}
    (hu : rawSubtreeEmbed (k + 1) 1 (by omega) p u' = u)
    (hv : rawSubtreeEmbed (k + 1) 1 (by omega) p v' = v)
    (hw : rawSubtreeEmbed (k + 1) 1 (by omega) p w' = w)
    (hy : rawSubtreeEmbed (k + 1) 1 (by omega) p y' = y)
    (P : (rawCounterGraph (k + 1)).Walk u v) (Q : (rawCounterGraph (k + 1)).Walk w y)
    (hP : P.IsPath) (hQ : Q.IsPath) (hdisj : P.support.Disjoint Q.support)
    (hno : ¬ HasNonZShortWalk (k + 1) P Q)
    (hPin : ∀ z ∈ P.support, z ∈ Set.range (rawSubtreeEmbed (k + 1) 1 (by omega) p))
    (hQin : ∀ z ∈ Q.support, z ∈ Set.range (rawSubtreeEmbed (k + 1) 1 (by omega) p)) :
    ∃ (P' : (rawCounterGraph k).Walk u' v') (Q' : (rawCounterGraph k).Walk w' y'),
      P'.IsPath ∧ Q'.IsPath ∧ P'.support.Disjoint Q'.support ∧ ¬ HasNonZShortWalk k P' Q' ∧
      (∀ z, z ∈ P'.support ↔ rawSubtreeEmbed (k + 1) 1 (by omega) p z ∈ P.support) ∧
      (∀ z, z ∈ Q'.support ↔ rawSubtreeEmbed (k + 1) 1 (by omega) p z ∈ Q.support) ∧
      P'.support.map (rawSubtreeEmbed (k + 1) 1 (by omega) p) = P.support := by
  let emb := rawSubtreeEmbed (k + 1) 1 (by omega) p
  obtain ⟨P', hP'⟩ := exists_walk_map_eq_of_embedding emb P hPin hu hv
  obtain ⟨Q', hQ'⟩ := exists_walk_map_eq_of_embedding emb Q hQin hw hy
  have hP'_path : P'.IsPath :=
    (Walk.isPath_map_iff_of_injective emb.injective).mp (by rw [hP', Walk.isPath_copy]; exact hP)
  have hQ'_path : Q'.IsPath :=
    (Walk.isPath_map_iff_of_injective emb.injective).mp (by rw [hQ', Walk.isPath_copy]; exact hQ)
  have hP'_map : P'.support.map emb = P.support := by
    have hsup := congrArg Walk.support hP'
    rw [Walk.support_map, Walk.support_copy] at hsup
    exact hsup
  have hQ'_map : Q'.support.map emb = Q.support := by
    have hsup := congrArg Walk.support hQ'
    rw [Walk.support_map, Walk.support_copy] at hsup
    exact hsup
  have hP'_sup : ∀ z, z ∈ P'.support ↔ emb z ∈ P.support := fun z ↦ by
    rw [← hP'_map, List.mem_map]
    exact ⟨fun hz ↦ ⟨z, hz, rfl⟩, fun ⟨x, hx, hxe⟩ ↦ (emb.injective hxe) ▸ hx⟩
  have hQ'_sup : ∀ z, z ∈ Q'.support ↔ emb z ∈ Q.support := fun z ↦ by
    rw [← hQ'_map, List.mem_map]
    exact ⟨fun hz ↦ ⟨z, hz, rfl⟩, fun ⟨x, hx, hxe⟩ ↦ (emb.injective hxe) ▸ hx⟩
  have hdisj' : P'.support.Disjoint Q'.support := by
    rw [List.disjoint_left]
    intro z hzP hzQ
    exact hdisj ((hP'_sup z).mp hzP) ((hQ'_sup z).mp hzQ)
  have hno' : ¬ HasNonZShortWalk k P' Q' := by
    intro h
    have hmap := h.map_rawSubtreeEmbed (k := k + 1) (d := 1) (by omega) p
    rw [hP', hQ', hasNonZShortWalk_copy_left, hasNonZShortWalk_copy_right] at hmap
    exact hno hmap
  exact ⟨P', Q', hP'_path, hQ'_path, hdisj', hno', hP'_sup, hQ'_sup, hP'_map⟩

end WalkHelpers

/-! ### 3. Mutual Induction `(PropA k ∧ PropB k)` for `2 ≤ k` -/

section MutualInduction

private def PropA (k : ℕ) : Prop :=
  ∀ (hk : 2 ≤ k) {a b c d : RawCounterVertex k},
    a ∈ ({rawS1 k, rawS2 k} : Set (RawCounterVertex k)) →
    b ∈ ({rawT1 k, rawT2 k} : Set (RawCounterVertex k)) →
    c ∈ ({rawS1 k, rawS2 k} : Set (RawCounterVertex k)) →
    d ∈ ({rawT1 k, rawT2 k} : Set (RawCounterVertex k)) →
    ∀ (P : (rawCounterGraph k).Walk a b) (Q : (rawCounterGraph k).Walk c d),
      P.IsPath → Q.IsPath → P.support.Disjoint Q.support → ¬ HasNonZShortWalk k P Q →
        (∃ (ha : a = rawS1 k) (hb : b = rawT2 k), P.copy ha hb = rawTreeSpine k hk) ∨
          (∃ (hc : c = rawS1 k) (hd : d = rawT2 k), Q.copy hc hd = rawTreeSpine k hk)

private def PropB (k : ℕ) : Prop :=
  ∀ (hk : 2 ≤ k) {a c d : RawCounterVertex k},
    a ∈ ({rawS1 k, rawS2 k} : Set (RawCounterVertex k)) →
    c ∈ ({rawS1 k, rawS2 k} : Set (RawCounterVertex k)) →
    d ∈ ({rawT1 k, rawT2 k} : Set (RawCounterVertex k)) →
    ∀ (P : (rawCounterGraph k).Walk a (rawRoot k hk)) (Q : (rawCounterGraph k).Walk c d),
      P.IsPath → Q.IsPath → P.support.Disjoint Q.support →
      rawT1 k ∉ P.support → rawT2 k ∉ P.support → ¬ HasNonZShortWalk k P Q →
        ∃ ha : a = rawS1 k, P.copy ha rfl = (rawLeftPath k hk).reverse

private lemma propB_two : PropB 2 := by
  intro hk a c d ha hc _ P Q hP _ hdisj _ ht2 _
  have hne : rawRoot 2 hk ≠ a := fun heq ↦
    rawRoot_notMem_Z hk (heq ▸ by rcases ha with rfl | rfl <;> simp)
  obtain ⟨y, hadj, R, hPrev⟩ := walk_cons_of_ne hne P.reverse
  have hy_adj := (rawCounterGraph_adj_root_iff hk).mp hadj
  rw [dite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))] at hy_adj
  have hy_sup : y ∈ P.support := by
    rw [← List.mem_reverse, ← Walk.support_reverse, hPrev]; simp
  have hy_s1 : y = rawS1 2 := hy_adj.resolve_right (fun hy ↦ ht2 (hy ▸ hy_sup))
  subst hy_s1
  have hc_s2 : c = rawS2 2 :=
    hc.resolve_left (fun h ↦ hdisj hy_sup (h ▸ Q.start_mem_support))
  have hs2_notP : rawS2 2 ∉ P.support := fun h ↦ hdisj h (hc_s2 ▸ Q.start_mem_support)
  have ha1 : a = rawS1 2 := ha.resolve_right (fun h ↦ hs2_notP (h ▸ P.start_mem_support))
  refine ⟨ha1, ?_⟩
  subst ha1
  have hR_nil : R.Nil := Walk.isPath_iff_nil.mp (hPrev ▸ hP.reverse).of_cons
  have hR_eq : R = Walk.nil := by cases hR_nil; rfl
  rw [hR_eq] at hPrev
  apply Walk.ext_support
  have hP_sup : P.support = [rawS1 2, rawRoot 2 hk] := by
    simpa using congrArg (fun w ↦ w.support.reverse) hPrev
  have hL_sup : (rawLeftPath 2 hk).support = [rawRoot 2 hk, rawS1 2] := by
    rw [rawLeftPath_def, Walk.support_copy, rawLeftSpineFrom_zero, Walk.support_cons,
      Walk.support_nil, rawRoot_def, rawS1_def]
  rw [Walk.support_copy, hP_sup, Walk.support_reverse, hL_sup]; rfl

private lemma propB_imp_propA_of_root_mem {k : ℕ} (hk : 2 ≤ k) (hB : PropB k)
    {a b c d : RawCounterVertex k}
    (ha : a ∈ ({rawS1 k, rawS2 k} : Set (RawCounterVertex k)))
    (hb : b ∈ ({rawT1 k, rawT2 k} : Set (RawCounterVertex k)))
    (hc : c ∈ ({rawS1 k, rawS2 k} : Set (RawCounterVertex k)))
    (hd : d ∈ ({rawT1 k, rawT2 k} : Set (RawCounterVertex k)))
    (P : (rawCounterGraph k).Walk a b) (Q : (rawCounterGraph k).Walk c d)
    (hP : P.IsPath) (hQ : Q.IsPath) (hdisj : P.support.Disjoint Q.support)
    (hno : ¬ HasNonZShortWalk k P Q)
    (hr : rawRoot k hk ∈ P.support) :
    ∃ (ha1 : a = rawS1 k) (hb2 : b = rawT2 k), P.copy ha1 hb2 = rawTreeSpine k hk := by
  classical
  let r := rawRoot k hk
  let P₁ := P.takeUntil r hr
  let P₂ := P.dropUntil r hr
  have hspec : P₁.append P₂ = P := P.take_spec hr
  have hP₁_sub : P₁.support ⊆ P.support := P.support_takeUntil_subset_support hr
  have hP₂_sub : P₂.support ⊆ P.support := P.support_dropUntil_subset_support hr
  have hdisj1 : P₁.support.Disjoint Q.support := disjoint_mono hP₁_sub (List.Subset.refl _) hdisj
  have hdisj2 : P₂.support.Disjoint Q.support := disjoint_mono hP₂_sub (List.Subset.refl _) hdisj
  have hno1 : ¬ HasNonZShortWalk k P₁ Q := fun h ↦ hno (h.of_support_subset_left hP₁_sub)
  have hno2 : ¬ HasNonZShortWalk k P₂ Q := fun h ↦ hno (h.of_support_subset_left hP₂_sub)
  have hP_app_path : (P₁.append P₂).IsPath := hspec ▸ hP
  have hb_ne_r : b ≠ r := fun h ↦ rawRoot_notMem_Z hk (by
    change b = rawRoot k hk at h; rw [← h]; rcases hb with rfl | rfl <;> simp)
  have ha_ne_r : a ≠ r := fun h ↦ rawRoot_notMem_Z hk (by
    change a = rawRoot k hk at h; rw [← h]; rcases ha with rfl | rfl <;> simp)
  have hb_not1 : b ∉ P₁.support := fun h ↦
    hP_app_path.ne_of_mem_support_of_append hb_ne_r h P₂.end_mem_support rfl
  have ha_not2 : a ∉ P₂.support := fun h ↦
    hP_app_path.ne_of_mem_support_of_append ha_ne_r P₁.start_mem_support h rfl
  have hT_not1 := notMem_of_pair (S := (· ∈ P₁.support)) hb hd
    (fun h ↦ hdisj P.end_mem_support (h ▸ Q.end_mem_support))
    hb_not1 (fun h ↦ hdisj1 h Q.end_mem_support)
  have hS_not2 := notMem_of_pair (S := (· ∈ P₂.support)) ha hc
    (fun h ↦ hdisj P.start_mem_support (h ▸ Q.start_mem_support))
    ha_not2 (fun h ↦ hdisj2 h Q.start_mem_support)
  obtain ⟨ha1, hP₁_eq⟩ :=
    hB hk ha hc hd P₁ Q (hP.takeUntil hr) hQ hdisj1 hT_not1.1 hT_not1.2 hno1
  let flip := rawGraphFlip k
  let P₂' : (rawCounterGraph k).Walk (flip b) r :=
    (P₂.reverse.map flip.toHom).copy rfl (rawGraphFlip_root hk)
  let Q' : (rawCounterGraph k).Walk (flip d) (flip c) := Q.reverse.map flip.toHom
  have hfb : flip b ∈ ({rawS1 k, rawS2 k} : Set (RawCounterVertex k)) := by
    rcases hb with rfl | rfl
    · exact Or.inr (rawGraphFlip_t1 k)
    · exact Or.inl (rawGraphFlip_t2 k)
  have hfd : flip d ∈ ({rawS1 k, rawS2 k} : Set (RawCounterVertex k)) := by
    rcases hd with rfl | rfl
    · exact Or.inr (rawGraphFlip_t1 k)
    · exact Or.inl (rawGraphFlip_t2 k)
  have hfc : flip c ∈ ({rawT1 k, rawT2 k} : Set (RawCounterVertex k)) := by
    rcases hc with rfl | rfl
    · exact Or.inr (rawGraphFlip_s1 k)
    · exact Or.inl (rawGraphFlip_s2 k)
  have hdisj2' : P₂'.support.Disjoint Q'.support := by
    rw [List.disjoint_left]
    intro x hxP hxQ
    simp only [P₂', Q', Walk.support_copy, Walk.support_map, Walk.support_reverse,
      List.mem_map, List.mem_reverse] at hxP hxQ
    obtain ⟨u, hu, rfl⟩ := hxP
    obtain ⟨v, hv, huv⟩ := hxQ
    exact hdisj2 hu ((flip.injective huv) ▸ hv)
  have hmem_flip : ∀ {z : RawCounterVertex k}, flip z ∈ P₂'.support → z ∈ P₂.support :=
    fun {z} hmem ↦ by
      simp only [P₂', Walk.support_copy, Walk.support_map, Walk.support_reverse,
        List.mem_map, List.mem_reverse] at hmem
      obtain ⟨u, hu, hu_eq⟩ := hmem
      have hinv := congrArg flip hu_eq
      change flip (flip u) = flip (flip z) at hinv
      rw [rawGraphFlip_involutive, rawGraphFlip_involutive] at hinv
      exact hinv ▸ hu
  have ht1_not2' : rawT1 k ∉ P₂'.support := fun h ↦
    hS_not2.2 (hmem_flip (by simpa [flip, rawGraphFlip_s2] using h))
  have ht2_not2' : rawT2 k ∉ P₂'.support := fun h ↦
    hS_not2.1 (hmem_flip (by simpa [flip, rawGraphFlip_s1] using h))
  have hno2' : ¬ HasNonZShortWalk k P₂' Q' := fun h ↦ by
    rw [hasNonZShortWalk_copy_left] at h
    exact hno2 ((h.of_map_flip).reverse_left.reverse_right.of_support_subset_left (by simp)
      |>.of_support_subset_right (by simp))
  obtain ⟨hfb_eq, hP₂'_eq⟩ := hB hk hfb hfd hfc P₂' Q'
    (by rw [Walk.isPath_copy]; exact (hP.dropUntil hr).reverse.map flip.injective)
    (hQ.reverse.map flip.injective) hdisj2' ht1_not2' ht2_not2' hno2'
  obtain ⟨hb2, hP₂_eq⟩ := eq_rawRightPath_of_flipped_copy hk hfb_eq hP₂'_eq
  refine ⟨ha1, hb2, ?_⟩
  subst ha1 hb2
  apply Walk.ext_support
  have hsup1 := congrArg Walk.support hP₁_eq
  have hsup2 := congrArg Walk.support hP₂_eq
  rw [Walk.support_copy, Walk.support_reverse] at hsup1
  rw [Walk.support_copy] at hsup2
  rw [Walk.support_copy, ← hspec, Walk.support_append, hsup1, hsup2, rawTreeSpine_def,
    Walk.support_append, Walk.support_reverse]

private lemma mem_support_rawS2_two_of_notMem_root {u v : RawCounterVertex 2}
    (hu : u ∈ ({rawS1 2, rawS2 2} : Set (RawCounterVertex 2)))
    (hv : v ∈ ({rawT1 2, rawT2 2} : Set (RawCounterVertex 2)))
    (w : (rawCounterGraph 2).Walk u v) (hroot : rawRoot 2 (by decide) ∉ w.support) :
    rawS2 2 ∈ w.support := by
  let pred : RawCounterVertex 2 → Prop := fun x ↦ x = rawS1 2 ∨ x = rawS2 2
  have hv_not : ¬ pred v := fun h ↦ (rawS_disjoint_rawT (by decide : 2 ≤ 2)).ne_of_mem h hv rfl
  obtain ⟨a, b, q₁, hadj, q₂, hde, ha, hb, _⟩ := walk_first_crossing pred w hu hv_not
  have ha_sup : a ∈ w.support := by rw [hde, Walk.mem_support_append_iff]; exact Or.inl (by simp)
  have hb_sup : b ∈ w.support := by rw [hde, Walk.mem_support_append_iff]; exact Or.inr (by simp)
  have hb_inr : ∃ j : Fin (2 ^ (2 - 1) + 2), b = Sum.inr j := by
    rcases b with ⟨⟨d, hd⟩, ⟨i, hi⟩⟩ | j
    · exfalso; apply hroot
      have hd0 : d = 0 := by omega
      subst hd0
      have hpow : 2 ^ 0 = 1 := rfl
      have hi0 : i = 0 := by rw [hpow] at hi; omega
      subst hi0
      exact hb_sup
    · exact ⟨j, rfl⟩
  obtain ⟨j, rfl⟩ := hb_inr
  rcases ha with rfl | rfl
  · exfalso; apply hb
    rw [rawS1_def, rawCounterGraph_adj_inr_inr] at hadj
    have hj1 : 1 = j.1 := by simpa using hadj
    exact Or.inr (by rw [rawS2_def]; exact congrArg Sum.inr (Fin.ext (by simp [hj1.symm])))
  · exact ha_sup

private lemma propA_two_of_propB_two (hB : PropB 2) : PropA 2 := by
  intro hk a b c d ha hb hc hd P Q hP hQ hdisj hno
  by_cases hrP : rawRoot 2 hk ∈ P.support
  · exact Or.inl (propB_imp_propA_of_root_mem hk hB ha hb hc hd P Q hP hQ hdisj hno hrP)
  · by_cases hrQ : rawRoot 2 hk ∈ Q.support
    · exact Or.inr (propB_imp_propA_of_root_mem hk hB hc hd ha hb Q P hQ hP hdisj.symm
        (fun h ↦ hno h.symm) hrQ)
    · exact False.elim (hdisj (mem_support_rawS2_two_of_notMem_root ha hb P hrP)
        (mem_support_rawS2_two_of_notMem_root hc hd Q hrQ))

private lemma apply_propA_left {k : ℕ} (hk : 2 ≤ k) (hA : PropA k)
    {u xP v xQ : RawCounterVertex (k + 1)}
    (hu : u ∈ ({rawS1 (k + 1), rawS2 (k + 1)} : Set (RawCounterVertex (k + 1))))
    (hxP : xP ∈ ({rawQ1 (k + 1), rawQ2 (k + 1)} : Set (RawCounterVertex (k + 1))))
    (hv : v ∈ ({rawS1 (k + 1), rawS2 (k + 1)} : Set (RawCounterVertex (k + 1))))
    (hxQ : xQ ∈ ({rawQ1 (k + 1), rawQ2 (k + 1)} : Set (RawCounterVertex (k + 1))))
    (Psub : (rawCounterGraph (k + 1)).Walk u xP)
    (Qsub : (rawCounterGraph (k + 1)).Walk v xQ)
    (hPsub : Psub.IsPath) (hQsub : Qsub.IsPath)
    (hdisj : Psub.support.Disjoint Qsub.support)
    (hno : ¬ HasNonZShortWalk (k + 1) Psub Qsub)
    (hPin : ∀ z ∈ Psub.support, z ∈ Set.range (rawSubtreeEmbed (k + 1) 1 (by omega) 0))
    (hQin : ∀ z ∈ Qsub.support, z ∈ Set.range (rawSubtreeEmbed (k + 1) 1 (by omega) 0)) :
    (xP = rawQ2 (k + 1) ∧ rawA1 (k + 1) (by omega) ∈ Psub.support) ∨
      (xQ = rawQ2 (k + 1) ∧ rawA1 (k + 1) (by omega) ∈ Qsub.support) := by
  obtain ⟨u', hu', hu_eq⟩ := mem_left_pullback_start hk hu
  obtain ⟨xP', hxP', hxP_eq⟩ := mem_left_pullback_end hk hxP
  obtain ⟨v', hv', hv_eq⟩ := mem_left_pullback_start hk hv
  obtain ⟨xQ', hxQ', hxQ_eq⟩ := mem_left_pullback_end hk hxQ
  obtain ⟨P', Q', hP', hQ', hdisj', hno', hP'_sup, hQ'_sup, _⟩ :=
    pullback_disjoint_pair hk 0 hu_eq hxP_eq hv_eq hxQ_eq Psub Qsub hPsub hQsub hdisj hno hPin hQin
  rcases hA hk hu' hxP' hv' hxQ' P' Q' hP' hQ' hdisj' hno' with
    ⟨_, hb, hspine⟩ | ⟨_, hd, hspine⟩
  · left
    have hrt : rawRoot k hk ∈ P'.support := by
      have := rawRoot_mem_rawTreeSpine_support hk; rwa [← hspine, Walk.support_copy] at this
    refine ⟨?_, ?_⟩
    · calc xP = rawSubtreeEmbed (k + 1) 1 (by omega) 0 (rawT2 k) := hb ▸ hxP_eq.symm
        _ = rawQ2 (k + 1) := rawSubtreeEmbed_left_t2 (by omega)
    · have h1 := (hP'_sup (rawRoot k hk)).mp hrt
      rwa [show rawSubtreeEmbed (k + 1) 1 (by omega) 0 (rawRoot k hk) =
        rawA1 (k + 1) (by omega) from rawSubtreeEmbed_left_root (by omega)] at h1
  · right
    have hrt : rawRoot k hk ∈ Q'.support := by
      have := rawRoot_mem_rawTreeSpine_support hk; rwa [← hspine, Walk.support_copy] at this
    refine ⟨?_, ?_⟩
    · calc xQ = rawSubtreeEmbed (k + 1) 1 (by omega) 0 (rawT2 k) := hd ▸ hxQ_eq.symm
        _ = rawQ2 (k + 1) := rawSubtreeEmbed_left_t2 (by omega)
    · have h1 := (hQ'_sup (rawRoot k hk)).mp hrt
      rwa [show rawSubtreeEmbed (k + 1) 1 (by omega) 0 (rawRoot k hk) =
        rawA1 (k + 1) (by omega) from rawSubtreeEmbed_left_root (by omega)] at h1

private lemma apply_propA_right {k : ℕ} (hk : 2 ≤ k) (hA : PropA k)
    {xP b xQ d : RawCounterVertex (k + 1)}
    (hxP : xP ∈ ({rawQ1 (k + 1), rawQ2 (k + 1)} : Set (RawCounterVertex (k + 1))))
    (hb : b ∈ ({rawT1 (k + 1), rawT2 (k + 1)} : Set (RawCounterVertex (k + 1))))
    (hxQ : xQ ∈ ({rawQ1 (k + 1), rawQ2 (k + 1)} : Set (RawCounterVertex (k + 1))))
    (hd : d ∈ ({rawT1 (k + 1), rawT2 (k + 1)} : Set (RawCounterVertex (k + 1))))
    (Psub : (rawCounterGraph (k + 1)).Walk xP b)
    (Qsub : (rawCounterGraph (k + 1)).Walk xQ d)
    (hPsub : Psub.IsPath) (hQsub : Qsub.IsPath)
    (hdisj : Psub.support.Disjoint Qsub.support)
    (hno : ¬ HasNonZShortWalk (k + 1) Psub Qsub)
    (hPin : ∀ z ∈ Psub.support, z ∈ Set.range (rawSubtreeEmbed (k + 1) 1 (by omega) 1))
    (hQin : ∀ z ∈ Qsub.support, z ∈ Set.range (rawSubtreeEmbed (k + 1) 1 (by omega) 1)) :
    (xP = rawQ1 (k + 1) ∧ rawA2 (k + 1) (by omega) ∈ Psub.support) ∨
      (xQ = rawQ1 (k + 1) ∧ rawA2 (k + 1) (by omega) ∈ Qsub.support) := by
  obtain ⟨xP', hxP', hxP_eq⟩ := mem_right_pullback_start hk hxP
  obtain ⟨b', hb', hb_eq⟩ := mem_right_pullback_end hk hb
  obtain ⟨xQ', hxQ', hxQ_eq⟩ := mem_right_pullback_start hk hxQ
  obtain ⟨d', hd', hd_eq⟩ := mem_right_pullback_end hk hd
  obtain ⟨P', Q', hP', hQ', hdisj', hno', hP'_sup, hQ'_sup, _⟩ :=
    pullback_disjoint_pair hk 1 hxP_eq hb_eq hxQ_eq hd_eq Psub Qsub hPsub hQsub hdisj hno hPin hQin
  rcases hA hk hxP' hb' hxQ' hd' P' Q' hP' hQ' hdisj' hno' with
    ⟨ha, _, hspine⟩ | ⟨hc, _, hspine⟩
  · left
    have hrt : rawRoot k hk ∈ P'.support := by
      have := rawRoot_mem_rawTreeSpine_support hk; rwa [← hspine, Walk.support_copy] at this
    refine ⟨?_, ?_⟩
    · calc xP = rawSubtreeEmbed (k + 1) 1 (by omega) 1 (rawS1 k) := ha ▸ hxP_eq.symm
        _ = rawQ1 (k + 1) := rawSubtreeEmbed_right_s1 (by omega)
    · have h1 := (hP'_sup (rawRoot k hk)).mp hrt
      rwa [show rawSubtreeEmbed (k + 1) 1 (by omega) 1 (rawRoot k hk) =
        rawA2 (k + 1) (by omega) from rawSubtreeEmbed_right_root (by omega)] at h1
  · right
    have hrt : rawRoot k hk ∈ Q'.support := by
      have := rawRoot_mem_rawTreeSpine_support hk; rwa [← hspine, Walk.support_copy] at this
    refine ⟨?_, ?_⟩
    · calc xQ = rawSubtreeEmbed (k + 1) 1 (by omega) 1 (rawS1 k) := hc ▸ hxQ_eq.symm
        _ = rawQ1 (k + 1) := rawSubtreeEmbed_right_s1 (by omega)
    · have h1 := (hQ'_sup (rawRoot k hk)).mp hrt
      rwa [show rawSubtreeEmbed (k + 1) 1 (by omega) 1 (rawRoot k hk) =
        rawA2 (k + 1) (by omega) from rawSubtreeEmbed_right_root (by omega)] at h1

private lemma apply_propB_right_contradiction {k : ℕ} (hk : 2 ≤ k) (hB : PropB k)
    {d : RawCounterVertex (k + 1)}
    (hd : d ∈ ({rawT1 (k + 1), rawT2 (k + 1)} : Set (RawCounterVertex (k + 1))))
    (Psub : (rawCounterGraph (k + 1)).Walk (rawQ2 (k + 1)) (rawA2 (k + 1) (by omega)))
    (Qsub : (rawCounterGraph (k + 1)).Walk (rawQ1 (k + 1)) d)
    (hPsub : Psub.IsPath) (hQsub : Qsub.IsPath)
    (hdisj : Psub.support.Disjoint Qsub.support)
    (ht1 : rawT1 (k + 1) ∉ Psub.support) (ht2 : rawT2 (k + 1) ∉ Psub.support)
    (hno : ¬ HasNonZShortWalk (k + 1) Psub Qsub)
    (hPin : ∀ z ∈ Psub.support, z ∈ Set.range (rawSubtreeEmbed (k + 1) 1 (by omega) 1))
    (hQin : ∀ z ∈ Qsub.support, z ∈ Set.range (rawSubtreeEmbed (k + 1) 1 (by omega) 1)) :
    False := by
  obtain ⟨d', hd', hd_eq⟩ := mem_right_pullback_end hk hd
  obtain ⟨P', Q', hP', hQ', hdisj', hno', hP'_sup, _, _⟩ :=
    pullback_disjoint_pair hk 1
      (rawSubtreeEmbed_right_s2 (k := k + 1) (by omega))
      (rawSubtreeEmbed_right_root (k := k + 1) (by omega))
      (rawSubtreeEmbed_right_s1 (k := k + 1) (by omega))
      hd_eq Psub Qsub hPsub hQsub hdisj hno hPin hQin
  have ht1' : rawT1 k ∉ P'.support := fun h ↦ by
    have hmem := (hP'_sup (rawT1 k)).mp h
    rw [show rawSubtreeEmbed (k + 1) 1 (by omega) 1 (rawT1 k) = rawT1 (k + 1) from
      rawSubtreeEmbed_right_t1 (by omega)] at hmem
    exact ht1 hmem
  have ht2' : rawT2 k ∉ P'.support := fun h ↦ by
    have hmem := (hP'_sup (rawT2 k)).mp h
    rw [show rawSubtreeEmbed (k + 1) 1 (by omega) 1 (rawT2 k) = rawT2 (k + 1) from
      rawSubtreeEmbed_right_t2 (by omega)] at hmem
    exact ht2 hmem
  obtain ⟨hcontra, _⟩ := hB hk (Or.inr rfl) (Or.inl rfl) hd' P' Q' hP' hQ' hdisj' ht1' ht2' hno'
  exact rawS1_ne_rawS2 k hcontra.symm

private lemma apply_propB_left {k : ℕ} (hk : 2 ≤ k) (hB : PropB k)
    {a c xQ : RawCounterVertex (k + 1)}
    (ha : a ∈ ({rawS1 (k + 1), rawS2 (k + 1)} : Set (RawCounterVertex (k + 1))))
    (hc : c ∈ ({rawS1 (k + 1), rawS2 (k + 1)} : Set (RawCounterVertex (k + 1))))
    (hxQ : xQ ∈ ({rawQ1 (k + 1), rawQ2 (k + 1)} : Set (RawCounterVertex (k + 1))))
    (Psub : (rawCounterGraph (k + 1)).Walk a (rawA1 (k + 1) (by omega)))
    (Qsub : (rawCounterGraph (k + 1)).Walk c xQ)
    (hPsub : Psub.IsPath) (hQsub : Qsub.IsPath)
    (hdisj : Psub.support.Disjoint Qsub.support)
    (hq1 : rawQ1 (k + 1) ∉ Psub.support) (hq2 : rawQ2 (k + 1) ∉ Psub.support)
    (hno : ¬ HasNonZShortWalk (k + 1) Psub Qsub)
    (hPin : ∀ z ∈ Psub.support, z ∈ Set.range (rawSubtreeEmbed (k + 1) 1 (by omega) 0))
    (hQin : ∀ z ∈ Qsub.support, z ∈ Set.range (rawSubtreeEmbed (k + 1) 1 (by omega) 0)) :
    a = rawS1 (k + 1) ∧
      Psub.support =
        (rawLeftPath k hk).support.reverse.map (rawSubtreeEmbed (k + 1) 1 (by omega) 0) := by
  obtain ⟨a', ha', ha_eq⟩ := mem_left_pullback_start hk ha
  obtain ⟨c', hc', hc_eq⟩ := mem_left_pullback_start hk hc
  obtain ⟨xQ', hxQ', hxQ_eq⟩ := mem_left_pullback_end hk hxQ
  obtain ⟨P', Q', hP', hQ', hdisj', hno', hP'_sup, _, hP'_map⟩ :=
    pullback_disjoint_pair hk 0 ha_eq (rawSubtreeEmbed_left_root (k := k + 1) (by omega))
      hc_eq hxQ_eq Psub Qsub hPsub hQsub hdisj hno hPin hQin
  have ht1' : rawT1 k ∉ P'.support := fun h ↦ by
    have hmem := (hP'_sup (rawT1 k)).mp h
    rw [show rawSubtreeEmbed (k + 1) 1 (by omega) 0 (rawT1 k) = rawQ1 (k + 1) from
      rawSubtreeEmbed_left_t1 (by omega)] at hmem
    exact hq1 hmem
  have ht2' : rawT2 k ∉ P'.support := fun h ↦ by
    have hmem := (hP'_sup (rawT2 k)).mp h
    rw [show rawSubtreeEmbed (k + 1) 1 (by omega) 0 (rawT2 k) = rawQ2 (k + 1) from
      rawSubtreeEmbed_left_t2 (by omega)] at hmem
    exact hq2 hmem
  obtain ⟨ha', hP'_eq⟩ := hB hk ha' hc' hxQ' P' Q' hP' hQ' hdisj' ht1' ht2' hno'
  refine ⟨?_, ?_⟩
  · calc a = rawSubtreeEmbed (k + 1) 1 (by omega) 0 (rawS1 k) := ha' ▸ ha_eq.symm
      _ = rawS1 (k + 1) := rawSubtreeEmbed_left_s1 (by omega)
  · have hsup := congrArg Walk.support hP'_eq
    rw [Walk.support_copy, Walk.support_reverse] at hsup
    rw [← hP'_map, hsup]

private lemma propB_succ_left {k : ℕ} (hk : 2 ≤ k) (hA : PropA k) (hB : PropB k)
    {a c d xQ : RawCounterVertex (k + 1)}
    (ha : a ∈ ({rawS1 (k + 1), rawS2 (k + 1)} : Set (RawCounterVertex (k + 1))))
    (hc : c ∈ ({rawS1 (k + 1), rawS2 (k + 1)} : Set (RawCounterVertex (k + 1))))
    (hxQ : xQ ∈ ({rawQ1 (k + 1), rawQ2 (k + 1)} : Set (RawCounterVertex (k + 1))))
    {P : (rawCounterGraph (k + 1)).Walk a (rawRoot (k + 1) (by omega))}
    {P' : (rawCounterGraph (k + 1)).Walk a (rawA1 (k + 1) (by omega))}
    {Q : (rawCounterGraph (k + 1)).Walk c d} {Q_L : (rawCounterGraph (k + 1)).Walk c xQ}
    (hadj : (rawCounterGraph (k + 1)).Adj (rawA1 (k + 1) (by omega)) (rawRoot (k + 1) (by omega)))
    (hP_eq : P = P'.concat hadj) (hP' : P'.IsPath) (hQL_path : Q_L.IsPath)
    (hP'_sub : P'.support ⊆ P.support) (hQL_sup : Q_L.support ⊆ Q.support)
    (hdisj : P.support.Disjoint Q.support) (hno : ¬ HasNonZShortWalk (k + 1) P Q)
    (hroot_notP' : rawRoot (k + 1) (by omega) ∉ P'.support)
    (hQL_in : ∀ z ∈ Q_L.support, z ∈ Set.range (rawSubtreeEmbed (k + 1) 1 (by omega) 0)) :
    ∃ ha1 : a = rawS1 (k + 1), P.copy ha1 rfl = (rawLeftPath (k + 1) (by omega)).reverse := by
  classical
  have ha_inL := mem_range_left_of_S (by omega) ha
  have ha1_notQ : rawA1 (k + 1) (by omega) ∉ Q.support :=
    fun h ↦ hdisj (hP'_sub P'.end_mem_support) h
  have hP'_inL : ∀ v ∈ P'.support, v ∈ Set.range (rawSubtreeEmbed (k + 1) 1 (by omega) 0) := by
    intro v hv
    by_contra hv_notL
    let P_v := P'.takeUntil v hv
    have hPv_sub : P_v.support ⊆ P'.support := P'.support_takeUntil_subset_support hv
    have hv_ne_a1 : rawA1 (k + 1) (by omega) ≠ v := fun h ↦
      hv_notL (h ▸ ⟨rawRoot k hk, rawSubtreeEmbed_left_root (by omega)⟩)
    have ha1_notPv : rawA1 (k + 1) (by omega) ∉ P_v.support :=
      Walk.endpoint_notMem_support_takeUntil hP' hv hv_ne_a1
    obtain ⟨xP, hxP_mem, P_L, hPL_sub, hPL_in⟩ :=
      first_crossing_rawSubtreeEmbed_left (k := k + 1) (by omega) P_v ha_inL hv_notL
        (fun h ↦ hroot_notP' (hPv_sub h))
    have hPL_sup : P_L.support ⊆ P.support :=
      fun z hz ↦ hP'_sub (hPv_sub (hPL_sub.support_subset hz))
    rcases apply_propA_left hk hA ha hxP_mem hc hxQ P_L Q_L
        (Walk.isPath_of_isSubwalk hPL_sub (hP'.takeUntil hv)) hQL_path
        (disjoint_mono hPL_sup hQL_sup hdisj)
        (fun h ↦ hno ((h.of_support_subset_left hPL_sup).of_support_subset_right hQL_sup))
        hPL_in hQL_in with ⟨_, ha1_in⟩ | ⟨_, ha1_in⟩
    · exact ha1_notPv (hPL_sub.support_subset ha1_in)
    · exact ha1_notQ (hQL_sup ha1_in)
  have hq_notP' : ∀ q ∈ ({rawQ1 (k + 1), rawQ2 (k + 1)} : Set (RawCounterVertex (k + 1))),
      q ∉ P'.support := fun q hq_mem hq_sup ↦ by
    let P_q := P'.takeUntil q hq_sup
    have hPq_sub : P_q.support ⊆ P'.support := P'.support_takeUntil_subset_support hq_sup
    have hq_ne_a1 : rawA1 (k + 1) (by omega) ≠ q := fun h ↦
      rawA1_notMem_Z (by omega : 3 ≤ k + 1) (by rw [h]; rcases hq_mem with rfl | rfl <;> simp)
    have ha1_notPq : rawA1 (k + 1) (by omega) ∉ P_q.support :=
      Walk.endpoint_notMem_support_takeUntil hP' hq_sup hq_ne_a1
    have hPq_sup : P_q.support ⊆ P.support := fun z hz ↦ hP'_sub (hPq_sub hz)
    rcases apply_propA_left hk hA ha hq_mem hc hxQ P_q Q_L (hP'.takeUntil hq_sup) hQL_path
        (disjoint_mono hPq_sup hQL_sup hdisj)
        (fun h ↦ hno ((h.of_support_subset_left hPq_sup).of_support_subset_right hQL_sup))
        (fun z hz ↦ hP'_inL z (hPq_sub hz)) hQL_in with ⟨_, ha1_in⟩ | ⟨_, ha1_in⟩
    · exact ha1_notPq ha1_in
    · exact ha1_notQ (hQL_sup ha1_in)
  obtain ⟨ha1, hP'_sup_eq⟩ := apply_propB_left hk hB ha hc hxQ P' Q_L hP' hQL_path
    (disjoint_mono hP'_sub hQL_sup hdisj)
    (hq_notP' _ (Or.inl rfl)) (hq_notP' _ (Or.inr rfl))
    (fun h ↦ hno ((h.of_support_subset_left hP'_sub).of_support_subset_right hQL_sup))
    hP'_inL hQL_in
  refine ⟨ha1, ?_⟩
  subst ha1
  apply Walk.ext_support
  rw [Walk.support_copy, hP_eq, Walk.support_concat, hP'_sup_eq, Walk.support_reverse,
    support_rawLeftPath_succ hk]
  simp [List.reverse_cons]

private lemma propB_succ_right_absurd {k : ℕ} (hk : 2 ≤ k) (hA : PropA k) (hB : PropB k)
    {a c d xQ : RawCounterVertex (k + 1)}
    (ha : a ∈ ({rawS1 (k + 1), rawS2 (k + 1)} : Set (RawCounterVertex (k + 1))))
    (hc : c ∈ ({rawS1 (k + 1), rawS2 (k + 1)} : Set (RawCounterVertex (k + 1))))
    (hd : d ∈ ({rawT1 (k + 1), rawT2 (k + 1)} : Set (RawCounterVertex (k + 1))))
    (hxQ : xQ ∈ ({rawQ1 (k + 1), rawQ2 (k + 1)} : Set (RawCounterVertex (k + 1))))
    {P : (rawCounterGraph (k + 1)).Walk a (rawRoot (k + 1) (by omega))}
    {P' : (rawCounterGraph (k + 1)).Walk a (rawA2 (k + 1) (by omega))}
    {Q : (rawCounterGraph (k + 1)).Walk c d} {Q_L : (rawCounterGraph (k + 1)).Walk c xQ}
    (hP' : P'.IsPath) (hQ : Q.IsPath) (hQL_path : Q_L.IsPath)
    (hP'_sub : P'.support ⊆ P.support) (hQL_sup : Q_L.support ⊆ Q.support)
    (hdisj : P.support.Disjoint Q.support)
    (ht1 : rawT1 (k + 1) ∉ P.support) (ht2 : rawT2 (k + 1) ∉ P.support)
    (hno : ¬ HasNonZShortWalk (k + 1) P Q)
    (hroot_notP' : rawRoot (k + 1) (by omega) ∉ P'.support)
    (hroot_notQ : rawRoot (k + 1) (by omega) ∉ Q.support)
    (hQL_in : ∀ z ∈ Q_L.support, z ∈ Set.range (rawSubtreeEmbed (k + 1) 1 (by omega) 0)) :
    False := by
  obtain ⟨xP1, hxP1_mem, P_L, hPL_sub, hPL_in⟩ :=
    first_crossing_rawSubtreeEmbed_left (k := k + 1) (by omega) P'
      (mem_range_left_of_S (by omega) ha) (rawA2_notMem_range_left (by omega)) hroot_notP'
  have hPL_sup : P_L.support ⊆ P.support := fun z hz ↦ hP'_sub (hPL_sub.support_subset hz)
  have hq2_inP' : rawQ2 (k + 1) ∈ P'.support := by
    rcases apply_propA_left hk hA ha hxP1_mem hc hxQ P_L Q_L
        (Walk.isPath_of_isSubwalk hPL_sub hP') hQL_path
        (disjoint_mono hPL_sup hQL_sup hdisj)
        (fun h ↦ hno ((h.of_support_subset_left hPL_sup).of_support_subset_right hQL_sup))
        hPL_in hQL_in with ⟨hxP1_q2, _⟩ | ⟨_, ha1_inQ⟩
    · exact hPL_sub.support_subset (hxP1_q2 ▸ P_L.end_mem_support)
    · exfalso; apply hno
      rw [hasNonZShortWalk_iff]
      refine ⟨rawRoot (k + 1) (by omega), P.end_mem_support, rawA1 (k + 1) (by omega),
        hQL_sup ha1_inQ, (rawCounterGraph_adj_root_a1 (by omega)).toWalk, by simp,
        fun e he z hz ↦ ?_⟩
      simp only [Adj.edges_toWalk, List.mem_singleton] at he
      subst he; rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> simp
  have hq1_inQ : rawQ1 (k + 1) ∈ Q.support := by
    have hxQ_q1 := hxQ.resolve_right
      (fun h ↦ hdisj (hP'_sub hq2_inP') (h ▸ hQL_sup Q_L.end_mem_support))
    exact hQL_sup (hxQ_q1 ▸ Q_L.end_mem_support)
  obtain ⟨xP2, hxP2_mem, P_R, hPR_sub, hPR_in⟩ :=
    last_crossing_rawSubtreeEmbed_right (k := k + 1) (by omega) P'
      (notMem_range_right_of_S (by omega) ha)
      ⟨rawRoot k hk, rawSubtreeEmbed_right_root (by omega)⟩ hroot_notP'
  obtain ⟨xQ2, hxQ2_mem, Q_R, hQR_sub, hQR_in⟩ :=
    last_crossing_rawSubtreeEmbed_right (k := k + 1) (by omega) Q
      (notMem_range_right_of_S (by omega) hc) (mem_range_right_of_T (by omega) hd) hroot_notQ
  have hPR_sup : P_R.support ⊆ P.support := fun z hz ↦ hP'_sub (hPR_sub.support_subset hz)
  have hQR_sup : Q_R.support ⊆ Q.support := hQR_sub.support_subset
  have hxP2_q2 : xP2 = rawQ2 (k + 1) := hxP2_mem.resolve_left
    (fun h ↦ hdisj (hPR_sup (h ▸ P_R.start_mem_support)) hq1_inQ)
  have hxQ2_q1 : xQ2 = rawQ1 (k + 1) := hxQ2_mem.resolve_right
    (fun h ↦ hdisj (hP'_sub hq2_inP') (hQR_sup (h ▸ Q_R.start_mem_support)))
  let P_R' := P_R.copy hxP2_q2 rfl
  let Q_R' := Q_R.copy hxQ2_q1 rfl
  have hPR'_sup : P_R'.support ⊆ P.support := by simpa [P_R'] using hPR_sup
  have hQR'_sup : Q_R'.support ⊆ Q.support := by simpa [Q_R'] using hQR_sup
  exact apply_propB_right_contradiction hk hB hd P_R' Q_R'
    (by simpa [P_R'] using Walk.isPath_of_isSubwalk hPR_sub hP')
    (by simpa [Q_R'] using Walk.isPath_of_isSubwalk hQR_sub hQ)
    (disjoint_mono hPR'_sup hQR'_sup hdisj)
    (fun h ↦ ht1 (hPR'_sup h)) (fun h ↦ ht2 (hPR'_sup h))
    (fun h ↦ hno ((h.of_support_subset_left hPR'_sup).of_support_subset_right hQR'_sup))
    (fun z hz ↦ hPR_in z (by simpa [P_R'] using hz))
    (fun z hz ↦ hQR_in z (by simpa [Q_R'] using hz))

private lemma propB_succ {k : ℕ} (hk : 2 ≤ k) (hA : PropA k) (hB : PropB k) : PropB (k + 1) := by
  intro hk3 a c d ha hc hd P Q hP hQ hdisj ht1 ht2 hno
  have hne : rawRoot (k + 1) hk3 ≠ a := fun heq ↦
    rawRoot_notMem_Z hk3 (heq ▸ by rcases ha with rfl | rfl <;> simp)
  obtain ⟨u, hadj, R, hPrev⟩ := walk_cons_of_ne hne P.reverse
  let P' : (rawCounterGraph (k + 1)).Walk a u := R.reverse
  have hP_eq : P = P'.concat hadj.symm := by
    rw [← Walk.reverse_reverse P, hPrev, Walk.reverse_cons, ← Walk.concat_eq_append]
  have hP'_path : P'.IsPath := (hPrev ▸ hP.reverse).of_cons.reverse
  have hP'_sub : P'.support ⊆ P.support := fun z hz ↦ by
    rw [hP_eq, Walk.support_concat]; simp [hz]
  have hroot_notP' : rawRoot (k + 1) hk3 ∉ P'.support := by
    have hpath := hP.reverse
    rw [hPrev, Walk.cons_isPath_iff] at hpath
    simpa [P', Walk.support_reverse] using hpath.2
  have hroot_notQ : rawRoot (k + 1) hk3 ∉ Q.support := fun h ↦ hdisj P.end_mem_support h
  have hu_adj := (rawCounterGraph_adj_root_iff hk3).mp hadj
  split_ifs at hu_adj with h3
  · obtain ⟨xQ, hxQ_mem, Q_L, hQL_sub, hQL_in⟩ :=
      first_crossing_rawSubtreeEmbed_left (k := k + 1) (by omega) Q
        (mem_range_left_of_S (by omega) hc) (notMem_range_left_of_T (by omega) hd) hroot_notQ
    rcases hu_adj with rfl | rfl
    · exact propB_succ_left hk hA hB ha hc hxQ_mem hadj.symm hP_eq hP'_path
        (Walk.isPath_of_isSubwalk hQL_sub hQ) hP'_sub hQL_sub.support_subset hdisj hno hroot_notP'
        hQL_in
    · exact False.elim (propB_succ_right_absurd hk hA hB ha hc hd hxQ_mem hP'_path hQ
        (Walk.isPath_of_isSubwalk hQL_sub hQ) hP'_sub hQL_sub.support_subset hdisj ht1 ht2 hno
        hroot_notP' hroot_notQ hQL_in)
  · exact absurd (by omega : 3 ≤ k + 1) h3

private lemma propA_succ_of_notMem_root {k : ℕ} (hk : 2 ≤ k) (hA : PropA k)
    {a b c d : RawCounterVertex (k + 1)}
    (ha : a ∈ ({rawS1 (k + 1), rawS2 (k + 1)} : Set (RawCounterVertex (k + 1))))
    (hb : b ∈ ({rawT1 (k + 1), rawT2 (k + 1)} : Set (RawCounterVertex (k + 1))))
    (hc : c ∈ ({rawS1 (k + 1), rawS2 (k + 1)} : Set (RawCounterVertex (k + 1))))
    (hd : d ∈ ({rawT1 (k + 1), rawT2 (k + 1)} : Set (RawCounterVertex (k + 1))))
    (P : (rawCounterGraph (k + 1)).Walk a b) (Q : (rawCounterGraph (k + 1)).Walk c d)
    (hP : P.IsPath) (hQ : Q.IsPath) (hdisj : P.support.Disjoint Q.support)
    (hno : ¬ HasNonZShortWalk (k + 1) P Q)
    (hrP : rawRoot (k + 1) (by omega) ∉ P.support)
    (hrQ : rawRoot (k + 1) (by omega) ∉ Q.support) : False := by
  obtain ⟨xP1, hxP1_mem, P_L, hPL_sub, hPL_in⟩ :=
    first_crossing_rawSubtreeEmbed_left (k := k + 1) (by omega) P
      (mem_range_left_of_S (by omega) ha) (notMem_range_left_of_T (by omega) hb) hrP
  obtain ⟨xQ1, hxQ1_mem, Q_L, hQL_sub, hQL_in⟩ :=
    first_crossing_rawSubtreeEmbed_left (k := k + 1) (by omega) Q
      (mem_range_left_of_S (by omega) hc) (notMem_range_left_of_T (by omega) hd) hrQ
  obtain ⟨xP2, hxP2_mem, P_R, hPR_sub, hPR_in⟩ :=
    last_crossing_rawSubtreeEmbed_right (k := k + 1) (by omega) P
      (notMem_range_right_of_S (by omega) ha) (mem_range_right_of_T (by omega) hb) hrP
  obtain ⟨xQ2, hxQ2_mem, Q_R, hQR_sub, hQR_in⟩ :=
    last_crossing_rawSubtreeEmbed_right (k := k + 1) (by omega) Q
      (notMem_range_right_of_S (by omega) hc) (mem_range_right_of_T (by omega) hd) hrQ
  have hL := apply_propA_left hk hA ha hxP1_mem hc hxQ1_mem P_L Q_L
    (Walk.isPath_of_isSubwalk hPL_sub hP) (Walk.isPath_of_isSubwalk hQL_sub hQ)
    (disjoint_mono hPL_sub.support_subset hQL_sub.support_subset hdisj)
    (fun h ↦ hno ((h.of_support_subset_left hPL_sub.support_subset).of_support_subset_right
      hQL_sub.support_subset))
    hPL_in hQL_in
  have hR := apply_propA_right hk hA hxP2_mem hb hxQ2_mem hd P_R Q_R
    (Walk.isPath_of_isSubwalk hPR_sub hP) (Walk.isPath_of_isSubwalk hQR_sub hQ)
    (disjoint_mono hPR_sub.support_subset hQR_sub.support_subset hdisj)
    (fun h ↦ hno ((h.of_support_subset_left hPR_sub.support_subset).of_support_subset_right
      hQR_sub.support_subset))
    hPR_in hQR_in
  have hbridge : ∀ {u₁ v₁ u₂ v₂ : RawCounterVertex (k + 1)}
      {W₁ : (rawCounterGraph (k + 1)).Walk u₁ v₁}
      {W₂ : (rawCounterGraph (k + 1)).Walk u₂ v₂},
      rawA1 (k + 1) (by omega) ∈ W₁.support →
      rawA2 (k + 1) (by omega) ∈ W₂.support →
      HasNonZShortWalk (k + 1) W₁ W₂ := fun ha1 ha2 ↦ by
    rw [hasNonZShortWalk_iff]
    refine ⟨rawA1 (k + 1) (by omega), ha1, rawA2 (k + 1) (by omega), ha2,
      Walk.cons (rawCounterGraph_adj_root_a1 (by omega)).symm
        (Walk.cons (rawCounterGraph_adj_root_a2 (by omega)) Walk.nil),
      le_rfl, fun e he z hz ↦ ?_⟩
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rw [Sym2.mem_iff] at hz <;> rcases hz with rfl | rfl <;> simp
  rcases hL with ⟨hxP1_q2, ha1_P⟩ | ⟨hxQ1_q2, ha1_Q⟩
  · have hq2_P : rawQ2 (k + 1) ∈ P.support := hPL_sub.support_subset (hxP1_q2 ▸ P_L.end_mem_support)
    have hxQ1_q1 := hxQ1_mem.resolve_right
      (fun h ↦ hdisj hq2_P (hQL_sub.support_subset (h ▸ Q_L.end_mem_support)))
    have hq1_Q : rawQ1 (k + 1) ∈ Q.support := hQL_sub.support_subset (hxQ1_q1 ▸ Q_L.end_mem_support)
    have hxP2_ne : xP2 ≠ rawQ1 (k + 1) :=
      fun h ↦ hdisj (hPR_sub.support_subset (h ▸ P_R.start_mem_support)) hq1_Q
    rcases hR with ⟨hxP2_q1, _⟩ | ⟨_, ha2_Q⟩
    · exact hxP2_ne hxP2_q1
    · exact hno (hbridge (hPL_sub.support_subset ha1_P) (hQR_sub.support_subset ha2_Q))
  · have hq2_Q : rawQ2 (k + 1) ∈ Q.support := hQL_sub.support_subset (hxQ1_q2 ▸ Q_L.end_mem_support)
    have hxP1_q1 := hxP1_mem.resolve_right
      (fun h ↦ hdisj (hPL_sub.support_subset (h ▸ P_L.end_mem_support)) hq2_Q)
    have hq1_P : rawQ1 (k + 1) ∈ P.support := hPL_sub.support_subset (hxP1_q1 ▸ P_L.end_mem_support)
    have hxQ2_ne : xQ2 ≠ rawQ1 (k + 1) :=
      fun h ↦ hdisj hq1_P (hQR_sub.support_subset (h ▸ Q_R.start_mem_support))
    rcases hR with ⟨_, ha2_P⟩ | ⟨hxQ2_q1, _⟩
    · exact hno (hbridge (hQL_sub.support_subset ha1_Q) (hPR_sub.support_subset ha2_P)).symm
    · exact hxQ2_ne hxQ2_q1

private lemma propA_and_propB : ∀ k : ℕ, 2 ≤ k → PropA k ∧ PropB k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact ⟨propA_two_of_propB_two propB_two, propB_two⟩
  | succ k hk ih =>
    have hB_succ : PropB (k + 1) := propB_succ hk ih.1 ih.2
    refine ⟨?_, hB_succ⟩
    intro hk3 a b c d ha hb hc hd P Q hP hQ hdisj hno
    by_cases hrP : rawRoot (k + 1) hk3 ∈ P.support
    · exact Or.inl (propB_imp_propA_of_root_mem hk3 hB_succ ha hb hc hd P Q hP hQ hdisj hno hrP)
    · by_cases hrQ : rawRoot (k + 1) hk3 ∈ Q.support
      · exact Or.inr (propB_imp_propA_of_root_mem hk3 hB_succ hc hd ha hb Q P hQ hP hdisj.symm
          (fun h ↦ hno h.symm) hrQ)
      · exact False.elim (propA_succ_of_notMem_root hk ih.1 ha hb hc hd P Q hP hQ hdisj hno hrP hrQ)

end MutualInduction

/-! ### 4. Main Disjoint-Paths Theorem (`\label{counterbetter}`) -/

section MainTheorem

/-- For every `2 ≤ k`, if `P` and `Q` are vertex-disjoint simple paths in `rawCounterGraph k`
between `{rawS1 k, rawS2 k}` and `{rawT1 k, rawT2 k}`, then either `HasNonZShortWalk k P Q` holds
(some vertices of `P` and `Q` are joined by a walk of length at most `2` avoiding `rawCounterZ k`),
or one of `P` and `Q` equals `rawTreeSpine k hk` (up to endpoint copy). -/
theorem rawCounterGraph_disjoint_paths_or_nonZ_shortWalk {k : ℕ} (hk : 2 ≤ k)
    {a b c d : RawCounterVertex k}
    (ha : a ∈ ({rawS1 k, rawS2 k} : Set (RawCounterVertex k)))
    (hb : b ∈ ({rawT1 k, rawT2 k} : Set (RawCounterVertex k)))
    (hc : c ∈ ({rawS1 k, rawS2 k} : Set (RawCounterVertex k)))
    (hd : d ∈ ({rawT1 k, rawT2 k} : Set (RawCounterVertex k)))
    (P : (rawCounterGraph k).Walk a b) (Q : (rawCounterGraph k).Walk c d)
    (hP : P.IsPath) (hQ : Q.IsPath) (hdisj : P.support.Disjoint Q.support) :
    HasNonZShortWalk k P Q ∨
      (∃ (ha1 : a = rawS1 k) (hb2 : b = rawT2 k), P.copy ha1 hb2 = rawTreeSpine k hk) ∨
      (∃ (hc1 : c = rawS1 k) (hd2 : d = rawT2 k), Q.copy hc1 hd2 = rawTreeSpine k hk) := by
  rw [or_iff_not_imp_left]
  intro hno
  exact (propA_and_propB k hk).1 hk ha hb hc hd P Q hP hQ hdisj hno

end MainTheorem

/-! ### 5. Non-Vacuity and Sharpness Witnesses (`k = 2` and `k = 3`) -/

section Witnesses

/-- Non-vacuity and negative `HasNonZShortWalk` witness at `k = 2`: `rawTreeSpine 2` and the edge
`rawS2 2 — rawT1 2` are vertex-disjoint simple paths in the nontrivial graph `rawCounterGraph 2`
with `¬ HasNonZShortWalk 2 P Q`, realizing the `rawTreeSpine` branch of
`rawCounterGraph_disjoint_paths_or_nonZ_shortWalk`. -/
theorem rawCounterGraph_disjoint_paths_witness_two :
    Nontrivial (RawCounterVertex 2) ∧
      ∃ (P : (rawCounterGraph 2).Walk (rawS1 2) (rawT2 2))
        (Q : (rawCounterGraph 2).Walk (rawS2 2) (rawT1 2)),
        P.IsPath ∧ Q.IsPath ∧ P.support.Disjoint Q.support ∧
          ¬ HasNonZShortWalk 2 P Q ∧ P = rawTreeSpine 2 (by decide) := by
  have hnt : Nontrivial (RawCounterVertex 2) := ⟨⟨rawS1 2, rawS2 2, rawS1_ne_rawS2 2⟩⟩
  let P := rawTreeSpine 2 (by decide)
  have hq_adj : (rawCounterGraph 2).Adj (rawS2 2) (rawT1 2) := by
    rw [rawS2_def, rawT1_def, rawCounterGraph_adj_inr_inr]; exact Or.inl rfl
  let Q := hq_adj.toWalk
  have hP : P.IsPath := rawTreeSpine_isPath (by decide)
  have hQ : Q.IsPath := hq_adj.isPath_toWalk
  have hdisj : P.support.Disjoint Q.support := by
    rw [List.disjoint_right]
    intro x hxQ hxP
    have hxZ : x ∈ rawCounterZ 2 := by
      simp only [Q, Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hxQ
      rcases hxQ with rfl | rfl <;> simp
    simp only [Q, Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hxQ
    rcases rawTreeSpine_mem_Z_iff (by decide : 2 ≤ 2) hxP hxZ with rfl | rfl <;>
      rcases hxQ with h | h
    · exact rawS1_ne_rawS2 2 h
    · exact (rawS_disjoint_rawT (by decide : 2 ≤ 2)).ne_of_mem (Or.inl rfl) (Or.inl rfl) h
    · exact (rawS_disjoint_rawT (by decide : 2 ≤ 2)).ne_of_mem (Or.inr rfl) (Or.inr rfl) h.symm
    · exact rawT1_ne_rawT2 2 h.symm
  have hno : ¬ HasNonZShortWalk 2 P Q := by
    intro h
    obtain ⟨_, _, q, hq, hstep⟩ := h.exists_nonZ_adj_or_two_step hdisj
    have hqZ : q ∈ rawCounterZ 2 := by
      simp only [Q, Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp
    rcases hstep with ⟨_, _, hnq⟩ | ⟨z, _, _, _, _, hnq⟩ <;> exact hnq hqZ
  exact ⟨hnt, P, Q, hP, hQ, hdisj, hno, rfl⟩

/-- Non-vacuity and positive `HasNonZShortWalk` witness at `k = 3`: the disjoint simple paths
`s₁ — a₁ — q₂ — t₁` and `s₂ — q₁ — a₂ — t₂` in the nontrivial graph `rawCounterGraph 3` satisfy
`HasNonZShortWalk 3 P Q` via `a₁ — r — a₂` (and satisfy `exists_nonZ_adj_or_two_step`). -/
theorem rawCounterGraph_hasNonZShortWalk_witness_three :
    Nontrivial (RawCounterVertex 3) ∧
      ∃ (P : (rawCounterGraph 3).Walk (rawS1 3) (rawT1 3))
        (Q : (rawCounterGraph 3).Walk (rawS2 3) (rawT2 3)),
        P.IsPath ∧ Q.IsPath ∧ P.support.Disjoint Q.support ∧ HasNonZShortWalk 3 P Q ∧
          (∃ p ∈ P.support, ∃ q ∈ Q.support, ∃ z : RawCounterVertex 3,
            (rawCounterGraph 3).Adj p z ∧ (rawCounterGraph 3).Adj z q ∧
              p ∉ rawCounterZ 3 ∧ z ∉ rawCounterZ 3 ∧ q ∉ rawCounterZ 3) := by
  have hnt : Nontrivial (RawCounterVertex 3) := ⟨⟨rawS1 3, rawS2 3, rawS1_ne_rawS2 3⟩⟩
  have h_s1_a1 : (rawCounterGraph 3).Adj (rawS1 3) (rawA1 3 (by decide)) := by
    rw [rawS1_def, rawA1_def, rawCounterGraph_adj_inr_inl]; exact ⟨by decide, Or.inl rfl⟩
  have h_a1_q2 : (rawCounterGraph 3).Adj (rawA1 3 (by decide)) (rawQ2 3) := by
    rw [rawA1_def, rawQ2_def, rawCounterGraph_adj_inl_inr]; exact ⟨by decide, Or.inr rfl⟩
  have h_q2_t1 : (rawCounterGraph 3).Adj (rawQ2 3) (rawT1 3) := by
    rw [rawQ2_def, rawT1_def, rawCounterGraph_adj_inr_inr]; exact Or.inl rfl
  have h_s2_q1 : (rawCounterGraph 3).Adj (rawS2 3) (rawQ1 3) := by
    rw [rawS2_def, rawQ1_def, rawCounterGraph_adj_inr_inr]; exact Or.inl rfl
  have h_q1_a2 : (rawCounterGraph 3).Adj (rawQ1 3) (rawA2 3 (by decide)) := by
    rw [rawQ1_def, rawA2_def, rawCounterGraph_adj_inr_inl]; exact ⟨by decide, Or.inl rfl⟩
  have h_a2_t2 : (rawCounterGraph 3).Adj (rawA2 3 (by decide)) (rawT2 3) := by
    rw [rawA2_def, rawT2_def, rawCounterGraph_adj_inl_inr]; exact ⟨by decide, Or.inr rfl⟩
  let P : (rawCounterGraph 3).Walk (rawS1 3) (rawT1 3) :=
    Walk.cons h_s1_a1 (Walk.cons h_a1_q2 (Walk.cons h_q2_t1 Walk.nil))
  let Q : (rawCounterGraph 3).Walk (rawS2 3) (rawT2 3) :=
    Walk.cons h_s2_q1 (Walk.cons h_q1_a2 (Walk.cons h_a2_t2 Walk.nil))
  have hP_sup : P.support = [rawS1 3, rawA1 3 (by decide), rawQ2 3, rawT1 3] := rfl
  have hQ_sup : Q.support = [rawS2 3, rawQ1 3, rawA2 3 (by decide), rawT2 3] := rfl
  have hP : P.IsPath := by
    rw [Walk.isPath_def, hP_sup]
    simp only [rawS1_def, rawA1_def, rawQ2_def, rawT1_def]
    decide
  have hQ : Q.IsPath := by
    rw [Walk.isPath_def, hQ_sup]
    simp only [rawS2_def, rawQ1_def, rawA2_def, rawT2_def]
    decide
  have hdisj : P.support.Disjoint Q.support := by
    rw [hP_sup, hQ_sup, List.disjoint_left]
    simp only [rawS1_def, rawA1_def, rawQ2_def, rawT1_def, rawS2_def, rawQ1_def,
      rawA2_def, rawT2_def, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl) (h | h | h | h) <;> simp [Fin.ext_iff] at h
  have hw : HasNonZShortWalk 3 P Q := by
    rw [hasNonZShortWalk_iff]
    refine ⟨rawA1 3 (by decide), by simp [P], rawA2 3 (by decide), by simp [Q],
      Walk.cons (rawCounterGraph_adj_root_a1 (by decide)).symm
        (Walk.cons (rawCounterGraph_adj_root_a2 (by decide)) Walk.nil),
      le_rfl, fun e he z hz ↦ ?_⟩
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rw [Sym2.mem_iff] at hz <;> rcases hz with rfl | rfl <;> simp
  obtain ⟨p, hp, q, hq, hstep⟩ := hw.exists_nonZ_adj_or_two_step hdisj
  rcases hstep with ⟨hadj, hpZ, hqZ⟩ | htwo
  · exfalso
    have hp_eq : p = rawA1 3 (by decide) := by
      simp only [P, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> first | rfl | exact False.elim (hpZ (by simp))
    have hq_eq : q = rawA2 3 (by decide) := by
      simp only [Q, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> first | rfl | exact False.elim (hqZ (by simp))
    subst hp_eq hq_eq
    rw [rawA1_def, rawA2_def, rawCounterGraph_adj_inl_inl] at hadj
    simp at hadj
  · exact ⟨hnt, P, Q, hP, hQ, hdisj, hw, p, hp, q, hq, htwo⟩

end Witnesses

end Papers.arxiv_2401_06685
