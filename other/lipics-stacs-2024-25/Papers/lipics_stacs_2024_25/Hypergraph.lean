module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tameem Choudhury and Karteek Sreenivasaiah,
   "Depth-3 Circuit Lower Bounds for $k$-OV", lipics-stacs-2024-25, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2024.25. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2024_25.Prelims
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $k$-Partite Hypergraph Sunflower Lemma

This module formalizes the hypergraph combinatorics of Section 3.4 of
"Depth-3 Circuit Lower Bounds for $k$-OV" (`lipics-stacs-2024-25`):

* **Lemma 20 (`exists_disjoint_or_high_degree`):** Every non-empty $k$-partite hypergraph
  ($k \ge 2$) with $m$ hyperedges contains either more than $t$ pairwise vertex-disjoint
  hyperedges or a vertex of degree strictly exceeding $\lfloor m / (k t) \rfloor$.
  We also record explicit boundary witnesses (`lemma20_counterexample_empty` for $m = 0$,
  `lemma20_counterexample_k_one` for $k = 1$).
* **Lemma 21 (`exists_kPartite_sunflower`):** Every finite $k$-partite hypergraph ($k \ge 2$)
  with more than $k! t^k / 2$ hyperedges ($t \ge 1$) contains a subset $S$ of more than $t$
  hyperedges forming a coordinate-wise sunflower: in each part $V_i$, either all hyperedges in
  $S$ share a single vertex, or no two hyperedges in $S$ share a vertex (and the two cases are
  mutually exclusive). Proved by induction on $k$, with base case $k = 2$ via Proposition 10
  (Kőnig's theorem) and inductive step via Lemma 20.
-/

public section

namespace Papers.lipics_stacs_2024_25

open Finset

/-! ### $k$-Partite Hypergraph Definitions -/

/-- Two hyperedges in a $k$-partite hypergraph are vertex-disjoint if they differ in every part. -/
@[expose] def PairwiseVertexDisjoint {k : ℕ} {V : Fin k → Type*}
    (S : Finset ((i : Fin k) → V i)) : Prop :=
  ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → ∀ i : Fin k, e₁ i ≠ e₂ i

/-- The degree of a vertex `u : V i` in a $k$-partite hypergraph `E`. -/
@[expose] def vertexDegree {k : ℕ} {V : Fin k → Type*} [∀ i, DecidableEq (V i)]
    (E : Finset ((i : Fin k) → V i)) (i : Fin k) (u : V i) : ℕ :=
  (E.filter fun e => e i = u).card

/-- Coordinate-wise sunflower condition for a set `S` of hyperedges in a $k$-partite hypergraph:
in each part `i : Fin k`, either all edges in `S` agree at `i`, or all edges in `S` are
pairwise distinct at `i`. -/
@[expose] def IsKPartiteSunflower {k : ℕ} {V : Fin k → Type*}
    (S : Finset ((i : Fin k) → V i)) : Prop :=
  ∀ i : Fin k,
    (∃ u : V i, ∀ e ∈ S, e i = u) ∨
    (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → e₁ i ≠ e₂ i)

/-- When `2 ≤ S.card`, the two cases in `IsKPartiteSunflower` are mutually exclusive in every
part `i : Fin k`. -/
theorem IsKPartiteSunflower.xor_of_two_le_card {k : ℕ} {V : Fin k → Type*}
    {S : Finset ((i : Fin k) → V i)} (hS : IsKPartiteSunflower S) (hcard : 2 ≤ S.card)
    (i : Fin k) :
    ((∃ u : V i, ∀ e ∈ S, e i = u) ∧ ¬ (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → e₁ i ≠ e₂ i)) ∨
    ((¬ ∃ u : V i, ∀ e ∈ S, e i = u) ∧ (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → e₁ i ≠ e₂ i)) := by
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  rcases hS i with hsame | hdiff
  · refine Or.inl ⟨hsame, fun hd => ?_⟩
    obtain ⟨u, hu⟩ := hsame
    exact hd e₁ he₁ e₂ he₂ hne ((hu e₁ he₁).trans (hu e₂ he₂).symm)
  · refine Or.inr ⟨fun ⟨u, hu⟩ => ?_, hdiff⟩
    exact hdiff e₁ he₁ e₂ he₂ hne ((hu e₁ he₁).trans (hu e₂ he₂).symm)

/-! ### Lemma 20: Disjoint Hyperedges or High-Degree Vertex -/

/-- **Lemma 20.** Let $G$ be a non-empty $k$-partite hypergraph ($k \ge 2$) with $m$ hyperedges.
Then for all $t \ge 1$, either $G$ has more than $t$ pairwise vertex-disjoint hyperedges, or some
vertex has degree strictly greater than $\lfloor m / (k t) \rfloor$. -/
theorem exists_disjoint_or_high_degree {k t : ℕ} {V : Fin k → Type*}
    [∀ i, DecidableEq (V i)] (hk : 2 ≤ k) (ht : 1 ≤ t)
    (E : Finset ((i : Fin k) → V i)) (hE : E.Nonempty) :
    (∃ S ⊆ E, t < S.card ∧ PairwiseVertexDisjoint S) ∨
    (∃ (i : Fin k) (u : V i), E.card / (k * t) < vertexDegree E i u) := by
  classical
  let matchings : Finset (Finset ((i : Fin k) → V i)) :=
    E.powerset.filter fun S => PairwiseVertexDisjoint S
  have hMne : matchings.Nonempty := by
    obtain ⟨e₀, he₀⟩ := hE
    refine ⟨{e₀}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.singleton_subset_iff.mpr he₀), ?_⟩⟩
    intro e₁ he₁ e₂ he₂ hne
    rw [Finset.mem_singleton.mp he₁, Finset.mem_singleton.mp he₂] at hne
    exact absurd rfl hne
  obtain ⟨S, hSM, hSmax⟩ := Finset.exists_max_image matchings Finset.card hMne
  have hSE : S ⊆ E := Finset.mem_powerset.mp (Finset.mem_filter.mp hSM).1
  have hSdisj : PairwiseVertexDisjoint S := (Finset.mem_filter.mp hSM).2
  have hSpos : 1 ≤ S.card := by
    obtain ⟨e₀, he₀⟩ := hE
    have hmem : ({e₀} : Finset _) ∈ matchings := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.singleton_subset_iff.mpr he₀), ?_⟩
      intro e₁ he₁ e₂ he₂ hne
      rw [Finset.mem_singleton.mp he₁, Finset.mem_singleton.mp he₂] at hne
      exact absurd rfl hne
    simpa using hSmax {e₀} hmem
  by_cases hbig : t < S.card
  · exact Or.inl ⟨S, hSE, hbig, hSdisj⟩
  · push Not at hbig
    right
    -- Define the set of vertices covered by the maximum matching `S`.
    let edgeVerts : ((i : Fin k) → V i) → Finset (Σ i : Fin k, V i) :=
      fun e => Finset.univ.image fun i => ⟨i, e i⟩
    let VS : Finset (Σ i : Fin k, V i) := S.biUnion edgeVerts
    have hcard_edgeVerts : ∀ e, (edgeVerts e).card = k := fun e => by
      rw [Finset.card_image_of_injective]
      · simp
      · intro i j hij
        exact congrArg Sigma.fst hij
    have hdisj_edgeVerts : (S : Set _).PairwiseDisjoint edgeVerts := by
      intro e₁ he₁ e₂ he₂ hne
      change Disjoint (edgeVerts e₁) (edgeVerts e₂)
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [edgeVerts, Finset.mem_image, Finset.mem_univ, true_and] at hp₁ hp₂
      obtain ⟨i₁, rfl⟩ := hp₁
      obtain ⟨i₂, hi₂⟩ := hp₂
      have hi : i₂ = i₁ := congrArg Sigma.fst hi₂
      subst hi
      have hval : e₂ i₂ = e₁ i₂ := eq_of_heq (Sigma.mk.inj_iff.mp hi₂).2
      exact hSdisj e₁ he₁ e₂ he₂ hne i₂ hval.symm
    have hVScard : VS.card = S.card * k := by
      rw [Finset.card_biUnion hdisj_edgeVerts]
      simp [hcard_edgeVerts]
    -- Double-count incidences between `VS` and `E`.
    have hdouble : ∑ p ∈ VS, vertexDegree E p.1 p.2 =
        ∑ e ∈ E, (VS.filter fun p => e p.1 = p.2).card := by
      simp only [vertexDegree, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
    -- Every edge in `S` contributes `k` incidences with `VS`.
    have hS_contrib : ∀ e ∈ S, k ≤ (VS.filter fun p => e p.1 = p.2).card := by
      intro e he
      have hsub : edgeVerts e ⊆ VS.filter fun p => e p.1 = p.2 := by
        intro p hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨e, he, hp⟩, ?_⟩
        simp only [edgeVerts, Finset.mem_image, Finset.mem_univ, true_and] at hp
        obtain ⟨i, rfl⟩ := hp
        rfl
      calc k = (edgeVerts e).card := (hcard_edgeVerts e).symm
        _ ≤ (VS.filter fun p => e p.1 = p.2).card := Finset.card_le_card hsub
    -- Every edge in `E \ S` intersects `VS` by maximality of `S`.
    have hE_sdiff_contrib : ∀ e ∈ E \ S, 1 ≤ (VS.filter fun p => e p.1 = p.2).card := by
      intro e he
      obtain ⟨heE, heS⟩ := Finset.mem_sdiff.mp he
      have hnot : insert e S ∉ matchings := by
        intro hmem
        have hle := hSmax (insert e S) hmem
        rw [Finset.card_insert_of_notMem heS] at hle
        omega
      have hnotdisj : ¬ PairwiseVertexDisjoint (insert e S) := by
        intro hd
        apply hnot
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.insert_subset_iff.mpr ⟨heE, hSE⟩), hd⟩
      unfold PairwiseVertexDisjoint at hnotdisj
      push Not at hnotdisj
      obtain ⟨e₁, he₁, e₂, he₂, hne, i, heq⟩ := hnotdisj
      have hshare : ∃ e' ∈ S, e i = e' i := by
        rcases Finset.mem_insert.mp he₁ with rfl | h1S
        · rcases Finset.mem_insert.mp he₂ with rfl | h2S
          · exact absurd rfl hne
          · exact ⟨e₂, h2S, heq⟩
        · rcases Finset.mem_insert.mp he₂ with rfl | h2S
          · exact ⟨e₁, h1S, heq.symm⟩
          · exact absurd heq (hSdisj e₁ h1S e₂ h2S hne i)
      obtain ⟨e', he'S, he'eq⟩ := hshare
      have hp : (⟨i, e i⟩ : Σ j : Fin k, V j) ∈ VS.filter fun p => e p.1 = p.2 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨e', he'S, ?_⟩, rfl⟩
        simp only [edgeVerts, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨i, by rw [he'eq]⟩
      exact Finset.card_pos.mpr ⟨_, hp⟩
    -- Combine the lower bound on the sum of degrees over `VS`.
    have hsum_ge : S.card * k + (E.card - S.card) ≤ ∑ p ∈ VS, vertexDegree E p.1 p.2 := by
      rw [hdouble, ← Finset.sum_sdiff hSE]
      have h1 : S.card * k ≤ ∑ e ∈ S, (VS.filter fun p => e p.1 = p.2).card := by
        calc S.card * k = ∑ _e ∈ S, k := by simp
          _ ≤ ∑ e ∈ S, (VS.filter fun p => e p.1 = p.2).card := Finset.sum_le_sum hS_contrib
      have h2 : (E \ S).card ≤ ∑ e ∈ E \ S, (VS.filter fun p => e p.1 = p.2).card := by
        calc (E \ S).card = ∑ _e ∈ E \ S, 1 := by simp
          _ ≤ ∑ e ∈ E \ S, (VS.filter fun p => e p.1 = p.2).card :=
            Finset.sum_le_sum hE_sdiff_contrib
      rw [Finset.card_sdiff_of_subset hSE] at h2
      omega
    -- Derive existence of a vertex in `VS` with degree `> E.card / (k * t)`.
    by_contra hall
    push Not at hall
    set q := E.card / (k * t)
    have hsum_le : ∑ p ∈ VS, vertexDegree E p.1 p.2 ≤ S.card * k * q := by
      calc ∑ p ∈ VS, vertexDegree E p.1 p.2
          ≤ ∑ _p ∈ VS, q := Finset.sum_le_sum fun p _ => hall p.1 p.2
        _ = VS.card * q := by simp
        _ = S.card * k * q := by rw [hVScard]
    have hSEcard : S.card ≤ E.card := Finset.card_le_card hSE
    have hqmul : k * t * q ≤ E.card := Nat.mul_div_le E.card (k * t)
    rcases Nat.eq_zero_or_pos q with hq0 | hqpos
    · rw [hq0, mul_zero] at hsum_le
      nlinarith
    · have hk1 : S.card * k = S.card + S.card * (k - 1) := by
        have hkm : k = 1 + (k - 1) := by omega
        calc S.card * k = S.card * (1 + (k - 1)) := by rw [← hkm]
          _ = S.card + S.card * (k - 1) := by ring
      have h1 : E.card + S.card * (k - 1) ≤ S.card * k * q := by omega
      have h2 : S.card * k * q - S.card * (k - 1) = S.card * (k * q - (k - 1)) := by
        rw [mul_assoc]
        exact (Nat.mul_sub_left_distrib S.card (k * q) (k - 1)).symm
      have h3 : S.card * (k * q - (k - 1)) ≤ t * (k * q - (k - 1)) :=
        Nat.mul_le_mul_right _ hbig
      have h4 : t * (k * q - (k - 1)) = k * t * q - t * (k - 1) := by
        rw [Nat.mul_sub_left_distrib t (k * q) (k - 1)]
        congr 1
        ring
      have h5 : 1 ≤ t * (k - 1) := Nat.mul_pos ht (by omega)
      have h6 : k - 1 ≤ k * q := by nlinarith
      have h7 : S.card * (k - 1) ≤ S.card * (k * q) := Nat.mul_le_mul_left _ h6
      have h8 : t * (k - 1) ≤ k * t * q := by nlinarith
      omega

/-- Boundary witness for Lemma 20: when $m = 0$ (empty edge set), neither (i) nor (ii) holds. -/
theorem lemma20_counterexample_empty :
    let E : Finset (Fin 2 → Fin 1) := ∅
    ¬ (∃ S ⊆ E, 1 < S.card ∧ PairwiseVertexDisjoint S) ∧
    ¬ (∃ (i : Fin 2) (u : Fin 1), E.card / (2 * 1) < vertexDegree E i u) := by
  constructor
  · rintro ⟨S, hSE, hcard, -⟩
    have hS0 : S.card = 0 := by
      have := Finset.subset_empty.mp hSE
      simp [this]
    omega
  · rintro ⟨i, u, hdeg⟩
    simp [vertexDegree] at hdeg

/-- Boundary witness for Lemma 20: when $k = 1$, $t = 2$, and $m = 2$, neither (i) nor (ii)
holds (since $\lfloor m / (k t) \rfloor = 1$ equals the maximum degree). -/
theorem lemma20_counterexample_k_one :
    let E : Finset (Fin 1 → Fin 2) := Finset.univ
    E.card = 2 ∧
    ¬ (∃ S ⊆ E, 2 < S.card ∧ PairwiseVertexDisjoint S) ∧
    ¬ (∃ (i : Fin 1) (u : Fin 2), E.card / (1 * 2) < vertexDegree E i u) := by
  refine ⟨by decide, ?_, ?_⟩
  · rintro ⟨S, hSE, hcard, -⟩
    have hle : S.card ≤ (Finset.univ : Finset (Fin 1 → Fin 2)).card := Finset.card_le_card hSE
    have h2 : (Finset.univ : Finset (Fin 1 → Fin 2)).card = 2 := by decide
    omega
  · rintro ⟨i, u, hdeg⟩
    fin_cases i
    fin_cases u
    · revert hdeg; decide
    · revert hdeg; decide

/-! ### Lemma 21: $k$-Partite Hypergraph Sunflower Lemma -/

/-- Base case ($k = 2$) of Lemma 21 via Proposition 10 (Kőnig's theorem): any bipartite graph
with more than $t^2$ edges contains either a matching of size $> t$ or a vertex of degree $> t$,
yielding a coordinate-wise sunflower of size $> t$. -/
theorem exists_bipartite_sunflower {t : ℕ} {V : Fin 2 → Type*}
    [∀ i, Finite (V i)]
    (E : Finset ((i : Fin 2) → V i)) (hE : t ^ 2 < E.card) :
    ∃ S ⊆ E, t < S.card ∧ IsKPartiteSunflower S := by
  classical
  -- Transport `E` to a bipartite adjacency predicate `G : V 0 × V 1 → Bool`.
  let toPair : ((i : Fin 2) → V i) → V 0 × V 1 := fun e => (e 0, e 1)
  have htoPair_inj : Function.Injective toPair := by
    intro e₁ e₂ h
    funext i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  let E_pair : Finset (V 0 × V 1) := E.image toPair
  have hE_pair_card : E_pair.card = E.card := Finset.card_image_of_injective E htoPair_inj
  let G : V 0 × V 1 → Bool := fun p => decide (p ∈ E_pair)
  obtain ⟨M, C, hMmax, hCmin, hMC⟩ := konig_bipartite_matching_vertexCover G
  have hM : Cslib.Algorithms.Lean.MaxFlow.IsMatching G M := hMmax.1
  have hC : Cslib.Algorithms.Lean.MaxFlow.IsVertexCover G C := hCmin.1
  let fromPair : V 0 × V 1 → ((i : Fin 2) → V i) := fun p i =>
    match i with
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2
  have hfrom_to : ∀ e, fromPair (toPair e) = e := fun e => by
    funext i
    fin_cases i <;> rfl
  have hto_from : ∀ p, toPair (fromPair p) = p := fun p => by
    rcases p with ⟨u, v⟩
    rfl
  have hfrom_inj : Function.Injective fromPair := by
    intro p₁ p₂ h
    have := congrArg toPair h
    simpa [hto_from] using this
  by_cases hMbig : t < M.card
  · -- Case 1: Matching of size `> t`.
    refine ⟨M.image fromPair, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨p, hpM, rfl⟩ := Finset.mem_image.mp he
      have hpE : p ∈ E_pair := by
        have hGp := hM.1 p hpM
        simpa [G] using hGp
      obtain ⟨e', he'E, he'p⟩ := Finset.mem_image.mp hpE
      rw [← he'p, hfrom_to]
      exact he'E
    · rwa [Finset.card_image_of_injective _ hfrom_inj]
    · intro i
      right
      intro e₁ he₁ e₂ he₂ hne heq
      obtain ⟨p₁, hp₁M, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨p₂, hp₂M, rfl⟩ := Finset.mem_image.mp he₂
      apply hne
      congr 1
      fin_cases i
      · have hf : p₁.1 = p₂.1 := heq
        exact Prod.ext hf (hM.2.1 p₁.1 p₁.2 p₂.2 hp₁M (hf ▸ hp₂M))
      · have hs : p₁.2 = p₂.2 := heq
        exact Prod.ext (hM.2.2 p₁.1 p₂.1 p₁.2 hp₁M (hs ▸ hp₂M)) hs
  · -- Case 2: `M.card ≤ t`, so `C.size ≤ t`, hence some cover vertex has degree `> t`.
    push Not at hMbig
    have hCsize : C.size ≤ t := hMC ▸ hMbig
    have hcover : E_pair.card ≤
        (∑ u ∈ C.left, (E_pair.filter fun p => p.1 = u).card) +
        (∑ v ∈ C.right, (E_pair.filter fun p => p.2 = v).card) := by
      have hsub : E_pair ⊆ (C.left.biUnion fun u => E_pair.filter fun p => p.1 = u) ∪
          (C.right.biUnion fun v => E_pair.filter fun p => p.2 = v) := by
        intro p hp
        have hGp : G p = true := by simp [G, hp]
        rcases hC p.1 p.2 hGp with hu | hv
        · exact Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨p.1, hu, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨p.2, hv, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩)
      calc E_pair.card
          ≤ ((C.left.biUnion fun u => E_pair.filter fun p => p.1 = u) ∪
              (C.right.biUnion fun v => E_pair.filter fun p => p.2 = v)).card :=
            Finset.card_le_card hsub
        _ ≤ (C.left.biUnion fun u => E_pair.filter fun p => p.1 = u).card +
              (C.right.biUnion fun v => E_pair.filter fun p => p.2 = v).card :=
            Finset.card_union_le _ _
        _ ≤ (∑ u ∈ C.left, (E_pair.filter fun p => p.1 = u).card) +
              (∑ v ∈ C.right, (E_pair.filter fun p => p.2 = v).card) :=
            Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
    have hex : (∃ u ∈ C.left, t < (E_pair.filter fun p => p.1 = u).card) ∨
        (∃ v ∈ C.right, t < (E_pair.filter fun p => p.2 = v).card) := by
      by_contra hno
      push Not at hno
      obtain ⟨hl, hr⟩ := hno
      have h1 : ∑ u ∈ C.left, (E_pair.filter fun p => p.1 = u).card ≤ C.left.card * t :=
        (Finset.sum_le_sum hl).trans (by simp)
      have h2 : ∑ v ∈ C.right, (E_pair.filter fun p => p.2 = v).card ≤ C.right.card * t :=
        (Finset.sum_le_sum hr).trans (by simp)
      have hCdef : C.left.card + C.right.card = C.size := rfl
      have hmul : C.left.card * t + C.right.card * t ≤ t ^ 2 := by
        calc C.left.card * t + C.right.card * t = (C.left.card + C.right.card) * t := by ring
          _ = C.size * t := by rw [hCdef]
          _ ≤ t * t := Nat.mul_le_mul_right t hCsize
          _ = t ^ 2 := by ring
      omega
    rcases hex with ⟨u, -, hu⟩ | ⟨v, -, hv⟩
    · -- High-degree vertex `u : V 0` in part 0.
      refine ⟨E.filter fun e => e 0 = u, Finset.filter_subset _ _, ?_, ?_⟩
      · have hcard_eq : (E.filter fun e => e 0 = u).card =
            (E_pair.filter fun p => p.1 = u).card := by
          rw [← Finset.card_image_of_injective _ htoPair_inj]
          congr 1
          ext p
          simp only [Finset.mem_image, Finset.mem_filter, E_pair]
          constructor
          · rintro ⟨e, ⟨heE, he0⟩, rfl⟩
            exact ⟨⟨e, heE, rfl⟩, he0⟩
          · rintro ⟨⟨e, heE, rfl⟩, hp1⟩
            exact ⟨e, ⟨heE, hp1⟩, rfl⟩
        omega
      · intro i
        fin_cases i
        · left
          exact ⟨u, fun e he => (Finset.mem_filter.mp he).2⟩
        · right
          intro e₁ he₁ e₂ he₂ hne h1
          apply hne
          funext j
          fin_cases j
          · exact (Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm
          · exact h1
    · -- High-degree vertex `v : V 1` in part 1.
      refine ⟨E.filter fun e => e 1 = v, Finset.filter_subset _ _, ?_, ?_⟩
      · have hcard_eq : (E.filter fun e => e 1 = v).card =
            (E_pair.filter fun p => p.2 = v).card := by
          rw [← Finset.card_image_of_injective _ htoPair_inj]
          congr 1
          ext p
          simp only [Finset.mem_image, Finset.mem_filter, E_pair]
          constructor
          · rintro ⟨e, ⟨heE, he1⟩, rfl⟩
            exact ⟨⟨e, heE, rfl⟩, he1⟩
          · rintro ⟨⟨e, heE, rfl⟩, hp2⟩
            exact ⟨e, ⟨heE, hp2⟩, rfl⟩
        omega
      · intro i
        fin_cases i
        · right
          intro e₁ he₁ e₂ he₂ hne h0
          apply hne
          funext j
          fin_cases j
          · exact h0
          · exact (Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm
        · left
          exact ⟨v, fun e he => (Finset.mem_filter.mp he).2⟩

/-- Helper arithmetic for Lemma 21's inductive step: when `2 ≤ k` and `1 ≤ t`,
`(k + 1)! * t ^ (k + 1) / 2 < m` implies `k! * t ^ k / 2 ≤ m / ((k + 1) * t)`. -/
private theorem half_factorial_pow_le_div {k t m : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t)
    (hm : (k + 1).factorial * t ^ (k + 1) / 2 < m) :
    k.factorial * t ^ k / 2 ≤ m / ((k + 1) * t) := by
  have heven : 2 ∣ k.factorial := Nat.dvd_factorial (by omega) hk
  obtain ⟨r, hr⟩ := heven
  have h1 : (k + 1).factorial * t ^ (k + 1) = 2 * ((k + 1) * t * (r * t ^ k)) := by
    rw [Nat.factorial_succ, pow_succ, hr]
    ring
  have h2 : k.factorial * t ^ k / 2 = r * t ^ k := by
    rw [hr, mul_assoc, Nat.mul_div_right _ (by omega)]
  rw [h1, Nat.mul_div_right _ (by omega)] at hm
  rw [h2, Nat.le_div_iff_mul_le (by positivity)]
  calc r * t ^ k * ((k + 1) * t) = (k + 1) * t * (r * t ^ k) := by ring
    _ ≤ m := hm.le

/-- **Lemma 21.** Let $k \ge 2$ and $t \ge 1$, and let $G = (V_1 \cup \dots \cup V_k, E)$ be a
finite $k$-partite hypergraph with $|E| > k! t^k / 2$. Then there exists a subset $S \subseteq E$
with $|S| > t$ forming a coordinate-wise sunflower (and since $|S| \ge 2$, the two cases in each
part $V_i$ are mutually exclusive). -/
theorem exists_kPartite_sunflower {k t : ℕ} {V : Fin k → Type*}
    [∀ i, Finite (V i)]
    (hk : 2 ≤ k) (ht : 1 ≤ t)
    (E : Finset ((i : Fin k) → V i)) (hE : k.factorial * t ^ k / 2 < E.card) :
    ∃ S ⊆ E, t < S.card ∧ IsKPartiteSunflower S := by
  classical
  induction k with
  | zero => omega
  | succ k' ih =>
    by_cases hk2 : k' + 1 = 2
    · have hk1 : k' = 1 := by omega
      subst hk1
      have hE' : t ^ 2 < E.card := by
        simpa [Nat.factorial] using hE
      exact exists_bipartite_sunflower E hE'
    · have hk' : 2 ≤ k' := by omega
      have hEne : E.Nonempty := Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt hE)
      rcases exists_disjoint_or_high_degree hk ht E hEne with
        ⟨S, hSE, hScard, hSdisj⟩ | ⟨z, u, hdeg⟩
      · exact ⟨S, hSE, hScard, fun i => Or.inr fun e₁ he₁ e₂ he₂ hne => hSdisj e₁ he₁ e₂ he₂ hne i⟩
      · -- Restrict to hyperedges incident to `u : V z`, then project out coordinate `z`.
        let Sz : Finset ((i : Fin (k' + 1)) → V i) := E.filter fun e => e z = u
        let proj : ((i : Fin (k' + 1)) → V i) → ((j : Fin k') → V (z.succAbove j)) :=
          fun e j => e (z.succAbove j)
        have hproj_injOn : Set.InjOn proj (Sz : Set _) := by
          intro e₁ he₁ e₂ he₂ hpeq
          have hu₁ : e₁ z = u := (Finset.mem_filter.mp he₁).2
          have hu₂ : e₂ z = u := (Finset.mem_filter.mp he₂).2
          funext i
          by_cases hiz : i = z
          · subst hiz
            exact hu₁.trans hu₂.symm
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hiz
            exact congrFun hpeq j
        let E' : Finset ((j : Fin k') → V (z.succAbove j)) := Sz.image proj
        have hE'card : E'.card = Sz.card := Finset.card_image_of_injOn hproj_injOn
        have hE'gt : k'.factorial * t ^ k' / 2 < E'.card := by
          rw [hE'card]
          exact (half_factorial_pow_le_div hk' ht hE).trans_lt hdeg
        obtain ⟨S', hS'E', hS'card, hS'sun⟩ := ih (V := fun j => V (z.succAbove j)) hk' E' hE'gt
        -- Lift `S'` back to `S ⊆ Sz ⊆ E`.
        let S : Finset ((i : Fin (k' + 1)) → V i) := Sz.filter fun e => proj e ∈ S'
        have hSsub : S ⊆ E := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
        have hSimg : S.image proj = S' := by
          ext e'
          simp only [Finset.mem_image, S, Finset.mem_filter]
          constructor
          · rintro ⟨e, ⟨-, he'⟩, rfl⟩
            exact he'
          · intro he'
            have he'E' : e' ∈ E' := hS'E' he'
            obtain ⟨e, heSz, rfl⟩ := Finset.mem_image.mp he'E'
            exact ⟨e, ⟨heSz, he'⟩, rfl⟩
        have hScard : S.card = S'.card := by
          rw [← hSimg]
          exact (Finset.card_image_of_injOn (hproj_injOn.mono (Finset.filter_subset _ _))).symm
        refine ⟨S, hSsub, hScard ▸ hS'card, fun i => ?_⟩
        by_cases hiz : i = z
        · subst hiz
          left
          exact ⟨u, fun e he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2⟩
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hiz
          rcases hS'sun j with ⟨w, hw⟩ | hdiff
          · left
            refine ⟨w, fun e he => hw (proj e) (Finset.mem_filter.mp he).2⟩
          · right
            intro e₁ he₁ e₂ he₂ hne
            have hp₁ : proj e₁ ∈ S' := (Finset.mem_filter.mp he₁).2
            have hp₂ : proj e₂ ∈ S' := (Finset.mem_filter.mp he₂).2
            have hpne : proj e₁ ≠ proj e₂ := fun hpeq =>
              hne (hproj_injOn (Finset.mem_filter.mp he₁).1 (Finset.mem_filter.mp he₂).1 hpeq)
            exact hdiff (proj e₁) hp₁ (proj e₂) hp₂ hpne

/-- Exclusive-or phrasing of Lemma 21 (matching "exactly one of (1) and (2) holds"). -/
theorem exists_kPartite_sunflower_xor {k t : ℕ} {V : Fin k → Type*}
    [∀ i, Finite (V i)]
    (hk : 2 ≤ k) (ht : 1 ≤ t)
    (E : Finset ((i : Fin k) → V i)) (hE : k.factorial * t ^ k / 2 < E.card) :
    ∃ S ⊆ E, t < S.card ∧
      ∀ i : Fin k,
        ((∃ u : V i, ∀ e ∈ S, e i = u) ∧ ¬ (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → e₁ i ≠ e₂ i)) ∨
        ((¬ ∃ u : V i, ∀ e ∈ S, e i = u) ∧ (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → e₁ i ≠ e₂ i)) := by
  obtain ⟨S, hSE, hScard, hSsun⟩ := exists_kPartite_sunflower hk ht E hE
  exact ⟨S, hSE, hScard, fun i => hSsun.xor_of_two_le_card (by omega) i⟩

end Papers.lipics_stacs_2024_25
