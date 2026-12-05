module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Basu, Griffin Johnston, Vojtěch Rödl,
   Marcelo Sales, "Note on set representation of bounded degree hypergaphs", arXiv:2402.16984,
   https://arxiv.org/abs/2402.16984. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16984.Defs
public import Papers.arxiv_2402_16984.ChernoffSampling
public import TauCeti.Combinatorics.Hypergraph.Basic
public import PaperLib.Combinatorics.Hypergraph.Uniform
public import PaperLib.Combinatorics.Hypergraph.EdgeColoring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Upper Bounds on Set Representation Numbers of Bounded Degree Hypergraphs

This module formalizes the matching decomposition lemma, the probabilistic representation
construction and intersection bounds, the chromatic-index upper-bound lemma (both general and
linear cases), and the main maximum-degree upper bound theorem, together with a joint
intended-domain non-vacuity witness on regular linear `3`-uniform hypergraphs.

## Main declarations

- `Papers.arxiv_2402_16984.matching_decomposition`: bounds `G.chromaticIndex ≤ Δ * r` when
  `G.maxDegree ≤ Δ` and `1 ≤ r`.
- `Papers.arxiv_2402_16984.vertexColorSubset`, `Papers.arxiv_2402_16984.repSetFamily`,
  `Papers.arxiv_2402_16984.matchingCoverCount`: representation subsets built from a matching
  decomposition and Chernoff-sampled edge families.
- `Papers.arxiv_2402_16984.card_inter_repSetFamily_eq_sum`,
  `Papers.arxiv_2402_16984.bounds_on_intersections`,
  `Papers.arxiv_2402_16984.inter_card_le_two_of_not_mem`: exact block sum decomposition and
  edge/non-edge intersection cardinality bounds.
- `Papers.arxiv_2402_16984.upper_bound_main_lemma`: upper bounds on `tildeRepNum G` in terms of
  a chromatic-index bound `L` for general and linear `r`-uniform hypergraphs (`r ≥ 3`).
- `Papers.arxiv_2402_16984.upper_bound_main_thm`: upper bounds on `tildeRepNum G` in terms of
  `G.maxDegree` for general and linear `r`-uniform hypergraphs (`r ≥ 3`).
- `Papers.arxiv_2402_16984.exists_nonvacuous_upper_bound_witness`: joint intended-domain
  witness inhabiting all hypotheses and both conclusions of `upper_bound_main_thm` at `r = 3`.

## Source correspondence

- `NoteonSetRepresentationofBoundedDegreeHypergraphs.tex`:
  - Section 1 (`Introduction`), `\label{MainThm}`: `upper_bound_main_thm`.
  - Section 2 (`Proof of Upper Bound`), `\label{matchingdecomposition}`: `matching_decomposition`.
  - Section 2 (`Construction of Representation`), `\label{bounds on intersections}`:
    `vertexColorSubset`, `repSetFamily`, `matchingCoverCount`, `card_inter_repSetFamily_eq_sum`,
    `bounds_on_intersections`, `inter_card_le_two_of_not_mem`.
  - Section 2, `\label{MainLemma}`: `upper_bound_main_lemma`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2402_16984

section MatchingDecomposition

/-- **Matching decomposition lemma**: for `1 ≤ r`, any `r`-uniform hypergraph `G` with
`G.maxDegree ≤ Δ` satisfies `G.chromaticIndex ≤ Δ * r`, decomposing `G.edges` into at most
`Δ * r` matchings. -/
theorem matching_decomposition {r : ℕ} (hr : 1 ≤ r) {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (G : TauCeti.UniformHypergraph r V) {Δ : ℕ} (hΔ : G.maxDegree ≤ Δ) :
    G.chromaticIndex ≤ Δ * r := by
  by_cases hemp : G.edges = ∅
  · exact (G.chromaticIndex_le_card_edges.trans_eq (by simp [hemp])).trans (Nat.zero_le _)
  · have hne : G.edges.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
    have h1 : 1 ≤ G.maxDegree := G.one_le_maxDegree hne hr
    have hgreedy : G.chromaticIndex ≤ r * (G.maxDegree - 1) + 1 :=
      G.chromaticIndex_le_listChromaticIndex.trans G.listChromaticIndex_le_greedy
    have hbound : r * (G.maxDegree - 1) + 1 ≤ Δ * r := by
      have hmul : r * (G.maxDegree - 1) + r = r * G.maxDegree := by
        calc r * (G.maxDegree - 1) + r
            = r * (G.maxDegree - 1 + 1) := by ring
          _ = r * G.maxDegree := by rw [Nat.sub_add_cancel h1]
      calc r * (G.maxDegree - 1) + 1
          ≤ r * (G.maxDegree - 1) + r := Nat.add_le_add_left hr _
        _ = r * G.maxDegree := hmul
        _ ≤ r * Δ := Nat.mul_le_mul_left r hΔ
        _ = Δ * r := mul_comm r Δ
    exact hgreedy.trans hbound

end MatchingDecomposition

section RepresentationConstruction

variable {r : ℕ} {V : Type*} [DecidableEq V]

/-- The subset `R(v, i) ⊆ Fin t` assigned to vertex `v` in color block `i : Fin L`: equal to
`R_edge i e` if `v ∈ e ∈ M i`, and `∅` otherwise (when `M i` is a matching). -/
def vertexColorSubset {L t : ℕ} (M : Fin L → Finset (Finset V))
    (R_edge : Fin L → Finset V → Finset (Fin t)) (v : V) (i : Fin L) : Finset (Fin t) :=
  ((M i).filter (v ∈ ·)).biUnion (R_edge i)

/-- Definitional unfolding of `vertexColorSubset`. -/
lemma vertexColorSubset_def {L t : ℕ} (M : Fin L → Finset (Finset V))
    (R_edge : Fin L → Finset V → Finset (Fin t)) (v : V) (i : Fin L) :
    vertexColorSubset M R_edge v i = ((M i).filter (v ∈ ·)).biUnion (R_edge i) := rfl

/-- Membership characterization for `vertexColorSubset`. -/
@[simp, grind =]
theorem mem_vertexColorSubset_iff {L t : ℕ} {M : Fin L → Finset (Finset V)}
    {R_edge : Fin L → Finset V → Finset (Fin t)} {v : V} {i : Fin L} {x : Fin t} :
    x ∈ vertexColorSubset M R_edge v i ↔ ∃ e ∈ M i, v ∈ e ∧ x ∈ R_edge i e := by
  simp [vertexColorSubset_def, and_assoc]

/-- On a matching `M i`, if `v ∈ e ∈ M i`, then `vertexColorSubset M R_edge v i = R_edge i e`. -/
theorem vertexColorSubset_eq_of_mem {L t : ℕ} {M : Fin L → Finset (Finset V)}
    (R_edge : Fin L → Finset V → Finset (Fin t)) {i : Fin L}
    (hdisj : (M i : Set (Finset V)).PairwiseDisjoint id) {e : Finset V} (he : e ∈ M i)
    {v : V} (hv : v ∈ e) :
    vertexColorSubset M R_edge v i = R_edge i e := by
  ext x
  rw [mem_vertexColorSubset_iff]
  refine ⟨?_, fun hx ↦ ⟨e, he, hv, hx⟩⟩
  rintro ⟨f, hf, hvf, hx⟩
  rcases eq_or_ne f e with rfl | hne
  · exact hx
  · exact False.elim ((Finset.disjoint_left.mp (hdisj hf he hne)) hvf hv)

/-- If `v` does not belong to any edge of `M i`, then `vertexColorSubset M R_edge v i = ∅`. -/
theorem vertexColorSubset_eq_empty_of_notMem {L t : ℕ} (M : Fin L → Finset (Finset V))
    (R_edge : Fin L → Finset V → Finset (Fin t)) {v : V} {i : Fin L}
    (hv : v ∉ (M i).biUnion id) :
    vertexColorSubset M R_edge v i = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rcases mem_vertexColorSubset_iff.mp hx with ⟨e, he, hve, _⟩
  exact hv (Finset.mem_biUnion.mpr ⟨e, he, hve⟩)

/-- The representing family `S_v ⊆ Fin L × Fin t` obtained as the disjoint union across color
classes `i : Fin L` of `vertexColorSubset M R_edge v i`. -/
def repSetFamily {L t : ℕ} (M : Fin L → Finset (Finset V))
    (R_edge : Fin L → Finset V → Finset (Fin t)) (v : V) : Finset (Fin L × Fin t) :=
  Finset.univ.filter fun p ↦ p.2 ∈ vertexColorSubset M R_edge v p.1

/-- Definitional unfolding of `repSetFamily`. -/
lemma repSetFamily_def {L t : ℕ} (M : Fin L → Finset (Finset V))
    (R_edge : Fin L → Finset V → Finset (Fin t)) (v : V) :
    repSetFamily M R_edge v =
      Finset.univ.filter fun p ↦ p.2 ∈ vertexColorSubset M R_edge v p.1 := rfl

/-- Membership characterization for `repSetFamily`. -/
@[simp, grind =]
theorem mem_repSetFamily_iff {L t : ℕ} {M : Fin L → Finset (Finset V)}
    {R_edge : Fin L → Finset V → Finset (Fin t)} {v : V} {p : Fin L × Fin t} :
    p ∈ repSetFamily M R_edge v ↔ p.2 ∈ vertexColorSubset M R_edge v p.1 := by
  simp [repSetFamily_def]

/-- The number `a_i(e)` of edges in a matching `M` that intersect `e`. -/
def matchingCoverCount (M : Finset (Finset V)) (e : Finset V) : ℕ :=
  #(M.filter fun f ↦ ¬ Disjoint f e)

/-- Definitional unfolding of `matchingCoverCount`. -/
lemma matchingCoverCount_def (M : Finset (Finset V)) (e : Finset V) :
    matchingCoverCount M e = #(M.filter fun f ↦ ¬ Disjoint f e) := rfl

/-- The cardinality of the common intersection `⋂_{v ∈ e} S_v` in `Fin L × Fin t` equals the sum
across `i : Fin L` of the block intersection cardinalities `|⋂_{v ∈ e} R(v, i)|`. -/
theorem card_inter_repSetFamily_eq_sum {L t : ℕ} (M : Fin L → Finset (Finset V))
    (R_edge : Fin L → Finset V → Finset (Fin t)) (e : Finset V) :
    #((Finset.univ : Finset (Fin L × Fin t)).filter fun p ↦ ∀ v ∈ e, p ∈ repSetFamily M R_edge v) =
      ∑ i : Fin L, #((Finset.univ : Finset (Fin t)).filter fun x ↦
        ∀ v ∈ e, x ∈ vertexColorSubset M R_edge v i) := by
  let S : Finset (Fin L × Fin t) :=
    Finset.univ.filter fun p ↦ ∀ v ∈ e, p ∈ repSetFamily M R_edge v
  have hfib : #S = ∑ i : Fin L, #(S.filter fun p ↦ p.1 = i) :=
    Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
      fun _ _ ↦ Finset.mem_univ _
  rw [hfib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpS, hpi⟩
    have hmem := (Finset.mem_filter.mp hpS).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv ↦ ?_⟩
    rw [← hpi]
    exact mem_repSetFamily_iff.mp (hmem v hv)
  · intro p₁ hp₁ p₂ hp₂ hEq
    exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) hEq
  · intro x hx
    refine ⟨(i, x), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun v hv ↦ mem_repSetFamily_iff.mpr ((Finset.mem_filter.mp hx).2 v hv)⟩, rfl⟩, rfl⟩

private lemma filter_vertexColorSubset_subset_filter {L t : ℕ} {M : Fin L → Finset (Finset V)}
    (R_edge : Fin L → Finset V → Finset (Fin t)) {i : Fin L}
    (hdisj : (M i : Set (Finset V)).PairwiseDisjoint id) {e : Finset V}
    {J : Finset (Finset V)} (hJ : J ⊆ (M i).filter fun f ↦ ¬ Disjoint f e) :
    (Finset.univ : Finset (Fin t)).filter (fun x ↦ ∀ v ∈ e, x ∈ vertexColorSubset M R_edge v i) ⊆
      (Finset.univ : Finset (Fin t)).filter (fun x ↦ ∀ f ∈ J, x ∈ R_edge i f) := by
  intro x hx
  have hx' := (Finset.mem_filter.mp hx).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun f hfJ ↦ ?_⟩
  rcases Finset.mem_filter.mp (hJ hfJ) with ⟨hfM, hnd⟩
  obtain ⟨v, hvf, hve⟩ := Finset.not_disjoint_iff.mp hnd
  rw [← vertexColorSubset_eq_of_mem R_edge hdisj hfM hvf]
  exact hx' v hve

private lemma filter_vertexColorSubset_eq_filter_of_subset {L t : ℕ}
    {M : Fin L → Finset (Finset V)} (R_edge : Fin L → Finset V → Finset (Fin t)) {i : Fin L}
    (hdisj : (M i : Set (Finset V)).PairwiseDisjoint id) {e : Finset V}
    (hsub : e ⊆ (M i).biUnion id) :
    (Finset.univ : Finset (Fin t)).filter (fun x ↦ ∀ v ∈ e, x ∈ vertexColorSubset M R_edge v i) =
      (Finset.univ : Finset (Fin t)).filter
        (fun x ↦ ∀ f ∈ (M i).filter (fun f ↦ ¬ Disjoint f e), x ∈ R_edge i f) := by
  refine Finset.Subset.antisymm (filter_vertexColorSubset_subset_filter R_edge hdisj Subset.rfl)
    fun x hx ↦ ?_
  have hx' := (Finset.mem_filter.mp hx).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv ↦ ?_⟩
  obtain ⟨f, hfM, hvf⟩ := Finset.mem_biUnion.mp (hsub hv)
  have hfJ : f ∈ (M i).filter (fun f ↦ ¬ Disjoint f e) :=
    Finset.mem_filter.mpr ⟨hfM, Finset.not_disjoint_iff.mpr ⟨v, hvf, hv⟩⟩
  exact mem_vertexColorSubset_iff.mpr ⟨f, hfM, hvf, hx' f hfJ⟩

private lemma matchingCoverCount_le_card {M : Finset (Finset V)}
    (hdisj : (M : Set (Finset V)).PairwiseDisjoint id) (e : Finset V) :
    matchingCoverCount M e ≤ #e := by
  let J := M.filter fun f ↦ ¬ Disjoint f e
  have hJdisj : (J : Set (Finset V)).PairwiseDisjoint (fun f ↦ e ∩ f) := fun f₁ hf₁ f₂ hf₂ hne ↦
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
      (hdisj (Finset.mem_filter.mp hf₁).1 (Finset.mem_filter.mp hf₂).1 hne)
  have hcard : #(J.biUnion fun f ↦ e ∩ f) = ∑ f ∈ J, #(e ∩ f) := Finset.card_biUnion hJdisj
  have hsum_ge : #J ≤ ∑ f ∈ J, #(e ∩ f) := by
    calc #J = ∑ _f ∈ J, 1 := by simp
      _ ≤ ∑ f ∈ J, #(e ∩ f) := Finset.sum_le_sum fun f hf ↦ by
          obtain ⟨v, hvf, hve⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hf).2
          exact Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hve, hvf⟩⟩
  have hsub : J.biUnion (fun f ↦ e ∩ f) ⊆ e := Finset.biUnion_subset.mpr fun _ _ ↦ inter_subset_left
  exact (hsum_ge.trans_eq hcard.symm).trans (Finset.card_le_card hsub)

private lemma filter_vertexColorSubset_eq_empty_of_not_subset {L t : ℕ}
    (M : Fin L → Finset (Finset V)) (R_edge : Fin L → Finset V → Finset (Fin t))
    {e : Finset V} {i : Fin L} (hnot : ¬ e ⊆ (M i).biUnion id) :
    (Finset.univ : Finset (Fin t)).filter
      (fun x ↦ ∀ v ∈ e, x ∈ vertexColorSubset M R_edge v i) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [Finset.not_subset] at hnot
  obtain ⟨v, hve, hv_not⟩ := hnot
  have hv' : v ∉ (M i).biUnion id := by simpa using hv_not
  have hmem := (Finset.mem_filter.mp hx).2 v hve
  rw [vertexColorSubset_eq_empty_of_notMem M R_edge hv'] at hmem
  exact Finset.notMem_empty x hmem

private lemma two_le_matchingCoverCount_of_not_mem {G : TauCeti.UniformHypergraph r V}
    (hr : 1 ≤ r) {M : Finset (Finset V)} (hMsub : M ⊆ G.edges) {e : Finset V}
    (he_card : #e = r) (he_not : e ∉ G.edges) (hsub : e ⊆ M.biUnion id) :
    2 ≤ matchingCoverCount M e := by
  let J := M.filter fun f ↦ ¬ Disjoint f e
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (he_card ▸ hr)
  obtain ⟨f₀, hf₀M, hvf₀⟩ := Finset.mem_biUnion.mp (hsub hv₀)
  have hJne : J.Nonempty := ⟨f₀, Finset.mem_filter.mpr
    ⟨hf₀M, Finset.not_disjoint_iff.mpr ⟨v₀, hvf₀, hv₀⟩⟩⟩
  by_contra! hlt
  have hJcard : #J = 1 := by
    have h1 : 1 ≤ #J := Finset.card_pos.mpr hJne
    have h2 : matchingCoverCount M e = #J := rfl
    omega
  obtain ⟨f, hf⟩ := Finset.card_eq_one.mp hJcard
  have hfJ : f ∈ J := hf ▸ Finset.mem_singleton_self f
  have hfM : f ∈ M := (Finset.mem_filter.mp hfJ).1
  have he_sub_f : e ⊆ f := fun v hv ↦ by
    obtain ⟨f', hf'M, hvf'⟩ := Finset.mem_biUnion.mp (hsub hv)
    have hf'J : f' ∈ J := Finset.mem_filter.mpr
      ⟨hf'M, Finset.not_disjoint_iff.mpr ⟨v, hvf', hv⟩⟩
    rw [hf, Finset.mem_singleton] at hf'J
    exact hf'J ▸ hvf'
  have hef : e = f := Finset.eq_of_subset_of_card_le he_sub_f
    (by rw [he_card, G.edge_card f (hMsub hfM)])
  exact he_not (hef ▸ hMsub hfM)

/-- **Intersection bounds for the matching representation**:
1. For every hyperedge `e ∈ G.edges`, some color block `i` has intersection cardinality at least
   `(1 - ε) * p * t`.
2. For every `r`-element non-edge `e ∉ G.edges`:
   - If `¬ e ⊆ (M i).biUnion id` (`i ∈ I₁`), the `i`-block intersection has cardinality `0`.
   - If `e ⊆ (M i).biUnion id` (`i ∈ I₂`), then `2 ≤ matchingCoverCount (M i) e`, and whenever
     `matchingCoverCount (M i) e ≤ m`, the `i`-block intersection cardinality is at most
     `(1 + ε) * p ^ (matchingCoverCount (M i) e) * t`. -/
theorem bounds_on_intersections {G : TauCeti.UniformHypergraph r V} {L t m : ℕ}
    (hm2 : 2 ≤ m) (hmr : m ≤ r)
    {M : Fin L → Finset (Finset V)} (hMsub : ∀ i, M i ⊆ G.edges)
    (hMdisj : ∀ i, (M i : Set (Finset V)).PairwiseDisjoint id)
    (hMcov : ∀ e ∈ G.edges, ∃ i, e ∈ M i)
    {ε p : ℝ} (R_edge : Fin L → Finset V → Finset (Fin t))
    (hR : ∀ i : Fin L, ∀ l : ℕ, 1 ≤ l → l ≤ m →
      ∀ J : Finset (Finset V), J ⊆ M i → J.card = l →
        (1 - ε) * p ^ l * t ≤
          (#((Finset.univ : Finset (Fin t)).filter fun x ↦ ∀ f ∈ J, x ∈ R_edge i f) : ℝ) ∧
        (#((Finset.univ : Finset (Fin t)).filter fun x ↦ ∀ f ∈ J, x ∈ R_edge i f) : ℝ) ≤
          (1 + ε) * p ^ l * t) :
    (∀ e ∈ G.edges, ∃ i : Fin L,
      (1 - ε) * p * t ≤
        (#((Finset.univ : Finset (Fin t)).filter fun x ↦
          ∀ v ∈ e, x ∈ vertexColorSubset M R_edge v i) : ℝ)) ∧
    (∀ e : Finset V, e.card = r → e ∉ G.edges → ∀ i : Fin L,
      (¬ e ⊆ (M i).biUnion id →
        #((Finset.univ : Finset (Fin t)).filter fun x ↦
          ∀ v ∈ e, x ∈ vertexColorSubset M R_edge v i) = 0) ∧
      (e ⊆ (M i).biUnion id →
        2 ≤ matchingCoverCount (M i) e ∧
          (matchingCoverCount (M i) e ≤ m →
            (#((Finset.univ : Finset (Fin t)).filter fun x ↦
              ∀ v ∈ e, x ∈ vertexColorSubset M R_edge v i) : ℝ) ≤
                (1 + ε) * p ^ (matchingCoverCount (M i) e) * t))) := by
  have hr1 : 1 ≤ r := by omega
  refine ⟨fun e he ↦ ?_, fun e he_card he_not i ↦ ⟨fun hnot ↦ ?_, fun hsub ↦ ?_⟩⟩
  · obtain ⟨i, hi⟩ := hMcov e he
    refine ⟨i, ?_⟩
    have hfilt :
        (Finset.univ : Finset (Fin t)).filter
            (fun x ↦ ∀ v ∈ e, x ∈ vertexColorSubset M R_edge v i) =
          (Finset.univ : Finset (Fin t)).filter
            (fun x ↦ ∀ f ∈ ({e} : Finset (Finset V)), x ∈ R_edge i f) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, forall_eq]
      refine ⟨fun h ↦ ?_, fun hx v hv ↦ ?_⟩
      · obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp ((G.edge_card e he).symm ▸ hr1)
        simpa [vertexColorSubset_eq_of_mem R_edge (hMdisj i) hi hv₀] using h v₀ hv₀
      · rwa [vertexColorSubset_eq_of_mem R_edge (hMdisj i) hi hv]
    rw [hfilt]
    have hbound := (hR i 1 (le_refl 1) (by omega) {e} (Finset.singleton_subset_iff.mpr hi)
      (Finset.card_singleton e)).1
    simpa only [pow_one] using hbound
  · rw [filter_vertexColorSubset_eq_empty_of_not_subset M R_edge hnot, Finset.card_empty]
  · have h2 : 2 ≤ matchingCoverCount (M i) e :=
      two_le_matchingCoverCount_of_not_mem hr1 (hMsub i) he_card he_not hsub
    refine ⟨h2, fun hm_le ↦ ?_⟩
    rw [filter_vertexColorSubset_eq_filter_of_subset R_edge (hMdisj i) hsub]
    exact (hR i (matchingCoverCount (M i) e) (by omega) hm_le
      ((M i).filter fun f ↦ ¬ Disjoint f e) (Finset.filter_subset _ _) rfl).2

/-- Uniform quadratic upper bound for non-edges across all color blocks: for any `e ∉ G.edges`
with `e.card = r` and any `i : Fin L`, the `i`-block intersection cardinality is at most
`(1 + ε) * p ^ 2 * t`, even when `matchingCoverCount (M i) e > m` (e.g. when `m = 2`). -/
theorem inter_card_le_two_of_not_mem {G : TauCeti.UniformHypergraph r V} {L t m : ℕ}
    (hm2 : 2 ≤ m) (hmr : m ≤ r)
    {M : Fin L → Finset (Finset V)} (hMsub : ∀ i, M i ⊆ G.edges)
    (hMdisj : ∀ i, (M i : Set (Finset V)).PairwiseDisjoint id)
    {ε p : ℝ} (hε0 : 0 < ε) (R_edge : Fin L → Finset V → Finset (Fin t))
    (hR : ∀ i : Fin L, ∀ l : ℕ, 1 ≤ l → l ≤ m →
      ∀ J : Finset (Finset V), J ⊆ M i → J.card = l →
        (1 - ε) * p ^ l * t ≤
          (#((Finset.univ : Finset (Fin t)).filter fun x ↦ ∀ f ∈ J, x ∈ R_edge i f) : ℝ) ∧
        (#((Finset.univ : Finset (Fin t)).filter fun x ↦ ∀ f ∈ J, x ∈ R_edge i f) : ℝ) ≤
          (1 + ε) * p ^ l * t)
    {e : Finset V} (he_card : #e = r) (he_not : e ∉ G.edges) (i : Fin L) :
    (#((Finset.univ : Finset (Fin t)).filter fun x ↦
      ∀ v ∈ e, x ∈ vertexColorSubset M R_edge v i) : ℝ) ≤ (1 + ε) * p ^ 2 * t := by
  have hr1 : 1 ≤ r := by omega
  by_cases hsub : e ⊆ (M i).biUnion id
  · have h2 : 2 ≤ #((M i).filter fun f ↦ ¬ Disjoint f e) :=
      two_le_matchingCoverCount_of_not_mem hr1 (hMsub i) he_card he_not hsub
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq h2
    have hfilt_sub := filter_vertexColorSubset_subset_filter R_edge (hMdisj i) hJsub
    have hle : (#((Finset.univ : Finset (Fin t)).filter fun x ↦
        ∀ v ∈ e, x ∈ vertexColorSubset M R_edge v i) : ℝ) ≤
        (#((Finset.univ : Finset (Fin t)).filter fun x ↦ ∀ f ∈ J, x ∈ R_edge i f) : ℝ) := by
      exact_mod_cast Finset.card_le_card hfilt_sub
    have hJ_bound := (hR i 2 (by omega) hm2 J (hJsub.trans (Finset.filter_subset _ _)) hJcard).2
    exact hle.trans hJ_bound
  · rw [filter_vertexColorSubset_eq_empty_of_not_subset M R_edge hsub, Finset.card_empty,
      Nat.cast_zero]
    have h1ε : 0 ≤ 1 + ε := by linarith
    positivity

end RepresentationConstruction

section MainLemma

private lemma one_lt_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : (1 : ℝ) < Real.log n := by
  have hn_pos : (0 : ℝ) < n := by positivity
  refine (Real.lt_log_iff_exp_lt hn_pos).mpr ?_
  have hexp3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  exact hexp3.trans_le (by exact_mod_cast hn)

private lemma exists_edge_double_intersect_of_lt {r : ℕ} {V : Type*} [DecidableEq V]
    {M : Finset (Finset V)} (hdisj : (M : Set (Finset V)).PairwiseDisjoint id)
    {e : Finset V} (he_card : #e = r) (hsub : e ⊆ M.biUnion id)
    (hlt : matchingCoverCount M e < r) :
    ∃ f ∈ M, 2 ≤ #(f ∩ e) := by
  let J := M.filter fun f ↦ ¬ Disjoint f e
  have hJdisj : (J : Set (Finset V)).PairwiseDisjoint (fun f ↦ e ∩ f) := fun f₁ hf₁ f₂ hf₂ hne ↦
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
      (hdisj (Finset.mem_filter.mp hf₁).1 (Finset.mem_filter.mp hf₂).1 hne)
  have he_eq : e = J.biUnion fun f ↦ e ∩ f := by
    ext v
    refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · obtain ⟨f, hfM, hvf⟩ := Finset.mem_biUnion.mp (hsub hv)
      exact Finset.mem_biUnion.mpr ⟨f, Finset.mem_filter.mpr
        ⟨hfM, Finset.not_disjoint_iff.mpr ⟨v, hvf, hv⟩⟩, Finset.mem_inter.mpr ⟨hv, hvf⟩⟩
    · rcases Finset.mem_biUnion.mp hv with ⟨_, _, hve⟩
      exact (Finset.mem_inter.mp hve).1
  have hcard : #e = ∑ f ∈ J, #(e ∩ f) := by
    conv_lhs => rw [he_eq]
    exact Finset.card_biUnion hJdisj
  by_contra! hle1
  have hsum_le : ∑ f ∈ J, #(e ∩ f) ≤ #J := by
    calc ∑ f ∈ J, #(e ∩ f)
        ≤ ∑ _f ∈ J, 1 := Finset.sum_le_sum fun f hf ↦ by
            have hle : #(f ∩ e) ≤ 1 := Nat.lt_succ_iff.mp (hle1 f (Finset.mem_filter.mp hf).1)
            simpa [Finset.inter_comm] using hle
      _ = #J := by simp
  have hcontra : r ≤ matchingCoverCount M e := by
    rw [← he_card, hcard]
    exact hsum_le
  omega

private lemma card_filter_lt_r_le_choose_two {r L : ℕ} {V : Type*} [DecidableEq V]
    {G : TauCeti.UniformHypergraph r V} (hlin : G.IsLinear)
    {c : Finset V → Fin L} (hc : G.IsProperEdgeColoring c) {e : Finset V} (he_card : #e = r) :
    #(Finset.univ.filter fun i : Fin L ↦
        e ⊆ ((G.edges.filter fun f ↦ c f = i)).biUnion id ∧
          matchingCoverCount (G.edges.filter fun f ↦ c f = i) e < r) ≤ r.choose 2 := by
  classical
  let M : Fin L → Finset (Finset V) := fun i ↦ G.edges.filter fun f ↦ c f = i
  let Ibad : Finset (Fin L) :=
    Finset.univ.filter fun i : Fin L ↦ e ⊆ (M i).biUnion id ∧ matchingCoverCount (M i) e < r
  let Sbad : Finset (Finset V) := G.edges.filter fun f ↦ 2 ≤ #(f ∩ e)
  have hex_f : ∀ i : Fin L, i ∈ Ibad → ∃ f ∈ M i, 2 ≤ #(f ∩ e) := fun i hi ↦
    exists_edge_double_intersect_of_lt (hc.pairwiseDisjoint_fiber i) he_card
      (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2
  let fOf : Fin L → Finset V := fun i ↦ if hi : i ∈ Ibad then (hex_f i hi).choose else ∅
  have hf_spec : ∀ i (hi : i ∈ Ibad), fOf i ∈ M i ∧ 2 ≤ #(fOf i ∩ e) := fun i hi ↦ by
    dsimp only [fOf]
    split_ifs
    exact (hex_f i hi).choose_spec
  have hIbad_le : #Ibad ≤ #Sbad := by
    refine Finset.card_le_card_of_injOn fOf ?_ ?_
    · intro i hi
      obtain ⟨hfM, hf2⟩ := hf_spec i hi
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hfM).1, hf2⟩)
    · intro i₁ hi₁ i₂ hi₂ hEq
      have hc₁ : c (fOf i₁) = i₁ := (Finset.mem_filter.mp (hf_spec i₁ hi₁).1).2
      have hc₂ : c (fOf i₂) = i₂ := (Finset.mem_filter.mp (hf_spec i₂ hi₂).1).2
      rw [← hc₁, ← hc₂, hEq]
  have hex_P : ∀ f : Finset V, f ∈ Sbad → ∃ P ⊆ f ∩ e, #P = 2 := fun f hf ↦
    Finset.exists_subset_card_eq (Finset.mem_filter.mp hf).2
  let pairOf : Finset V → Finset V := fun f ↦ if hf : f ∈ Sbad then (hex_P f hf).choose else ∅
  have hP_spec : ∀ f (hf : f ∈ Sbad), pairOf f ⊆ f ∩ e ∧ #(pairOf f) = 2 := fun f hf ↦ by
    dsimp only [pairOf]
    split_ifs
    exact (hex_P f hf).choose_spec
  have hSbad_le : #Sbad ≤ #(e.powersetCard 2) := by
    refine Finset.card_le_card_of_injOn pairOf ?_ ?_
    · intro f hf
      obtain ⟨hPsub, hPcard⟩ := hP_spec f hf
      exact Finset.mem_coe.mpr
        (Finset.mem_powersetCard.mpr ⟨hPsub.trans Finset.inter_subset_right, hPcard⟩)
    · intro f₁ hf₁ f₂ hf₂ hEq
      obtain ⟨hP₁, hPcard⟩ := hP_spec f₁ hf₁
      obtain ⟨hP₂, _⟩ := hP_spec f₂ hf₂
      have hPsub : pairOf f₁ ⊆ f₁ ∩ f₂ := Finset.subset_inter
        (hP₁.trans Finset.inter_subset_left) (hEq ▸ hP₂.trans Finset.inter_subset_left)
      have h2 : 2 ≤ #(f₁ ∩ f₂) := hPcard ▸ Finset.card_le_card hPsub
      by_contra hne
      have h1 := hlin (Finset.mem_filter.mp hf₁).1 (Finset.mem_filter.mp hf₂).1 hne
      omega
  calc #Ibad ≤ #Sbad := hIbad_le
    _ ≤ #(e.powersetCard 2) := hSbad_le
    _ = r.choose 2 := by rw [Finset.card_powersetCard, he_card]

private lemma chernoff_pullback_matchings {m n t L : ℕ} {V : Type*}
    {M : Fin L → Finset (Finset V)} (hM_le_n : ∀ i : Fin L, #(M i) ≤ n)
    {ε p : ℝ} {R : Fin n → Finset (Fin t)}
    (hR : ∀ l : ℕ, 1 ≤ l → l ≤ m → ∀ I : Finset (Fin n), I.card = l →
      (1 - ε) * p ^ l * t ≤ (#(Finset.univ.filter fun x ↦ ∀ j ∈ I, x ∈ R j) : ℝ) ∧
      (#(Finset.univ.filter fun x ↦ ∀ j ∈ I, x ∈ R j) : ℝ) ≤ (1 + ε) * p ^ l * t) :
    ∃ R_edge : Fin L → Finset V → Finset (Fin t),
      ∀ i : Fin L, ∀ l : ℕ, 1 ≤ l → l ≤ m →
        ∀ J : Finset (Finset V), J ⊆ M i → J.card = l →
          (1 - ε) * p ^ l * t ≤
            (#((Finset.univ : Finset (Fin t)).filter fun x ↦ ∀ f ∈ J, x ∈ R_edge i f) : ℝ) ∧
          (#((Finset.univ : Finset (Fin t)).filter fun x ↦ ∀ f ∈ J, x ∈ R_edge i f) : ℝ) ≤
            (1 + ε) * p ^ l * t := by
  classical
  let φ : ∀ i : Fin L, ↥(M i) ≃ Fin #(M i) := fun i ↦ (M i).equivFin
  let R_edge : Fin L → Finset V → Finset (Fin t) := fun i f ↦
    if hf : f ∈ M i then R (Fin.castLE (hM_le_n i) (φ i ⟨f, hf⟩)) else ∅
  refine ⟨R_edge, fun i l hl1 hlm J hJsub hJcard ↦ ?_⟩
  let g : ↥J → Fin n := fun f ↦ Fin.castLE (hM_le_n i) (φ i ⟨f.1, hJsub f.2⟩)
  have hg_inj : Function.Injective g := fun f₁ f₂ hEq ↦ by
    have h1 := Fin.castLE_injective (hM_le_n i) hEq
    have h2 := (φ i).injective h1
    exact Subtype.ext (congrArg (Subtype.val : ↥(M i) → Finset V) h2)
  let I : Finset (Fin n) := J.attach.image g
  have hIcard : I.card = l := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_attach, hJcard]
  have hfilt :
      (Finset.univ : Finset (Fin t)).filter (fun x ↦ ∀ f ∈ J, x ∈ R_edge i f) =
        (Finset.univ : Finset (Fin t)).filter (fun x ↦ ∀ j ∈ I, x ∈ R j) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hx j hj ↦ ?_, fun hx f hfJ ↦ ?_⟩
    · rcases Finset.mem_image.mp hj with ⟨⟨f, hfJ⟩, _, rfl⟩
      have hfx := hx f hfJ
      dsimp only [R_edge] at hfx
      split_ifs at hfx with hfM
      · exact hfx
      · exact absurd (hJsub hfJ) hfM
    · have hmem : g ⟨f, hfJ⟩ ∈ I := Finset.mem_image.mpr ⟨⟨f, hfJ⟩, Finset.mem_attach _ _, rfl⟩
      have hgx := hx (g ⟨f, hfJ⟩) hmem
      dsimp only [R_edge]
      split_ifs with hfM
      · exact hgx
      · exact absurd (hJsub hfJ) hfM
  rw [hfilt]
  exact hR l hl1 hlm I hIcard

private lemma tildeRepNum_le_of_edge_nonedge_bounds {r L t : ℕ} {V : Type*} [DecidableEq V]
    {G : TauCeti.UniformHypergraph r V} {M : Fin L → Finset (Finset V)}
    {R_edge : Fin L → Finset V → Finset (Fin t)} {ε p : ℝ}
    (k : ℕ) (hk_pos : 0 < k) (hk_le : (k : ℝ) ≤ (1 - ε) * p * t)
    (hEdge : ∀ e ∈ G.edges, ∃ i : Fin L,
      (1 - ε) * p * t ≤ (#((Finset.univ : Finset (Fin t)).filter fun x ↦
        ∀ v ∈ e, x ∈ vertexColorSubset M R_edge v i) : ℝ))
    (hNonEdge : ∀ e : Finset V, #e = r → e ∉ G.edges →
      ((∑ i : Fin L, #((Finset.univ : Finset (Fin t)).filter fun x ↦
        ∀ v ∈ e, x ∈ vertexColorSubset M R_edge v i) : ℕ) : ℝ) < k) :
    tildeRepNum G ≤ L * t := by
  have hrep : IsKRepFamily G k (Finset.univ : Finset (Fin L × Fin t)) (repSetFamily M R_edge) := by
    refine ⟨fun _ ↦ Finset.subset_univ _, fun e he_card ↦ ?_⟩
    rw [card_inter_repSetFamily_eq_sum]
    constructor
    · intro he
      obtain ⟨i₀, hi₀⟩ := hEdge e he
      have hle_sum : (#((Finset.univ : Finset (Fin t)).filter fun x ↦
          ∀ v ∈ e, x ∈ vertexColorSubset M R_edge v i₀) : ℝ) ≤
          ((∑ i : Fin L, #((Finset.univ : Finset (Fin t)).filter fun x ↦
            ∀ v ∈ e, x ∈ vertexColorSubset M R_edge v i) : ℕ) : ℝ) := by
        exact_mod_cast Finset.single_le_sum (f := fun i ↦
          #((Finset.univ : Finset (Fin t)).filter fun x ↦
            ∀ v ∈ e, x ∈ vertexColorSubset M R_edge v i)) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i₀)
      exact_mod_cast hk_le.trans (hi₀.trans hle_sum)
    · intro hge
      by_contra he_not
      have hlt := hNonEdge e he_card he_not
      have hge' : (k : ℝ) ≤ ((∑ i : Fin L, #((Finset.univ : Finset (Fin t)).filter fun x ↦
          ∀ v ∈ e, x ∈ vertexColorSubset M R_edge v i) : ℕ) : ℝ) := by exact_mod_cast hge
      linarith only [hlt, hge']
  have hle := tildeRepNum_le_of_isKRep hk_pos ⟨repSetFamily M R_edge, hrep⟩
  simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using hle

private lemma upper_bound_general_case {r n L : ℕ} (hr : 3 ≤ r) (hL1 : 1 ≤ L)
    (hlog : (1 : ℝ) < Real.log n) {V : Type*} (G : TauCeti.UniformHypergraph r V)
    {M : Fin L → Finset (Finset V)} (hMsub : ∀ i, M i ⊆ G.edges)
    (hMdisj : ∀ i, (M i : Set (Finset V)).PairwiseDisjoint id)
    (hMcov : ∀ e ∈ G.edges, ∃ i, e ∈ M i) (hM_le_n : ∀ i : Fin L, #(M i) ≤ n)
    (hChernoff : ∀ {ε p : ℝ}, 0 < ε → ε < 1 → 0 ≤ p → p ≤ 1 → ∀ t : ℕ,
      3 * ((2 : ℝ) + 1) * Real.log n / (ε ^ 2 * p ^ 2) ≤ t →
      ∃ R : Fin n → Finset (Fin t),
        ∀ l : ℕ, 1 ≤ l → l ≤ 2 → ∀ I : Finset (Fin n), I.card = l →
          (1 - ε) * p ^ l * t ≤ (#(Finset.univ.filter fun x ↦ ∀ j ∈ I, x ∈ R j) : ℝ) ∧
          (#(Finset.univ.filter fun x ↦ ∀ j ∈ I, x ∈ R j) : ℝ) ≤ (1 + ε) * p ^ l * t) :
    (tildeRepNum G : ℝ) ≤ 577 * (L : ℝ) ^ 3 * Real.log n := by
  classical
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL1
  have h1L : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  let p : ℝ := 1 / (4 * (L : ℝ))
  let ε : ℝ := 1 / 2
  let t : ℕ := Nat.ceil (576 * (L : ℝ) ^ 2 * Real.log n)
  have hε0 : 0 < ε := by norm_num [ε]
  have hε1 : ε < 1 := by norm_num [ε]
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp only [p]
    rw [div_le_one (by positivity)]
    linarith only [h1L]
  have hreq_eq : 3 * ((2 : ℝ) + 1) * Real.log n / (ε ^ 2 * p ^ 2) =
      576 * (L : ℝ) ^ 2 * Real.log n := by
    dsimp only [ε, p]; field_simp; ring
  have ht_ge : 576 * (L : ℝ) ^ 2 * Real.log n ≤ t := Nat.le_ceil _
  have ht_req : 3 * ((2 : ℝ) + 1) * Real.log n / (ε ^ 2 * p ^ 2) ≤ t := hreq_eq ▸ ht_ge
  obtain ⟨R, hR⟩ := hChernoff hε0 hε1 hp0 hp1 t ht_req
  obtain ⟨R_edge, hR_edge⟩ := chernoff_pullback_matchings hM_le_n hR
  let k : ℕ := Nat.floor ((1 - ε) * p * t)
  have hL_le_sq : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [h1L]
  have ht_gt_32L : 32 * (L : ℝ) < t := by
    have hsq_pos : 0 < (L : ℝ) ^ 2 := sq_pos_of_pos hL_pos
    have h1 : 576 * (L : ℝ) ^ 2 < 576 * (L : ℝ) ^ 2 * Real.log n :=
      by nlinarith only [hsq_pos, hlog]
    linarith only [hL_le_sq, h1, ht_ge]
  have hdiff : (1 - ε) * p * t - (L : ℝ) * ((1 + ε) * p ^ 2 * t) = (t : ℝ) / (32 * (L : ℝ)) := by
    dsimp only [ε, p]; field_simp; ring
  have hgt1 : 1 < (t : ℝ) / (32 * (L : ℝ)) := (one_lt_div (by positivity)).mpr ht_gt_32L
  have hgap : (L : ℝ) * ((1 + ε) * p ^ 2 * t) + 1 < (1 - ε) * p * t :=
    lt_sub_iff_add_lt'.mp (hdiff ▸ hgt1)
  have hk_gt : (1 - ε) * p * t - 1 < k := Nat.sub_one_lt_floor _
  have hnonneg_rhs : 0 ≤ (L : ℝ) * ((1 + ε) * p ^ 2 * t) := by positivity
  have hk_pos : 0 < k := by
    have hk_pos_real : (0 : ℝ) < k :=
      hnonneg_rhs.trans_lt ((lt_sub_iff_add_lt.mpr hgap).trans hk_gt)
    exact_mod_cast hk_pos_real
  have hk_le : (k : ℝ) ≤ (1 - ε) * p * t := Nat.floor_le (by positivity)
  have hbounds := bounds_on_intersections (m := 2) (ε := ε) (p := p) (by decide)
    (by omega : 2 ≤ r) hMsub hMdisj hMcov R_edge hR_edge
  have htilde : tildeRepNum G ≤ L * t := by
    refine tildeRepNum_le_of_edge_nonedge_bounds k hk_pos hk_le hbounds.1 fun e he_card
      he_not ↦ ?_
    have hsum_le : ((∑ i : Fin L, #((Finset.univ : Finset (Fin t)).filter fun x ↦
        ∀ v ∈ e, x ∈ vertexColorSubset M R_edge v i) : ℕ) : ℝ) ≤
        (L : ℝ) * ((1 + ε) * p ^ 2 * t) := by
      rw [Nat.cast_sum]
      calc
        ∑ i : Fin L, (#((Finset.univ : Finset (Fin t)).filter fun x ↦
            ∀ v ∈ e, x ∈ vertexColorSubset M R_edge v i) : ℝ)
          ≤ ∑ _i : Fin L, ((1 + ε) * p ^ 2 * t) := Finset.sum_le_sum fun i _ ↦
              inter_card_le_two_of_not_mem (m := 2) (ε := ε) (p := p) (by decide)
                (by omega : 2 ≤ r) hMsub hMdisj hε0 R_edge hR_edge he_card he_not i
        _ = (L : ℝ) * ((1 + ε) * p ^ 2 * t) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact hsum_le.trans_lt ((lt_sub_iff_add_lt.mpr hgap).trans hk_gt)
  have ht_lt : (t : ℝ) < 576 * (L : ℝ) ^ 2 * Real.log n + 1 := by
    have hnonneg : 0 ≤ 576 * (L : ℝ) ^ 2 * Real.log n := by
      have : 0 ≤ Real.log n := zero_le_one.trans hlog.le
      positivity
    exact Nat.ceil_lt_add_one hnonneg
  have h1_le : (1 : ℝ) ≤ (L : ℝ) ^ 2 * Real.log n := by nlinarith only [h1L, hlog]
  calc
    (tildeRepNum G : ℝ) ≤ (L : ℝ) * (t : ℝ) := by exact_mod_cast htilde
    _ ≤ (L : ℝ) * (576 * (L : ℝ) ^ 2 * Real.log n + 1) :=
        mul_le_mul_of_nonneg_left ht_lt.le (by positivity)
    _ = 576 * (L : ℝ) ^ 3 * Real.log n + (L : ℝ) := by ring
    _ ≤ 576 * (L : ℝ) ^ 3 * Real.log n + (L : ℝ) * ((L : ℝ) ^ 2 * Real.log n) :=
        add_le_add le_rfl (le_mul_of_one_le_right hL_pos.le h1_le)
    _ = 577 * (L : ℝ) ^ 3 * Real.log n := by ring

private lemma upper_bound_linear_case {r n L : ℕ} (hr : 3 ≤ r) (hL1 : 1 ≤ L)
    (hL_choose : (24 * r.choose 2) ^ (r - 1) ≤ L) (hlog : (1 : ℝ) < Real.log n)
    {V : Type*} [DecidableEq V] (G : TauCeti.UniformHypergraph r V) (hlin : G.IsLinear)
    {c : Finset V → Fin L} (hc : G.IsProperEdgeColoring c)
    (hM_le_n : ∀ i : Fin L, #(G.edges.filter fun e ↦ c e = i) ≤ n)
    (hChernoff : ∀ {ε p : ℝ}, 0 < ε → ε < 1 → 0 ≤ p → p ≤ 1 → ∀ t : ℕ,
      3 * ((r : ℝ) + 1) * Real.log n / (ε ^ 2 * p ^ r) ≤ t →
      ∃ R : Fin n → Finset (Fin t),
        ∀ l : ℕ, 1 ≤ l → l ≤ r → ∀ I : Finset (Fin n), I.card = l →
          (1 - ε) * p ^ l * t ≤ (#(Finset.univ.filter fun x ↦ ∀ j ∈ I, x ∈ R j) : ℝ) ∧
          (#(Finset.univ.filter fun x ↦ ∀ j ∈ I, x ∈ R j) : ℝ) ≤ (1 + ε) * p ^ l * t) :
    (tildeRepNum G : ℝ) ≤
      577 * ((r : ℝ) + 1) * (L : ℝ) ^ ((2 : ℝ) + 1 / ((r : ℝ) - 1)) * Real.log n := by
  classical
  have hr1 : 1 ≤ r := by omega
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL1
  have h1L : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hlog_pos : (0 : ℝ) < Real.log n := zero_lt_one.trans hlog
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hr_sub_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith only [hr3]
  have hr_sub_ne : (r : ℝ) - 1 ≠ 0 := hr_sub_pos.ne'
  let p : ℝ := (1 / (4 * (L : ℝ))) ^ (1 / ((r : ℝ) - 1))
  let ε : ℝ := 1 / 2
  let t : ℕ := Nat.ceil (384 * ((r : ℝ) + 1) * (L : ℝ) ^ ((r : ℝ) / ((r : ℝ) - 1)) * Real.log n)
  have hε0 : 0 < ε := by norm_num [ε]
  have hε1 : ε < 1 := by norm_num [ε]
  have hp_pos : 0 < p := Real.rpow_pos_of_pos (by positivity) _
  have hp0 : 0 ≤ p := hp_pos.le
  have hp1 : p ≤ 1 := by
    refine Real.rpow_le_one (by positivity) ?_ (by positivity)
    rw [div_le_one (by positivity)]
    linarith only [h1L]
  have hp_pow_sub : p ^ (r - 1) = 1 / (4 * (L : ℝ)) := by
    have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1, Nat.cast_one]
    dsimp only [p]
    rw [← Real.rpow_natCast, hcast, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hr_sub_ne, Real.rpow_one]
  have hp_pow_r_eq : p ^ r = (1 / (4 * (L : ℝ))) * p := by
    have h1 : r = (r - 1) + 1 := (Nat.sub_add_cancel hr1).symm
    conv_lhs => rw [h1, pow_succ, hp_pow_sub]
  have hp_inv_r : 1 / p ^ r = (4 * (L : ℝ)) ^ ((r : ℝ) / ((r : ℝ) - 1)) := by
    have hpr : p ^ r = ((4 * (L : ℝ)) ^ ((r : ℝ) / ((r : ℝ) - 1)))⁻¹ := by
      dsimp only [p]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_eq_div,
        one_div, Real.inv_rpow (by positivity)]
    rw [hpr, one_div, inv_inv]
  have ht_req : 3 * ((r : ℝ) + 1) * Real.log n / (ε ^ 2 * p ^ r) ≤ t := by
    have hexp_le2 : (r : ℝ) / ((r : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ hr_sub_pos]; linarith only [hr3]
    have h4pow : (4 : ℝ) ^ ((r : ℝ) / ((r : ℝ) - 1)) ≤ 16 := by
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hexp_le2
      norm_num at h; exact h
    have hdiv : 3 * ((r : ℝ) + 1) * Real.log n / (ε ^ 2 * p ^ r) =
        12 * ((r : ℝ) + 1) * Real.log n *
          ((4 : ℝ) ^ ((r : ℝ) / ((r : ℝ) - 1)) * (L : ℝ) ^ ((r : ℝ) / ((r : ℝ) - 1))) := by
      have hεsq : ε ^ 2 = (1 : ℝ) / 4 := by norm_num [ε]
      rw [hεsq, ← Real.mul_rpow (by norm_num) (by positivity), ← hp_inv_r]
      field_simp; ring
    have hnonneg_tail : 0 ≤ ((r : ℝ) + 1) * (L : ℝ) ^ ((r : ℝ) / ((r : ℝ) - 1)) * Real.log n := by
      positivity
    have hcoeff :
        12 * ((r : ℝ) + 1) * Real.log n *
          ((4 : ℝ) ^ ((r : ℝ) / ((r : ℝ) - 1)) * (L : ℝ) ^ ((r : ℝ) / ((r : ℝ) - 1))) ≤
        384 * ((r : ℝ) + 1) * (L : ℝ) ^ ((r : ℝ) / ((r : ℝ) - 1)) * Real.log n := by
      calc 12 * ((r : ℝ) + 1) * Real.log n *
            ((4 : ℝ) ^ ((r : ℝ) / ((r : ℝ) - 1)) * (L : ℝ) ^ ((r : ℝ) / ((r : ℝ) - 1)))
          ≤ 12 * ((r : ℝ) + 1) * Real.log n *
              (16 * (L : ℝ) ^ ((r : ℝ) / ((r : ℝ) - 1))) := by gcongr
        _ = 192 * ((r : ℝ) + 1) * (L : ℝ) ^ ((r : ℝ) / ((r : ℝ) - 1)) * Real.log n := by ring
        _ ≤ 384 * ((r : ℝ) + 1) * (L : ℝ) ^ ((r : ℝ) / ((r : ℝ) - 1)) * Real.log n := by
            linarith only [hnonneg_tail]
    exact (hdiv ▸ hcoeff).trans (Nat.le_ceil _)
  obtain ⟨R, hR⟩ := hChernoff hε0 hε1 hp0 hp1 t ht_req
  let M : Fin L → Finset (Finset V) := fun i ↦ G.edges.filter fun e ↦ c e = i
  have hMsub : ∀ i, M i ⊆ G.edges := fun _ ↦ Finset.filter_subset _ _
  have hMdisj : ∀ i, (M i : Set (Finset V)).PairwiseDisjoint id :=
    fun i ↦ hc.pairwiseDisjoint_fiber i
  have hMcov : ∀ e ∈ G.edges, ∃ i, e ∈ M i :=
    fun e he ↦ ⟨c e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
  obtain ⟨R_edge, hR_edge⟩ := chernoff_pullback_matchings hM_le_n hR
  let k : ℕ := Nat.floor ((1 - ε) * p * t)
  have h24_choose_p : 24 * (r.choose 2 : ℝ) * p ≤ 1 := by
    have hc_le_L : ((24 * r.choose 2 : ℕ) : ℝ) ^ (r - 1) ≤ 4 * (L : ℝ) := by
      have hreal : (((24 * r.choose 2) ^ (r - 1) : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_choose
      rw [Nat.cast_pow] at hreal; linarith only [hreal, hL_pos]
    have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1, Nat.cast_one]
    have hroot := Real.rpow_le_rpow (by positivity) hc_le_L
      (by positivity : (0 : ℝ) ≤ 1 / ((r : ℝ) - 1))
    have hlhs : (((24 * r.choose 2 : ℕ) : ℝ) ^ (r - 1)) ^ (1 / ((r : ℝ) - 1)) =
        ((24 * r.choose 2 : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast, hcast, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hr_sub_ne, Real.rpow_one]
    rw [hlhs] at hroot
    have hp_inv : p = ((4 * (L : ℝ)) ^ (1 / ((r : ℝ) - 1)))⁻¹ := by
      dsimp only [p]; rw [one_div, Real.inv_rpow (by positivity)]
    rw [hp_inv]
    have hrhs_pos : 0 < (4 * (L : ℝ)) ^ (1 / ((r : ℝ) - 1)) := by positivity
    calc
      24 * (r.choose 2 : ℝ) * ((4 * (L : ℝ)) ^ (1 / ((r : ℝ) - 1)))⁻¹
        = ((24 * r.choose 2 : ℕ) : ℝ) / ((4 * (L : ℝ)) ^ (1 / ((r : ℝ) - 1))) := by
            simp only [Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv]
      _ ≤ 1 := (div_le_one hrhs_pos).mpr hroot
  have hpt_gt_16 : 16 < p * t := by
    have hreq_12 : 12 * ((r : ℝ) + 1) * Real.log n / p ^ r ≤ t := by
      have hεsq : ε ^ 2 = 1 / 4 := by norm_num [ε]
      calc 12 * ((r : ℝ) + 1) * Real.log n / p ^ r
          = 3 * ((r : ℝ) + 1) * Real.log n / (ε ^ 2 * p ^ r) := by rw [hεsq]; ring
        _ ≤ t := ht_req
    have hmul_p := mul_le_mul_of_nonneg_left hreq_12 hp0
    have hp_eq : p ^ r = p ^ (r - 1) * p := by
      conv_lhs => rw [show r = (r - 1) + 1 from (Nat.sub_add_cancel hr1).symm, pow_succ]
    have hpr_sub : p * (12 * ((r : ℝ) + 1) * Real.log n / p ^ r) =
        48 * ((r : ℝ) + 1) * (L : ℝ) * Real.log n := by
      have hp_ne : p ≠ 0 := hp_pos.ne'
      have hL_ne : (L : ℝ) ≠ 0 := hL_pos.ne'
      rw [hp_eq]; field_simp; rw [hp_pow_sub]; field_simp; ring
    have h4L : (4 : ℝ) ≤ ((r : ℝ) + 1) * (L : ℝ) := by nlinarith only [hr3, h1L]
    have h192 : 192 < 48 * ((r : ℝ) + 1) * (L : ℝ) * Real.log n := by
      have hmul : 4 * (1 : ℝ) < (((r : ℝ) + 1) * (L : ℝ)) * Real.log n := by
        nlinarith only [h4L, hlog]
      linarith only [hmul]
    linarith only [hmul_p, hpr_sub, h192]
  have h7_16 : (7 / 16 : ℝ) * (p * t) + 1 < (1 - ε) * p * t := by
    have hεeq : (1 - ε) * p * t = (1 / 2 : ℝ) * (p * t) := by norm_num [ε]; ring
    linarith only [hpt_gt_16, hεeq]
  have hk_gt : (1 - ε) * p * t - 1 < k := Nat.sub_one_lt_floor _
  have hnonneg_pt : 0 ≤ (7 / 16 : ℝ) * (p * t) := by positivity
  have hk_pos : 0 < k := by
    have hk_pos_real : (0 : ℝ) < k :=
      hnonneg_pt.trans_lt ((lt_sub_iff_add_lt.mpr h7_16).trans hk_gt)
    exact_mod_cast hk_pos_real
  have hk_le : (k : ℝ) ≤ (1 - ε) * p * t := Nat.floor_le (by positivity)
  have hbounds := bounds_on_intersections (m := r) (ε := ε) (p := p) (by omega) le_rfl
    hMsub hMdisj hMcov R_edge hR_edge
  have htilde : tildeRepNum G ≤ L * t := by
    refine tildeRepNum_le_of_edge_nonedge_bounds k hk_pos hk_le hbounds.1 fun e he_card
      he_not ↦ ?_
    let Ibad : Finset (Fin L) := Finset.univ.filter fun i : Fin L ↦
      e ⊆ (M i).biUnion id ∧ matchingCoverCount (M i) e < r
    have hIbad_card : #Ibad ≤ r.choose 2 :=
      card_filter_lt_r_le_choose_two hlin hc he_card
    have he_bounds := hbounds.2 e he_card he_not
    have hterm_bad : ∀ i ∈ Ibad, (#((Finset.univ : Finset (Fin t)).filter fun x ↦
        ∀ v ∈ e, x ∈ vertexColorSubset M R_edge v i) : ℝ) ≤ (1 + ε) * p ^ 2 * t :=
      fun i _ ↦ inter_card_le_two_of_not_mem (m := r) (ε := ε) (p := p) (by omega) le_rfl
        hMsub hMdisj hε0 R_edge hR_edge he_card he_not i
    have hterm_good : ∀ i ∈ (Finset.univ : Finset (Fin L)) \ Ibad,
        (#((Finset.univ : Finset (Fin t)).filter fun x ↦
          ∀ v ∈ e, x ∈ vertexColorSubset M R_edge v i) : ℝ) ≤ (1 + ε) * p ^ r * t := by
      intro i hi
      have hi_not : i ∉ Ibad := (Finset.mem_sdiff.mp hi).2
      by_cases hsub : e ⊆ (M i).biUnion id
      · have ha_ge : r ≤ matchingCoverCount (M i) e := by
          by_contra! hlt
          exact hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub, hlt⟩)
        have ha_le : matchingCoverCount (M i) e ≤ r :=
          he_card ▸ matchingCoverCount_le_card (hMdisj i) e
        have ha_eq : matchingCoverCount (M i) e = r := le_antisymm ha_le ha_ge
        have hbi := ((he_bounds i).2 hsub).2 ha_le
        simpa only [ha_eq] using hbi
      · rw [(he_bounds i).1 hsub, Nat.cast_zero]
        have h1ε : 0 ≤ 1 + ε := by linarith only [hε0]
        positivity
    have hsplit : ∑ i : Fin L, (#((Finset.univ : Finset (Fin t)).filter fun x ↦
          ∀ v ∈ e, x ∈ vertexColorSubset M R_edge v i) : ℝ) =
        ∑ i ∈ Ibad, (#((Finset.univ : Finset (Fin t)).filter fun x ↦
          ∀ v ∈ e, x ∈ vertexColorSubset M R_edge v i) : ℝ) +
        ∑ i ∈ (Finset.univ : Finset (Fin L)) \ Ibad,
          (#((Finset.univ : Finset (Fin t)).filter fun x ↦
            ∀ v ∈ e, x ∈ vertexColorSubset M R_edge v i) : ℝ) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ Ibad), add_comm]
    have h1 : ∑ i ∈ Ibad, (#((Finset.univ : Finset (Fin t)).filter fun x ↦
        ∀ v ∈ e, x ∈ vertexColorSubset M R_edge v i) : ℝ) ≤
        (#Ibad : ℝ) * ((1 + ε) * p ^ 2 * t) := by
      calc ∑ i ∈ Ibad, _ ≤ ∑ _i ∈ Ibad, ((1 + ε) * p ^ 2 * t) := Finset.sum_le_sum hterm_bad
        _ = (#Ibad : ℝ) * ((1 + ε) * p ^ 2 * t) := by simp [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ (Finset.univ : Finset (Fin L)) \ Ibad,
        (#((Finset.univ : Finset (Fin t)).filter fun x ↦
          ∀ v ∈ e, x ∈ vertexColorSubset M R_edge v i) : ℝ) ≤
        (L : ℝ) * ((1 + ε) * p ^ r * t) := by
      calc ∑ i ∈ (Finset.univ : Finset (Fin L)) \ Ibad, _
          ≤ ∑ _i ∈ (Finset.univ : Finset (Fin L)) \ Ibad, ((1 + ε) * p ^ r * t) :=
            Finset.sum_le_sum hterm_good
        _ = (#((Finset.univ : Finset (Fin L)) \ Ibad) : ℝ) * ((1 + ε) * p ^ r * t) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (L : ℝ) * ((1 + ε) * p ^ r * t) := by
            have hcard_le : (#((Finset.univ : Finset (Fin L)) \ Ibad) : ℝ) ≤ L := by
              exact_mod_cast (Finset.card_le_univ ((Finset.univ : Finset (Fin L)) \ Ibad)).trans_eq
                (by simp)
            have hnonneg : 0 ≤ (1 + ε) * p ^ r * t := by
              have : 0 ≤ 1 + ε := by linarith only [hε0]
              positivity
            exact mul_le_mul_of_nonneg_right hcard_le hnonneg
    have h3 : (#Ibad : ℝ) * ((1 + ε) * p ^ 2 * t) ≤
        (r.choose 2 : ℝ) * ((1 + ε) * p ^ 2 * t) := by
      have hnonneg : 0 ≤ (1 + ε) * p ^ 2 * t := by
        have : 0 ≤ 1 + ε := by linarith only [hε0]
        positivity
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hIbad_card) hnonneg
    have h4 : (r.choose 2 : ℝ) * ((1 + ε) * p ^ 2 * t) + (L : ℝ) * ((1 + ε) * p ^ r * t) ≤
        (7 / 16 : ℝ) * (p * t) := by
      have hε32 : 1 + ε = 3 / 2 := by norm_num [ε]
      have hLpr : (L : ℝ) * p ^ r = 1 / 4 * p := by
        rw [hp_pow_r_eq]
        have hL_ne : (L : ℝ) ≠ 0 := hL_pos.ne'
        field_simp
      have hrewrite :
          (r.choose 2 : ℝ) * ((1 + ε) * p ^ 2 * t) + (L : ℝ) * ((1 + ε) * p ^ r * t) =
          (3 / 2 : ℝ) * ((r.choose 2 : ℝ) * p + 1 / 4) * (p * t) := by
        rw [hε32]
        calc (r.choose 2 : ℝ) * ((3 / 2 : ℝ) * p ^ 2 * t) + (L : ℝ) * ((3 / 2 : ℝ) * p ^ r * t)
            = (3 / 2 : ℝ) * (r.choose 2 : ℝ) * p * (p * t) +
                (3 / 2 : ℝ) * ((L : ℝ) * p ^ r) * t := by ring
          _ = (3 / 2 : ℝ) * ((r.choose 2 : ℝ) * p + 1 / 4) * (p * t) := by
              rw [hLpr]; ring
      rw [hrewrite]
      have hcoeff : (3 / 2 : ℝ) * ((r.choose 2 : ℝ) * p + 1 / 4) ≤ 7 / 16 := by
        linarith only [h24_choose_p]
      exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
    have hsum_le : ((∑ i : Fin L, #((Finset.univ : Finset (Fin t)).filter fun x ↦
        ∀ v ∈ e, x ∈ vertexColorSubset M R_edge v i) : ℕ) : ℝ) ≤ (7 / 16 : ℝ) * (p * t) := by
      rw [Nat.cast_sum, hsplit]
      exact (add_le_add (h1.trans h3) h2).trans h4
    exact hsum_le.trans_lt ((lt_sub_iff_add_lt.mpr h7_16).trans hk_gt)
  have ht_lt : (t : ℝ) <
      384 * ((r : ℝ) + 1) * (L : ℝ) ^ ((r : ℝ) / ((r : ℝ) - 1)) * Real.log n + 1 := by
    have hnonneg : 0 ≤ 384 * ((r : ℝ) + 1) * (L : ℝ) ^ ((r : ℝ) / ((r : ℝ) - 1)) * Real.log n := by
      positivity
    exact Nat.ceil_lt_add_one hnonneg
  have hL_rpow_eq : (L : ℝ) * (L : ℝ) ^ ((r : ℝ) / ((r : ℝ) - 1)) =
      (L : ℝ) ^ ((2 : ℝ) + 1 / ((r : ℝ) - 1)) := by
    have hexp_eq : 1 + (r : ℝ) / ((r : ℝ) - 1) = (2 : ℝ) + 1 / ((r : ℝ) - 1) := by
      field_simp; ring
    conv_lhs => arg 1; rw [← Real.rpow_one (L : ℝ)]
    rw [← Real.rpow_add hL_pos, hexp_eq]
  have hL_le_term :
      (L : ℝ) ≤ ((r : ℝ) + 1) * (L : ℝ) ^ ((2 : ℝ) + 1 / ((r : ℝ) - 1)) * Real.log n := by
    have hLrpow_ge1 : (1 : ℝ) ≤ (L : ℝ) ^ ((r : ℝ) / ((r : ℝ) - 1)) :=
      Real.one_le_rpow h1L (by positivity)
    have hr1_ge1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith only [hr3]
    calc (L : ℝ) = 1 * ((L : ℝ) * 1) * 1 := by ring
      _ ≤ ((r : ℝ) + 1) * ((L : ℝ) * (L : ℝ) ^ ((r : ℝ) / ((r : ℝ) - 1))) * Real.log n := by
          gcongr
      _ = ((r : ℝ) + 1) * (L : ℝ) ^ ((2 : ℝ) + 1 / ((r : ℝ) - 1)) * Real.log n := by
          rw [hL_rpow_eq]
  have hnonneg :
      0 ≤ ((r : ℝ) + 1) * (L : ℝ) ^ ((2 : ℝ) + 1 / ((r : ℝ) - 1)) * Real.log n := by
    have : 0 ≤ (L : ℝ) ^ ((2 : ℝ) + 1 / ((r : ℝ) - 1)) := Real.rpow_nonneg hL_pos.le _
    positivity
  calc
    (tildeRepNum G : ℝ) ≤ (L : ℝ) * (t : ℝ) := by exact_mod_cast htilde
    _ ≤ (L : ℝ) *
          (384 * ((r : ℝ) + 1) * (L : ℝ) ^ ((r : ℝ) / ((r : ℝ) - 1)) * Real.log n + 1) :=
        mul_le_mul_of_nonneg_left ht_lt.le hL_pos.le
    _ = 384 * ((r : ℝ) + 1) * ((L : ℝ) * (L : ℝ) ^ ((r : ℝ) / ((r : ℝ) - 1))) * Real.log n +
          (L : ℝ) := by ring
    _ = 384 * ((r : ℝ) + 1) * (L : ℝ) ^ ((2 : ℝ) + 1 / ((r : ℝ) - 1)) * Real.log n +
          (L : ℝ) := by rw [hL_rpow_eq]
    _ ≤ 384 * ((r : ℝ) + 1) * (L : ℝ) ^ ((2 : ℝ) + 1 / ((r : ℝ) - 1)) * Real.log n +
          ((r : ℝ) + 1) * (L : ℝ) ^ ((2 : ℝ) + 1 / ((r : ℝ) - 1)) * Real.log n :=
        add_le_add le_rfl hL_le_term
    _ = 385 * ((r : ℝ) + 1) * (L : ℝ) ^ ((2 : ℝ) + 1 / ((r : ℝ) - 1)) * Real.log n := by ring
    _ ≤ 577 * ((r : ℝ) + 1) * (L : ℝ) ^ ((2 : ℝ) + 1 / ((r : ℝ) - 1)) * Real.log n := by
        linarith only [hnonneg]

/-- **Chromatic-index upper bound lemma**: there exists an absolute constant `A > 0` (`A = 577`)
such that for all `r ≥ 3`, sufficiently large vertex count `n ≥ n₀(r)` and chromatic-index bound
`L ≥ L₀(r)`, every `r`-uniform hypergraph `G` on `n` vertices with `G.chromaticIndex ≤ L`
satisfies `\tilde{θ}(G) ≤ A * L^3 * log n`, and if `G` is linear,
`\tilde{θ}(G) ≤ A * (r + 1) * L^{2 + 1/(r - 1)} * log n`. -/
theorem upper_bound_main_lemma :
    ∃ A : ℝ, 0 < A ∧
      ∀ r : ℕ, 3 ≤ r →
        ∃ n₀ L₀ : ℕ, 0 < n₀ ∧ 0 < L₀ ∧
          ∀ (n L : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
            (G : TauCeti.UniformHypergraph r V),
            Fintype.card V = n → n₀ ≤ n → L₀ ≤ L → G.chromaticIndex ≤ L →
            (tildeRepNum G : ℝ) ≤ A * (L : ℝ) ^ 3 * Real.log n ∧
              (G.IsLinear →
                (tildeRepNum G : ℝ) ≤
                  A * ((r : ℝ) + 1) * (L : ℝ) ^ ((2 : ℝ) + 1 / ((r : ℝ) - 1)) * Real.log n) := by
  refine ⟨577, by norm_num, fun r hr ↦ ?_⟩
  obtain ⟨nC, hnC⟩ := chernoff_sampling_lemma r
  let n₀ : ℕ := max 3 nC
  let L₀ : ℕ := (24 * r.choose 2) ^ (r - 1) + 1
  refine ⟨n₀, L₀, by omega, by omega, fun n L {V} _ _ G hn_card hn₀ hL₀ hchrom ↦ ?_⟩
  have hr1 : 1 ≤ r := by omega
  have hn3 : 3 ≤ n := le_trans (le_max_left 3 nC) hn₀
  have hnnC : nC ≤ n := le_trans (le_max_right 3 nC) hn₀
  have hL1 : 1 ≤ L := by omega
  have hL_choose : (24 * r.choose 2) ^ (r - 1) ≤ L := by omega
  have hlog_gt : (1 : ℝ) < Real.log n := one_lt_log_of_three_le hn3
  obtain ⟨c, hc⟩ :=
    (TauCeti.UniformHypergraph.isEdgeColorable_iff_exists_fin hL1).mp
      (TauCeti.UniformHypergraph.chromaticIndex_le_iff.mp hchrom)
  let M : Fin L → Finset (Finset V) := fun i ↦ G.edges.filter fun e ↦ c e = i
  have hMsub : ∀ i, M i ⊆ G.edges := fun _ ↦ Finset.filter_subset _ _
  have hMdisj : ∀ i, (M i : Set (Finset V)).PairwiseDisjoint id :=
    fun i ↦ hc.pairwiseDisjoint_fiber i
  have hMcov : ∀ e ∈ G.edges, ∃ i, e ∈ M i :=
    fun e he ↦ ⟨c e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
  have hM_le_n : ∀ i : Fin L, #(M i) ≤ n := fun i ↦ by
    have hmul := G.mul_card_le_card_of_pairwiseDisjoint (hMsub i) (hMdisj i)
    exact ((Nat.le_mul_of_pos_left _ hr1).trans hmul).trans_eq hn_card
  refine ⟨upper_bound_general_case hr hL1 hlog_gt G hMsub hMdisj hMcov hM_le_n
      (fun hε0 hε1 hp0 hp1 t ht ↦ hnC 2 (by decide) (by omega) hε0 hε1 hp0 hp1 n t hnnC ht),
    fun hlin ↦ upper_bound_linear_case hr hL1 hL_choose hlog_gt G hlin hc hM_le_n
      (fun hε0 hε1 hp0 hp1 t ht ↦ hnC r (by omega) le_rfl hε0 hε1 hp0 hp1 n t hnnC ht)⟩

end MainLemma

section MainTheoremAndWitness

/-- **Upper bound on the minimum set representation number**: for every `r ≥ 3`, there exist
`C > 0` and thresholds `Δ₀, n₀ > 0` such that any `r`-uniform hypergraph `G` on `n ≥ n₀` vertices
with `G.maxDegree ≥ Δ₀` satisfies `\tilde{θ}(G) ≤ C * Δ(G)^3 * log n`, and if `G` is linear,
`\tilde{θ}(G) ≤ C * Δ(G)^{2 + 1/(r - 1)} * log n`. -/
theorem upper_bound_main_thm (r : ℕ) (hr : 3 ≤ r) :
    ∃ (C : ℝ) (Δ₀ n₀ : ℕ), 0 < C ∧ 0 < Δ₀ ∧ 0 < n₀ ∧
      ∀ {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
        (G : TauCeti.UniformHypergraph r V),
        n₀ ≤ Fintype.card V → Δ₀ ≤ G.maxDegree →
        (tildeRepNum G : ℝ) ≤ C * (G.maxDegree : ℝ) ^ 3 * Real.log (Fintype.card V) ∧
          (G.IsLinear →
            (tildeRepNum G : ℝ) ≤
              C * (G.maxDegree : ℝ) ^ ((2 : ℝ) + 1 / ((r : ℝ) - 1)) *
                Real.log (Fintype.card V)) := by
  obtain ⟨A, hA, hlemma⟩ := upper_bound_main_lemma
  obtain ⟨n₀, L₀, hn₀, hL₀, hmain⟩ := hlemma r hr
  let C : ℝ := A * (r : ℝ) ^ 3 * ((r : ℝ) + 1)
  let Δ₀ : ℕ := L₀ / r + 1
  have hC : 0 < C := by positivity
  have hΔ₀ : 0 < Δ₀ := Nat.succ_pos _
  refine ⟨C, Δ₀, n₀, hC, hΔ₀, hn₀, fun {V} _ _ _ G hn hΔ ↦ ?_⟩
  have hr1 : 1 ≤ r := by omega
  let L : ℕ := G.maxDegree * r
  have hL₀_le : L₀ ≤ L := by
    have hdiv : L₀ < r * (L₀ / r + 1) := Nat.lt_mul_div_succ L₀ (by omega : 0 < r)
    have hmul : r * (L₀ / r + 1) ≤ r * G.maxDegree := Nat.mul_le_mul_left r hΔ
    exact (Nat.le_of_lt hdiv).trans (hmul.trans_eq (mul_comm r G.maxDegree))
  have hL_ge : L₀ ≤ L := hL₀_le
  have hchrom : G.chromaticIndex ≤ L := matching_decomposition hr1 G le_rfl
  obtain ⟨hgen, hlin⟩ := hmain (Fintype.card V) L G rfl hn hL_ge hchrom
  have hlog_nonneg : 0 ≤ Real.log (Fintype.card V) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ Fintype.card V by omega))
  refine ⟨?_, fun hGlin ↦ ?_⟩
  · have hcast : (L : ℝ) ^ 3 = (r : ℝ) ^ 3 * (G.maxDegree : ℝ) ^ 3 := by
      dsimp only [L]; push_cast; ring
    have hr1_le : (1 : ℝ) ≤ (r : ℝ) + 1 := by
      have : (3 : ℝ) ≤ r := by exact_mod_cast hr
      linarith
    have hnonneg : 0 ≤ A * (r : ℝ) ^ 3 * (G.maxDegree : ℝ) ^ 3 * Real.log (Fintype.card V) := by
      positivity
    calc
      (tildeRepNum G : ℝ) ≤ A * (L : ℝ) ^ 3 * Real.log (Fintype.card V) := hgen
      _ = A * (r : ℝ) ^ 3 * (G.maxDegree : ℝ) ^ 3 * Real.log (Fintype.card V) := by
          rw [hcast]; ring
      _ ≤ (A * (r : ℝ) ^ 3 * (G.maxDegree : ℝ) ^ 3 * Real.log (Fintype.card V)) * ((r : ℝ) + 1) :=
          le_mul_of_one_le_right hnonneg hr1_le
      _ = C * (G.maxDegree : ℝ) ^ 3 * Real.log (Fintype.card V) := by
          dsimp only [C]; ring
  · have hr_sub_pos : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (3 : ℝ) ≤ r := by exact_mod_cast hr
      linarith
    have hexp_nonneg : 0 ≤ (2 : ℝ) + 1 / ((r : ℝ) - 1) := by positivity
    have hexp_le3 : (2 : ℝ) + 1 / ((r : ℝ) - 1) ≤ 3 := by
      have hfrac : 1 / ((r : ℝ) - 1) ≤ 1 := by
        rw [div_le_one hr_sub_pos]
        have : (3 : ℝ) ≤ r := by exact_mod_cast hr
        linarith
      linarith
    have hrpow_le : (r : ℝ) ^ ((2 : ℝ) + 1 / ((r : ℝ) - 1)) ≤ (r : ℝ) ^ 3 := by
      have h := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr1 : (1 : ℝ) ≤ r) hexp_le3
      simpa using h
    have hmul_rpow : (L : ℝ) ^ ((2 : ℝ) + 1 / ((r : ℝ) - 1)) =
        (G.maxDegree : ℝ) ^ ((2 : ℝ) + 1 / ((r : ℝ) - 1)) *
          (r : ℝ) ^ ((2 : ℝ) + 1 / ((r : ℝ) - 1)) := by
      dsimp only [L]; push_cast
      exact Real.mul_rpow (by positivity) (by positivity)
    have hnonneg : 0 ≤ A * ((r : ℝ) + 1) *
        (G.maxDegree : ℝ) ^ ((2 : ℝ) + 1 / ((r : ℝ) - 1)) * Real.log (Fintype.card V) := by
      have : 0 ≤ (G.maxDegree : ℝ) ^ ((2 : ℝ) + 1 / ((r : ℝ) - 1)) :=
        Real.rpow_nonneg (by positivity) _
      positivity
    calc
      (tildeRepNum G : ℝ)
        ≤ A * ((r : ℝ) + 1) * (L : ℝ) ^ ((2 : ℝ) + 1 / ((r : ℝ) - 1)) *
            Real.log (Fintype.card V) := hlin hGlin
      _ = (A * ((r : ℝ) + 1) * (G.maxDegree : ℝ) ^ ((2 : ℝ) + 1 / ((r : ℝ) - 1)) *
            Real.log (Fintype.card V)) * (r : ℝ) ^ ((2 : ℝ) + 1 / ((r : ℝ) - 1)) := by
          rw [hmul_rpow]; ring
      _ ≤ (A * ((r : ℝ) + 1) * (G.maxDegree : ℝ) ^ ((2 : ℝ) + 1 / ((r : ℝ) - 1)) *
            Real.log (Fintype.card V)) * (r : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hrpow_le hnonneg
      _ = C * (G.maxDegree : ℝ) ^ ((2 : ℝ) + 1 / ((r : ℝ) - 1)) *
            Real.log (Fintype.card V) := by
          dsimp only [C]; ring

/-- Joint intended-domain non-vacuity witness for `upper_bound_main_thm` at `r = 3`: for the
parameters `(C, Δ₀, n₀)` witnessing `upper_bound_main_thm`, there exists a nonempty linear
`3`-uniform hypergraph `G` on `Fin (n + 1)` satisfying `n₀ ≤ n + 1`, `Δ₀ ≤ G.maxDegree`,
`G.IsLinear`, `G.edges.Nonempty`, and both upper-bound conclusions. -/
theorem exists_nonvacuous_upper_bound_witness :
    ∃ (C : ℝ) (Δ₀ n₀ : ℕ), 0 < C ∧ 0 < Δ₀ ∧ 0 < n₀ ∧
      (∀ {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
          (G : TauCeti.UniformHypergraph 3 V),
          n₀ ≤ Fintype.card V → Δ₀ ≤ G.maxDegree →
          (tildeRepNum G : ℝ) ≤ C * (G.maxDegree : ℝ) ^ 3 * Real.log (Fintype.card V) ∧
            (G.IsLinear →
              (tildeRepNum G : ℝ) ≤
                C * (G.maxDegree : ℝ) ^ ((2 : ℝ) + 1 / ((3 : ℝ) - 1)) *
                  Real.log (Fintype.card V))) ∧
      ∃ (n : ℕ) (G : TauCeti.UniformHypergraph 3 (Fin (n + 1))),
        n₀ ≤ n + 1 ∧ Δ₀ ≤ G.maxDegree ∧ G.IsLinear ∧ G.edges.Nonempty ∧
          (tildeRepNum G : ℝ) ≤ C * (G.maxDegree : ℝ) ^ 3 * Real.log (n + 1) ∧
          (tildeRepNum G : ℝ) ≤
            C * (G.maxDegree : ℝ) ^ ((2 : ℝ) + 1 / ((3 : ℝ) - 1)) * Real.log (n + 1) := by
  obtain ⟨C, Δ₀, n₀, hC, hΔ₀, hn₀, hthm⟩ := upper_bound_main_thm.{0} 3 (by decide)
  let d : ℕ := max Δ₀ n₀
  have hd1 : 1 ≤ d := le_trans hn₀ (le_max_right Δ₀ n₀)
  obtain ⟨n, G, hn1, hGne, hGlin, hGdeg, _⟩ :=
    TauCeti.UniformHypergraph.exists_regular_linear_uniformHypergraph 3 d (by decide) hd1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn1)
  have h12d_le : 1 + 2 * d ≤ m + 1 := by
    let v₀ : Fin (m + 1) := 0
    let E₀ : Finset (Finset (Fin (m + 1))) := G.incEdges v₀
    have hE₀_disj : (E₀ : Set (Finset (Fin (m + 1)))).PairwiseDisjoint (fun e ↦ e \ {v₀}) := by
      intro e₁ he₁ e₂ he₂ hne
      rcases TauCeti.UniformHypergraph.mem_incEdges_iff.mp (Finset.mem_coe.mp he₁) with
        ⟨he₁G, hv₁⟩
      rcases TauCeti.UniformHypergraph.mem_incEdges_iff.mp (Finset.mem_coe.mp he₂) with
        ⟨he₂G, hv₂⟩
      refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
      rcases Finset.mem_sdiff.mp hw₁ with ⟨hwe₁, hw_ne⟩
      rcases Finset.mem_sdiff.mp hw₂ with ⟨hwe₂, _⟩
      have hpair_sub : {v₀, w} ⊆ e₁ ∩ e₂ := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact Finset.mem_inter.mpr ⟨hv₁, hv₂⟩
        · rw [Finset.mem_singleton.mp hu']
          exact Finset.mem_inter.mpr ⟨hwe₁, hwe₂⟩
      have hw_ne' : v₀ ≠ w := fun hEq ↦ hw_ne (Finset.mem_singleton.mpr hEq.symm)
      have h2 : 2 ≤ #(e₁ ∩ e₂) :=
        (Finset.card_pair hw_ne').symm.trans_le (Finset.card_le_card hpair_sub)
      have h1 := hGlin he₁G he₂G hne
      omega
    let U : Finset (Fin (m + 1)) := E₀.biUnion fun e ↦ e \ {v₀}
    have hUcard : #U = 2 * d := by
      rw [Finset.card_biUnion hE₀_disj]
      have heach : ∀ e ∈ E₀, #(e \ {v₀}) = 2 := fun e he ↦ by
        rcases TauCeti.UniformHypergraph.mem_incEdges_iff.mp he with ⟨heG, hv⟩
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv),
          G.edge_card e heG, Finset.card_singleton]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm,
        ← TauCeti.UniformHypergraph.degree_def, hGdeg v₀]
    have hv₀_not : v₀ ∉ U := by
      intro hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨e, _, hwe⟩
      exact (Finset.mem_sdiff.mp hwe).2 (Finset.mem_singleton_self v₀)
    have hcard_ins : #(insert v₀ U) = 1 + 2 * d := by
      rw [Finset.card_insert_of_notMem hv₀_not, hUcard, add_comm]
    calc 1 + 2 * d = #(insert v₀ U) := hcard_ins.symm
      _ ≤ #(Finset.univ : Finset (Fin (m + 1))) := Finset.card_le_univ _
      _ = m + 1 := by simp
  have hn₀_le : n₀ ≤ m + 1 := by
    have : n₀ ≤ d := le_max_right Δ₀ n₀
    omega
  have hΔ_le : Δ₀ ≤ G.maxDegree := by
    have hdeg_le := G.degree_le_maxDegree 0
    rw [hGdeg] at hdeg_le
    exact (le_max_left Δ₀ n₀).trans hdeg_le
  have hcard_eq : Fintype.card (Fin (m + 1)) = m + 1 := Fintype.card_fin (m + 1)
  obtain ⟨h1, h2⟩ := hthm G (hcard_eq.symm ▸ hn₀_le) hΔ_le
  refine ⟨C, Δ₀, n₀, hC, hΔ₀, hn₀, hthm, m, G, hn₀_le, hΔ_le, hGlin, hGne, ?_, ?_⟩
  · simpa [hcard_eq] using h1
  · simpa [hcard_eq] using h2 hGlin

end MainTheoremAndWitness

end Papers.arxiv_2402_16984
