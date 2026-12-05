module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Manoussakis, "New results for the
   detection of bicliques", arXiv:2412.11234, https://arxiv.org/abs/2412.11234. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11234.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.3: Subgraph Containment, Bipartite Sufficiency, and Algorithm 1 (`arXiv:2412.11234`)

This module formalizes all sound positive results of Section 4.3
(`main.tex:105-220`), together with bipartite-graph sufficiency
for the claims refuted on general graphs in `Counterexamples.lean` and the corrected
`O(n c^{2Δ} Δ^{O(1)})` running-time bound for Algorithm 1.

## Main definitions

* `Papers.arxiv_2412_11234.minRank`: minimum `σ`-rank of a nonempty vertex subset `B`.
* `Papers.arxiv_2412_11234.IsValidMaxBicliqueOracle` and
  `Papers.arxiv_2412_11234.bruteForceMaxBiclique`: specification and unconditional inhabitant
  for a maximum-biclique subroutine on finite graphs.
* `Papers.arxiv_2412_11234.algo1`: Algorithm 1 (`\label{algo}`, `main.tex:162-187`).
* `Papers.arxiv_2412_11234.algo1OracleTime`: total oracle time incurred by Algorithm 1 across
  all subgraphs `G_{i,k}`.

## Main results

* `Papers.arxiv_2412_11234.biclique_subset_subVerts_min` and
  `Papers.arxiv_2412_11234.lemma_atl1`: Lemma 2 (`\label{atl1}`, `main.tex:131-134`), proved
  for all induced bicliques and specialized to maximum bicliques.
* `Papers.arxiv_2412_11234.not_subset_subVerts_of_gt`: the valid `j > σ(v)` half of Lemma 3
  (`main.tex:152`).
* `Papers.arxiv_2412_11234.lemma_vert_of_isBipartite`,
  `Papers.arxiv_2412_11234.lemma_atm1_of_isBipartite`, and
  `Papers.arxiv_2412_11234.corollary_main_of_isBipartite`: sharp positive theorems showing
  that Lemma 1, Lemma 3, and Corollary 1 hold when `G` is bipartite.
* `Papers.arxiv_2412_11234.theorem_corre`: Theorem 1 (`\label{corre}`, `main.tex:193-196`),
  correctness of Algorithm 1 on any finite graph with at least one edge.
* `Papers.arxiv_2412_11234.algo1_complexity_two_delta`: sharp complexity bound
  `O(n c^{2Δ} Δ^{d+1})` for Algorithm 1 (correcting the exponent in Theorem 2).
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2412_11234

universe u

section MinRank

variable {V : Type u}

/-- The minimum `σ`-rank among vertices of a nonempty set `B`. -/
def minRank {n : ℕ} (σ : V ≃ Fin n) (B : Finset V) (hB : B.Nonempty) : Fin n :=
  (B.image σ).min' (hB.image σ)

/-- The vertex achieving `minRank σ B hB` belongs to `B`. -/
theorem symm_minRank_mem {n : ℕ} (σ : V ≃ Fin n) {B : Finset V} (hB : B.Nonempty) :
    σ.symm (minRank σ B hB) ∈ B := by
  have hmem : minRank σ B hB ∈ B.image σ := Finset.min'_mem (B.image σ) (hB.image σ)
  obtain ⟨v, hvB, hv⟩ := Finset.mem_image.mp hmem
  rw [← hv, Equiv.symm_apply_apply]
  exact hvB

/-- Every vertex of `B` has `σ`-rank at least `minRank σ B hB`. -/
theorem minRank_le {n : ℕ} (σ : V ≃ Fin n) {B : Finset V} (hB : B.Nonempty)
    {w : V} (hw : w ∈ B) :
    minRank σ B hB ≤ σ w :=
  Finset.min'_le (B.image σ) (σ w) (Finset.mem_image_of_mem σ hw)

end MinRank

section Lemma2AndContainment

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Lemma 2 (`\label{atl1}`, `main.tex:131-134`), generalized to any induced biclique `B` of `G`:
`B` is contained in `V(G_i)` where `i = minRank σ B hB.nonempty`. -/
theorem biclique_subset_subVerts_min {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (σ : V ≃ Fin n) {B : Finset V} (hB : IsInducedBiclique G B) :
    B ⊆ subVerts G σ (minRank σ B hB.nonempty) := by
  set i := minRank σ B hB.nonempty
  set v := σ.symm i
  have hvB : v ∈ B := symm_minRank_mem σ hB.nonempty
  obtain ⟨X, Y, hX, hY, hBXY, hXi, hYi, hcomp⟩ := isInducedBiclique_iff.mp hB
  have hmem_of_parts : ∀ {A C : Finset V},
      (B : Set V) = (A : Set V) ∪ (C : Set V) →
      C.Nonempty → v ∈ A → G.IsIndepSet (A : Set V) →
      G.IsCompleteBetween (A : Set V) (C : Set V) →
      B ⊆ subVerts G σ i := by
    intro A C hBAC hC hvA hAi hAC w hwB
    have hiw : i ≤ σ w := minRank_le σ hB.nonempty hwB
    have hwAC : w ∈ (A : Set V) ∨ w ∈ (C : Set V) := by
      have : w ∈ (B : Set V) := hwB
      rwa [hBAC] at this
    rw [mem_subVerts_iff]
    rcases hwAC with hwA | hwC
    · by_cases hvw : w = v
      · exact Or.inl hvw
      · right; right
        refine ⟨hiw, dist_eq_two_iff.mpr ⟨Ne.symm hvw, hAi hvA hwA (Ne.symm hvw), ?_⟩⟩
        obtain ⟨y, hyC⟩ := hC
        exact ⟨y, hAC hvA hyC, (hAC hwA hyC).symm⟩
    · exact Or.inr (Or.inl ⟨hiw, hAC hvA hwC⟩)
  have hvXY : v ∈ (X : Set V) ∨ v ∈ (Y : Set V) := by
    have : v ∈ (B : Set V) := hvB
    rwa [hBXY] at this
  rcases hvXY with hvX | hvY
  · exact hmem_of_parts hBXY hY hvX hXi hcomp
  · exact hmem_of_parts (by rw [hBXY, Set.union_comm]) hX hvY hYi hcomp.symm

/-- Section 4.3, Lemma 2 (`\label{atl1}`, `main.tex:131-134`): any maximum induced biclique `B`
of `G` is an induced subgraph (and in fact a maximum induced biclique) of `G_i`, where `i` is
the lowest `σ`-rank among vertices of `B`. -/
theorem lemma_atl1 {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (σ : V ≃ Fin n) {B : Finset V} (hB : IsMaximumInducedBiclique G B) :
    let i := minRank σ B hB.isInduced.nonempty
    B ⊆ subVerts G σ i ∧
      IsMaximumInducedBiclique (inducedGi G σ i) (B.subtype (· ∈ subVerts G σ i)) := by
  intro i
  have hsub : B ⊆ subVerts G σ i := biclique_subset_subVerts_min σ hB.isInduced
  refine ⟨hsub, isMaximumInducedBiclique_iff.mpr ⟨hB.isInduced.subtype_of_subset hsub, ?_⟩⟩
  intro B' hB'
  have hmap : IsInducedBiclique G (B'.map (Function.Embedding.subtype _)) := hB'.map_subtype
  have hle := hB.card_le hmap
  rw [Finset.card_map] at hle
  rwa [card_subtype_of_subset hsub]

/-- The valid `j > σ(v)` half of Lemma 3 (`\label{atm1}`, `main.tex:152`): no vertex set `B`
is contained in `V(G_j)` for any `j` strictly greater than `minRank σ B`. -/
theorem not_subset_subVerts_of_gt {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (σ : V ≃ Fin n) {B : Finset V} (hB : B.Nonempty) {j : Fin n}
    (hj : minRank σ B hB < j) :
    ¬ (B ⊆ subVerts G σ j) := by
  intro hsub
  have hvmem : σ.symm (minRank σ B hB) ∈ subVerts G σ j := hsub (symm_minRank_mem σ hB)
  have hle : j ≤ σ (σ.symm (minRank σ B hB)) :=
    mem_suffixVerts_iff.mp (subVerts_subset_suffixVerts G σ j hvmem)
  rw [Equiv.apply_symm_apply] at hle
  exact not_lt_of_ge hle hj

/-- Section 4.3 (`main.tex:200`): every induced biclique `B` of `G` is contained in `V(G_{i,x})`
where `i = minRank σ B hB.nonempty` and `x ∈ N_i(v_i)` is any vertex of `B` on the opposite side
from `v_i`. -/
theorem exists_neighbor_biclique_subset_subVertsPair {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} (σ : V ≃ Fin n) {B : Finset V} (hB : IsInducedBiclique G B) :
    let i := minRank σ B hB.nonempty
    ∃ x ∈ suffixNeighbors G σ i (σ.symm i), B ⊆ subVertsPair G σ i x := by
  intro i
  set v := σ.symm i
  have hvB : v ∈ B := symm_minRank_mem σ hB.nonempty
  obtain ⟨X, Y, hX, hY, hBXY, hXi, hYi, hcomp⟩ := isInducedBiclique_iff.mp hB
  have hbuild : ∀ {A C : Finset V},
      (B : Set V) = (A : Set V) ∪ (C : Set V) →
      C.Nonempty → v ∈ A → G.IsIndepSet (A : Set V) →
      G.IsCompleteBetween (A : Set V) (C : Set V) →
      ∃ x ∈ suffixNeighbors G σ i v, B ⊆ subVertsPair G σ i x := by
    intro A C hBAC ⟨x, hxC⟩ hvA hAi hAC
    have hxB : x ∈ B := Finset.mem_coe.mp (by rw [hBAC]; exact Or.inr hxC)
    refine ⟨x, mem_suffixNeighbors_iff.mpr ⟨minRank_le σ hB.nonempty hxB, hAC hvA hxC⟩, ?_⟩
    intro w hwB
    have hiw : i ≤ σ w := minRank_le σ hB.nonempty hwB
    have hwAC : w ∈ (A : Set V) ∨ w ∈ (C : Set V) := by
      have : w ∈ (B : Set V) := hwB
      rwa [hBAC] at this
    rw [mem_subVertsPair_iff]
    rcases hwAC with hwA | hwC
    · by_cases hvw : w = v
      · exact Or.inl hvw
      · right; right
        refine ⟨hiw, (hAC hwA hxC).symm,
          dist_eq_two_iff.mpr ⟨Ne.symm hvw, hAi hvA hwA (Ne.symm hvw),
            ⟨x, hAC hvA hxC, (hAC hwA hxC).symm⟩⟩⟩
    · exact Or.inr (Or.inl ⟨hiw, hAC hvA hwC⟩)
  have hvXY : v ∈ (X : Set V) ∨ v ∈ (Y : Set V) := by
    have : v ∈ (B : Set V) := hvB
    rwa [hBXY] at this
  rcases hvXY with hvX | hvY
  · exact hbuild hBXY hY hvX hXi hcomp
  · exact hbuild (by rw [hBXY, Set.union_comm]) hX hvY hYi hcomp.symm

end Lemma2AndContainment

section BipartiteSufficiency

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Sharp positive boundary for Lemma 1 (`\label{vert}`, `main.tex:122-125`): when `G` is
bipartite, every maximal (in particular, every maximum) induced biclique `B` of `G_i` contains
`v_i`. (Compare `not_lemma_vert` in `Counterexamples.lean` on general graphs.) -/
theorem lemma_vert_of_isBipartite {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (hbip : G.IsBipartite) (σ : V ≃ Fin n) (i : Fin n)
    {B : Finset (subVerts G σ i)} (hB : IsMaximalInducedBiclique (inducedGi G σ i) B) :
    ⟨σ.symm i, self_mem_subVerts G σ i⟩ ∈ B := by
  set v := σ.symm i
  set v' : subVerts G σ i := ⟨v, self_mem_subVerts G σ i⟩
  by_contra hv'not
  obtain ⟨X, Y, ⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩, hBXY, hXi, hYi, hcomp⟩ :=
    isInducedBiclique_iff.mp hB.isInduced
  have hadj₀ : G.Adj x₀.1 y₀.1 := hcomp hx₀ hy₀
  obtain ⟨s, t, hst⟩ := hbip.exists_isBipartiteWith
  have hv_in_st : v ∈ s ∨ v ∈ t := by
    rcases mem_subVerts_iff.mp x₀.2 with heq | ⟨_, hadj⟩ | ⟨_, hdist⟩
    · have hadjv : G.Adj v y₀.1 := by simpa [v, ← heq] using hadj₀
      rcases hst.mem_of_adj hadjv with ⟨hvs, _⟩ | ⟨hvt, _⟩
      · exact Or.inl hvs
      · exact Or.inr hvt
    · rcases hst.mem_of_adj hadj with ⟨hvs, _⟩ | ⟨hvt, _⟩
      · exact Or.inl hvs
      · exact Or.inr hvt
    · obtain ⟨_, _, u, hvu, _⟩ := dist_eq_two_iff.mp hdist
      rcases hst.mem_of_adj hvu with ⟨hvs, _⟩ | ⟨hvt, _⟩
      · exact Or.inl hvs
      · exact Or.inr hvt
  have hadd : ∀ {A C : Finset (subVerts G σ i)},
      (B : Set (subVerts G σ i)) = (A : Set _) ∪ (C : Set _) →
      C.Nonempty →
      (inducedGi G σ i).IsIndepSet (A : Set _) →
      (inducedGi G σ i).IsIndepSet (C : Set _) →
      (inducedGi G σ i).IsCompleteBetween (A : Set _) (C : Set _) →
      (∀ a ∈ A, ¬ G.Adj v a.1) → (∀ c ∈ C, G.Adj v c.1) → False := by
    intro A C hBAC hC hAi hCi hAC hnoA hallC
    have hB' : IsInducedBiclique (inducedGi G σ i) (insert v' B) := by
      refine isInducedBiclique_iff.mpr ⟨insert v' A, C, Finset.insert_nonempty v' A, hC, ?_,
        ?_, hCi, ?_⟩
      · rw [Finset.coe_insert, Finset.coe_insert, hBAC, Set.insert_union]
      · intro a ha b hb hab
        rw [Finset.coe_insert, Set.mem_insert_iff] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact (hab rfl).elim
        · exact hnoA b hb
        · exact fun hadj ↦ hnoA a ha hadj.symm
        · exact hAi ha hb hab
      · intro a ha c hc
        rw [Finset.coe_insert, Set.mem_insert_iff] at ha
        rcases ha with rfl | ha
        · exact hallC c hc
        · exact hAC ha hc
    have heq := hB.eq_of_subset hB' (Finset.subset_insert v' B)
    have : v' ∈ B := by
      rw [← heq]; exact Finset.mem_insert_self v' B
    exact hv'not this
  have hside_adj : ∀ (S T : Set V), G.IsBipartiteWith S T → v ∈ S →
      (∀ w : subVerts G σ i, w.1 ∈ S → ¬ G.Adj v w.1) ∧
      (∀ w : subVerts G σ i, w.1 ∈ T → G.Adj v w.1) := by
    intro S T hST hvS
    refine ⟨fun w hwS hadj ↦ Set.disjoint_left.mp hST.disjoint hwS (hST.mem_of_mem_adj hvS hadj),
      fun w hwT ↦ ?_⟩
    rcases mem_subVerts_iff.mp w.2 with heq | ⟨_, hadj⟩ | ⟨_, hdist⟩
    · have hvT : v ∈ T := by simpa [v, ← heq] using hwT
      exact absurd hvT (Set.disjoint_left.mp hST.disjoint hvS)
    · exact hadj
    · obtain ⟨_, _, u, hvu, huw⟩ := dist_eq_two_iff.mp hdist
      have huT : u ∈ T := hST.mem_of_mem_adj hvS hvu
      have hwS : w.1 ∈ S := hST.mem_of_mem_adj' huT huw.symm
      exact absurd hwT (Set.disjoint_left.mp hST.disjoint hwS)
  have hfinish : ∀ (S T : Set V), G.IsBipartiteWith S T → v ∈ S → False := by
    intro S T hST hvS
    obtain ⟨hnoS, hallT⟩ := hside_adj S T hST hvS
    rcases hST.mem_of_adj hadj₀ with ⟨hx₀S, hy₀T⟩ | ⟨hx₀T, hy₀S⟩
    · exact hadd hBXY ⟨y₀, hy₀⟩ hXi hYi hcomp
        (fun x hx ↦ hnoS x (hST.mem_of_mem_adj' hy₀T (hcomp hx hy₀)))
        (fun y hy ↦ hallT y (hST.mem_of_mem_adj hx₀S (hcomp hx₀ hy)))
    · exact hadd (by rw [hBXY, Set.union_comm]) ⟨x₀, hx₀⟩ hYi hXi hcomp.symm
        (fun y hy ↦ hnoS y (hST.mem_of_mem_adj' hx₀T (hcomp hx₀ hy).symm))
        (fun x hx ↦ hallT x (hST.mem_of_mem_adj hy₀S (hcomp hx hy₀).symm))
  rcases hv_in_st with hvs | hvt
  · exact hfinish s t hst hvs
  · exact hfinish t s hst.symm hvt

/-- Sharp positive boundary for Lemma 3 (`\label{atm1}`, `main.tex:144-147`): when `G` is
bipartite, a maximal (in particular, maximum) induced biclique `B` of `G` is not contained in
`V(G_j)` for any `j ≠ minRank σ B`. -/
theorem lemma_atm1_of_isBipartite {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (hbip : G.IsBipartite) (σ : V ≃ Fin n) {B : Finset V}
    (hB : IsMaximalInducedBiclique G B) {j : Fin n}
    (hj : j ≠ minRank σ B hB.isInduced.nonempty) :
    ¬ (B ⊆ subVerts G σ j) := by
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · intro hsub
    have hBsub : IsMaximalInducedBiclique (inducedGi G σ j) (B.subtype (· ∈ subVerts G σ j)) := by
      refine isMaximalInducedBiclique_iff.mpr ⟨hB.isInduced.subtype_of_subset hsub, ?_⟩
      intro B' hB' hle
      have hmap : IsInducedBiclique G (B'.map (Function.Embedding.subtype _)) := hB'.map_subtype
      have hBmap : B ⊆ B'.map (Function.Embedding.subtype _) := by
        intro v hv
        exact Finset.mem_map.mpr ⟨⟨v, hsub hv⟩, hle (Finset.mem_subtype.mpr hv), rfl⟩
      have heq := hB.eq_of_subset hmap hBmap
      ext ⟨w, hw⟩
      constructor
      · intro hw'
        have : w ∈ B := by
          rw [← heq]
          exact Finset.mem_map.mpr ⟨⟨w, hw⟩, hw', rfl⟩
        exact Finset.mem_subtype.mpr this
      · exact fun hw' ↦ hle hw'
    have hvj : ⟨σ.symm j, self_mem_subVerts G σ j⟩ ∈ B.subtype (· ∈ subVerts G σ j) :=
      lemma_vert_of_isBipartite hbip σ j hBsub
    have hvjB : σ.symm j ∈ B := Finset.mem_subtype.mp hvj
    have hle : minRank σ B hB.isInduced.nonempty ≤ σ (σ.symm j) :=
      minRank_le σ hB.isInduced.nonempty hvjB
    rw [Equiv.apply_symm_apply] at hle
    exact not_lt_of_ge hle hlt
  · exact not_subset_subVerts_of_gt σ hB.isInduced.nonempty hgt

/-- Sharp positive boundary for Corollary 1 (`\label{main}`, `main.tex:156-159`): when `G` is
bipartite, every maximum induced biclique `B` of `G` is contained in `V(G_i)` for a unique
index `i : Fin n`. -/
theorem corollary_main_of_isBipartite {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (hbip : G.IsBipartite) (σ : V ≃ Fin n) {B : Finset V}
    (hB : IsMaximumInducedBiclique G B) :
    ∃! i : Fin n, B ⊆ subVerts G σ i := by
  refine ⟨minRank σ B hB.isInduced.nonempty, biclique_subset_subVerts_min σ hB.isInduced, ?_⟩
  intro j hj
  by_contra hne
  exact lemma_atm1_of_isBipartite hbip σ hB.isMaximal hne hj

end BipartiteSufficiency

section Algorithm1AndCorrectness

/-- Specification of a maximum-biclique subroutine on finite graphs `H : SimpleGraph (Fin m)`:
it returns a maximum induced biclique of `H` when `H` has at least one edge, and `∅` otherwise. -/
def IsValidMaxBicliqueOracle
    (alg : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj], Finset (Fin m)) : Prop :=
  ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
    ((∃ u v : Fin m, H.Adj u v) → IsMaximumInducedBiclique H (alg m H)) ∧
    ((¬ ∃ u v : Fin m, H.Adj u v) → alg m H = ∅)

/-- Unconditional existence witness for `IsValidMaxBicliqueOracle` via exhaustive choice over
induced bicliques of `H`. -/
noncomputable def bruteForceMaxBiclique (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] :
    Finset (Fin m) := by
  classical
  exact if h : ∃ u v : Fin m, H.Adj u v then
    (exists_isMaximumInducedBiclique_of_exists_adj h).choose
  else ∅

/-- `bruteForceMaxBiclique` satisfies `IsValidMaxBicliqueOracle` unconditionally. -/
theorem isValidMaxBicliqueOracle_bruteForce :
    IsValidMaxBicliqueOracle bruteForceMaxBiclique := by
  intro m H _
  classical
  constructor
  · intro h
    simp only [bruteForceMaxBiclique]
    split_ifs
    exact (exists_isMaximumInducedBiclique_of_exists_adj h).choose_spec
  · intro h
    simp only [bruteForceMaxBiclique]
    split_ifs
    rfl

variable {V : Type u}

/-- Invoke `alg` on the induced subgraph `G[S]` by relabelling `S` via `S.equivFin` and lifting
the returned vertex set back to `Finset V`. -/
noncomputable def runOracleOnSubgraph
    (alg : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj], Finset (Fin m))
    (G : SimpleGraph V) (S : Finset V) : Finset V :=
  let e : S ≃ Fin S.card := S.equivFin
  let H : SimpleGraph (Fin S.card) := (G.induce (S : Set V)).map e.toEmbedding
  ((@alg S.card H (Classical.decRel H.Adj)).map e.symm.toEmbedding).map
    (Function.Embedding.subtype (· ∈ (S : Set V)))

/-- If `alg` is valid and `G[S]` has at least one edge, then `runOracleOnSubgraph alg G S` is an
induced biclique of `G` contained in `S` whose cardinality is at least that of any induced
biclique of `G` contained in `S`. -/
theorem runOracleOnSubgraph_spec
    {alg : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj], Finset (Fin m)}
    (halg : IsValidMaxBicliqueOracle alg)
    (G : SimpleGraph V) (S : Finset V) :
    (runOracleOnSubgraph alg G S = ∅ ∨ IsInducedBiclique G (runOracleOnSubgraph alg G S)) ∧
      (∀ B : Finset V, IsInducedBiclique G B → B ⊆ S →
        B.card ≤ (runOracleOnSubgraph alg G S).card) := by
  classical
  let e : S ≃ Fin S.card := S.equivFin
  let H : SimpleGraph (Fin S.card) := (G.induce (S : Set V)).map e.toEmbedding
  let res : Finset (Fin S.card) := @alg S.card H (Classical.decRel H.Adj)
  have hspec := @halg S.card H (Classical.decRel H.Adj)
  by_cases hedge : ∃ u v : Fin S.card, H.Adj u v
  · have hmaxH : IsMaximumInducedBiclique H res := hspec.1 hedge
    have hBack : (res.map e.symm.toEmbedding).map e.toEmbedding = res := by
      ext x; simp
    have hmap_back : IsMaximumInducedBiclique (G.induce (S : Set V))
        (res.map e.symm.toEmbedding) :=
      (isMaximumInducedBiclique_map_equiv_iff (G := G.induce (S : Set V))
        (B := res.map e.symm.toEmbedding) e).mp (by rwa [hBack])
    have hbicG : IsInducedBiclique G (runOracleOnSubgraph alg G S) :=
      hmap_back.isInduced.map_subtype
    refine ⟨Or.inr hbicG, fun B hB hBS ↦ ?_⟩
    have hBsub : IsInducedBiclique (G.induce (S : Set V)) (B.subtype (· ∈ S)) :=
      hB.subtype_of_subset hBS
    have hle := hmap_back.card_le hBsub
    rw [card_subtype_of_subset hBS] at hle
    simpa only [runOracleOnSubgraph, res, Finset.card_map] using hle
  · have hempty : res = ∅ := hspec.2 hedge
    have hres : runOracleOnSubgraph alg G S = ∅ := by
      change ((res.map e.symm.toEmbedding).map (Function.Embedding.subtype _)) = ∅
      rw [hempty, Finset.map_empty, Finset.map_empty]
    refine ⟨Or.inl hres, fun B hB hBS ↦ ?_⟩
    exfalso
    obtain ⟨u, huB, v, hvB, huv⟩ := hB.exists_adj
    apply hedge
    refine ⟨e ⟨u, hBS huB⟩, e ⟨v, hBS hvB⟩, ?_⟩
    rw [SimpleGraph.map_adj]
    exact ⟨⟨u, hBS huB⟩, ⟨v, hBS hvB⟩, huv, rfl, rfl⟩

/-- Compare two candidate sets and retain the strictly larger one (Line 8 of Algorithm 1,
`main.tex:179`). -/
def keepLarger (S B : Finset V) : Finset V :=
  if S.card < B.card then B else S

private lemma foldl_keepLarger_invariant {α : Type*} (f : α → Finset V) (l : List α)
    (S₀ : Finset V) (P : Finset V → Prop) (hS₀ : P S₀)
    (hf : ∀ a ∈ l, P (f a)) :
    P (l.foldl (fun S a ↦ keepLarger S (f a)) S₀) ∧
      S₀.card ≤ (l.foldl (fun S a ↦ keepLarger S (f a)) S₀).card ∧
      ∀ a ∈ l, (f a).card ≤ (l.foldl (fun S a ↦ keepLarger S (f a)) S₀).card := by
  induction l generalizing S₀ with
  | nil => exact ⟨hS₀, le_rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | cons a t ih =>
    have hstepP : P (keepLarger S₀ (f a)) := by
      unfold keepLarger
      split_ifs
      · exact hf a (List.mem_cons_self ..)
      · exact hS₀
    have hstep_ge_S₀ : S₀.card ≤ (keepLarger S₀ (f a)).card := by
      unfold keepLarger; split_ifs <;> omega
    have hstep_ge_fa : (f a).card ≤ (keepLarger S₀ (f a)).card := by
      unfold keepLarger; split_ifs <;> omega
    obtain ⟨hPt, hge_step, hge_t⟩ :=
      ih (keepLarger S₀ (f a)) hstepP (fun b hb ↦ hf b (List.mem_cons_of_mem a hb))
    refine ⟨hPt, hstep_ge_S₀.trans hge_step, fun b hb ↦ ?_⟩
    rcases List.mem_cons.mp hb with rfl | hbt
    · exact hstep_ge_fa.trans hge_step
    · exact hge_t b hbt

variable [Fintype V] [DecidableEq V]

/-- Section 4.3, Algorithm 1 (`\label{algo}`, `main.tex:162-187`): iterate over all vertices
`v_i` (`i = 0, ..., n - 1`) and all neighbors `x ∈ N(v_i)`, run the maximum-biclique subroutine
on `G_{i,x}`, and return the largest biclique encountered. -/
noncomputable def algo1 (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (σ : V ≃ Fin n)
    (alg : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj], Finset (Fin m)) :
    Finset V :=
  (List.finRange n).foldl (fun S i ↦
    ((List.finRange n).filter (fun r ↦ G.Adj (σ.symm i) (σ.symm r))).foldl (fun S' r ↦
      keepLarger S' (runOracleOnSubgraph alg G (subVertsPair G σ i (σ.symm r)))) S) ∅

/-- Section 4.3, Theorem 1 (`\label{corre}`, `main.tex:193-196`): given a valid maximum-biclique
subroutine and any finite graph `G` containing at least one edge, Algorithm 1 outputs a maximum
induced biclique of `G`. -/
theorem theorem_corre (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (σ : V ≃ Fin n)
    {alg : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj], Finset (Fin m)}
    (halg : IsValidMaxBicliqueOracle alg)
    (hedge : ∃ u v : V, G.Adj u v) :
    IsMaximumInducedBiclique G (algo1 G σ alg) := by
  let P : Finset V → Prop := fun S ↦ S = ∅ ∨ IsInducedBiclique G S
  have houter : ∀ (l : List (Fin n)) (S₀ : Finset V), P S₀ →
      P (l.foldl (fun S i ↦
        ((List.finRange n).filter (fun r ↦ G.Adj (σ.symm i) (σ.symm r))).foldl (fun S' r ↦
          keepLarger S' (runOracleOnSubgraph alg G (subVertsPair G σ i (σ.symm r)))) S) S₀) ∧
      S₀.card ≤ (l.foldl (fun S i ↦
        ((List.finRange n).filter (fun r ↦ G.Adj (σ.symm i) (σ.symm r))).foldl (fun S' r ↦
          keepLarger S' (runOracleOnSubgraph alg G (subVertsPair G σ i (σ.symm r)))) S) S₀).card ∧
      ∀ i ∈ l, ∀ r : Fin n, G.Adj (σ.symm i) (σ.symm r) →
        (runOracleOnSubgraph alg G (subVertsPair G σ i (σ.symm r))).card ≤
          (l.foldl (fun S i ↦
            ((List.finRange n).filter (fun r ↦ G.Adj (σ.symm i) (σ.symm r))).foldl
              (fun S' r ↦
                keepLarger S' (runOracleOnSubgraph alg G (subVertsPair G σ i (σ.symm r))))
              S) S₀).card := by
    intro l
    induction l with
    | nil =>
      intro S₀ hS₀
      exact ⟨hS₀, le_rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩
    | cons i t ih =>
      intro S₀ hS₀
      let inner := ((List.finRange n).filter (fun r ↦ G.Adj (σ.symm i) (σ.symm r))).foldl
        (fun S' r ↦ keepLarger S' (runOracleOnSubgraph alg G (subVertsPair G σ i (σ.symm r)))) S₀
      obtain ⟨hPinner, hge_S₀, hge_inner⟩ :=
        foldl_keepLarger_invariant
          (fun r ↦ runOracleOnSubgraph alg G (subVertsPair G σ i (σ.symm r)))
          ((List.finRange n).filter (fun r ↦ G.Adj (σ.symm i) (σ.symm r)))
          S₀ P hS₀ (fun r _ ↦ (runOracleOnSubgraph_spec halg G _).1)
      obtain ⟨hPt, hge_inner_t, hge_t⟩ := ih inner hPinner
      refine ⟨hPt, hge_S₀.trans hge_inner_t, fun j hj r hadj ↦ ?_⟩
      rcases List.mem_cons.mp hj with rfl | hjt
      · have hr : r ∈ (List.finRange n).filter (fun r ↦ G.Adj (σ.symm j) (σ.symm r)) := by
          simp [hadj]
        exact (hge_inner r hr).trans hge_inner_t
      · exact hge_t j hjt r hadj
  obtain ⟨hPout, _, hge_all⟩ := houter (List.finRange n) ∅ (Or.inl rfl)
  obtain ⟨Bstar, hBstar⟩ := exists_isMaximumInducedBiclique_of_exists_adj hedge
  obtain ⟨x, hxN, hBsub⟩ := exists_neighbor_biclique_subset_subVertsPair σ hBstar.isInduced
  set i := minRank σ Bstar hBstar.isInduced.nonempty
  have hadj_vx : G.Adj (σ.symm i) (σ.symm (σ x)) := by
    rw [Equiv.symm_apply_apply]
    exact (mem_suffixNeighbors_iff.mp hxN).2
  have hBcard_le_sub : Bstar.card ≤
      (runOracleOnSubgraph alg G (subVertsPair G σ i (σ.symm (σ x)))).card := by
    rw [Equiv.symm_apply_apply]
    exact (runOracleOnSubgraph_spec halg G _).2 Bstar hBstar.isInduced hBsub
  have hBcard_le_out : Bstar.card ≤ (algo1 G σ alg).card :=
    hBcard_le_sub.trans (hge_all i (List.mem_finRange i) (σ x) hadj_vx)
  have hout_bic : IsInducedBiclique G (algo1 G σ alg) := by
    rcases hPout with hempty | hbic
    · exfalso
      have h2 := hBstar.isInduced.two_le_card
      change algo1 G σ alg = ∅ at hempty
      rw [hempty, Finset.card_empty] at hBcard_le_out
      omega
    · exact hbic
  exact isMaximumInducedBiclique_iff.mpr
    ⟨hout_bic, fun B' hB' ↦ (hBstar.card_le hB').trans hBcard_le_out⟩

/-- First claim of the proof of Theorem 1 (`main.tex:199`): the returned set `S` is nonempty
whenever `G` has at least one edge. -/
theorem algo1_nonempty (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (σ : V ≃ Fin n)
    {alg : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj], Finset (Fin m)}
    (halg : IsValidMaxBicliqueOracle alg)
    (hedge : ∃ u v : V, G.Adj u v) :
    (algo1 G σ alg).Nonempty :=
  (theorem_corre G σ halg hedge).isInduced.nonempty

end Algorithm1AndCorrectness

section Algorithm1Complexity

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Total oracle-call running time of Algorithm 1 on `(G, σ)` when the maximum-biclique
subroutine takes time `T m` on graphs of order `m`. -/
noncomputable def algo1OracleTime (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (σ : V ≃ Fin n) (T : ℕ → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ x ∈ G.neighborFinset (σ.symm i), T (subVertsPair G σ i x).card

/-- Expansion of `algo1OracleTime` as the sum of subroutine costs over all `(i, x)` pairs. -/
theorem algo1OracleTime_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (σ : V ≃ Fin n) (T : ℕ → ℝ) :
    algo1OracleTime G σ T =
      ∑ i : Fin n, ∑ x ∈ G.neighborFinset (σ.symm i), T (subVertsPair G σ i x).card := by
  rfl

/-- Sharp corrected complexity bound for Algorithm 1 (cf. Theorem 2,
`main.tex:207-210`, whose literal `O(n c^Δ Δ^{O(1)})` claim is refuted in
`Counterexamples.lean`): because `|V(G_{i,k})| ≤ 2 * Δ(G)`, invoking an `O(c^m (m+1)^d)`
maximum-biclique oracle across all `≤ n * Δ(G)` subgraphs `G_{i,k}` runs in time
`O(n c^{2Δ} (Δ + 1)^{d + 1})`. -/
theorem algo1_complexity_two_delta (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (σ : V ≃ Fin n) {c C : ℝ} {d : ℕ} (hc : 1 ≤ c) (hC : 0 ≤ C)
    (T : ℕ → ℝ) (hT : ∀ m : ℕ, T m ≤ C * c ^ m * (m + 1 : ℝ) ^ d) :
    algo1OracleTime G σ T ≤
      (C * (2 : ℝ) ^ d) * (n : ℝ) * c ^ (2 * G.maxDegree) *
        ((G.maxDegree : ℝ) + 1) ^ (d + 1) := by
  let Δ := G.maxDegree
  have hterm : ∀ (i : Fin n), ∀ x ∈ G.neighborFinset (σ.symm i),
      T (subVertsPair G σ i x).card ≤
        (C * (2 : ℝ) ^ d) * c ^ (2 * Δ) * ((Δ : ℝ) + 1) ^ d := by
    intro i x hx
    have hadj : G.Adj (σ.symm i) x := (SimpleGraph.mem_neighborFinset G (σ.symm i) x).mp hx
    have hcard : (subVertsPair G σ i x).card ≤ 2 * Δ := card_subVertsPair_le G σ i hadj
    have hpow_c : c ^ (subVertsPair G σ i x).card ≤ c ^ (2 * Δ) :=
      pow_le_pow_right₀ hc hcard
    have hbase : ((subVertsPair G σ i x).card : ℝ) + 1 ≤ 2 * ((Δ : ℝ) + 1) := by
      have hcardR : ((subVertsPair G σ i x).card : ℝ) ≤ 2 * (Δ : ℝ) := by exact_mod_cast hcard
      linarith
    have hpow_d : (((subVertsPair G σ i x).card : ℝ) + 1) ^ d ≤
        (2 : ℝ) ^ d * ((Δ : ℝ) + 1) ^ d := by
      calc (((subVertsPair G σ i x).card : ℝ) + 1) ^ d
          ≤ (2 * ((Δ : ℝ) + 1)) ^ d := by gcongr
        _ = (2 : ℝ) ^ d * ((Δ : ℝ) + 1) ^ d := mul_pow 2 ((Δ : ℝ) + 1) d
    calc T (subVertsPair G σ i x).card
        ≤ C * c ^ (subVertsPair G σ i x).card * (((subVertsPair G σ i x).card : ℝ) + 1) ^ d :=
          hT _
      _ ≤ C * c ^ (2 * Δ) * ((2 : ℝ) ^ d * ((Δ : ℝ) + 1) ^ d) := by gcongr
      _ = (C * (2 : ℝ) ^ d) * c ^ (2 * Δ) * ((Δ : ℝ) + 1) ^ d := by ring
  have hnonneg : 0 ≤ (C * (2 : ℝ) ^ d) * c ^ (2 * Δ) * ((Δ : ℝ) + 1) ^ d := by positivity
  calc algo1OracleTime G σ T
      ≤ ∑ i : Fin n, ∑ _x ∈ G.neighborFinset (σ.symm i),
          (C * (2 : ℝ) ^ d) * c ^ (2 * Δ) * ((Δ : ℝ) + 1) ^ d :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun x hx ↦ hterm i x hx
    _ = ∑ i : Fin n, ((G.neighborFinset (σ.symm i)).card : ℝ) *
          ((C * (2 : ℝ) ^ d) * c ^ (2 * Δ) * ((Δ : ℝ) + 1) ^ d) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ _i : Fin n, ((Δ : ℝ) + 1) *
          ((C * (2 : ℝ) ^ d) * c ^ (2 * Δ) * ((Δ : ℝ) + 1) ^ d) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine mul_le_mul_of_nonneg_right ?_ hnonneg
        have hdeg : (G.neighborFinset (σ.symm i)).card ≤ Δ := by
          rw [G.card_neighborFinset_eq_degree (σ.symm i)]
          exact G.degree_le_maxDegree (σ.symm i)
        have hdegR : ((G.neighborFinset (σ.symm i)).card : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hdeg
        linarith
    _ = (n : ℝ) * (((Δ : ℝ) + 1) * ((C * (2 : ℝ) ^ d) * c ^ (2 * Δ) * ((Δ : ℝ) + 1) ^ d)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (C * (2 : ℝ) ^ d) * (n : ℝ) * c ^ (2 * Δ) * ((Δ : ℝ) + 1) ^ (d + 1) := by
        rw [pow_succ]; ring

end Algorithm1Complexity

section NonVacuityWitness

/-- Concrete complete bipartite graph `K_{2,3}` on `Fin 5` (parts `{0, 1}` and `{2, 3, 4}`). -/
def k23Graph : SimpleGraph (Fin 5) where
  Adj u v := (u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2)
  symm := ⟨fun _ _ h ↦ h.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩)⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Decidable adjacency for `k23Graph`. -/
instance instDecidableRelK23 : DecidableRel k23Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2)))

/-- Non-degenerate concrete witness on `K_{2,3}`: it is bipartite with edges, `algo1` with
`bruteForceMaxBiclique` outputs a maximum induced biclique of size `5`, and every maximum
induced biclique lies in a unique `G_i`. -/
theorem algorithm_witness_k23 :
    let σ : Fin 5 ≃ Fin 5 := Equiv.refl (Fin 5)
    k23Graph.IsBipartite ∧
      IsMaximumInducedBiclique k23Graph (algo1 k23Graph σ bruteForceMaxBiclique) ∧
      (algo1 k23Graph σ bruteForceMaxBiclique).card = 5 ∧
      ∃! i : Fin 5, (algo1 k23Graph σ bruteForceMaxBiclique) ⊆ subVerts k23Graph σ i := by
  intro σ
  have hbip : k23Graph.IsBipartite := by
    refine SimpleGraph.IsBipartiteWith.isBipartite (s := {u : Fin 5 | u.val < 2})
      (t := {u : Fin 5 | 2 ≤ u.val}) ⟨?_, fun u v hadj ↦ ?_⟩
    · rw [Set.disjoint_left]
      intro u hu1 hu2
      simp only [Set.mem_ofPred_eq] at hu1 hu2
      omega
    · exact hadj
  have hedge : ∃ u v : Fin 5, k23Graph.Adj u v := ⟨0, 2, by decide⟩
  have hmax : IsMaximumInducedBiclique k23Graph (algo1 k23Graph σ bruteForceMaxBiclique) :=
    theorem_corre k23Graph σ isValidMaxBicliqueOracle_bruteForce hedge
  have huniv_bic : IsInducedBiclique k23Graph Finset.univ := by
    refine isInducedBiclique_iff.mpr
      ⟨({0, 1} : Finset (Fin 5)), ({2, 3, 4} : Finset (Fin 5)), by decide, by decide, ?_,
        ?_, ?_, ?_⟩
    · ext w
      fin_cases w <;> simp
    · intro u hu v hv _
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide
    · intro u hu v hv _
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> decide
    · intro u hu v hv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> decide
  have hcard : (algo1 k23Graph σ bruteForceMaxBiclique).card = 5 := by
    have hge : 5 ≤ (algo1 k23Graph σ bruteForceMaxBiclique).card := by
      have h := hmax.card_le huniv_bic
      simpa using h
    have hle : (algo1 k23Graph σ bruteForceMaxBiclique).card ≤ 5 := by
      have h := Finset.card_le_univ (algo1 k23Graph σ bruteForceMaxBiclique)
      simpa using h
    omega
  exact ⟨hbip, hmax, hcard, corollary_main_of_isBipartite hbip σ hmax⟩

end NonVacuityWitness

end Papers.arxiv_2412_11234
