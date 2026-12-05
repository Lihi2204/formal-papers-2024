module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Dutta, Arnab Bhattacharya, "RSVP:
   Beyond Weisfeiler Lehman Graph Isomorphism Test", arXiv:2409.20157,
   https://arxiv.org/abs/2409.20157. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.WeisfeilerLeman
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2409_20157.Correctness
import CslibFrontier.Foundations.Data.Fintype.FiberEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weisfeiler–Lehman Indistinguishability and RSVP Separation Benchmarks

This module formalizes the graph isomorphism separation benchmarks from Section 2 and Section 4 of
Dutta and Bhattacharya (arXiv:2409.20157, Fig. 1(a), Fig. 1(b), `main.tex:119-122, 139-141,
244-247, 402-404`):

1. **General 2-FWL indistinguishability of strongly regular graphs**: any two finite graphs
   satisfying `SimpleGraph.IsSRGWith n k ℓ μ` have identical 2-dimensional folklore
   Weisfeiler–Lehman (`2`-FWL, equivalent to oblivious `3`-WL in the paper's terminology) color
   histograms in every round (`isSRGWith_wlHistogram_two_eq`), as well as identical 1-WL color
   refinement histograms (`isSRGWith_colorHistogram_eq`).
2. **Exact RSVP signatures of `(16, 6, 2, 2)` strongly regular graphs**: a conceptual derivation
   showing that for every graph with `IsSRGWith 16 6 2 2` and every `v₁ ≠ vₜ`, the active hops
   are `{2, 3, 4}`, `avpdQ` at hops `3` and `4` is identically `8 / 5`, and the hop-`2` factor
   equals `1` if the two common neighbors of `v₁, vₜ` are adjacent and `2` otherwise.
3. **Fig. 1(a) (`C₆` vs `2 K₃`)**: `cycle6Graph` and `twoTrianglesGraph` on `Fin 6` are both
   `2`-regular, hence indistinguishable by `1`-WL in every round, yet separated by RSVP for every
   positive encoding `P` (including `rsvpPrime`).
4. **Fig. 1(b) (`4×4` Rook's graph vs Shrikhande graph)**: `rook4Graph` and `shrikhandeGraph` on
   `ZMod 4 × ZMod 4` both satisfy `IsSRGWith 16 6 2 2`, hence are indistinguishable by both `1`-WL
   and `2`-FWL (`3`-WL) in every round, yet separated by RSVP for every encoding `P` with
   `∀ h, 2 ≤ P h` (including every `IsPrimeEncoding P` and `rsvpPrime`).

## Main definitions

* `Papers.arxiv_2409_20157.cycle6Graph`, `Papers.arxiv_2409_20157.twoTrianglesGraph`: the
  6-cycle `C₆` and disjoint union `2 K₃` on `Fin 6` (Fig. 1(a)).
* `Papers.arxiv_2409_20157.rook4Graph`, `Papers.arxiv_2409_20157.shrikhandeGraph`: the `4×4`
  Rook's graph and Shrikhande graph on `ZMod 4 × ZMod 4` (Fig. 1(b)).

## Main results

* `Papers.arxiv_2409_20157.isSRGWith_wlHistogram_two_eq`: any two strongly regular graphs with
  identical parameters `(n, k, ℓ, μ)` have equal `2`-FWL histograms in every round.
* `Papers.arxiv_2409_20157.cycle6_twoTriangles_wl1_indistinguishable` and
  `Papers.arxiv_2409_20157.cycle6_twoTriangles_rsvp_separated`: `1`-WL fails on `(C₆, 2 K₃)`,
  while RSVP separates them.
* `Papers.arxiv_2409_20157.rook4_shrikhande_wl2_indistinguishable` and
  `Papers.arxiv_2409_20157.rook4_shrikhande_rsvp_separated`: `1`-WL and `2`-FWL fail on
  `(Rook₄, Shrikhande)`, while RSVP separates them for every `P` with `∀ h, 2 ≤ P h`.
-/

public section

namespace Papers.arxiv_2409_20157

open Finset SimpleGraph

/-! ### Part 1: 2-FWL Indistinguishability of Strongly Regular Graphs -/

section SRGWeisfeilerLeman

variable {V V₁ V₂ : Type*}

private theorem card_sdiff_eq_sub_inter [DecidableEq V] (s t : Finset V) :
    #(s \ t) = #s - #(s ∩ t) := by
  have := Finset.card_sdiff_add_card_inter s t
  omega

/-- Classification of a vertex `v` relative to an ordered pair `u : Fin 2 → V` by equality and
adjacency to `u 0` and `u 1`. -/
private def srgTripleClass (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (u : Fin 2 → V) (v : V) : Bool × Bool × Bool × Bool :=
  (decide (v = u 0), decide (v = u 1), decide (G.Adj v (u 0)), decide (G.Adj v (u 1)))

/-- Expected cardinality of each `srgTripleClass` fiber in a strongly regular graph with
parameters `(n, k, ℓ, μ)`, given `(decide (u 0 = u 1), decide (G.Adj (u 0) (u 1)))`. -/
private def srgTripleCount (n k ℓ μ : ℕ) (eq01 adj01 : Bool) :
    Bool × Bool × Bool × Bool → ℕ
  | (true, true, false, false) => if eq01 then 1 else 0
  | (true, false, false, true) => if !eq01 && adj01 then 1 else 0
  | (true, false, false, false) => if !eq01 && !adj01 then 1 else 0
  | (false, true, true, false) => if !eq01 && adj01 then 1 else 0
  | (false, true, false, false) => if !eq01 && !adj01 then 1 else 0
  | (false, false, true, true) =>
      if eq01 then k else if adj01 then ℓ else μ
  | (false, false, true, false) =>
      if eq01 then 0 else if adj01 then k - ℓ - 1 else k - μ
  | (false, false, false, true) =>
      if eq01 then 0 else if adj01 then k - ℓ - 1 else k - μ
  | (false, false, false, false) =>
      if eq01 then n - k - 1 else if adj01 then n - (2 * k - ℓ) else n - (2 * k - μ + 2)
  | _ => 0

private theorem card_inter_neighborFinset_eq [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (v w : V) :
    #(G.neighborFinset v ∩ G.neighborFinset w) = Fintype.card (G.commonNeighbors v w) := by
  rw [← Set.toFinset_card]
  congr 1
  ext x
  simp only [Finset.mem_inter, mem_neighborFinset, Set.mem_toFinset, mem_commonNeighbors]

private theorem card_filter_srgTripleClass [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k ℓ μ : ℕ} (hG : G.IsSRGWith n k ℓ μ)
    (u : Fin 2 → V) (c : Bool × Bool × Bool × Bool) :
    #(Finset.univ.filter fun v ↦ srgTripleClass G u v = c) =
      srgTripleCount n k ℓ μ (decide (u 0 = u 1)) (decide (G.Adj (u 0) (u 1))) c := by
  have hcardV : Fintype.card V = n := hG.card
  have hdeg : ∀ z : V, #(G.neighborFinset z) = k := fun z ↦ by
    rw [card_neighborFinset_eq_degree, hG.regular.degree_eq]
  have hinter_eq : ∀ z w : V, #(G.neighborFinset z ∩ G.neighborFinset w) =
      Fintype.card (G.commonNeighbors z w) := card_inter_neighborFinset_eq
  rcases c with ⟨b0, b1, a0, a1⟩
  by_cases hxy : u 0 = u 1
  · have hnadj : ¬G.Adj (u 0) (u 1) := by rw [hxy]; exact G.loopless.irrefl _
    simp only [decide_eq_true hxy, decide_eq_false hnadj]
    cases b0 <;> cases b1 <;> cases a0 <;> cases a1 <;>
      simp only [srgTripleCount, ↓reduceIte, Bool.not_true, Bool.false_and, Bool.false_eq_true]
    all_goals
      try
        (rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
         intro v _ hv
         simp only [srgTripleClass, hxy, Prod.mk.injEq, decide_eq_true_eq,
           decide_eq_false_iff_not] at hv
         rcases hv with ⟨h1, h2, h3, h4⟩
         first | exact h1 h2 | exact h2 h1 | exact h3 h4 | exact h4 h3 |
           (subst h1; exact G.loopless.irrefl _ h3))
    · -- `(false, false, false, false)` when `u 0 = u 1`
      have hset : (Finset.univ.filter fun v : V ↦
          srgTripleClass G u v = (false, false, false, false)) =
          (G.neighborFinset (u 1) ∪ {u 1})ᶜ := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, srgTripleClass, hxy,
          Prod.mk.injEq, decide_eq_false_iff_not, Finset.mem_compl, Finset.mem_union,
          mem_neighborFinset, Finset.mem_singleton, not_or, adj_comm]
        tauto
      rw [hset, Finset.card_compl, hcardV]
      have hdisj : Disjoint (G.neighborFinset (u 1)) {u 1} := by
        rw [Finset.disjoint_singleton_right, mem_neighborFinset]
        exact G.loopless.irrefl _
      rw [Finset.card_union_of_disjoint hdisj, hdeg (u 1), Finset.card_singleton]
      omega
    · -- `(false, false, true, true)` when `u 0 = u 1`
      have hset : (Finset.univ.filter fun v : V ↦
          srgTripleClass G u v = (false, false, true, true)) = G.neighborFinset (u 1) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, srgTripleClass, hxy,
          Prod.mk.injEq, decide_eq_false_iff_not, decide_eq_true_eq, mem_neighborFinset, adj_comm]
        exact ⟨fun h ↦ h.2.2.1, fun h ↦ ⟨G.ne_of_adj h, G.ne_of_adj h, h, h⟩⟩
      rw [hset, hdeg (u 1)]
    · -- `(true, true, false, false)` when `u 0 = u 1`
      have hset : (Finset.univ.filter fun v : V ↦
          srgTripleClass G u v = (true, true, false, false)) = {u 1} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, srgTripleClass, hxy,
          Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h, by rw [h]; exact G.loopless.irrefl _,
          by rw [h]; exact G.loopless.irrefl _⟩⟩
      rw [hset, Finset.card_singleton]
  · by_cases hadj : G.Adj (u 0) (u 1)
    · simp only [decide_eq_false hxy, decide_eq_true hadj]
      have hcommon : #(G.neighborFinset (u 0) ∩ G.neighborFinset (u 1)) = ℓ := by
        rw [hinter_eq, hG.of_adj (u 0) (u 1) hadj]
      have hunion : #(G.neighborFinset (u 0) ∪ G.neighborFinset (u 1)) = 2 * k - ℓ :=
        hG.card_neighborFinset_union_of_adj hadj
      cases b0 <;> cases b1 <;> cases a0 <;> cases a1 <;>
        simp only [srgTripleCount, ↓reduceIte, Bool.not_false, Bool.true_and, Bool.not_true,
          Bool.and_false, Bool.false_eq_true]
      all_goals
        try
          (rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
           intro v _ hv
           simp only [srgTripleClass, Prod.mk.injEq, decide_eq_true_eq,
             decide_eq_false_iff_not] at hv
           rcases hv with ⟨h1, h2, h3, h4⟩
           first | (subst h1; exact hxy h2) | (subst h1; exact G.loopless.irrefl _ h3) |
             (subst h1; exact h4 hadj) | (subst h2; exact G.loopless.irrefl _ h4) |
             (subst h2; exact h3 hadj.symm))
      · -- `(false, false, false, false)` when `u 0 ≠ u 1`, `G.Adj (u 0) (u 1)`
        have hset : (Finset.univ.filter fun v : V ↦
            srgTripleClass G u v = (false, false, false, false)) =
            (G.neighborFinset (u 0) ∪ G.neighborFinset (u 1))ᶜ := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, srgTripleClass, Prod.mk.injEq,
            decide_eq_false_iff_not, Finset.mem_compl, Finset.mem_union, mem_neighborFinset,
            not_or, adj_comm]
          refine ⟨fun h ↦ ⟨h.2.2.1, h.2.2.2⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_, h1, h2⟩⟩
          · rintro rfl; exact h2 hadj
          · rintro rfl; exact h1 hadj.symm
        rw [hset, Finset.card_compl, hcardV, hunion]
      · -- `(false, false, false, true)` when `u 0 ≠ u 1`, `G.Adj (u 0) (u 1)`
        have hset : (Finset.univ.filter fun v : V ↦
            srgTripleClass G u v = (false, false, false, true)) =
            (G.neighborFinset (u 1) \ G.neighborFinset (u 0)) \ {u 0} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, srgTripleClass, Prod.mk.injEq,
            decide_eq_false_iff_not, decide_eq_true_eq, Finset.mem_sdiff, mem_neighborFinset,
            Finset.mem_singleton, adj_comm]
          refine ⟨fun ⟨h1, _, h3, h4⟩ ↦ ⟨⟨h4, h3⟩, h1⟩, fun ⟨⟨h4, h3⟩, h1⟩ ↦
            ⟨h1, G.ne_of_adj h4, h3, h4⟩⟩
        have hx_mem : u 0 ∈ G.neighborFinset (u 1) \ G.neighborFinset (u 0) := by
          simp only [Finset.mem_sdiff, mem_neighborFinset]
          exact ⟨hadj.symm, G.loopless.irrefl _⟩
        rw [hset, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hx_mem),
          Finset.card_singleton, card_sdiff_eq_sub_inter, Finset.inter_comm, hdeg (u 1), hcommon]
      · -- `(false, false, true, false)` when `u 0 ≠ u 1`, `G.Adj (u 0) (u 1)`
        have hset : (Finset.univ.filter fun v : V ↦
            srgTripleClass G u v = (false, false, true, false)) =
            (G.neighborFinset (u 0) \ G.neighborFinset (u 1)) \ {u 1} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, srgTripleClass, Prod.mk.injEq,
            decide_eq_false_iff_not, decide_eq_true_eq, Finset.mem_sdiff, mem_neighborFinset,
            Finset.mem_singleton, adj_comm]
          refine ⟨fun ⟨_, h2, h3, h4⟩ ↦ ⟨⟨h3, h4⟩, h2⟩, fun ⟨⟨h3, h4⟩, h2⟩ ↦
            ⟨G.ne_of_adj h3, h2, h3, h4⟩⟩
        have hy_mem : u 1 ∈ G.neighborFinset (u 0) \ G.neighborFinset (u 1) := by
          simp only [Finset.mem_sdiff, mem_neighborFinset]
          exact ⟨hadj, G.loopless.irrefl _⟩
        rw [hset, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hy_mem),
          Finset.card_singleton, card_sdiff_eq_sub_inter, hdeg (u 0), hcommon]
      · -- `(false, false, true, true)` when `u 0 ≠ u 1`, `G.Adj (u 0) (u 1)`
        have hset : (Finset.univ.filter fun v : V ↦
            srgTripleClass G u v = (false, false, true, true)) =
            G.neighborFinset (u 0) ∩ G.neighborFinset (u 1) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, srgTripleClass, Prod.mk.injEq,
            decide_eq_false_iff_not, decide_eq_true_eq, Finset.mem_inter, mem_neighborFinset,
            adj_comm]
          exact ⟨fun ⟨_, _, h3, h4⟩ ↦ ⟨h3, h4⟩,
            fun ⟨h3, h4⟩ ↦ ⟨G.ne_of_adj h3, G.ne_of_adj h4, h3, h4⟩⟩
        rw [hset, hcommon]
      · -- `(false, true, true, false)` when `u 0 ≠ u 1`, `G.Adj (u 0) (u 1)`
        have hset : (Finset.univ.filter fun v : V ↦
            srgTripleClass G u v = (false, true, true, false)) = {u 1} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, srgTripleClass, Prod.mk.injEq,
            decide_eq_false_iff_not, decide_eq_true_eq, Finset.mem_singleton]
          exact ⟨fun h ↦ h.2.1,
            fun h ↦ ⟨by rw [h]; exact Ne.symm hxy, h, by rw [h]; exact hadj.symm,
              by rw [h]; exact G.loopless.irrefl _⟩⟩
        rw [hset, Finset.card_singleton]
      · -- `(true, false, false, true)` when `u 0 ≠ u 1`, `G.Adj (u 0) (u 1)`
        have hset : (Finset.univ.filter fun v : V ↦
            srgTripleClass G u v = (true, false, false, true)) = {u 0} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, srgTripleClass, Prod.mk.injEq,
            decide_eq_false_iff_not, decide_eq_true_eq, Finset.mem_singleton]
          exact ⟨fun h ↦ h.1,
            fun h ↦ ⟨h, by rw [h]; exact hxy, by rw [h]; exact G.loopless.irrefl _,
              by rw [h]; exact hadj⟩⟩
        rw [hset, Finset.card_singleton]
    · simp only [decide_eq_false hxy, decide_eq_false hadj]
      have hcommon : #(G.neighborFinset (u 0) ∩ G.neighborFinset (u 1)) = μ := by
        rw [hinter_eq, hG.of_not_adj hxy hadj]
      have hunion : #(G.neighborFinset (u 0) ∪ G.neighborFinset (u 1)) = 2 * k - μ :=
        hG.card_neighborFinset_union_of_not_adj hxy hadj
      cases b0 <;> cases b1 <;> cases a0 <;> cases a1 <;>
        simp only [srgTripleCount, ↓reduceIte, Bool.not_false, Bool.true_and, Bool.and_false,
          Bool.false_eq_true]
      all_goals
        try
          (rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
           intro v _ hv
           simp only [srgTripleClass, Prod.mk.injEq, decide_eq_true_eq,
             decide_eq_false_iff_not] at hv
           rcases hv with ⟨h1, h2, h3, h4⟩
           first | (subst h1; exact hxy h2) | (subst h1; exact G.loopless.irrefl _ h3) |
             (subst h1; exact hadj h4) | (subst h2; exact G.loopless.irrefl _ h4) |
             (subst h2; exact hadj h3.symm))
      · -- `(false, false, false, false)` when `u 0 ≠ u 1`, `¬G.Adj (u 0) (u 1)`
        have hset : (Finset.univ.filter fun v : V ↦
            srgTripleClass G u v = (false, false, false, false)) =
            (G.neighborFinset (u 0) ∪ G.neighborFinset (u 1) ∪ {u 0, u 1})ᶜ := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, srgTripleClass, Prod.mk.injEq,
            decide_eq_false_iff_not, Finset.mem_compl, Finset.mem_union, mem_neighborFinset,
            Finset.mem_insert, Finset.mem_singleton, not_or, adj_comm]
          tauto
        have hdisj : Disjoint (G.neighborFinset (u 0) ∪ G.neighborFinset (u 1)) {u 0, u 1} := by
          rw [Finset.disjoint_left]
          intro v hv hxy_mem
          simp only [Finset.mem_union, mem_neighborFinset] at hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxy_mem
          rcases hxy_mem with rfl | rfl
          · rcases hv with h | h
            · exact G.loopless.irrefl _ h
            · exact hadj h.symm
          · rcases hv with h | h
            · exact hadj h
            · exact G.loopless.irrefl _ h
        rw [hset, Finset.card_compl, hcardV, Finset.card_union_of_disjoint hdisj, hunion,
          Finset.card_pair hxy]
      · -- `(false, false, false, true)` when `u 0 ≠ u 1`, `¬G.Adj (u 0) (u 1)`
        have hset : (Finset.univ.filter fun v : V ↦
            srgTripleClass G u v = (false, false, false, true)) =
            G.neighborFinset (u 1) \ G.neighborFinset (u 0) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, srgTripleClass, Prod.mk.injEq,
            decide_eq_false_iff_not, decide_eq_true_eq, Finset.mem_sdiff, mem_neighborFinset,
            adj_comm]
          refine ⟨fun ⟨_, _, h3, h4⟩ ↦ ⟨h4, h3⟩,
            fun ⟨h4, h3⟩ ↦ ⟨?_, G.ne_of_adj h4, h3, h4⟩⟩
          rintro rfl
          exact hadj h4
        rw [hset, card_sdiff_eq_sub_inter, Finset.inter_comm, hdeg (u 1), hcommon]
      · -- `(false, false, true, false)` when `u 0 ≠ u 1`, `¬G.Adj (u 0) (u 1)`
        have hset : (Finset.univ.filter fun v : V ↦
            srgTripleClass G u v = (false, false, true, false)) =
            G.neighborFinset (u 0) \ G.neighborFinset (u 1) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, srgTripleClass, Prod.mk.injEq,
            decide_eq_false_iff_not, decide_eq_true_eq, Finset.mem_sdiff, mem_neighborFinset,
            adj_comm]
          refine ⟨fun ⟨_, _, h3, h4⟩ ↦ ⟨h3, h4⟩,
            fun ⟨h3, h4⟩ ↦ ⟨G.ne_of_adj h3, ?_, h3, h4⟩⟩
          rintro rfl
          exact hadj h3.symm
        rw [hset, card_sdiff_eq_sub_inter, hdeg (u 0), hcommon]
      · -- `(false, false, true, true)` when `u 0 ≠ u 1`, `¬G.Adj (u 0) (u 1)`
        have hset : (Finset.univ.filter fun v : V ↦
            srgTripleClass G u v = (false, false, true, true)) =
            G.neighborFinset (u 0) ∩ G.neighborFinset (u 1) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, srgTripleClass, Prod.mk.injEq,
            decide_eq_false_iff_not, decide_eq_true_eq, Finset.mem_inter, mem_neighborFinset,
            adj_comm]
          exact ⟨fun ⟨_, _, h3, h4⟩ ↦ ⟨h3, h4⟩,
            fun ⟨h3, h4⟩ ↦ ⟨G.ne_of_adj h3, G.ne_of_adj h4, h3, h4⟩⟩
        rw [hset, hcommon]
      · -- `(false, true, false, false)` when `u 0 ≠ u 1`, `¬G.Adj (u 0) (u 1)`
        have hset : (Finset.univ.filter fun v : V ↦
            srgTripleClass G u v = (false, true, false, false)) = {u 1} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, srgTripleClass, Prod.mk.injEq,
            decide_eq_false_iff_not, decide_eq_true_eq, Finset.mem_singleton]
          exact ⟨fun h ↦ h.2.1,
            fun h ↦ ⟨by rw [h]; exact Ne.symm hxy, h, by rw [h]; exact fun ha ↦ hadj ha.symm,
              by rw [h]; exact G.loopless.irrefl _⟩⟩
        rw [hset, Finset.card_singleton]
      · -- `(true, false, false, false)` when `u 0 ≠ u 1`, `¬G.Adj (u 0) (u 1)`
        have hset : (Finset.univ.filter fun v : V ↦
            srgTripleClass G u v = (true, false, false, false)) = {u 0} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, srgTripleClass, Prod.mk.injEq,
            decide_eq_false_iff_not, decide_eq_true_eq, Finset.mem_singleton]
          exact ⟨fun h ↦ h.1,
            fun h ↦ ⟨h, by rw [h]; exact hxy, by rw [h]; exact G.loopless.irrefl _,
              by rw [h]; exact hadj⟩⟩
        rw [hset, Finset.card_singleton]

private theorem tupleAtom_snoc_eq_of_srgTripleClass_eq [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {u : Fin 2 → V₁} {w : Fin 2 → V₂} (hatom : G₁.tupleAtom u = G₂.tupleAtom w)
    {v : V₁} {z : V₂} (hcls : srgTripleClass G₁ u v = srgTripleClass G₂ w z) :
    G₁.tupleAtom (Fin.snoc u v) = G₂.tupleAtom (Fin.snoc w z) := by
  rw [tupleAtom_eq_iff] at hatom ⊢
  simp only [srgTripleClass, Prod.mk.injEq, decide_eq_decide] at hcls
  rcases hcls with ⟨he0, he1, ha0, ha1⟩
  have hu0 : (Fin.snoc u v : Fin 3 → V₁) 0 = u 0 := rfl
  have hu1 : (Fin.snoc u v : Fin 3 → V₁) 1 = u 1 := rfl
  have hu2 : (Fin.snoc u v : Fin 3 → V₁) 2 = v := rfl
  have hw0 : (Fin.snoc w z : Fin 3 → V₂) 0 = w 0 := rfl
  have hw1 : (Fin.snoc w z : Fin 3 → V₂) 1 = w 1 := rfl
  have hw2 : (Fin.snoc w z : Fin 3 → V₂) 2 = z := rfl
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hu0, hu1, hu2, hw0, hw1, hw2]
  · exact ⟨trivial, (hatom 0 0).2⟩
  · exact hatom 0 1
  · exact ⟨by simpa only [eq_comm] using he0, by simpa only [adj_comm] using ha0⟩
  · exact hatom 1 0
  · exact ⟨trivial, (hatom 1 1).2⟩
  · exact ⟨by simpa only [eq_comm] using he1, by simpa only [adj_comm] using ha1⟩
  · exact ⟨he0, ha0⟩
  · exact ⟨he1, ha1⟩
  · exact ⟨trivial, ⟨fun h ↦ (G₁.loopless.irrefl _ h).elim,
      fun h ↦ (G₂.loopless.irrefl _ h).elim⟩⟩

private theorem tupleAtom_update_eq_of_snoc {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {u : Fin 2 → V₁} {w : Fin 2 → V₂} {v : V₁} {z : V₂}
    (hsnoc : G₁.tupleAtom (Fin.snoc u v) = G₂.tupleAtom (Fin.snoc w z)) (i : Fin 2) :
    G₁.tupleAtom (Function.update u i v) = G₂.tupleAtom (Function.update w i z) := by
  let g : Fin 2 → Fin 3 := if i = 0 then ![2, 1] else ![0, 2]
  have hu : Function.update u i v = Fin.snoc u v ∘ g := by
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  have hw : Function.update w i z = Fin.snoc w z ∘ g := by
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hu, hw]
  exact tupleAtom_comp_eq hsnoc g

private theorem multiset_count_map_eq_card_filter {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (c : β) :
    ((Finset.univ : Finset α).val.map f).count c = #(Finset.univ.filter fun x ↦ f x = c) := by
  rw [Multiset.count_map]
  change (Multiset.filter (fun x ↦ c = f x) (Finset.univ : Finset α).val).card =
    (Finset.univ.filter fun x ↦ f x = c).val.card
  congr 1
  rw [Finset.filter_val]
  refine Multiset.filter_congr fun x _ ↦ eq_comm

/-- In any two strongly regular graphs with identical parameters `(n, k, ℓ, μ)`, any two ordered
vertex pairs with the same atomic isomorphism type (`eq`, `adj`, or `nonadj`) receive the exact
same `2`-FWL color in every round `r : ℕ`. -/
theorem isSRGWith_wlColoring_two_eq [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {n k ℓ μ : ℕ}
    (h₁ : G₁.IsSRGWith n k ℓ μ) (h₂ : G₂.IsSRGWith n k ℓ μ) (r : ℕ)
    {u : Fin 2 → V₁} {w : Fin 2 → V₂} (hatom : G₁.tupleAtom u = G₂.tupleAtom w) :
    G₁.wlColoring r u = G₂.wlColoring r w := by
  classical
  induction r generalizing u w with
  | zero =>
    rw [wlColoring_zero, wlColoring_zero]
    exact hatom
  | succ r ih =>
    rw [wlColoring_succ_eq_iff]
    refine ⟨ih hatom, ?_⟩
    have hatom' := tupleAtom_eq_iff.mp hatom
    have heq01 : decide (u 0 = u 1) = decide (w 0 = w 1) :=
      decide_eq_decide.mpr (hatom' 0 1).1
    have hadj01 : decide (G₁.Adj (u 0) (u 1)) = decide (G₂.Adj (w 0) (w 1)) :=
      decide_eq_decide.mpr (hatom' 0 1).2
    have hmap_cls :
        (Finset.univ : Finset V₁).val.map (srgTripleClass G₁ u) =
          (Finset.univ : Finset V₂).val.map (srgTripleClass G₂ w) := by
      refine Multiset.ext.mpr fun c ↦ ?_
      rw [multiset_count_map_eq_card_filter, multiset_count_map_eq_card_filter,
        card_filter_srgTripleClass h₁, card_filter_srgTripleClass h₂, heq01, hadj01]
    obtain ⟨e, he⟩ := Equiv.exists_apply_eq_iff_map_univ_eq.mpr hmap_cls
    refine Equiv.exists_apply_eq_iff_map_univ_eq.mp ⟨e, fun v ↦ ?_⟩
    have hsnoc : G₁.tupleAtom (Fin.snoc u v) = G₂.tupleAtom (Fin.snoc w (e v)) :=
      tupleAtom_snoc_eq_of_srgTripleClass_eq hatom (he v).symm
    exact (wlStepProfile_eq_iff.mpr
      ⟨hsnoc, fun i ↦ ih (tupleAtom_update_eq_of_snoc hsnoc i)⟩).symm

/-- Classification of an ordered pair `u : Fin 2 → V` by equality and adjacency. -/
private def srgPairClass (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (u : Fin 2 → V) : Bool × Bool :=
  (decide (u 0 = u 1), decide (G.Adj (u 0) (u 1)))

private theorem card_filter_srgPairClass [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k ℓ μ : ℕ} (hG : G.IsSRGWith n k ℓ μ) (c : Bool × Bool) :
    #(Finset.univ.filter fun u : Fin 2 → V ↦ srgPairClass G u = c) =
      match c with
      | (true, false) => n
      | (false, true) => n * k
      | (false, false) => n * (n - k - 1)
      | (true, true) => 0 := by
  have hcardV : Fintype.card V = n := hG.card
  have hdeg : ∀ x : V, #(G.neighborFinset x) = k := fun x ↦ by
    rw [card_neighborFinset_eq_degree, hG.regular.degree_eq]
  let pairEquiv : (Fin 2 → V) ≃ V × V :=
    { toFun := fun u ↦ (u 0, u 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun u ↦ by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hbij : #(Finset.univ.filter fun u : Fin 2 → V ↦ srgPairClass G u = c) =
      #(Finset.univ.filter fun p : V × V ↦ (decide (p.1 = p.2), decide (G.Adj p.1 p.2)) = c) := by
    refine Finset.card_bij (fun u _ ↦ pairEquiv u) ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨Finset.mem_univ _, hu.2⟩
    · intro u₁ _ u₂ _ h
      exact pairEquiv.injective h
    · intro p hp
      rw [Finset.mem_filter] at hp
      refine ⟨pairEquiv.symm p, ?_, pairEquiv.apply_symm_apply p⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hp.2⟩
  rw [hbij]
  rcases c with ⟨b0, b1⟩
  cases b0 <;> cases b1
  · -- `(false, false)`: `p.1 ≠ p.2 ∧ ¬G.Adj p.1 p.2`
    have hsigma : #(Finset.univ.filter fun p : V × V ↦
        (decide (p.1 = p.2), decide (G.Adj p.1 p.2)) = (false, false)) =
        ∑ x : V, #((G.neighborFinset x ∪ {x})ᶜ) := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
          decide_eq_false_iff_not] at hp
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_compl,
          Finset.mem_union, mem_neighborFinset, Finset.mem_singleton, not_or]
        exact ⟨hp.2, Ne.symm hp.1⟩
      · intro p₁ _ p₂ _ h
        cases p₁; cases p₂; simpa using h
      · rintro ⟨x, y⟩ hxy
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_compl,
          Finset.mem_union, mem_neighborFinset, Finset.mem_singleton, not_or] at hxy
        refine ⟨(x, y), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
          decide_eq_false_iff_not]
        exact ⟨Ne.symm hxy.2, hxy.1⟩
    rw [hsigma]
    have hterm : ∀ x : V, #((G.neighborFinset x ∪ {x})ᶜ) = n - k - 1 := fun x ↦ by
      have hdisj : Disjoint (G.neighborFinset x) {x} := by
        rw [Finset.disjoint_singleton_right, mem_neighborFinset]
        exact G.loopless.irrefl _
      rw [Finset.card_compl, hcardV, Finset.card_union_of_disjoint hdisj, hdeg x,
        Finset.card_singleton]
      omega
    simp only [hterm, Finset.sum_const, Finset.card_univ, hcardV, smul_eq_mul]
  · -- `(false, true)`: `G.Adj p.1 p.2`
    have hsigma : #(Finset.univ.filter fun p : V × V ↦
        (decide (p.1 = p.2), decide (G.Adj p.1 p.2)) = (false, true)) =
        ∑ x : V, #(G.neighborFinset x) := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
          decide_eq_false_iff_not, decide_eq_true_eq] at hp
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, mem_neighborFinset]
        exact hp.2
      · intro p₁ _ p₂ _ h
        cases p₁; cases p₂; simpa using h
      · rintro ⟨x, y⟩ hxy
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, mem_neighborFinset] at hxy
        refine ⟨(x, y), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
          decide_eq_false_iff_not, decide_eq_true_eq]
        exact ⟨G.ne_of_adj hxy, hxy⟩
    rw [hsigma]
    simp only [hdeg, Finset.sum_const, Finset.card_univ, hcardV, smul_eq_mul]
  · -- `(true, false)`: `p.1 = p.2`
    have hdiag : #(Finset.univ.filter fun p : V × V ↦
        (decide (p.1 = p.2), decide (G.Adj p.1 p.2)) = (true, false)) = Fintype.card V := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
          decide_eq_true_eq, decide_eq_false_iff_not] at hp₁ hp₂
        exact Prod.ext heq (hp₁.1.symm.trans (heq.trans hp₂.1))
      · intro x _
        refine ⟨(x, x), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
          decide_eq_true_eq, decide_eq_false_iff_not]
        exact G.loopless.irrefl _
    rw [hdiag, hcardV]
  · -- `(true, true)`: impossible
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    simp only [Prod.mk.injEq, decide_eq_true_eq] at hp
    rw [hp.1] at hp
    exact G.loopless.irrefl p.2 hp.2

/-- **Incompleteness of `2`-FWL (oblivious `3`-WL) on strongly regular graphs**: any two finite
strongly regular graphs with identical parameters `(n, k, ℓ, μ)` have identical `2`-FWL histograms
in every round `r : ℕ`. -/
theorem isSRGWith_wlHistogram_two_eq [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {n k ℓ μ : ℕ}
    (h₁ : G₁.IsSRGWith n k ℓ μ) (h₂ : G₂.IsSRGWith n k ℓ μ) (r : ℕ) :
    G₁.wlHistogram 2 r = G₂.wlHistogram 2 r := by
  classical
  have hmap_cls :
      (Finset.univ : Finset (Fin 2 → V₁)).val.map (srgPairClass G₁) =
        (Finset.univ : Finset (Fin 2 → V₂)).val.map (srgPairClass G₂) := by
    refine Multiset.ext.mpr fun c ↦ ?_
    rw [multiset_count_map_eq_card_filter, multiset_count_map_eq_card_filter,
      card_filter_srgPairClass h₁, card_filter_srgPairClass h₂]
  obtain ⟨e, he⟩ := Equiv.exists_apply_eq_iff_map_univ_eq.mpr hmap_cls
  rw [wlHistogram_eq, wlHistogram_eq]
  refine Equiv.exists_apply_eq_iff_map_univ_eq.mp ⟨e, fun u ↦ ?_⟩
  have hpair := he u
  simp only [srgPairClass, Prod.mk.injEq, decide_eq_decide] at hpair
  have hatom : G₁.tupleAtom u = G₂.tupleAtom (e u) := by
    rw [tupleAtom_eq_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · exact ⟨trivial, ⟨fun h ↦ (G₁.loopless.irrefl _ h).elim,
        fun h ↦ (G₂.loopless.irrefl _ h).elim⟩⟩
    · exact ⟨hpair.1.symm, hpair.2.symm⟩
    · exact ⟨by simpa only [eq_comm] using hpair.1.symm,
        by simpa only [adj_comm] using hpair.2.symm⟩
    · exact ⟨trivial, ⟨fun h ↦ (G₁.loopless.irrefl _ h).elim,
        fun h ↦ (G₂.loopless.irrefl _ h).elim⟩⟩
  exact (isSRGWith_wlColoring_two_eq h₁ h₂ r hatom).symm

/-- Any two strongly regular graphs with the same parameters `(n, k, ℓ, μ)` also have identical
`1`-WL color refinement histograms in every round. -/
theorem isSRGWith_colorHistogram_eq [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {n k ℓ μ : ℕ}
    (h₁ : G₁.IsSRGWith n k ℓ μ) (h₂ : G₂.IsSRGWith n k ℓ μ) (r : ℕ) :
    G₁.colorHistogram (fun _ ↦ ()) r = G₂.colorHistogram (fun _ ↦ ()) r :=
  h₁.regular.colorHistogram_eq h₂.regular (h₁.card.trans h₂.card.symm) r

end SRGWeisfeilerLeman

/-! ### Part 2: Exact RSVP Signatures of `(16, 6, 2, 2)` Strongly Regular Graphs -/

section SRG16RSVP

variable {V : Type*} [Fintype V]

/-- In any strongly regular graph with `0 < μ`, every pair of vertices is reachable and has
distance `0` (equal), `1` (adjacent), or `2` (distinct non-adjacent). -/
private theorem dist_eq_of_isSRGWith [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k ℓ μ : ℕ} (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (u v : V) :
    G.dist u v = if u = v then 0 else if G.Adj u v then 1 else 2 := by
  by_cases huv : u = v
  · subst huv; simp only [↓reduceIte, G.dist_self]
  · simp only [huv, ↓reduceIte]
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte, dist_eq_one_iff_adj.mpr hadj]
    · simp only [hadj, ↓reduceIte]
      have hcard : 0 < Fintype.card (G.commonNeighbors u v) := by
        rw [hG.of_not_adj huv hadj]; exact hμ
      obtain ⟨⟨w, hwu, hwv⟩⟩ := Fintype.card_pos_iff.mp hcard
      let hp : G.Walk u v := Walk.cons hwu (Walk.cons hwv.symm Walk.nil)
      have hreach : G.Reachable u v := ⟨hp⟩
      have hle : G.dist u v ≤ 2 := G.dist_le hp
      have hpos : 0 < G.dist u v := hreach.pos_dist_of_ne huv
      have hne1 : G.dist u v ≠ 1 := fun h1 ↦ hadj (dist_eq_one_iff_adj.mp h1)
      omega

/-- In any strongly regular graph with `2 ≤ μ`, deleting a single vertex `v₁` still leaves every
pair of remaining vertices reachable at distance `0`, `1`, or `2`. -/
private theorem deleteVertex_dist_eq_of_isSRGWith [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k ℓ μ : ℕ} (hG : G.IsSRGWith n k ℓ μ) (hμ : 2 ≤ μ) (v₁ : V)
    (s p : {x : V // x ≠ v₁}) :
    (deleteVertex G v₁).Reachable s p ∧
      (deleteVertex G v₁).dist s p =
        if s = p then 0 else if G.Adj s.1 p.1 then 1 else 2 := by
  by_cases hsp : s = p
  · subst hsp
    exact ⟨Reachable.refl _, by simp only [↓reduceIte, dist_self]⟩
  · have hsp_val : s.1 ≠ p.1 := fun h ↦ hsp (Subtype.ext h)
    by_cases hadj : G.Adj s.1 p.1
    · have hadj' : (deleteVertex G v₁).Adj s p := (deleteVertex_adj_iff G v₁ s p).mpr hadj
      exact ⟨hadj'.reachable, by
        simp only [hsp, hadj, ↓reduceIte, dist_eq_one_iff_adj.mpr hadj']⟩
    · have hcard : 2 ≤ #(G.neighborFinset s.1 ∩ G.neighborFinset p.1) := by
        rw [card_inter_neighborFinset_eq, hG.of_not_adj hsp_val hadj]
        exact hμ
      have hne_sdiff : ((G.neighborFinset s.1 ∩ G.neighborFinset p.1) \ {v₁}).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : G.neighborFinset s.1 ∩ G.neighborFinset p.1 ⊆ {v₁} :=
          Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hsub
        rw [Finset.card_singleton] at this
        omega
      obtain ⟨w, hw⟩ := hne_sdiff
      simp only [Finset.mem_sdiff, Finset.mem_inter, mem_neighborFinset,
        Finset.mem_singleton] at hw
      let w' : {x : V // x ≠ v₁} := ⟨w, hw.2⟩
      let hp : (deleteVertex G v₁).Walk s p :=
        Walk.cons ((deleteVertex_adj_iff G v₁ s w').mpr hw.1.1)
          (Walk.cons ((deleteVertex_adj_iff G v₁ w' p).mpr hw.1.2.symm) Walk.nil)
      have hreach : (deleteVertex G v₁).Reachable s p := ⟨hp⟩
      have hle : (deleteVertex G v₁).dist s p ≤ 2 := (deleteVertex G v₁).dist_le hp
      have hpos : 0 < (deleteVertex G v₁).dist s p := hreach.pos_dist_of_ne hsp
      have hne1 : (deleteVertex G v₁).dist s p ≠ 1 := fun h1 ↦
        hadj ((deleteVertex_adj_iff G v₁ s p).mp (dist_eq_one_iff_adj.mp h1))
      refine ⟨hreach, ?_⟩
      simp only [hsp, hadj, ↓reduceIte]
      omega

private theorem rsvpParentSet_two_of_srg16 [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsSRGWith 16 6 2 2) {v₁ vₜ : V} (hne : v₁ ≠ vₜ) :
    rsvpParentSet G v₁ vₜ 2 = G.neighborFinset v₁ ∩ G.neighborFinset vₜ := by
  ext p
  rw [mem_rsvpParentSet_iff]
  simp only [Finset.mem_inter, mem_neighborFinset]
  constructor
  · rintro ⟨_, hp, hpt, s, hs, hvs, _, hdist⟩
    have h0 : (deleteVertex G v₁).dist ⟨s, hs⟩ ⟨p, hp⟩ = 0 := by omega
    have hsp := deleteVertex_dist_eq_of_isSRGWith hG (by omega) v₁ ⟨s, hs⟩ ⟨p, hp⟩
    rw [hsp.2] at h0
    split_ifs at h0 with heq
    have : s = p := congrArg Subtype.val heq
    subst this
    exact ⟨hvs, hpt.symm⟩
  · rintro ⟨hvp, htp⟩
    have hp : p ≠ v₁ := G.ne_of_adj hvp.symm
    exact ⟨hne.symm, hp, htp.symm, p, hp, hvp, Reachable.refl _, by rw [dist_self]⟩

private theorem rsvpParentSet_three_of_srg16 [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsSRGWith 16 6 2 2) {v₁ vₜ : V} (hne : v₁ ≠ vₜ) :
    rsvpParentSet G v₁ vₜ 3 = G.neighborFinset vₜ \ {v₁} := by
  ext p
  rw [mem_rsvpParentSet_iff]
  simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hp, hpt, _⟩
    exact ⟨hpt.symm, hp⟩
  · rintro ⟨htp, hp⟩
    have hcommon_pos : 0 < #(G.neighborFinset v₁ ∩ G.neighborFinset p) := by
      rw [card_inter_neighborFinset_eq]
      by_cases hadj : G.Adj v₁ p
      · rw [hG.of_adj v₁ p hadj]; omega
      · rw [hG.of_not_adj (Ne.symm hp) hadj]; omega
    obtain ⟨s, hs_mem⟩ := Finset.card_pos.mp hcommon_pos
    simp only [Finset.mem_inter, mem_neighborFinset] at hs_mem
    have hs : s ≠ v₁ := G.ne_of_adj hs_mem.1.symm
    have hsp : (deleteVertex G v₁).Adj ⟨s, hs⟩ ⟨p, hp⟩ :=
      (deleteVertex_adj_iff G v₁ _ _).mpr hs_mem.2.symm
    exact ⟨hne.symm, hp, htp.symm, s, hs, hs_mem.1, hsp.reachable, by
      rw [dist_eq_one_iff_adj.mpr hsp]⟩

private theorem rsvpParentSet_four_of_srg16 [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsSRGWith 16 6 2 2) {v₁ vₜ : V} (hne : v₁ ≠ vₜ) :
    rsvpParentSet G v₁ vₜ 4 = G.neighborFinset vₜ \ {v₁} := by
  ext p
  rw [mem_rsvpParentSet_iff]
  simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hp, hpt, _⟩
    exact ⟨hpt.symm, hp⟩
  · rintro ⟨htp, hp⟩
    have hbad_le : #(G.neighborFinset v₁ ∩ (G.neighborFinset p ∪ {p})) ≤ 3 := by
      calc
        #(G.neighborFinset v₁ ∩ (G.neighborFinset p ∪ {p}))
            = #((G.neighborFinset v₁ ∩ G.neighborFinset p) ∪ (G.neighborFinset v₁ ∩ {p})) := by
              rw [Finset.inter_union_distrib_left]
        _ ≤ #(G.neighborFinset v₁ ∩ G.neighborFinset p) + #(G.neighborFinset v₁ ∩ {p}) :=
              Finset.card_union_le _ _
        _ ≤ 2 + 1 := by
              have h1 : #(G.neighborFinset v₁ ∩ G.neighborFinset p) = 2 := by
                rw [card_inter_neighborFinset_eq]
                by_cases hadj : G.Adj v₁ p
                · exact hG.of_adj v₁ p hadj
                · exact hG.of_not_adj (Ne.symm hp) hadj
              have h2 : #(G.neighborFinset v₁ ∩ {p}) ≤ 1 :=
                (Finset.card_le_card Finset.inter_subset_right).trans
                  (by rw [Finset.card_singleton])
              omega
        _ = 3 := rfl
    have hdeg1 : #(G.neighborFinset v₁) = 6 := by
      rw [card_neighborFinset_eq_degree, hG.regular.degree_eq]
    have hgood_pos : 0 < #(G.neighborFinset v₁ \ (G.neighborFinset p ∪ {p})) := by
      rw [card_sdiff_eq_sub_inter]
      omega
    obtain ⟨s, hs_mem⟩ := Finset.card_pos.mp hgood_pos
    simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_union, Finset.mem_singleton,
      not_or] at hs_mem
    have hs : s ≠ v₁ := G.ne_of_adj hs_mem.1.symm
    have hdist := deleteVertex_dist_eq_of_isSRGWith hG (by omega) v₁ ⟨s, hs⟩ ⟨p, hp⟩
    have hne_sp : (⟨s, hs⟩ : {x : V // x ≠ v₁}) ≠ ⟨p, hp⟩ := fun h ↦
      hs_mem.2.2 (congrArg Subtype.val h)
    have hnadj_sp : ¬G.Adj s p := fun h ↦ hs_mem.2.1 h.symm
    refine ⟨hne.symm, hp, htp.symm, s, hs, hs_mem.1, hdist.1, ?_⟩
    rw [hdist.2]
    simp only [hne_sp, hnadj_sp, ↓reduceIte]

private theorem rsvpActiveHops_of_srg16 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsSRGWith 16 6 2 2) {v₁ vₜ : V} (hne : v₁ ≠ vₜ) :
    rsvpActiveHops G v₁ vₜ = {2, 3, 4} := by
  classical
  ext h
  rw [mem_rsvpActiveHops_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, hp⟩
    rw [mem_rsvpParentSet_iff] at hp
    rcases hp with ⟨_, hpne, _, s, hs, _, _, hdist⟩
    have hd := (deleteVertex_dist_eq_of_isSRGWith hG (by omega) v₁ ⟨s, hs⟩ ⟨p, hpne⟩).2
    rw [hd] at hdist
    split_ifs at hdist <;> omega
  · rintro (rfl | rfl | rfl)
    · rw [rsvpParentSet_two_of_srg16 hG hne, Finset.nonempty_iff_ne_empty]
      intro hemp
      have hcard : #(G.neighborFinset v₁ ∩ G.neighborFinset vₜ) = 2 := by
        rw [card_inter_neighborFinset_eq]
        by_cases hadj : G.Adj v₁ vₜ
        · exact hG.of_adj v₁ vₜ hadj
        · exact hG.of_not_adj hne hadj
      rw [hemp, Finset.card_empty] at hcard
      omega
    · rw [rsvpParentSet_three_of_srg16 hG hne]
      have hdeg : #(G.neighborFinset vₜ) = 6 := by
        rw [card_neighborFinset_eq_degree, hG.regular.degree_eq]
      have hpos : 0 < #(G.neighborFinset vₜ \ {v₁}) := by
        have := Finset.card_sdiff_add_card_inter (G.neighborFinset vₜ) {v₁}
        have hle : #(G.neighborFinset vₜ ∩ {v₁}) ≤ 1 :=
          (Finset.card_le_card Finset.inter_subset_right).trans (by rw [Finset.card_singleton])
        omega
      exact Finset.card_pos.mp hpos
    · rw [rsvpParentSet_four_of_srg16 hG hne]
      have hdeg : #(G.neighborFinset vₜ) = 6 := by
        rw [card_neighborFinset_eq_degree, hG.regular.degree_eq]
      have hpos : 0 < #(G.neighborFinset vₜ \ {v₁}) := by
        have := Finset.card_sdiff_add_card_inter (G.neighborFinset vₜ) {v₁}
        have hle : #(G.neighborFinset vₜ ∩ {v₁}) ≤ 1 :=
          (Finset.card_le_card Finset.inter_subset_right).trans (by rw [Finset.card_singleton])
        omega
      exact Finset.card_pos.mp hpos

/-- For any `(16, 6, 2, 2)` strongly regular graph, the hop-`3` and hop-`4` parent set
`N(vₜ) \ {v₁}` always has `avpdQ = 8 / 5` regardless of whether `v₁` and `vₜ` are adjacent. -/
private theorem avpdQ_neighborFinset_sdiff_of_srg16 [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsSRGWith 16 6 2 2) {v₁ vₜ : V} :
    avpdQ G (G.neighborFinset vₜ \ {v₁}) = 8 / 5 := by
  set S := G.neighborFinset vₜ \ {v₁}
  have hdeg : ∀ x : V, #(G.neighborFinset x) = 6 := fun x ↦ by
    rw [card_neighborFinset_eq_degree, hG.regular.degree_eq]
  have hrow_nat : ∀ p ∈ S,
      ∑ q ∈ S, G.dist p q = 2 * (S.card - 1) - #(S ∩ G.neighborFinset p) := by
    intro p hp
    have hsum_split :
        ∑ q ∈ S, G.dist p q = ∑ q ∈ S.erase p, (if G.Adj p q then 1 else 2) := by
      rw [← Finset.add_sum_erase S (fun q ↦ G.dist p q) hp, G.dist_self, zero_add]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hne_pq : p ≠ q := (Finset.ne_of_mem_erase hq).symm
      rw [dist_eq_of_isSRGWith hG (by omega) p q]
      simp only [hne_pq, ↓reduceIte]
    rw [hsum_split]
    have hfilt : (S.erase p).filter (fun q ↦ G.Adj p q) = S ∩ G.neighborFinset p := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter, mem_neighborFinset]
      exact ⟨fun ⟨⟨_, hqS⟩, hadj⟩ ↦ ⟨hqS, hadj⟩,
        fun ⟨hqS, hadj⟩ ↦ ⟨⟨G.ne_of_adj hadj.symm, hqS⟩, hadj⟩⟩
    have hsub : S ∩ G.neighborFinset p ⊆ S.erase p := by
      rw [← hfilt]; exact Finset.filter_subset _ _
    have hle : #(S ∩ G.neighborFinset p) ≤ S.card - 1 := by
      have := Finset.card_le_card hsub
      rwa [Finset.card_erase_of_mem hp] at this
    have h2 : ∑ q ∈ S.erase p, (if G.Adj p q then 1 else 2) + #(S ∩ G.neighborFinset p) =
        2 * (S.card - 1) := by
      have h1 : ∑ q ∈ S.erase p, ((if G.Adj p q then 1 else 2) + (if G.Adj p q then 1 else 0)) =
          ∑ _q ∈ S.erase p, 2 := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        split_ifs <;> omega
      rw [Finset.sum_add_distrib] at h1
      have hind : ∑ q ∈ S.erase p, (if G.Adj p q then 1 else 0) = #(S ∩ G.neighborFinset p) := by
        rw [Finset.sum_boole, Nat.cast_id, hfilt]
      rw [hind, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hp] at h1
      linarith
    omega
  by_cases hadj : G.Adj v₁ vₜ
  · have hv₁_mem : v₁ ∈ G.neighborFinset vₜ := (mem_neighborFinset G vₜ v₁).mpr hadj.symm
    have hcardS : S.card = 5 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv₁_mem), hdeg vₜ,
        Finset.card_singleton]
    have hdeg_in_S : ∀ p ∈ S,
        #(S ∩ G.neighborFinset p) = 2 - if G.Adj v₁ p then 1 else 0 := by
      intro p hp
      have hp_adj : G.Adj vₜ p := (mem_neighborFinset G vₜ p).mp (Finset.mem_sdiff.mp hp).1
      have hfull : #(G.neighborFinset vₜ ∩ G.neighborFinset p) = 2 := by
        rw [card_inter_neighborFinset_eq, hG.of_adj vₜ p hp_adj]
      have hsplit : S ∩ G.neighborFinset p = (G.neighborFinset vₜ ∩ G.neighborFinset p) \ {v₁} := by
        ext q
        simp only [S, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton]
        tauto
      rw [hsplit]
      by_cases hvp : G.Adj v₁ p
      · have hv₁_in : v₁ ∈ G.neighborFinset vₜ ∩ G.neighborFinset p := by
          simp only [Finset.mem_inter, mem_neighborFinset]
          exact ⟨hadj.symm, hvp.symm⟩
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv₁_in), hfull,
          Finset.card_singleton]
        simp only [hvp, ↓reduceIte]
      · have hv₁_not : v₁ ∉ G.neighborFinset vₜ ∩ G.neighborFinset p := by
          simp only [Finset.mem_inter, mem_neighborFinset]
          exact fun h ↦ hvp h.2.symm
        rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hv₁_not, hfull]
        simp only [hvp, ↓reduceIte, Nat.sub_zero]
    have hsum_nat : ∑ p ∈ S, ∑ q ∈ S, G.dist p q = 32 := by
      have hsum_deg : ∑ p ∈ S, #(S ∩ G.neighborFinset p) = 8 := by
        have hsum_ind : ∑ p ∈ S, (if G.Adj v₁ p then 1 else 0) = 2 := by
          rw [Finset.sum_boole, Nat.cast_id]
          have hfilt : S.filter (fun p ↦ G.Adj v₁ p) =
              G.neighborFinset v₁ ∩ G.neighborFinset vₜ := by
            ext p
            simp only [S, Finset.mem_filter, Finset.mem_sdiff, mem_neighborFinset,
              Finset.mem_singleton, Finset.mem_inter]
            exact ⟨fun ⟨⟨htp, _⟩, hvp⟩ ↦ ⟨hvp, htp⟩,
              fun ⟨hvp, htp⟩ ↦ ⟨⟨htp, G.ne_of_adj hvp.symm⟩, hvp⟩⟩
          rw [hfilt, card_inter_neighborFinset_eq, hG.of_adj v₁ vₜ hadj]
        have hadd : ∑ p ∈ S, (#(S ∩ G.neighborFinset p) + if G.Adj v₁ p then 1 else 0) = 10 := by
          have : ∑ p ∈ S, (#(S ∩ G.neighborFinset p) + if G.Adj v₁ p then 1 else 0) =
              ∑ _p ∈ S, 2 := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            rw [hdeg_in_S p hp]
            split_ifs <;> omega
          rw [this, Finset.sum_const, smul_eq_mul, hcardS]
        rw [Finset.sum_add_distrib, hsum_ind] at hadd
        omega
      have hsum_tot : ∑ p ∈ S, (∑ q ∈ S, G.dist p q + #(S ∩ G.neighborFinset p)) = 40 := by
        have : ∑ p ∈ S, (∑ q ∈ S, G.dist p q + #(S ∩ G.neighborFinset p)) = ∑ _p ∈ S, 8 := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [hrow_nat p hp, hcardS]
          have hle : #(S ∩ G.neighborFinset p) ≤ 2 := by
            rw [hdeg_in_S p hp]; split_ifs <;> omega
          omega
        rw [this, Finset.sum_const, smul_eq_mul, hcardS]
      rw [Finset.sum_add_distrib, hsum_deg] at hsum_tot
      omega
    rw [avpdQ_of_two_le G (by omega : 2 ≤ S.card)]
    have hcast : ∑ p ∈ S, ∑ q ∈ S, (G.dist p q : ℚ) = (32 : ℚ) := by
      exact_mod_cast hsum_nat
    rw [hcast, hcardS]
    norm_num
  · have hv₁_not : v₁ ∉ G.neighborFinset vₜ := fun h ↦ hadj ((mem_neighborFinset G vₜ v₁).mp h).symm
    have hS_eq : S = G.neighborFinset vₜ := by
      dsimp only [S]
      rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hv₁_not]
    have hcardS : S.card = 6 := by rw [hS_eq, hdeg vₜ]
    have hsum_nat : ∑ p ∈ S, ∑ q ∈ S, G.dist p q = 48 := by
      have hterm : ∀ p ∈ S, ∑ q ∈ S, G.dist p q = 8 := by
        intro p hp
        rw [hrow_nat p hp, hcardS, hS_eq]
        have hp_adj : G.Adj vₜ p := (mem_neighborFinset G vₜ p).mp (hS_eq ▸ hp)
        rw [card_inter_neighborFinset_eq, hG.of_adj vₜ p hp_adj]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hcardS]
    rw [avpdQ_of_two_le G (by omega : 2 ≤ S.card)]
    have hcast : ∑ p ∈ S, ∑ q ∈ S, (G.dist p q : ℚ) = (48 : ℚ) := by
      exact_mod_cast hsum_nat
    rw [hcast, hcardS]
    norm_num

/-- On a 2-element subset `{p, q}` of a `(16, 6, 2, 2)` strongly regular graph, `avpdQ` equals `2`
when `p` and `q` are non-adjacent. -/
private theorem avpdQ_pair_of_srg16 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsSRGWith 16 6 2 2) {C : Finset V} (hC : C.card = 2)
    (hnadj : ∀ p ∈ C, ∀ q ∈ C, ¬G.Adj p q) : avpdQ G C = 2 := by
  classical
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hC
  rw [avpdQ_of_two_le G (by rw [Finset.card_pair hpq])]
  have hdist_pq : G.dist p q = 2 := by
    rw [dist_eq_of_isSRGWith hG (by omega) p q]
    have hna : ¬G.Adj p q := hnadj p (by simp) q (by simp)
    simp only [hpq, hna, ↓reduceIte]
  have hdist_qp : G.dist q p = 2 := by rw [dist_comm, hdist_pq]
  rw [Finset.card_pair hpq]
  simp only [Finset.sum_pair hpq, G.dist_self, hdist_pq, hdist_qp]
  norm_num

omit [Fintype V] in
/-- On a 2-element subset `{p, q}` of a `(16, 6, 2, 2)` strongly regular graph, `avpdQ` equals `1`
when `p` and `q` are adjacent. -/
private theorem avpdQ_pair_adj_of_srg16 {G : SimpleGraph V}
    {C : Finset V} (hC : C.card = 2) (hadj : ∃ p ∈ C, ∃ q ∈ C, G.Adj p q) :
    avpdQ G C = 1 := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hC
  rcases hadj with ⟨p, hp, q, hq, hpq_adj⟩
  have hab_adj : G.Adj a b := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact (G.loopless.irrefl _ hpq_adj).elim
    · exact hpq_adj
    · exact hpq_adj.symm
    · exact (G.loopless.irrefl _ hpq_adj).elim
  rw [avpdQ_of_two_le G (by rw [Finset.card_pair hab])]
  have hdist_ab : G.dist a b = 1 := dist_eq_one_iff_adj.mpr hab_adj
  have hdist_ba : G.dist b a = 1 := by rw [dist_comm, hdist_ab]
  rw [Finset.card_pair hab]
  simp only [Finset.sum_pair hab, G.dist_self, hdist_ab, hdist_ba]
  norm_num

/-- Exact closed-form RSVP pair signature `rsvpPairSigQ` on any `(16, 6, 2, 2)` strongly regular
graph for any `v₁ ≠ vₜ`. -/
private theorem rsvpPairSigQ_of_srg16 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsSRGWith 16 6 2 2) (P : ℕ → ℕ) {v₁ vₜ : V} (hne : v₁ ≠ vₜ) :
    rsvpPairSigQ G P v₁ vₜ =
      avpdQ G (G.neighborFinset v₁ ∩ G.neighborFinset vₜ) * (64 / 25 : ℚ) *
        (P 2 : ℚ) ^ 2 *
        (P 3 : ℚ) ^ (if G.Adj v₁ vₜ then 5 else 6) *
        (P 4 : ℚ) ^ (if G.Adj v₁ vₜ then 5 else 6) := by
  have hhops := rsvpActiveHops_of_srg16 hG hne
  have hne_hops : (rsvpActiveHops G v₁ vₜ).Nonempty := by rw [hhops]; exact ⟨2, by simp⟩
  rw [rsvpPairSigQ_of_activeHops_nonempty hne_hops, hhops]
  have h234 : (2 : ℕ) ∉ ({3, 4} : Finset ℕ) := by decide
  have h34 : (3 : ℕ) ∉ ({4} : Finset ℕ) := by decide
  rw [Finset.prod_insert h234, Finset.prod_insert h34, Finset.prod_singleton]
  rw [rsvpParentSet_two_of_srg16 hG hne, rsvpParentSet_three_of_srg16 hG hne,
    rsvpParentSet_four_of_srg16 hG hne, avpdQ_neighborFinset_sdiff_of_srg16 hG]
  have hcard2 : #(G.neighborFinset v₁ ∩ G.neighborFinset vₜ) = 2 := by
    rw [card_inter_neighborFinset_eq]
    by_cases hadj : G.Adj v₁ vₜ
    · exact hG.of_adj v₁ vₜ hadj
    · exact hG.of_not_adj hne hadj
  have hcard3 : #(G.neighborFinset vₜ \ {v₁}) = if G.Adj v₁ vₜ then 5 else 6 := by
    have hdeg : #(G.neighborFinset vₜ) = 6 := by
      rw [card_neighborFinset_eq_degree, hG.regular.degree_eq]
    by_cases hadj : G.Adj v₁ vₜ
    · have hv₁ : v₁ ∈ G.neighborFinset vₜ := (mem_neighborFinset G vₜ v₁).mpr hadj.symm
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv₁), hdeg,
        Finset.card_singleton]
      simp only [hadj, ↓reduceIte]
    · have hv₁ : v₁ ∉ G.neighborFinset vₜ := fun h ↦
        hadj ((mem_neighborFinset G vₜ v₁).mp h).symm
      rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hv₁, hdeg]
      simp only [hadj, ↓reduceIte]
  rw [hcard2, hcard3]
  ring

end SRG16RSVP

/-! ### Part 3: Fig. 1(a) — `C₆` vs `2 K₃` (`1`-WL fails, RSVP separates) -/

section Fig1a

/-- The 6-cycle `C₆` on `Fin 6` (Fig. 1(a) left, `main.tex:119-122`). -/
def cycle6Graph : SimpleGraph (Fin 6) where
  Adj u v := (u.val + 1) % 6 = v.val ∨ (v.val + 1) % 6 = u.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

instance : DecidableRel cycle6Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.val + 1) % 6 = v.val ∨ (v.val + 1) % 6 = u.val))

/-- The disjoint union of two triangles `2 K₃` on `Fin 6` (Fig. 1(a) right,
`main.tex:119-122`). -/
def twoTrianglesGraph : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ u.val / 3 = v.val / 3
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance : DecidableRel twoTrianglesGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ u.val / 3 = v.val / 3))

theorem cycle6Graph_isRegular : cycle6Graph.IsRegularOfDegree 2 := by
  intro v
  fin_cases v <;> decide

theorem twoTrianglesGraph_isRegular : twoTrianglesGraph.IsRegularOfDegree 2 := by
  intro v
  fin_cases v <;> decide

/-- **Fig. 1(a) (`1`-WL failure)**: `C₆` and `2 K₃` have identical `1`-WL color refinement
histograms in every round `r : ℕ`. -/
theorem cycle6_twoTriangles_wl1_indistinguishable (r : ℕ) :
    cycle6Graph.colorHistogram (fun _ ↦ ()) r =
      twoTrianglesGraph.colorHistogram (fun _ ↦ ()) r :=
  cycle6Graph_isRegular.colorHistogram_eq twoTrianglesGraph_isRegular rfl r

private def cycle6Shift (a : Fin 6) : cycle6Graph ≃g cycle6Graph where
  toFun i := ⟨(i.val + a.val) % 6, Nat.mod_lt _ (by omega)⟩
  invFun i := ⟨(i.val + (6 - a.val)) % 6, Nat.mod_lt _ (by omega)⟩
  left_inv i := by fin_cases a <;> fin_cases i <;> decide
  right_inv i := by fin_cases a <;> fin_cases i <;> decide
  map_rel_iff' := fun {u v} ↦ by fin_cases a <;> fin_cases u <;> fin_cases v <;> decide

private theorem cycle6_activeHops_nonempty_zero {vₜ : Fin 6} (hne : vₜ ≠ 0) :
    (rsvpActiveHops cycle6Graph 0 vₜ).Nonempty := by
  have hstep : ∀ (a b : {x : Fin 6 // x ≠ 0}), cycle6Graph.Adj a.1 b.1 →
      (deleteVertex cycle6Graph 0).Adj a b := fun a b h ↦
    (deleteVertex_adj_iff cycle6Graph 0 a b).mpr h
  have h12 : (deleteVertex cycle6Graph 0).Adj ⟨1, by decide⟩ ⟨2, by decide⟩ :=
    hstep _ _ (by decide)
  have h23 : (deleteVertex cycle6Graph 0).Adj ⟨2, by decide⟩ ⟨3, by decide⟩ :=
    hstep _ _ (by decide)
  have h34 : (deleteVertex cycle6Graph 0).Adj ⟨3, by decide⟩ ⟨4, by decide⟩ :=
    hstep _ _ (by decide)
  have h45 : (deleteVertex cycle6Graph 0).Adj ⟨4, by decide⟩ ⟨5, by decide⟩ :=
    hstep _ _ (by decide)
  fin_cases vₜ
  · exact (hne rfl).elim
  · refine ⟨(deleteVertex cycle6Graph 0).dist ⟨5, by decide⟩ ⟨2, by decide⟩ + 2,
      mem_rsvpActiveHops_iff.mpr ⟨2, mem_rsvpParentSet_iff.mpr ⟨by decide, by decide, by decide,
        5, by decide, by decide,
        h45.symm.reachable.trans (h34.symm.reachable.trans h23.symm.reachable), rfl⟩⟩⟩
  · refine ⟨(deleteVertex cycle6Graph 0).dist ⟨1, by decide⟩ ⟨1, by decide⟩ + 2,
      mem_rsvpActiveHops_iff.mpr ⟨1, mem_rsvpParentSet_iff.mpr ⟨by decide, by decide, by decide,
        1, by decide, by decide, Reachable.refl _, rfl⟩⟩⟩
  · refine ⟨(deleteVertex cycle6Graph 0).dist ⟨1, by decide⟩ ⟨2, by decide⟩ + 2,
      mem_rsvpActiveHops_iff.mpr ⟨2, mem_rsvpParentSet_iff.mpr ⟨by decide, by decide, by decide,
        1, by decide, by decide, h12.reachable, rfl⟩⟩⟩
  · refine ⟨(deleteVertex cycle6Graph 0).dist ⟨5, by decide⟩ ⟨5, by decide⟩ + 2,
      mem_rsvpActiveHops_iff.mpr ⟨5, mem_rsvpParentSet_iff.mpr ⟨by decide, by decide, by decide,
        5, by decide, by decide, Reachable.refl _, rfl⟩⟩⟩
  · refine ⟨(deleteVertex cycle6Graph 0).dist ⟨1, by decide⟩ ⟨4, by decide⟩ + 2,
      mem_rsvpActiveHops_iff.mpr ⟨4, mem_rsvpParentSet_iff.mpr ⟨by decide, by decide, by decide,
        1, by decide, by decide,
        h12.reachable.trans (h23.reachable.trans h34.reachable), rfl⟩⟩⟩

private theorem twoTriangles_not_reachable_of_diff_block {u v : Fin 6}
    (h : u.val / 3 ≠ v.val / 3) : ¬twoTrianglesGraph.Reachable u v := by
  rintro ⟨w⟩
  have hinv : ∀ {a b : Fin 6}, twoTrianglesGraph.Walk a b → a.val / 3 = b.val / 3 := by
    intro a b walk
    induction walk with
    | nil => rfl
    | cons hadj _ ih => exact hadj.2.trans ih
  exact h (hinv w)

private theorem twoTriangles_pairSigQ_eq_zero_of_diff_block (P : ℕ → ℕ) {v₁ vₜ : Fin 6}
    (h : v₁.val / 3 ≠ vₜ.val / 3) : rsvpPairSigQ twoTrianglesGraph P v₁ vₜ = 0 := by
  refine rsvpPairSigQ_of_activeHops_empty ?_
  ext k
  simp only [mem_rsvpActiveHops_iff, Finset.notMem_empty, iff_false]
  rintro ⟨p, hp⟩
  rw [mem_rsvpParentSet_iff] at hp
  rcases hp with ⟨_, _, hpt, s, _, hvs, hreach, _⟩
  have hreach_full : twoTrianglesGraph.Reachable s p := by
    rcases hreach with ⟨w⟩
    have hlft : ∀ {a b : {x : Fin 6 // x ≠ v₁}},
        (deleteVertex twoTrianglesGraph v₁).Walk a b → twoTrianglesGraph.Reachable a.1 b.1 := by
      intro a b walk
      induction walk with
      | nil => exact Reachable.refl _
      | cons hadj _ ih =>
        exact ((deleteVertex_adj_iff twoTrianglesGraph v₁ _ _).mp hadj).reachable.trans ih
    exact hlft w
  have hreach1t : twoTrianglesGraph.Reachable v₁ vₜ :=
    hvs.reachable.trans (hreach_full.trans hpt.reachable)
  exact twoTriangles_not_reachable_of_diff_block h hreach1t

/-- **Fig. 1(a) (RSVP separation)**: for every positive encoding `P : ℕ → ℕ` (including any
`IsPrimeEncoding P` and `rsvpPrime`), RSVP separates `C₆` from `2 K₃`. -/
theorem cycle6_twoTriangles_rsvp_separated {P : ℕ → ℕ} (hP : ∀ h, 0 < P h) :
    rsvpCertificate cycle6Graph P ≠ rsvpCertificate twoTrianglesGraph P := by
  rw [ne_eq, rsvpCertificate_eq_iff_q]
  intro heq
  have hmem : rsvpVertexSigQ twoTrianglesGraph P 0 ∈ rsvpCertificateQ cycle6Graph P := by
    rw [heq, rsvpCertificateQ_eq_map]
    exact Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (Finset.mem_univ (0 : Fin 6)))
  rw [rsvpCertificateQ_eq_map, Multiset.mem_map] at hmem
  rcases hmem with ⟨v₁, _, hv₁⟩
  have hshift : rsvpVertexSigQ cycle6Graph P v₁ = rsvpVertexSigQ cycle6Graph P 0 := by
    have h0 : cycle6Shift v₁ 0 = v₁ := by fin_cases v₁ <;> rfl
    rw [← h0]
    exact rsvpVertexSigQ_iso (cycle6Shift v₁) P 0
  have hsig_eq : rsvpVertexSigQ cycle6Graph P 0 = rsvpVertexSigQ twoTrianglesGraph P 0 :=
    hshift.symm.trans hv₁
  have hcnt_eq : (rsvpVertexSigQ cycle6Graph P 0 : Multiset ℚ).count 0 =
      (rsvpVertexSigQ twoTrianglesGraph P 0 : Multiset ℚ).count 0 := by
    rw [hsig_eq]
  rw [rsvpVertexSigQ_coe_multiset, rsvpVertexSigQ_coe_multiset] at hcnt_eq
  have hc6 :
      ((Finset.univ : Finset (Fin 6)).val.map (rsvpPairSigQ cycle6Graph P 0)).count 0 = 1 := by
    rw [multiset_count_map_eq_card_filter]
    have hfilt : (Finset.univ.filter fun u : Fin 6 ↦ rsvpPairSigQ cycle6Graph P 0 u = 0) =
        {0} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hu
        by_contra hne
        have hpos := rsvpPairSigQ_pos_of_activeHops_nonempty hP
          (cycle6_activeHops_nonempty_zero hne)
        linarith
      · rintro rfl
        exact rsvpPairSigQ_self cycle6Graph P 0
    rw [hfilt, Finset.card_singleton]
  have h2k3 : 4 ≤ ((Finset.univ : Finset (Fin 6)).val.map
      (rsvpPairSigQ twoTrianglesGraph P 0)).count 0 := by
    rw [multiset_count_map_eq_card_filter]
    have hsub : ({0, 3, 4, 5} : Finset (Fin 6)) ⊆
        Finset.univ.filter fun u : Fin 6 ↦ rsvpPairSigQ twoTrianglesGraph P 0 u = 0 := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hu with rfl | rfl | rfl | rfl
      · exact rsvpPairSigQ_self twoTrianglesGraph P 0
      · exact twoTriangles_pairSigQ_eq_zero_of_diff_block P (by decide)
      · exact twoTriangles_pairSigQ_eq_zero_of_diff_block P (by decide)
      · exact twoTriangles_pairSigQ_eq_zero_of_diff_block P (by decide)
    exact (by decide : 4 ≤ ({0, 3, 4, 5} : Finset (Fin 6)).card).trans (Finset.card_le_card hsub)
  omega

/-- Corollary: `C₆` and `2 K₃` are non-isomorphic (soundness of RSVP separation). -/
theorem cycle6_twoTriangles_not_iso : IsEmpty (cycle6Graph ≃g twoTrianglesGraph) :=
  isEmpty_iso_of_rsvpCertificate_ne
    (cycle6_twoTriangles_rsvp_separated (P := rsvpPrime) fun h ↦
      lt_of_lt_of_le (by omega) (three_le_rsvpPrime h))

end Fig1a

/-! ### Part 4: Fig. 1(b) — `4×4` Rook's Graph vs Shrikhande Graph -/

section Fig1b

/-- The `4×4` Rook's graph on `ZMod 4 × ZMod 4` (Fig. 1(b) left, `main.tex:139-141, 244-247`):
two distinct vertices are adjacent iff they share a row or column. -/
def rook4Graph : SimpleGraph (ZMod 4 × ZMod 4) where
  Adj u v := u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance : DecidableRel rook4Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2)))

/-- The Shrikhande graph on `ZMod 4 × ZMod 4` (Fig. 1(b) right, `main.tex:139-141, 244-247`):
the Cayley graph of `ZMod 4 × ZMod 4` with generating set `{±(1, 0), ±(0, 1), ±(1, 1)}`. -/
def shrikhandeGraph : SimpleGraph (ZMod 4 × ZMod 4) where
  Adj u v :=
    v - u = (1, 0) ∨ v - u = (3, 0) ∨ v - u = (0, 1) ∨
      v - u = (0, 3) ∨ v - u = (1, 1) ∨ v - u = (3, 3)
  symm := ⟨fun u v h ↦ by
    have hneg : u - v = -(v - u) := (neg_sub v u).symm
    rw [hneg]
    rcases h with h | h | h | h | h | h <;> rw [h] <;> decide⟩
  loopless := ⟨fun u h ↦ by simp only [sub_self] at h; revert h; decide⟩

instance : DecidableRel shrikhandeGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (v - u = (1, 0) ∨ v - u = (3, 0) ∨ v - u = (0, 1) ∨
    v - u = (0, 3) ∨ v - u = (1, 1) ∨ v - u = (3, 3)))

/-- Translation automorphism `x ↦ x + a` of `rook4Graph`. -/
private def rook4Shift (a : ZMod 4 × ZMod 4) : rook4Graph ≃g rook4Graph where
  toEquiv := Equiv.addRight a
  map_rel_iff' := fun {u v} ↦ by
    change (u + a ≠ v + a ∧ ((u + a).1 = (v + a).1 ∨ (u + a).2 = (v + a).2)) ↔
      (u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2))
    simp only [ne_eq, add_left_inj, Prod.fst_add, Prod.snd_add]

/-- Translation automorphism `x ↦ x + a` of `shrikhandeGraph`. -/
private def shrikhandeShift (a : ZMod 4 × ZMod 4) : shrikhandeGraph ≃g shrikhandeGraph where
  toEquiv := Equiv.addRight a
  map_rel_iff' := fun {u v} ↦ by
    change (v + a - (u + a) = (1, 0) ∨ v + a - (u + a) = (3, 0) ∨ v + a - (u + a) = (0, 1) ∨
      v + a - (u + a) = (0, 3) ∨ v + a - (u + a) = (1, 1) ∨ v + a - (u + a) = (3, 3)) ↔
      (v - u = (1, 0) ∨ v - u = (3, 0) ∨ v - u = (0, 1) ∨
        v - u = (0, 3) ∨ v - u = (1, 1) ∨ v - u = (3, 3))
    simp only [add_sub_add_right_eq_sub]

private theorem isSRGWith_of_shift {G : SimpleGraph (ZMod 4 × ZMod 4)} [DecidableRel G.Adj]
    (shift : ZMod 4 × ZMod 4 → G ≃g G) (hshift : ∀ a x, shift a x = x + a)
    (hdeg0 : G.degree (0, 0) = 6)
    (hadj0 : ∀ w, G.Adj (0, 0) w → #(G.neighborFinset (0, 0) ∩ G.neighborFinset w) = 2)
    (hnadj0 : ∀ w, (0, 0) ≠ w → ¬G.Adj (0, 0) w →
      #(G.neighborFinset (0, 0) ∩ G.neighborFinset w) = 2) :
    G.IsSRGWith 16 6 2 2 where
  card := by decide
  regular v := by
    have hdeg_eq : G.degree v = G.degree (0, 0) := by
      have hv : shift (-v) v = (0, 0) := by rw [hshift, add_neg_cancel]; rfl
      rw [← hv]
      exact ((shift (-v)).degree_eq v).symm
    exact hdeg_eq.trans hdeg0
  of_adj v w hvw := by
    rw [← card_inter_neighborFinset_eq]
    have hmap : #(G.neighborFinset v ∩ G.neighborFinset w) =
        #(G.neighborFinset (shift (-v) v) ∩ G.neighborFinset (shift (-v) w)) := by
      refine Finset.card_bij (fun x _ ↦ shift (-v) x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_inter, mem_neighborFinset] at hx ⊢
        exact ⟨(shift (-v)).map_rel_iff.mpr hx.1, (shift (-v)).map_rel_iff.mpr hx.2⟩
      · intro x₁ _ x₂ _ h
        exact (shift (-v)).injective h
      · intro y hy
        simp only [Finset.mem_inter, mem_neighborFinset] at hy
        refine ⟨(shift (-v)).symm y, ?_, (shift (-v)).apply_symm_apply y⟩
        simp only [Finset.mem_inter, mem_neighborFinset]
        exact ⟨by simpa using (shift (-v)).symm.map_rel_iff.mpr hy.1,
          by simpa using (shift (-v)).symm.map_rel_iff.mpr hy.2⟩
    have hv0 : shift (-v) v = (0, 0) := by rw [hshift, add_neg_cancel]; rfl
    have hvw' : G.Adj (0, 0) (shift (-v) w) := by
      rw [← hv0]; exact (shift (-v)).map_rel_iff.mpr hvw
    rw [hmap, hv0]
    exact hadj0 _ hvw'
  of_not_adj v w hne hvw := by
    rw [← card_inter_neighborFinset_eq]
    have hmap : #(G.neighborFinset v ∩ G.neighborFinset w) =
        #(G.neighborFinset (shift (-v) v) ∩ G.neighborFinset (shift (-v) w)) := by
      refine Finset.card_bij (fun x _ ↦ shift (-v) x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_inter, mem_neighborFinset] at hx ⊢
        exact ⟨(shift (-v)).map_rel_iff.mpr hx.1, (shift (-v)).map_rel_iff.mpr hx.2⟩
      · intro x₁ _ x₂ _ h
        exact (shift (-v)).injective h
      · intro y hy
        simp only [Finset.mem_inter, mem_neighborFinset] at hy
        refine ⟨(shift (-v)).symm y, ?_, (shift (-v)).apply_symm_apply y⟩
        simp only [Finset.mem_inter, mem_neighborFinset]
        exact ⟨by simpa using (shift (-v)).symm.map_rel_iff.mpr hy.1,
          by simpa using (shift (-v)).symm.map_rel_iff.mpr hy.2⟩
    have hv0 : shift (-v) v = (0, 0) := by rw [hshift, add_neg_cancel]; rfl
    have hne' : (0, 0) ≠ shift (-v) w := by
      rw [← hv0]; exact fun h ↦ hne ((shift (-v)).injective h)
    have hvw' : ¬G.Adj (0, 0) (shift (-v) w) := by
      rw [← hv0]; exact fun h ↦ hvw ((shift (-v)).map_rel_iff.mp h)
    rw [hmap, hv0]
    exact hnadj0 _ hne' hvw'

/-- The `4×4` Rook's graph is strongly regular with parameters `(16, 6, 2, 2)`. -/
theorem rook4Graph_isSRGWith : rook4Graph.IsSRGWith 16 6 2 2 :=
  isSRGWith_of_shift rook4Shift (fun _ _ ↦ rfl) (by decide) (by decide) (by decide)

/-- The Shrikhande graph is strongly regular with parameters `(16, 6, 2, 2)`. -/
theorem shrikhandeGraph_isSRGWith : shrikhandeGraph.IsSRGWith 16 6 2 2 :=
  isSRGWith_of_shift shrikhandeShift (fun _ _ ↦ rfl) (by decide) (by decide) (by decide)

/-- **Fig. 1(b) (`1`-WL failure)**: `4×4` Rook's graph and Shrikhande graph have identical `1`-WL
color refinement histograms in every round `r : ℕ`. -/
theorem rook4_shrikhande_wl1_indistinguishable (r : ℕ) :
    rook4Graph.colorHistogram (fun _ ↦ ()) r =
      shrikhandeGraph.colorHistogram (fun _ ↦ ()) r :=
  isSRGWith_colorHistogram_eq rook4Graph_isSRGWith shrikhandeGraph_isSRGWith r

/-- **Fig. 1(b) (`2`-FWL / oblivious `3`-WL failure, `main.tex:139-141, 402-404`)**: `4×4` Rook's
graph and Shrikhande graph have identical `2`-FWL histograms in every round `r : ℕ`. -/
theorem rook4_shrikhande_wl2_indistinguishable (r : ℕ) :
    rook4Graph.wlHistogram 2 r = shrikhandeGraph.wlHistogram 2 r :=
  isSRGWith_wlHistogram_two_eq rook4Graph_isSRGWith shrikhandeGraph_isSRGWith r

/-- In `shrikhandeGraph`, the two common neighbors of any adjacent pair `(v₁, vₜ)` are
non-adjacent (the local neighborhood of every vertex is a 6-cycle `C₆`, containing no `K₄`). -/
private theorem shrikhande_commonNeighbors_not_adj {v₁ vₜ : ZMod 4 × ZMod 4}
    (hadj : shrikhandeGraph.Adj v₁ vₜ) :
    ∀ p ∈ shrikhandeGraph.neighborFinset v₁ ∩ shrikhandeGraph.neighborFinset vₜ,
      ∀ q ∈ shrikhandeGraph.neighborFinset v₁ ∩ shrikhandeGraph.neighborFinset vₜ,
        ¬shrikhandeGraph.Adj p q := by
  have h0 : ∀ w : ZMod 4 × ZMod 4, shrikhandeGraph.Adj (0, 0) w →
      ∀ p ∈ shrikhandeGraph.neighborFinset (0, 0) ∩ shrikhandeGraph.neighborFinset w,
        ∀ q ∈ shrikhandeGraph.neighborFinset (0, 0) ∩ shrikhandeGraph.neighborFinset w,
          ¬shrikhandeGraph.Adj p q := by decide
  intro p hp q hq hpq
  let s := shrikhandeShift (-v₁)
  have hv0 : s v₁ = (0, 0) := by change v₁ + (-v₁) = (0, 0); rw [add_neg_cancel]; rfl
  have hadj' : shrikhandeGraph.Adj (0, 0) (s vₜ) := by
    rw [← hv0]; exact s.map_rel_iff.mpr hadj
  have hp' :
      s p ∈ shrikhandeGraph.neighborFinset (0, 0) ∩ shrikhandeGraph.neighborFinset (s vₜ) := by
    simp only [Finset.mem_inter, mem_neighborFinset] at hp ⊢
    exact ⟨by rw [← hv0]; exact s.map_rel_iff.mpr hp.1, s.map_rel_iff.mpr hp.2⟩
  have hq' :
      s q ∈ shrikhandeGraph.neighborFinset (0, 0) ∩ shrikhandeGraph.neighborFinset (s vₜ) := by
    simp only [Finset.mem_inter, mem_neighborFinset] at hq ⊢
    exact ⟨by rw [← hv0]; exact s.map_rel_iff.mpr hq.1, s.map_rel_iff.mpr hq.2⟩
  exact h0 (s vₜ) hadj' (s p) hp' (s q) hq' (s.map_rel_iff.mpr hpq)

/-- **Fig. 1(b) (RSVP separation, `main.tex:139-141, 244-247, 402-404`)**: for every encoding
`P : ℕ → ℕ` with `∀ h, 2 ≤ P h` (in particular, every `IsPrimeEncoding P` and `rsvpPrime`), RSVP
separates the `4×4` Rook's graph from the Shrikhande graph.

The witness value `A = (64/25) * P(2)² * P(3)⁵ * P(4)⁵` appears in every vertex signature of
`rook4Graph` (realized by adjacent vertices whose two common neighbors lie in the same row or
column and are therefore adjacent, giving hop-`2` `AvPD = 1`), whereas every pair signature in
`shrikhandeGraph` is either `0`, `2 * A` (for adjacent pairs, whose common neighbors are
non-adjacent in the local `C₆`), or `≥ P(3) * P(4) * A ≥ 4 * A` (for non-adjacent pairs). -/
theorem rook4_shrikhande_rsvp_separated {P : ℕ → ℕ} (hP : ∀ h, 2 ≤ P h) :
    rsvpCertificate rook4Graph P ≠ rsvpCertificate shrikhandeGraph P := by
  rw [ne_eq, rsvpCertificate_eq_iff_q]
  intro heq
  let A : ℚ := (64 / 25 : ℚ) * (P 2 : ℚ) ^ 2 * (P 3 : ℚ) ^ 5 * (P 4 : ℚ) ^ 5
  have hP2 : (2 : ℚ) ≤ P 2 := by exact_mod_cast hP 2
  have hP3 : (2 : ℚ) ≤ P 3 := by exact_mod_cast hP 3
  have hP4 : (2 : ℚ) ≤ P 4 := by exact_mod_cast hP 4
  have hA_pos : 0 < A := by
    dsimp only [A]
    positivity
  have hrook_pair : rsvpPairSigQ rook4Graph P (0, 0) (1, 0) = A := by
    have hne : ((0, 0) : ZMod 4 × ZMod 4) ≠ (1, 0) := by decide
    have hadj : rook4Graph.Adj (0, 0) (1, 0) := by decide
    rw [rsvpPairSigQ_of_srg16 rook4Graph_isSRGWith P hne]
    simp only [hadj, ↓reduceIte]
    have hcard : #(rook4Graph.neighborFinset (0, 0) ∩ rook4Graph.neighborFinset (1, 0)) = 2 := by
      rw [card_inter_neighborFinset_eq, rook4Graph_isSRGWith.of_adj _ _ hadj]
    have hcommon_adj : ∃ p ∈ rook4Graph.neighborFinset (0, 0) ∩ rook4Graph.neighborFinset (1, 0),
        ∃ q ∈ rook4Graph.neighborFinset (0, 0) ∩ rook4Graph.neighborFinset (1, 0),
          rook4Graph.Adj p q :=
      ⟨(2, 0), by decide, (3, 0), by decide, by decide⟩
    rw [avpdQ_pair_adj_of_srg16 hcard hcommon_adj]
    dsimp only [A]
    ring
  have hmem_cert : rsvpVertexSigQ rook4Graph P (0, 0) ∈ rsvpCertificateQ shrikhandeGraph P := by
    rw [← heq, rsvpCertificateQ_eq_map]
    exact Multiset.mem_map_of_mem _
      (Finset.mem_val.mpr (Finset.mem_univ ((0, 0) : ZMod 4 × ZMod 4)))
  rw [rsvpCertificateQ_eq_map, Multiset.mem_map] at hmem_cert
  rcases hmem_cert with ⟨v₁, _, hv₁⟩
  have hA_in_rook : A ∈ (rsvpVertexSigQ rook4Graph P (0, 0) : Multiset ℚ) := by
    rw [rsvpVertexSigQ_coe_multiset, Multiset.mem_map]
    exact ⟨(1, 0), Finset.mem_val.mpr (Finset.mem_univ ((1, 0) : ZMod 4 × ZMod 4)), hrook_pair⟩
  rw [← hv₁, rsvpVertexSigQ_coe_multiset, Multiset.mem_map] at hA_in_rook
  rcases hA_in_rook with ⟨vₜ, _, hshrik_eq⟩
  by_cases hne : v₁ = vₜ
  · subst hne
    rw [rsvpPairSigQ_self] at hshrik_eq
    linarith
  · rw [rsvpPairSigQ_of_srg16 shrikhandeGraph_isSRGWith P hne] at hshrik_eq
    by_cases hadj : shrikhandeGraph.Adj v₁ vₜ
    · simp only [hadj, ↓reduceIte] at hshrik_eq
      have hcard :
          #(shrikhandeGraph.neighborFinset v₁ ∩ shrikhandeGraph.neighborFinset vₜ) = 2 := by
        rw [card_inter_neighborFinset_eq, shrikhandeGraph_isSRGWith.of_adj _ _ hadj]
      rw [avpdQ_pair_of_srg16 shrikhandeGraph_isSRGWith hcard
        (shrikhande_commonNeighbors_not_adj hadj)] at hshrik_eq
      have h2A : (2 : ℚ) * (64 / 25 : ℚ) * (P 2 : ℚ) ^ 2 * (P 3 : ℚ) ^ 5 * (P 4 : ℚ) ^ 5 =
          2 * A := by dsimp only [A]; ring
      rw [h2A] at hshrik_eq
      linarith
    · simp only [hadj, ↓reduceIte] at hshrik_eq
      have hge1 : 1 ≤ avpdQ shrikhandeGraph
          (shrikhandeGraph.neighborFinset v₁ ∩ shrikhandeGraph.neighborFinset vₜ) := by
        rw [← rsvpParentSet_two_of_srg16 shrikhandeGraph_isSRGWith hne]
        refine one_le_avpdQ_rsvpParentSet ?_
        rw [rsvpParentSet_two_of_srg16 shrikhandeGraph_isSRGWith hne]
        have hcard :
            #(shrikhandeGraph.neighborFinset v₁ ∩ shrikhandeGraph.neighborFinset vₜ) = 2 := by
          rw [card_inter_neighborFinset_eq, shrikhandeGraph_isSRGWith.of_not_adj hne hadj]
        exact Finset.card_pos.mp (by omega)
      have hprod : avpdQ shrikhandeGraph
          (shrikhandeGraph.neighborFinset v₁ ∩ shrikhandeGraph.neighborFinset vₜ) *
          (64 / 25 : ℚ) * (P 2 : ℚ) ^ 2 * (P 3 : ℚ) ^ 6 * (P 4 : ℚ) ^ 6 =
          avpdQ shrikhandeGraph
            (shrikhandeGraph.neighborFinset v₁ ∩ shrikhandeGraph.neighborFinset vₜ) *
            ((P 3 : ℚ) * (P 4 : ℚ)) * A := by
        dsimp only [A]; ring
      rw [hprod] at hshrik_eq
      have hP34 : (4 : ℚ) ≤ (P 3 : ℚ) * (P 4 : ℚ) := by nlinarith
      have hge4 : (4 : ℚ) ≤ avpdQ shrikhandeGraph
          (shrikhandeGraph.neighborFinset v₁ ∩ shrikhandeGraph.neighborFinset vₜ) *
          ((P 3 : ℚ) * (P 4 : ℚ)) := by nlinarith
      have hge4A : 4 * A ≤ avpdQ shrikhandeGraph
          (shrikhandeGraph.neighborFinset v₁ ∩ shrikhandeGraph.neighborFinset vₜ) *
          ((P 3 : ℚ) * (P 4 : ℚ)) * A := by
        nlinarith
      linarith

/-- Specialized separation of `4×4` Rook's graph and Shrikhande graph under any prime encoding
`IsPrimeEncoding P`. -/
theorem rook4_shrikhande_rsvp_separated_of_isPrimeEncoding {P : ℕ → ℕ} (hP : IsPrimeEncoding P) :
    rsvpCertificate rook4Graph P ≠ rsvpCertificate shrikhandeGraph P :=
  rook4_shrikhande_rsvp_separated fun h ↦ le_trans (by omega) ((isPrimeEncoding_iff.mp hP).2 h).2

/-- Corollary: `4×4` Rook's graph and the Shrikhande graph are non-isomorphic. -/
theorem rook4_shrikhande_not_iso : IsEmpty (rook4Graph ≃g shrikhandeGraph) :=
  isEmpty_iso_of_rsvpCertificate_ne
    (rook4_shrikhande_rsvp_separated_of_isPrimeEncoding isPrimeEncoding_rsvpPrime)

end Fig1b

end Papers.arxiv_2409_20157
