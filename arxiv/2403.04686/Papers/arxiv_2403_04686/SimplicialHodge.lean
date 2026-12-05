module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, "Alternative Method for
   Estimating Betti Numbers", arXiv:2403.04686, https://arxiv.org/abs/2403.04686. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.Analysis.InnerProductSpace.HodgeLaplacian

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simplicial Complexes, Combinatorial Hodge Laplacian, and Betti Numbers

This module builds the combinatorial topological foundations for Nhat A. Nghiem's
*Alternative Method for Estimating Betti Numbers* (`arXiv:2403.04686`, §2):

* Vietoris–Rips simplicial complexes of `n` points in a pseudometric space at scale `d` and clique
  complexes of finite simple graphs on `Fin n`, as canonical `AbstractSimplicialComplex (Fin n)`.
* Candidate `k`-simplices `allKSubsets n k` (of cardinality `C_{k,n} = n.choose (k + 1)`) and
  complex `k`-simplices `kSimplices K k` (denoted `S_k` in the paper).
* Oriented simplicial chain spaces `ChainSpace K k`, boundary operators `boundaryOp K k` satisfying
  `∂_k ∘ ∂_{k+1} = 0`, and homological `k`-th Betti numbers
  `bettiNumber K k = dim_ℂ (ker ∂_k / im ∂_{k+1})`.
* The combinatorial `k`-th Hodge Laplacian `combinatorialHodgeLaplacian K k` constructed via
  `TauCeti`'s `ContinuousLinearMap.hodgeLaplacian`, together with the Combinatorial Hodge Theorem
  `bettiNumber_eq_finrank_ker_hodgeLaplacian : bettiNumber K k = finrank ℂ (ker Δ_k)`.
* The ambient Hodge Laplacian matrix `ambientHodgeMatrix K k` extended by zero outside `S_k`, and
  concrete non-degenerate evaluations on the 4-cycle `C_4` (unit square in `ℝ²`) and the 1-edge
  graph on 3 vertices (used both for non-vacuity and for analyzing the complement-graph claim).
-/

public section

namespace Papers.arxiv_2403_04686

open Matrix Finset
open scoped ComplexOrder

/-! ### Proximity graphs, clique complexes, and Vietoris–Rips complexes -/

/-- The proximity graph of `n` points `pts : Fin n → X` in a pseudometric space at length scale
`d : ℝ`: distinct vertices `u ≠ v` are adjacent iff `dist (pts u) (pts v) ≤ d`. -/
def proximityGraph {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (pts : Fin n → X) (d : ℝ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ dist (pts u) (pts v) ≤ d
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa only [dist_comm] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The clique (flag) complex of a simple graph `G` on `Fin n`, as an
`AbstractSimplicialComplex (Fin n)`. A nonempty vertex subset `s` is a face iff it is a clique
in `G`. -/
def cliqueComplex {n : ℕ} (G : SimpleGraph (Fin n)) : AbstractSimplicialComplex (Fin n) where
  faces := { s : Finset (Fin n) | s.Nonempty ∧ G.IsClique (s : Set (Fin n)) }
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, fun t hts ht_ne ↦ ⟨ht_ne, hs.2.subset (Finset.coe_subset.mpr hts)⟩⟩
  singleton_mem v := by
    refine ⟨Finset.singleton_nonempty v, ?_⟩
    simp only [Finset.coe_singleton, SimpleGraph.isClique_singleton]

/-- The Vietoris–Rips simplicial complex of `n` points `pts : Fin n → X` at length scale `d : ℝ`,
defined as the clique complex of their proximity graph at scale `d`. -/
def vietorisRipsComplex {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (pts : Fin n → X) (d : ℝ) : AbstractSimplicialComplex (Fin n) :=
  cliqueComplex (proximityGraph pts d)

/-- Membership in `cliqueComplex G` is equivalent to being a nonempty clique in `G`. -/
theorem mem_cliqueComplex_iff {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) :
    s ∈ cliqueComplex G ↔ s.Nonempty ∧ G.IsClique (s : Set (Fin n)) :=
  Iff.rfl

/-- For `0 ≤ d`, a nonempty finset `s` belongs to `vietorisRipsComplex pts d` iff all pairwise
distances between points indexed by `s` are at most `d`. -/
theorem mem_vietorisRipsComplex_iff {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (pts : Fin n → X) {d : ℝ} (hd : 0 ≤ d) (s : Finset (Fin n)) :
    s ∈ vietorisRipsComplex pts d ↔
      s.Nonempty ∧ ∀ u ∈ s, ∀ v ∈ s, dist (pts u) (pts v) ≤ d := by
  simp only [vietorisRipsComplex, mem_cliqueComplex_iff, SimpleGraph.isClique_iff, Set.Pairwise,
    Finset.mem_coe, proximityGraph]
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne, fun u hu v hv ↦ ?_⟩
    by_cases huv : u = v
    · subst huv
      simpa only [dist_self] using hd
    · exact (h hu hv huv).2
  · rintro ⟨hne, h⟩
    exact ⟨hne, fun u hu v hv huv ↦ ⟨huv, h u hu v hv⟩⟩

/-! ### Candidate `k`-simplices and complex `k`-simplices -/

/-- All `(k + 1)`-element subsets of `Fin n`, corresponding to candidate `k`-simplices. Its
cardinality is `C_{k,n} = n.choose (k + 1)`. -/
def allKSubsets (n k : ℕ) : Finset (Finset (Fin n)) :=
  Finset.powersetCard (k + 1) Finset.univ

/-- The type of all candidate `k`-simplices on `n` vertices. -/
abbrev AllKSubsets (n k : ℕ) : Type :=
  { s : Finset (Fin n) // s ∈ allKSubsets n k }

/-- Membership in `allKSubsets n k` is equivalent to having cardinality `k + 1`. -/
@[simp]
theorem mem_allKSubsets {n k : ℕ} {s : Finset (Fin n)} :
    s ∈ allKSubsets n k ↔ s.card = k + 1 := by
  simp only [allKSubsets, Finset.mem_powersetCard, Finset.subset_univ, true_and]

/-- The number of candidate `k`-simplices on `n` vertices is `C_{k,n} = n.choose (k + 1)`. -/
@[simp]
theorem card_allKSubsets (n k : ℕ) :
    (allKSubsets n k).card = Nat.choose n (k + 1) := by
  simp only [allKSubsets, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The cardinality of the subtype `AllKSubsets n k` equals `n.choose (k + 1)`. -/
theorem fintype_card_allKSubsets (n k : ℕ) :
    Fintype.card (AllKSubsets n k) = Nat.choose n (k + 1) := by
  rw [Fintype.card_coe, card_allKSubsets]

/-- Simplices of `K` having vertex cardinality `c` (empty when `c = 0`). For `c = k + 1`, this is
the set `S_k` of `k`-simplices in `K`. -/
noncomputable def simplexOfCard {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (c : ℕ) :
    Finset (Finset (Fin n)) := by
  classical
  exact if c = 0 then ∅ else (Finset.powersetCard c Finset.univ).filter (· ∈ K)

/-- The finite set `S_k` of `k`-simplices in `K` (vertex cardinality `k + 1`). -/
noncomputable def kSimplices {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ) :
    Finset (Finset (Fin n)) :=
  simplexOfCard K (k + 1)

/-- The subtype of simplices of `K` of vertex cardinality `c`. -/
abbrev SimplexOfCard {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (c : ℕ) : Type :=
  { s : Finset (Fin n) // s ∈ simplexOfCard K c }

/-- The subtype of `k`-simplices of `K`. -/
abbrev KSimplex {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ) : Type :=
  SimplexOfCard K (k + 1)

@[simp]
theorem simplexOfCard_zero {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) :
    simplexOfCard K 0 = ∅ := by
  classical
  simp only [simplexOfCard, ↓reduceIte]

/-- Characterization of membership in `simplexOfCard K c`. -/
theorem mem_simplexOfCard {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) {c : ℕ}
    {s : Finset (Fin n)} :
    s ∈ simplexOfCard K c ↔ 0 < c ∧ s.card = c ∧ s ∈ K := by
  classical
  unfold simplexOfCard
  by_cases hc : c = 0
  · subst hc
    simp only [↓reduceIte, Finset.notMem_empty, lt_self_iff_false, false_and]
  · have hcpos : 0 < c := Nat.pos_of_ne_zero hc
    simp only [hc, ↓reduceIte, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, hcpos]

/-- Characterization of membership in `kSimplices K k`. -/
theorem mem_kSimplices {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) {k : ℕ}
    {s : Finset (Fin n)} :
    s ∈ kSimplices K k ↔ s.card = k + 1 ∧ s ∈ K := by
  simp only [kSimplices, mem_simplexOfCard, Nat.succ_pos, true_and]

/-- Every `k`-simplex of `K` is a candidate `k`-simplex (`S_k ⊆ allKSubsets n k`). -/
theorem kSimplices_subset_allKSubsets {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ) :
    kSimplices K k ⊆ allKSubsets n k := by
  intro s hs
  exact mem_allKSubsets.mpr (mem_kSimplices K |>.mp hs).1

/-- The number of `k`-simplices is at most `C_{k,n} = n.choose (k + 1)`. -/
theorem card_kSimplices_le_choose {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ) :
    (kSimplices K k).card ≤ Nat.choose n (k + 1) := by
  calc (kSimplices K k).card
      ≤ (allKSubsets n k).card := Finset.card_le_card (kSimplices_subset_allKSubsets K k)
    _ = Nat.choose n (k + 1) := card_allKSubsets n k

/-- Every nonempty subset of a face of `K` of cardinality `c > 0` belongs to `simplexOfCard K c`. -/
theorem mem_simplexOfCard_of_subset {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) {c : ℕ}
    {s t : Finset (Fin n)} (hs : s ∈ K) (hts : t ⊆ s) (ht_card : t.card = c) (hc : 0 < c) :
    t ∈ simplexOfCard K c := by
  refine (mem_simplexOfCard K).mpr ⟨hc, ht_card, ?_⟩
  have ht_ne : t.Nonempty := Finset.card_pos.mp (ht_card.symm ▸ hc)
  exact (K.isRelLowerSet_faces hs).2 hts ht_ne

/-! ### Oriented simplicial boundary operators and `∂² = 0` -/

/-- Oriented incidence coefficient `⟨t | ∂ s⟩` between a `Finset (Fin n)` `t` and `s`:
if `t ⊆ s` and `s \ t = {v}`, this is `(-1)^{|{x ∈ t : x < v}|}`, and `0` otherwise. -/
def boundaryCoeff {n : ℕ} (t s : Finset (Fin n)) : ℂ :=
  if t ⊆ s ∧ (s \ t).card = 1 then
    ∑ v ∈ s \ t, (-1 : ℂ) ^ (t.filter (· < v)).card
  else 0

/-- For `t ⊆ s` with `s \ t = {v}`, `boundaryCoeff t s = (-1)^{|{x ∈ t : x < v}|}`. -/
theorem boundaryCoeff_of_sdiff_singleton {n : ℕ} {t s : Finset (Fin n)} {v : Fin n}
    (hts : t ⊆ s) (hsdiff : s \ t = {v}) :
    boundaryCoeff t s = (-1 : ℂ) ^ (t.filter (· < v)).card := by
  unfold boundaryCoeff
  simp only [hsdiff, Finset.card_singleton, hts, and_self, ↓reduceIte, Finset.sum_singleton]

/-- If `¬(t ⊆ s ∧ (s \ t).card = 1)`, then `boundaryCoeff t s = 0`. -/
theorem boundaryCoeff_eq_zero_of_not {n : ℕ} {t s : Finset (Fin n)}
    (h : ¬(t ⊆ s ∧ (s \ t).card = 1)) : boundaryCoeff t s = 0 := by
  unfold boundaryCoeff
  simp only [h, ↓reduceIte]

/-- Evaluation of `boundaryCoeff` on a vertex singleton `{a}` and an oriented edge `{b, c}` with
`b < c`: `-1` at `a = b`, `+1` at `a = c`, and `0` otherwise. -/
private theorem boundaryCoeff_singleton_pair {n : ℕ} {a b c : Fin n} (hbc : b < c) :
    boundaryCoeff ({a} : Finset (Fin n)) ({b, c} : Finset (Fin n)) =
      if a = b then -1 else if a = c then 1 else 0 := by
  by_cases hab : a = b
  · subst hab
    have hsub : ({a} : Finset (Fin n)) ⊆ {a, c} := by intro x hx; simp_all
    have hsdiff : ({a, c} : Finset (Fin n)) \ {a} = {c} := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hna⟩
        · exact absurd rfl hna
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, ne_of_gt hbc⟩
    rw [boundaryCoeff_of_sdiff_singleton hsub hsdiff]
    simp only [↓reduceIte, Finset.filter_singleton, hbc, Finset.card_singleton, pow_one]
  · by_cases hac : a = c
    · subst hac
      have hsub : ({a} : Finset (Fin n)) ⊆ {b, a} := by intro x hx; simp_all
      have hsdiff : ({b, a} : Finset (Fin n)) \ {a} = {b} := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hna⟩
          · rfl
          · exact absurd rfl hna
        · rintro rfl; exact ⟨Or.inl rfl, ne_of_lt hbc⟩
      rw [boundaryCoeff_of_sdiff_singleton hsub hsdiff]
      simp only [hab, ↓reduceIte, Finset.filter_singleton, not_lt.mpr (le_of_lt hbc),
        Finset.card_empty, pow_zero]
    · rw [boundaryCoeff_eq_zero_of_not]
      · simp [hab, hac]
      · intro h
        have ha : a ∈ ({b, c} : Finset (Fin n)) := h.1 (Finset.mem_singleton_self a)
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> contradiction

/-- The matrix of the boundary operator `∂` mapping `(c + 1)`-vertex simplices of `K` to
`c`-vertex simplices of `K`. -/
noncomputable def boundaryMatrix {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (c : ℕ) :
    Matrix (SimplexOfCard K c) (SimplexOfCard K (c + 1)) ℂ :=
  Matrix.of fun t s ↦ boundaryCoeff t.1 s.1

/-- Fundamental chain-complex identity: the product of consecutive boundary matrices is zero,
`∂_c * ∂_{c + 1} = 0`. -/
theorem boundaryMatrix_mul_boundaryMatrix {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (c : ℕ) :
    boundaryMatrix K c * boundaryMatrix K (c + 1) = 0 := by
  classical
  ext r s
  simp only [Matrix.mul_apply, boundaryMatrix, Matrix.of_apply, Matrix.zero_apply]
  have hr := (mem_simplexOfCard K).mp r.2
  have hs := (mem_simplexOfCard K).mp s.2
  by_cases hrs : r.1 ⊆ s.1
  · have hsdiff_card : (s.1 \ r.1).card = 2 := by
      rw [Finset.card_sdiff_of_subset hrs, hr.2.1, hs.2.1]
      omega
    obtain ⟨a, b, hab_ne, hsdiff_eq⟩ := Finset.card_eq_two.mp hsdiff_card
    have hab_ord : a < b ∨ b < a := lt_or_gt_of_ne hab_ne
    -- WLOG order the two removed vertices `u < w` with `s \ r = {u, w}`
    obtain ⟨u, w, huw, hsr_pair⟩ : ∃ u w : Fin n, u < w ∧ s.1 \ r.1 = {u, w} := by
      rcases hab_ord with hlt | hgt
      · exact ⟨a, b, hlt, hsdiff_eq⟩
      · exact ⟨b, a, hgt, by rw [hsdiff_eq, Finset.pair_comm]⟩
    have hu_mem : u ∈ s.1 \ r.1 := by rw [hsr_pair]; simp
    have hw_mem : w ∈ s.1 \ r.1 := by rw [hsr_pair]; simp
    have hu_s : u ∈ s.1 := (Finset.mem_sdiff.mp hu_mem).1
    have hu_nr : u ∉ r.1 := (Finset.mem_sdiff.mp hu_mem).2
    have hw_s : w ∈ s.1 := (Finset.mem_sdiff.mp hw_mem).1
    have hw_nr : w ∉ r.1 := (Finset.mem_sdiff.mp hw_mem).2
    let t₁_set : Finset (Fin n) := insert u r.1
    let t₂_set : Finset (Fin n) := insert w r.1
    have ht₁_sub : t₁_set ⊆ s.1 := Finset.insert_subset_iff.mpr ⟨hu_s, hrs⟩
    have ht₂_sub : t₂_set ⊆ s.1 := Finset.insert_subset_iff.mpr ⟨hw_s, hrs⟩
    have ht₁_card : t₁_set.card = c + 1 := by
      rw [Finset.card_insert_of_notMem hu_nr, hr.2.1]
    have ht₂_card : t₂_set.card = c + 1 := by
      rw [Finset.card_insert_of_notMem hw_nr, hr.2.1]
    have ht₁_mem : t₁_set ∈ simplexOfCard K (c + 1) :=
      mem_simplexOfCard_of_subset K hs.2.2 ht₁_sub ht₁_card (Nat.succ_pos c)
    have ht₂_mem : t₂_set ∈ simplexOfCard K (c + 1) :=
      mem_simplexOfCard_of_subset K hs.2.2 ht₂_sub ht₂_card (Nat.succ_pos c)
    let t₁ : SimplexOfCard K (c + 1) := ⟨t₁_set, ht₁_mem⟩
    let t₂ : SimplexOfCard K (c + 1) := ⟨t₂_set, ht₂_mem⟩
    have ht₁₂_ne : t₁ ≠ t₂ := by
      intro h_eq
      have h_val : t₁_set = t₂_set := congrArg Subtype.val h_eq
      have hu_t₂ : u ∈ t₂_set := h_val ▸ Finset.mem_insert_self u r.1
      rcases Finset.mem_insert.mp hu_t₂ with rfl | hu_r
      · exact lt_irrefl _ huw
      · exact hu_nr hu_r
    -- Show only `t₁` and `t₂` can contribute nonzero terms to the sum
    have h_only : ∀ t : SimplexOfCard K (c + 1), t ≠ t₁ → t ≠ t₂ →
        boundaryCoeff r.1 t.1 * boundaryCoeff t.1 s.1 = 0 := by
      intro t ht1 ht2
      by_cases hrt : r.1 ⊆ t.1
      · by_cases hts : t.1 ⊆ s.1
        · have ht_card : t.1.card = c + 1 := ((mem_simplexOfCard K).mp t.2).2.1
          have htr_card : (t.1 \ r.1).card = 1 := by
            rw [Finset.card_sdiff_of_subset hrt, ht_card, hr.2.1]; omega
          obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp htr_card
          have hv_mem : v ∈ s.1 \ r.1 := by
            have hv_tr : v ∈ t.1 \ r.1 := by rw [hv_eq]; simp
            exact Finset.mem_sdiff.mpr ⟨hts (Finset.mem_sdiff.mp hv_tr).1,
              (Finset.mem_sdiff.mp hv_tr).2⟩
          rw [hsr_pair, Finset.mem_insert, Finset.mem_singleton] at hv_mem
          have ht_eq_ins : t.1 = insert v r.1 := by
            ext x
            simp only [Finset.mem_insert]
            constructor
            · intro hx
              by_cases hxr : x ∈ r.1
              · exact Or.inr hxr
              · have hx_tr : x ∈ t.1 \ r.1 := Finset.mem_sdiff.mpr ⟨hx, hxr⟩
                rw [hv_eq, Finset.mem_singleton] at hx_tr
                exact Or.inl hx_tr
            · rintro (rfl | hxr)
              · have hx_tr : x ∈ t.1 \ r.1 := by rw [hv_eq]; simp
                exact (Finset.mem_sdiff.mp hx_tr).1
              · exact hrt hxr
          rcases hv_mem with rfl | rfl
          · exact absurd (Subtype.ext ht_eq_ins) ht1
          · exact absurd (Subtype.ext ht_eq_ins) ht2
        · rw [boundaryCoeff_eq_zero_of_not (fun h ↦ hts h.1), mul_zero]
      · rw [boundaryCoeff_eq_zero_of_not (fun h ↦ hrt h.1), zero_mul]
    rw [Finset.sum_eq_add t₁ t₂ ht₁₂_ne (fun t _ hne ↦ h_only t hne.1 hne.2)
      (fun h ↦ absurd (Finset.mem_univ t₁) h) (fun h ↦ absurd (Finset.mem_univ t₂) h)]
    -- Compute the two surviving terms explicitly
    have hsdiff_t₁_r : t₁_set \ r.1 = {u} := by
      ext x
      simp only [t₁_set, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hxr, hnr⟩
        · rfl
        · exact absurd hxr hnr
      · rintro rfl
        exact ⟨Or.inl rfl, hu_nr⟩
    have hsdiff_t₂_r : t₂_set \ r.1 = {w} := by
      ext x
      simp only [t₂_set, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hxr, hnr⟩
        · rfl
        · exact absurd hxr hnr
      · rintro rfl
        exact ⟨Or.inl rfl, hw_nr⟩
    have hsdiff_s_t₁ : s.1 \ t₁_set = {w} := by
      ext x
      simp only [t₁_set, Finset.mem_sdiff, Finset.mem_insert, not_or, Finset.mem_singleton]
      constructor
      · rintro ⟨hxs, hxu, hxr⟩
        have hx_sr : x ∈ s.1 \ r.1 := Finset.mem_sdiff.mpr ⟨hxs, hxr⟩
        rw [hsr_pair, Finset.mem_insert, Finset.mem_singleton] at hx_sr
        exact hx_sr.resolve_left hxu
      · rintro rfl
        exact ⟨hw_s, ne_of_gt huw, hw_nr⟩
    have hsdiff_s_t₂ : s.1 \ t₂_set = {u} := by
      ext x
      simp only [t₂_set, Finset.mem_sdiff, Finset.mem_insert, not_or, Finset.mem_singleton]
      constructor
      · rintro ⟨hxs, hxw, hxr⟩
        have hx_sr : x ∈ s.1 \ r.1 := Finset.mem_sdiff.mpr ⟨hxs, hxr⟩
        rw [hsr_pair, Finset.mem_insert, Finset.mem_singleton] at hx_sr
        exact hx_sr.resolve_right hxw
      · rintro rfl
        exact ⟨hu_s, ne_of_lt huw, hu_nr⟩
    have hc1 : boundaryCoeff r.1 t₁.1 = (-1 : ℂ) ^ (r.1.filter (· < u)).card :=
      boundaryCoeff_of_sdiff_singleton (Finset.subset_insert u r.1) hsdiff_t₁_r
    have hc2 : boundaryCoeff t₁.1 s.1 = (-1 : ℂ) ^ (t₁_set.filter (· < w)).card :=
      boundaryCoeff_of_sdiff_singleton ht₁_sub hsdiff_s_t₁
    have hc3 : boundaryCoeff r.1 t₂.1 = (-1 : ℂ) ^ (r.1.filter (· < w)).card :=
      boundaryCoeff_of_sdiff_singleton (Finset.subset_insert w r.1) hsdiff_t₂_r
    have hc4 : boundaryCoeff t₂.1 s.1 = (-1 : ℂ) ^ (t₂_set.filter (· < u)).card :=
      boundaryCoeff_of_sdiff_singleton ht₂_sub hsdiff_s_t₂
    have hfilt1 : (t₁_set.filter (· < w)).card = (r.1.filter (· < w)).card + 1 := by
      simp only [t₁_set, Finset.filter_insert, huw, ↓reduceIte]
      rw [Finset.card_insert_of_notMem]
      simp only [Finset.mem_filter, not_and]
      intro h
      exact absurd h hu_nr
    have hfilt2 : (t₂_set.filter (· < u)).card = (r.1.filter (· < u)).card := by
      simp only [t₂_set, Finset.filter_insert, not_lt.mpr (le_of_lt huw), ↓reduceIte]
    rw [hc1, hc2, hc3, hc4, hfilt1, hfilt2]
    ring
  · refine Finset.sum_eq_zero fun t _ ↦ ?_
    by_cases hrt : r.1 ⊆ t.1
    · have hts : ¬(t.1 ⊆ s.1) := fun h ↦ hrs (hrt.trans h)
      rw [boundaryCoeff_eq_zero_of_not (fun h ↦ hts h.1), mul_zero]
    · rw [boundaryCoeff_eq_zero_of_not (fun h ↦ hrt h.1), zero_mul]

/-! ### Chain Hilbert spaces, boundary operators, Hodge Laplacian, and Betti numbers -/

/-- The complex Hilbert space of simplicial chains on simplices of vertex cardinality `c`.
For `c = k + 1`, this is the `k`-chain space `C_k(K; ℂ)`. -/
abbrev CardChainSpace {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (c : ℕ) : Type :=
  EuclideanSpace ℂ (SimplexOfCard K c)

/-- The `k`-chain complex Hilbert space `C_k(K; ℂ)` spanned by `S_k`. -/
abbrev ChainSpace {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ) : Type :=
  CardChainSpace K (k + 1)

/-- The continuous linear boundary operator `∂_c : C_{c-1} ← C_c` (indexed by target vertex
cardinality `c`; for `c = k`, this is `∂_k : C_k → C_{k-1}`, and for `c = k + 1`, this is
`∂_{k+1} : C_{k+1} → C_k`). -/
noncomputable def cardBoundaryOp {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (c : ℕ) :
    CardChainSpace K (c + 1) →L[ℂ] CardChainSpace K c :=
  (Matrix.toEuclideanLin (boundaryMatrix K c)).toContinuousLinearMap

/-- The upper boundary map `∂_{k+1} : C_{k+1}(K; ℂ) → C_k(K; ℂ)`. -/
noncomputable def upperBoundaryOp {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ) :
    ChainSpace K (k + 1) →L[ℂ] ChainSpace K k :=
  cardBoundaryOp K (k + 1)

/-- The lower boundary map `∂_k : C_k(K; ℂ) → C_{k-1}(K; ℂ)` (mapping to the zero space for
`k = 0`). -/
noncomputable def lowerBoundaryOp {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ) :
    ChainSpace K k →L[ℂ] CardChainSpace K k :=
  cardBoundaryOp K k

/-- Composition helper for `Matrix.toEuclideanLin` on matrix multiplication. -/
private theorem toEuclideanLin_mul_apply {l m p : Type*}
    [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    (A : Matrix l m ℂ) (B : Matrix m p ℂ) (v : EuclideanSpace ℂ p) :
    Matrix.toEuclideanLin (A * B) v = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) := by
  ext i
  change ((A * B) *ᵥ v.ofLp) i = (A *ᵥ (B *ᵥ v.ofLp)) i
  rw [Matrix.mulVec_mulVec]

/-- Composition of consecutive boundary operators vanishes: `∂_k ∘ ∂_{k+1} = 0`. -/
theorem lowerBoundaryOp_comp_upperBoundaryOp {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    (k : ℕ) :
    lowerBoundaryOp K k ∘L upperBoundaryOp K k = 0 := by
  ext v i
  change ((Matrix.toEuclideanLin (boundaryMatrix K k))
    (Matrix.toEuclideanLin (boundaryMatrix K (k + 1)) v)).ofLp i = 0
  rw [← toEuclideanLin_mul_apply, boundaryMatrix_mul_boundaryMatrix]
  simp only [map_zero, LinearMap.zero_apply, PiLp.zero_apply]

/-- The image of `∂_{k+1}` is contained in the kernel of `∂_k`. -/
theorem range_upperBoundaryOp_le_ker_lowerBoundaryOp {n : ℕ}
    (K : AbstractSimplicialComplex (Fin n)) (k : ℕ) :
    LinearMap.range (upperBoundaryOp K k).toLinearMap ≤
      LinearMap.ker (lowerBoundaryOp K k).toLinearMap := by
  rintro _ ⟨w, rfl⟩
  rw [LinearMap.mem_ker]
  change (lowerBoundaryOp K k ∘L upperBoundaryOp K k) w = 0
  rw [lowerBoundaryOp_comp_upperBoundaryOp]
  rfl

/-- The homological `k`-th Betti number `β_k(K) = dim_ℂ (ker ∂_k / im ∂_{k+1})` of an abstract
simplicial complex `K` on `Fin n`. -/
noncomputable def bettiNumber {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ) : ℕ :=
  Module.finrank ℂ
    (LinearMap.ker (lowerBoundaryOp K k).toLinearMap ⧸
      (LinearMap.range (upperBoundaryOp K k).toLinearMap).comap
        (LinearMap.ker (lowerBoundaryOp K k).toLinearMap).subtype)

/-- The combinatorial `k`-th Hodge Laplacian
`Δ_k = ∂_{k+1} ∂_{k+1}† + ∂_k† ∂_k : C_k(K; ℂ) → C_k(K; ℂ)`, constructed directly via
`TauCeti`'s `ContinuousLinearMap.hodgeLaplacian`. -/
noncomputable def combinatorialHodgeLaplacian {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    (k : ℕ) : ChainSpace K k →L[ℂ] ChainSpace K k :=
  (upperBoundaryOp K k).hodgeLaplacian (lowerBoundaryOp K k)

/-- The combinatorial Hodge Laplacian is positive. -/
theorem combinatorialHodgeLaplacian_isPositive {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    (k : ℕ) : (combinatorialHodgeLaplacian K k).IsPositive :=
  ContinuousLinearMap.isPositive_hodgeLaplacian _ _

/-- The combinatorial Hodge Laplacian is self-adjoint. -/
theorem combinatorialHodgeLaplacian_isSelfAdjoint {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    (k : ℕ) : IsSelfAdjoint (combinatorialHodgeLaplacian K k) :=
  ContinuousLinearMap.isSelfAdjoint_hodgeLaplacian _ _

/-- In finite-dimensional complex inner product spaces, `ker (T†) = (range T)ᗮ`. -/
private theorem ker_adjoint_eq_orthogonal_range {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (T : E →L[ℂ] F) :
    LinearMap.ker (ContinuousLinearMap.adjoint T).toLinearMap =
      (LinearMap.range T.toLinearMap)ᗮ := by
  ext y
  simp only [LinearMap.mem_ker, Submodule.mem_orthogonal, LinearMap.mem_range,
    ContinuousLinearMap.coe_coe, forall_exists_index, forall_apply_eq_imp_iff]
  constructor
  · intro hy x
    rw [← ContinuousLinearMap.adjoint_inner_right, hy, inner_zero_right]
  · intro h
    refine (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact h (ContinuousLinearMap.adjoint T y)

/-- **Combinatorial Hodge Theorem** (Eckmann 1944; basis of LGZ [lloyd2016quantum] and
`arXiv:2403.04686` §2.1): the `k`-th homological Betti number equals the dimension of the
harmonic space `ker Δ_k`. -/
theorem bettiNumber_eq_finrank_ker_hodgeLaplacian {n : ℕ}
    (K : AbstractSimplicialComplex (Fin n)) (k : ℕ) :
    bettiNumber K k =
      Module.finrank ℂ (LinearMap.ker (combinatorialHodgeLaplacian K k).toLinearMap) := by
  set B : Submodule ℂ (ChainSpace K k) := LinearMap.range (upperBoundaryOp K k).toLinearMap
  set Z : Submodule ℂ (ChainSpace K k) := LinearMap.ker (lowerBoundaryOp K k).toLinearMap
  have hBZ : B ≤ Z := range_upperBoundaryOp_le_ker_lowerBoundaryOp K k
  have hker : LinearMap.ker (combinatorialHodgeLaplacian K k).toLinearMap = Bᗮ ⊓ Z := by
    unfold combinatorialHodgeLaplacian
    rw [ContinuousLinearMap.ker_hodgeLaplacian, ker_adjoint_eq_orthogonal_range]
  -- `finrank (Z ⧸ B.comap Z.subtype) = finrank Z - finrank B`
  have h_comap : Module.finrank ℂ (B.comap Z.subtype) = Module.finrank ℂ B := by
    have h_map : (B.comap Z.subtype).map Z.subtype = B := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hBZ]
    exact (Submodule.finrank_map_subtype_eq Z (B.comap Z.subtype)).symm.trans
      (congrArg (fun S : Submodule ℂ (ChainSpace K k) ↦ Module.finrank ℂ S) h_map)
  have h_betti : bettiNumber K k = Module.finrank ℂ Z - Module.finrank ℂ B := by
    unfold bettiNumber
    rw [Submodule.finrank_quotient, h_comap]
  -- `B ⊔ (Bᗮ ⊓ Z) = Z` and `B ⊓ (Bᗮ ⊓ Z) = ⊥`
  have h_sup : B ⊔ (Bᗮ ⊓ Z) = Z := by
    apply le_antisymm
    · exact sup_le hBZ inf_le_right
    · intro z hz
      have hproj_mem : (B.starProjection z : ChainSpace K k) ∈ B :=
        Submodule.starProjection_apply_mem B z
      have horth_mem : z - (B.starProjection z : ChainSpace K k) ∈ Bᗮ :=
        Submodule.sub_starProjection_mem_orthogonal z
      have horth_Z : z - (B.starProjection z : ChainSpace K k) ∈ Z :=
        Z.sub_mem hz (hBZ hproj_mem)
      have hz_eq : z = (B.starProjection z : ChainSpace K k) +
          (z - (B.starProjection z : ChainSpace K k)) := by abel
      rw [hz_eq]
      exact Submodule.add_mem_sup hproj_mem (Submodule.mem_inf.mpr ⟨horth_mem, horth_Z⟩)
  have h_inf : B ⊓ (Bᗮ ⊓ Z) = ⊥ := by
    rw [← inf_assoc, Submodule.inf_orthogonal_eq_bot, bot_inf_eq]
  have h_add : Module.finrank ℂ B + Module.finrank ℂ ↥(Bᗮ ⊓ Z) = Module.finrank ℂ Z := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq B (Bᗮ ⊓ Z)
    rw [h_sup, h_inf, finrank_bot, add_zero] at h
    exact h.symm
  rw [hker, h_betti]
  omega

/-- The `k`-th Betti number is bounded by the number of `k`-simplices `|S_k|`. -/
theorem bettiNumber_le_card_kSimplices {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ) :
    bettiNumber K k ≤ (kSimplices K k).card := by
  rw [bettiNumber_eq_finrank_ker_hodgeLaplacian]
  calc Module.finrank ℂ (LinearMap.ker (combinatorialHodgeLaplacian K k).toLinearMap)
      ≤ Module.finrank ℂ (ChainSpace K k) := Submodule.finrank_le _
    _ = Fintype.card (KSimplex K k) := finrank_euclideanSpace
    _ = (kSimplices K k).card := Fintype.card_coe _

/-! ### Matrix representation of the Hodge Laplacian on `S_k` and on all candidate `k`-subsets -/

/-- The matrix representation of the combinatorial `k`-th Hodge Laplacian `Δ_k` in the standard
simplex basis of `S_k`: `Δ_k = ∂_{k+1} ∂_{k+1}ᴴ + ∂_kᴴ ∂_k`. -/
noncomputable def hodgeMatrix {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ) :
    Matrix (KSimplex K k) (KSimplex K k) ℂ :=
  boundaryMatrix K (k + 1) * (boundaryMatrix K (k + 1))ᴴ +
    (boundaryMatrix K k)ᴴ * boundaryMatrix K k

/-- `hodgeMatrix K k` represents `combinatorialHodgeLaplacian K k` via `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_hodgeMatrix {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ) :
    Matrix.toEuclideanLin (hodgeMatrix K k) = (combinatorialHodgeLaplacian K k).toLinearMap := by
  ext v i
  simp only [hodgeMatrix, map_add, LinearMap.add_apply, combinatorialHodgeLaplacian,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.hodgeLaplacian_apply, upperBoundaryOp,
    lowerBoundaryOp, cardBoundaryOp]
  rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rfl

/-- `hodgeMatrix K k` is Hermitian. -/
theorem hodgeMatrix_isHermitian {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ) :
    (hodgeMatrix K k).IsHermitian := by
  unfold hodgeMatrix
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose]

/-- `hodgeMatrix K k` is positive semidefinite. -/
theorem hodgeMatrix_posSemidef {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ) :
    (hodgeMatrix K k).PosSemidef := by
  unfold hodgeMatrix
  exact (Matrix.posSemidef_self_mul_conjTranspose _).add
    (Matrix.posSemidef_conjTranspose_mul_self _)

/-- The ambient Hodge Laplacian matrix on all `C_{k,n}` candidate `k`-subsets `AllKSubsets n k`,
acting as `hodgeMatrix K k` on `S_k` and as `0` outside `S_k`. -/
noncomputable def ambientHodgeMatrix {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ) :
    Matrix (AllKSubsets n k) (AllKSubsets n k) ℂ := by
  classical
  exact Matrix.of fun s t ↦
    if hs : s.1 ∈ kSimplices K k then
      if ht : t.1 ∈ kSimplices K k then
        hodgeMatrix K k ⟨s.1, hs⟩ ⟨t.1, ht⟩
      else 0
    else 0

/-- `ambientHodgeMatrix K k` is Hermitian. -/
theorem ambientHodgeMatrix_isHermitian {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ) :
    (ambientHodgeMatrix K k).IsHermitian := by
  classical
  ext s t
  simp only [Matrix.conjTranspose_apply, ambientHodgeMatrix, Matrix.of_apply]
  by_cases hs : s.1 ∈ kSimplices K k <;> by_cases ht : t.1 ∈ kSimplices K k
  · simp only [hs, ht, ↓reduceDIte]
    have hh := congrFun (congrFun (hodgeMatrix_isHermitian K k) ⟨s.1, hs⟩) ⟨t.1, ht⟩
    simpa only [Matrix.conjTranspose_apply] using hh
  · simp only [hs, ht, ↓reduceDIte, star_zero]
  · simp only [hs, ht, ↓reduceDIte, star_zero]
  · simp only [hs, ht, ↓reduceDIte, star_zero]

/-- The spectral effective condition number `κ = λ_max / λ_min⁺` of the Hodge Laplacian `Δ_k`
(ratio of its largest eigenvalue to its smallest strictly positive eigenvalue, or `1` if `Δ_k = 0`).
In quantum TDA (`arXiv:2403.04686` Theorem 2), phase estimation of `exp(i Δ_k)` resolves the zero
eigenspace from nonzero eigenvalues with cost governed by `κ`. -/
noncomputable def hodgeConditionNumber {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ) :
    ℝ := by
  classical
  let eigs := (hodgeMatrix_isHermitian K k).eigenvalues
  let posEigs := Finset.univ.filter fun i : KSimplex K k ↦ 0 < eigs i
  exact if h : posEigs.Nonempty then
    (posEigs.sup' h eigs) / (posEigs.inf' h eigs)
  else 1

/-- The effective Hodge condition number is always at least `1`. -/
theorem one_le_hodgeConditionNumber {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ) :
    1 ≤ hodgeConditionNumber K k := by
  classical
  unfold hodgeConditionNumber
  dsimp only
  split_ifs with h
  · have hmin_pos : 0 < (Finset.univ.filter fun i ↦
        0 < (hodgeMatrix_isHermitian K k).eigenvalues i).inf' h
        (hodgeMatrix_isHermitian K k).eigenvalues := by
      rw [Finset.lt_inf'_iff]
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    rw [one_le_div hmin_pos]
    obtain ⟨i₀, hi₀⟩ := h
    exact le_trans (Finset.inf'_le _ hi₀) (Finset.le_sup' _ hi₀)
  · exact le_rfl

/-- The effective Hodge condition number is strictly positive. -/
theorem hodgeConditionNumber_pos {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ) :
    0 < hodgeConditionNumber K k :=
  lt_of_lt_of_le zero_lt_one (one_le_hodgeConditionNumber K k)

/-! ### Concrete non-degenerate simplicial complexes (`C_4` unit square and `K_2 ⊔ K_1`) -/

/-- Four vertices forming the unit square `[0, 1]² ⊂ ℝ²`: `(0,0), (1,0), (1,1), (0,1)`. -/
def unitSquarePoints : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0]
  | 1 => WithLp.toLp 2 ![1, 0]
  | 2 => WithLp.toLp 2 ![1, 1]
  | 3 => WithLp.toLp 2 ![0, 1]

/-- The 4-cycle graph `C_4` on `Fin 4` with edges `0-1-2-3-0`. -/
def cycleFourGraph : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3)
  symm := ⟨by intro u v h; fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨by intro u; fin_cases u <;> simp⟩

private theorem dist_unitSquarePoints_le_one_iff (u v : Fin 4) :
    dist (unitSquarePoints u) (unitSquarePoints v) ≤ 1 ↔
      u = v ∨ cycleFourGraph.Adj u v := by
  have hsq : ∀ x y : EuclideanSpace ℝ (Fin 2),
      dist x y ≤ 1 ↔ (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 ≤ 1 := by
    intro x y
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
      sq_abs, sq_abs, Real.sqrt_le_one]
  rw [hsq]
  fin_cases u <;> fin_cases v <;>
    simp [unitSquarePoints, cycleFourGraph]

/-- At length scale `d = 1`, the Vietoris–Rips complex of the four corners of the unit square in
`ℝ²` equals the clique complex of the 4-cycle `C_4`. -/
theorem vietorisRipsComplex_unitSquare_eq_cycleFour :
    vietorisRipsComplex unitSquarePoints 1 = cliqueComplex cycleFourGraph := by
  unfold vietorisRipsComplex
  congr 1
  ext u v
  simp only [proximityGraph, dist_unitSquarePoints_le_one_iff]
  constructor
  · rintro ⟨hne, rfl | hadj⟩
    · exact absurd rfl hne
    · exact hadj
  · intro hadj
    exact ⟨cycleFourGraph.ne_of_adj hadj, Or.inr hadj⟩

/-- `C_4` has no 2-simplices (triangles): `S_2(C_4) = ∅`. -/
theorem kSimplices_cycleFour_two :
    kSimplices (cliqueComplex cycleFourGraph) 2 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro s hs
  obtain ⟨hcard, _, hclq⟩ := (mem_kSimplices _).mp hs
  -- Any 3-element subset of `Fin 4` contains either `{0, 2}` or `{1, 3}`, neither an edge in `C_4`
  have h02 : ¬(0 ∈ s ∧ 2 ∈ s) := by
    rintro ⟨h0, h2⟩
    have hadj := hclq h0 h2 (by decide)
    simp [cycleFourGraph] at hadj
  have h13 : ¬(1 ∈ s ∧ 3 ∈ s) := by
    rintro ⟨h1, h3⟩
    have hadj := hclq h1 h3 (by decide)
    simp [cycleFourGraph] at hadj
  have hsub : s ⊆ Finset.univ := Finset.subset_univ s
  have hcard_le : s.card ≤ 2 := by
    have hsplit : s = (s ∩ {0, 2}) ∪ (s ∩ {1, 3}) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      fin_cases x <;> tauto
    have hc1 : (s ∩ {0, 2}).card ≤ 1 := by
      by_cases h0 : (0 : Fin 4) ∈ s
      · have h2 : (2 : Fin 4) ∉ s := fun h ↦ h02 ⟨h0, h⟩
        have : s ∩ {0, 2} = {0} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hxs, rfl | rfl⟩
            · rfl
            · exact absurd hxs h2
          · rintro rfl; exact ⟨h0, Or.inl rfl⟩
        rw [this, Finset.card_singleton]
      · have : s ∩ {0, 2} ⊆ {2} := by
          intro x hx
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx.2 with rfl | rfl
          · exact absurd hx.1 h0
          · rfl
        exact (Finset.card_le_card this).trans (by simp)
    have hc2 : (s ∩ {1, 3}).card ≤ 1 := by
      by_cases h1 : (1 : Fin 4) ∈ s
      · have h3 : (3 : Fin 4) ∉ s := fun h ↦ h13 ⟨h1, h⟩
        have : s ∩ {1, 3} = {1} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hxs, rfl | rfl⟩
            · rfl
            · exact absurd hxs h3
          · rintro rfl; exact ⟨h1, Or.inl rfl⟩
        rw [this, Finset.card_singleton]
      · have : s ∩ {1, 3} ⊆ {3} := by
          intro x hx
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx.2 with rfl | rfl
          · exact absurd hx.1 h1
          · rfl
        exact (Finset.card_le_card this).trans (by simp)
    calc s.card = ((s ∩ {0, 2}) ∪ (s ∩ {1, 3})).card := by rw [← hsplit]
      _ ≤ (s ∩ {0, 2}).card + (s ∩ {1, 3}).card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add hc1 hc2
  omega

/-- The set of 1-simplices (edges) of `C_4` has cardinality `4`. -/
theorem card_kSimplices_cycleFour_one :
    (kSimplices (cliqueComplex cycleFourGraph) 1).card = 4 := by
  have heq : kSimplices (cliqueComplex cycleFourGraph) 1 =
      {({0, 1} : Finset (Fin 4)), {1, 2}, {2, 3}, {0, 3}} := by
    ext s
    rw [mem_kSimplices, mem_cliqueComplex_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hcard, _, hclq⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
      have hadj : cycleFourGraph.Adj a b := hclq (by simp) (by simp) hab
      fin_cases a <;> fin_cases b <;> simp [cycleFourGraph] at hadj
      all_goals
        first
        | left; ext x; fin_cases x <;> decide
        | right; left; ext x; fin_cases x <;> decide
        | right; right; left; ext x; fin_cases x <;> decide
        | right; right; right; ext x; fin_cases x <;> decide
    · rintro (rfl | rfl | rfl | rfl)
      all_goals
        refine ⟨by decide, by decide, ?_⟩
        intro u hu v hv huv
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all [cycleFourGraph]
  rw [heq]
  decide

/-- The 1st Betti number of the 4-cycle `C_4` (equivalently the unit-square Vietoris–Rips complex
at scale `1`) equals `1`. -/
theorem bettiNumber_cycleFour_one :
    bettiNumber (cliqueComplex cycleFourGraph) 1 = 1 := by
  classical
  -- Since `S_2(C_4) = ∅`, `upperBoundaryOp` has domain 0, so `im ∂_2 = ⊥` and `β_1 = dim ker ∂_1`.
  have hS2_empty : IsEmpty (KSimplex (cliqueComplex cycleFourGraph) 2) :=
    ⟨fun x ↦ by
      have hx : x.1 ∈ kSimplices (cliqueComplex cycleFourGraph) 2 := x.2
      rw [kSimplices_cycleFour_two] at hx
      exact Finset.notMem_empty _ hx⟩
  have hupper_zero : upperBoundaryOp (cliqueComplex cycleFourGraph) 1 = 0 := by
    ext v
    have hv : v = 0 := Subsingleton.elim v 0
    simp [hv]
  have hbetti_ker : bettiNumber (cliqueComplex cycleFourGraph) 1 =
      Module.finrank ℂ
        (LinearMap.ker (lowerBoundaryOp (cliqueComplex cycleFourGraph) 1).toLinearMap) := by
    unfold bettiNumber
    rw [hupper_zero]
    have hrange : LinearMap.range (0 : ChainSpace (cliqueComplex cycleFourGraph) 2 →L[ℂ]
        ChainSpace (cliqueComplex cycleFourGraph) 1).toLinearMap = ⊥ := by
      ext x; simp
    rw [hrange, Submodule.comap_bot, Submodule.ker_subtype,
      Submodule.finrank_quotient, finrank_bot, Nat.sub_zero]
  rw [hbetti_ker]
  -- Explicitly characterize `ker ∂_1` as the 1-dimensional span of the cycle vector `e01 + e12 +
  -- e23 - e03`
  have he01 : ({0, 1} : Finset (Fin 4)) ∈ kSimplices (cliqueComplex cycleFourGraph) 1 := by
    rw [mem_kSimplices, mem_cliqueComplex_iff]
    refine ⟨by decide, by decide, ?_⟩
    intro u hu v hv huv
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all [cycleFourGraph]
  have he12 : ({1, 2} : Finset (Fin 4)) ∈ kSimplices (cliqueComplex cycleFourGraph) 1 := by
    rw [mem_kSimplices, mem_cliqueComplex_iff]
    refine ⟨by decide, by decide, ?_⟩
    intro u hu v hv huv
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all [cycleFourGraph]
  have he23 : ({2, 3} : Finset (Fin 4)) ∈ kSimplices (cliqueComplex cycleFourGraph) 1 := by
    rw [mem_kSimplices, mem_cliqueComplex_iff]
    refine ⟨by decide, by decide, ?_⟩
    intro u hu v hv huv
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all [cycleFourGraph]
  have he03 : ({0, 3} : Finset (Fin 4)) ∈ kSimplices (cliqueComplex cycleFourGraph) 1 := by
    rw [mem_kSimplices, mem_cliqueComplex_iff]
    refine ⟨by decide, by decide, ?_⟩
    intro u hu v hv huv
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all [cycleFourGraph]
  let e01 : KSimplex (cliqueComplex cycleFourGraph) 1 := ⟨{0, 1}, he01⟩
  let e12 : KSimplex (cliqueComplex cycleFourGraph) 1 := ⟨{1, 2}, he12⟩
  let e23 : KSimplex (cliqueComplex cycleFourGraph) 1 := ⟨{2, 3}, he23⟩
  let e03 : KSimplex (cliqueComplex cycleFourGraph) 1 := ⟨{0, 3}, he03⟩
  have hne01_03 : e01 ≠ e03 :=
    fun h ↦ absurd (show ({0, 1} : Finset (Fin 4)) = {0, 3} from congrArg Subtype.val h) (by decide)
  have hne12_03 : e12 ≠ e03 :=
    fun h ↦ absurd (show ({1, 2} : Finset (Fin 4)) = {0, 3} from congrArg Subtype.val h) (by decide)
  have hne23_03 : e23 ≠ e03 :=
    fun h ↦ absurd (show ({2, 3} : Finset (Fin 4)) = {0, 3} from congrArg Subtype.val h) (by decide)
  have huniv_edges : (Finset.univ : Finset (KSimplex (cliqueComplex cycleFourGraph) 1)) =
      {e01, e12, e23, e03} := by
    ext e
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Subtype.ext_iff]
    obtain ⟨hcard, _, hclq⟩ := (mem_kSimplices _).mp e.2
    obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hcard
    have hadj : cycleFourGraph.Adj a b := hclq (by rw [heq]; simp) (by rw [heq]; simp) hab
    rw [heq]
    fin_cases a <;> fin_cases b <;> simp [cycleFourGraph] at hadj
    all_goals
      dsimp only [e01, e12, e23, e03]
      first
      | left; ext x; fin_cases x <;> decide
      | right; left; ext x; fin_cases x <;> decide
      | right; right; left; ext x; fin_cases x <;> decide
      | right; right; right; ext x; fin_cases x <;> decide
  have hv_mem : ∀ v : Fin 4,
    ({v} : Finset (Fin 4)) ∈ simplexOfCard (cliqueComplex cycleFourGraph) 1 :=
    fun v ↦ (mem_simplexOfCard _).mpr ⟨by omega, Finset.card_singleton v,
      (cliqueComplex cycleFourGraph).singleton_mem v⟩
  let v0 : SimplexOfCard (cliqueComplex cycleFourGraph) 1 := ⟨{0}, hv_mem 0⟩
  let v1 : SimplexOfCard (cliqueComplex cycleFourGraph) 1 := ⟨{1}, hv_mem 1⟩
  let v2 : SimplexOfCard (cliqueComplex cycleFourGraph) 1 := ⟨{2}, hv_mem 2⟩
  let v3 : SimplexOfCard (cliqueComplex cycleFourGraph) 1 := ⟨{3}, hv_mem 3⟩
  have hnot1 : e01 ∉ ({e12, e23, e03} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
    change ¬(({0, 1} : Finset (Fin 4)) = {1, 2} ∨ ({0, 1} : Finset (Fin 4)) = {2, 3} ∨
      ({0, 1} : Finset (Fin 4)) = {0, 3})
    decide
  have hnot2 : e12 ∉ ({e23, e03} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
    change ¬(({1, 2} : Finset (Fin 4)) = {2, 3} ∨ ({1, 2} : Finset (Fin 4)) = {0, 3})
    decide
  have hnot3 : e23 ∉ ({e03} : Finset _) := by
    simp only [Finset.mem_singleton, Subtype.ext_iff]
    change ¬(({2, 3} : Finset (Fin 4)) = {0, 3})
    decide
  have hsum_apply : ∀ (x : ChainSpace (cliqueComplex cycleFourGraph) 1)
      (v : SimplexOfCard (cliqueComplex cycleFourGraph) 1),
      (lowerBoundaryOp (cliqueComplex cycleFourGraph) 1 x).ofLp v =
        boundaryCoeff v.1 e01.1 * x.ofLp e01 + boundaryCoeff v.1 e12.1 * x.ofLp e12 +
        boundaryCoeff v.1 e23.1 * x.ofLp e23 + boundaryCoeff v.1 e03.1 * x.ofLp e03 := by
    intro x v
    change (boundaryMatrix (cliqueComplex cycleFourGraph) 1 *ᵥ x.ofLp) v = _
    simp only [Matrix.mulVec, dotProduct, boundaryMatrix, Matrix.of_apply]
    rw [huniv_edges, Finset.sum_insert hnot1, Finset.sum_insert hnot2,
      Finset.sum_insert hnot3, Finset.sum_singleton]
    ring
  have hb_eval : ∀ (a b c : Fin 4), b < c →
      boundaryCoeff ({a} : Finset (Fin 4)) ({b, c} : Finset (Fin 4)) =
        if a = b then -1 else if a = c then 1 else 0 := fun _ _ _ hbc ↦
    boundaryCoeff_singleton_pair hbc
  -- Define the cycle generator `z = (1, 1, 1, -1)` on `(e01, e12, e23, e03)`
  let z : ChainSpace (cliqueComplex cycleFourGraph) 1 :=
    WithLp.toLp 2 fun e ↦ if e = e03 then (-1 : ℂ) else 1
  have hz_ne : z ≠ 0 := by
    intro hz
    have h0 : z.ofLp e01 = 0 := by rw [hz]; rfl
    simp only [z, hne01_03, ↓reduceIte] at h0
    exact one_ne_zero h0
  have hb0 : boundaryCoeff v0.1 e01.1 = -1 ∧ boundaryCoeff v0.1 e12.1 = 0 ∧
      boundaryCoeff v0.1 e23.1 = 0 ∧ boundaryCoeff v0.1 e03.1 = -1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using hb_eval 0 0 1 (by decide)
    · simpa using hb_eval 0 1 2 (by decide)
    · simpa using hb_eval 0 2 3 (by decide)
    · simpa using hb_eval 0 0 3 (by decide)
  have hb1 : boundaryCoeff v1.1 e01.1 = 1 ∧ boundaryCoeff v1.1 e12.1 = -1 ∧
      boundaryCoeff v1.1 e23.1 = 0 ∧ boundaryCoeff v1.1 e03.1 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using hb_eval 1 0 1 (by decide)
    · simpa using hb_eval 1 1 2 (by decide)
    · simpa using hb_eval 1 2 3 (by decide)
    · simpa using hb_eval 1 0 3 (by decide)
  have hb2 : boundaryCoeff v2.1 e01.1 = 0 ∧ boundaryCoeff v2.1 e12.1 = 1 ∧
      boundaryCoeff v2.1 e23.1 = -1 ∧ boundaryCoeff v2.1 e03.1 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using hb_eval 2 0 1 (by decide)
    · simpa using hb_eval 2 1 2 (by decide)
    · simpa using hb_eval 2 2 3 (by decide)
    · simpa using hb_eval 2 0 3 (by decide)
  have hb3 : boundaryCoeff v3.1 e01.1 = 0 ∧ boundaryCoeff v3.1 e12.1 = 0 ∧
      boundaryCoeff v3.1 e23.1 = 1 ∧ boundaryCoeff v3.1 e03.1 = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using hb_eval 3 0 1 (by decide)
    · simpa using hb_eval 3 1 2 (by decide)
    · simpa using hb_eval 3 2 3 (by decide)
    · simpa using hb_eval 3 0 3 (by decide)
  have hker_eq : LinearMap.ker (lowerBoundaryOp (cliqueComplex cycleFourGraph) 1).toLinearMap =
      Submodule.span ℂ {z} := by
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      have h0 : (lowerBoundaryOp (cliqueComplex cycleFourGraph) 1 x).ofLp v0 = 0 := by
        rw [ContinuousLinearMap.coe_coe] at hx; rw [hx]; rfl
      have h1 : (lowerBoundaryOp (cliqueComplex cycleFourGraph) 1 x).ofLp v1 = 0 := by
        rw [ContinuousLinearMap.coe_coe] at hx; rw [hx]; rfl
      have h2 : (lowerBoundaryOp (cliqueComplex cycleFourGraph) 1 x).ofLp v2 = 0 := by
        rw [ContinuousLinearMap.coe_coe] at hx; rw [hx]; rfl
      rw [hsum_apply] at h0 h1 h2
      rw [hb0.1, hb0.2.1, hb0.2.2.1, hb0.2.2.2] at h0
      rw [hb1.1, hb1.2.1, hb1.2.2.1, hb1.2.2.2] at h1
      rw [hb2.1, hb2.2.1, hb2.2.2.1, hb2.2.2.2] at h2
      rw [Submodule.mem_span_singleton]
      refine ⟨x.ofLp e01, ?_⟩
      ext e
      have he : e ∈ ({e01, e12, e23, e03} : Finset _) := by
        rw [← huniv_edges]; exact Finset.mem_univ e
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · simp only [PiLp.smul_apply, smul_eq_mul, z, hne01_03, ↓reduceIte, mul_one]
      · simp only [PiLp.smul_apply, smul_eq_mul, z, hne12_03, ↓reduceIte, mul_one]
        linear_combination h1
      · simp only [PiLp.smul_apply, smul_eq_mul, z, hne23_03, ↓reduceIte, mul_one]
        linear_combination h1 + h2
      · simp only [PiLp.smul_apply, smul_eq_mul, z, ↓reduceIte]
        linear_combination h0
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      ext v
      have hv_eq : v = v0 ∨ v = v1 ∨ v = v2 ∨ v = v3 := by
        obtain ⟨_, hcard, _⟩ := (mem_simplexOfCard _).mp v.2
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
        fin_cases a
        · exact Or.inl (Subtype.ext ha)
        · exact Or.inr (Or.inl (Subtype.ext ha))
        · exact Or.inr (Or.inr (Or.inl (Subtype.ext ha)))
        · exact Or.inr (Or.inr (Or.inr (Subtype.ext ha)))
      change (lowerBoundaryOp (cliqueComplex cycleFourGraph) 1 z).ofLp v = 0
      rw [hsum_apply]
      have hz01 : z.ofLp e01 = 1 := by simp only [z, hne01_03, ↓reduceIte]
      have hz12 : z.ofLp e12 = 1 := by simp only [z, hne12_03, ↓reduceIte]
      have hz23 : z.ofLp e23 = 1 := by simp only [z, hne23_03, ↓reduceIte]
      have hz03 : z.ofLp e03 = -1 := by simp only [z, ↓reduceIte]
      rw [hz01, hz12, hz23, hz03]
      rcases hv_eq with rfl | rfl | rfl | rfl
      · rw [hb0.1, hb0.2.1, hb0.2.2.1, hb0.2.2.2]; ring
      · rw [hb1.1, hb1.2.1, hb1.2.2.1, hb1.2.2.2]; ring
      · rw [hb2.1, hb2.2.1, hb2.2.2.1, hb2.2.2.2]; ring
      · rw [hb3.1, hb3.2.1, hb3.2.2.1, hb3.2.2.2]; ring
  rw [hker_eq, finrank_span_singleton hz_ne]

/-- The 1-edge graph on 3 vertices (`K_2 ⊔ K_1`, single edge `{0, 1}`). Its complement is the
2-edge path `P_3` (`0-2-1`), which is a tree with `β_1 = 0` and has no triangles. -/
def singleEdgeThreeGraph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
  symm := ⟨by intro u v h; fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨by intro u; fin_cases u <;> simp⟩

/-- The complement of `singleEdgeThreeGraph` has no 2-simplices (`S_2(Gᶜ) = ∅`). -/
theorem kSimplices_singleEdgeThree_compl_two :
    kSimplices (cliqueComplex singleEdgeThreeGraphᶜ) 2 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro s hs
  obtain ⟨hcard, _, hclq⟩ := (mem_kSimplices _).mp hs
  have hs_univ : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hcard)
  have h01 : singleEdgeThreeGraphᶜ.Adj 0 1 :=
    hclq (by rw [hs_univ]; simp) (by rw [hs_univ]; simp) (by decide)
  exact h01.2 (Or.inl ⟨rfl, rfl⟩)

/-- The 1st Betti number of the complement graph `singleEdgeThreeGraphᶜ` (the path `P_3`) is `0`. -/
theorem bettiNumber_singleEdgeThree_compl_one :
    bettiNumber (cliqueComplex singleEdgeThreeGraphᶜ) 1 = 0 := by
  classical
  have hS2_empty : IsEmpty (KSimplex (cliqueComplex singleEdgeThreeGraphᶜ) 2) :=
    ⟨fun x ↦ by
      have hx : x.1 ∈ kSimplices (cliqueComplex singleEdgeThreeGraphᶜ) 2 := x.2
      rw [kSimplices_singleEdgeThree_compl_two] at hx
      exact Finset.notMem_empty _ hx⟩
  have hupper_zero : upperBoundaryOp (cliqueComplex singleEdgeThreeGraphᶜ) 1 = 0 := by
    ext v
    have hv : v = 0 := Subsingleton.elim v 0
    simp [hv]
  unfold bettiNumber
  rw [hupper_zero]
  have hrange : LinearMap.range (0 : ChainSpace (cliqueComplex singleEdgeThreeGraphᶜ) 2 →L[ℂ]
      ChainSpace (cliqueComplex singleEdgeThreeGraphᶜ) 1).toLinearMap = ⊥ := by
    ext x; simp
  rw [hrange, Submodule.comap_bot, Submodule.ker_subtype,
    Submodule.finrank_quotient, finrank_bot, Nat.sub_zero]
  -- Show `ker ∂_1 = ⊥` since the only edges are `{0, 2}` and `{1, 2}`
  have he02 : ({0, 2} : Finset (Fin 3)) ∈ kSimplices (cliqueComplex singleEdgeThreeGraphᶜ) 1 := by
    rw [mem_kSimplices, mem_cliqueComplex_iff]
    refine ⟨by decide, by decide, ?_⟩
    intro u hu v hv huv
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      simp_all [singleEdgeThreeGraph]
  have he12 : ({1, 2} : Finset (Fin 3)) ∈ kSimplices (cliqueComplex singleEdgeThreeGraphᶜ) 1 := by
    rw [mem_kSimplices, mem_cliqueComplex_iff]
    refine ⟨by decide, by decide, ?_⟩
    intro u hu v hv huv
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      simp_all [singleEdgeThreeGraph]
  let e02 : KSimplex (cliqueComplex singleEdgeThreeGraphᶜ) 1 := ⟨{0, 2}, he02⟩
  let e12 : KSimplex (cliqueComplex singleEdgeThreeGraphᶜ) 1 := ⟨{1, 2}, he12⟩
  have hnot02 : e02 ∉ ({e12} : Finset _) := by
    simp only [Finset.mem_singleton, Subtype.ext_iff]
    change ¬(({0, 2} : Finset (Fin 3)) = {1, 2})
    decide
  have huniv_edges : (Finset.univ : Finset (KSimplex (cliqueComplex singleEdgeThreeGraphᶜ) 1)) =
      {e02, e12} := by
    ext e
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Subtype.ext_iff]
    obtain ⟨hcard, _, hclq⟩ := (mem_kSimplices _).mp e.2
    obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hcard
    have hadj := hclq (by rw [heq]; simp) (by rw [heq]; simp) hab
    rw [heq]
    fin_cases a <;> fin_cases b <;> simp [singleEdgeThreeGraph] at hadj
    all_goals
      dsimp only [e02, e12]
      first
      | left; ext x; fin_cases x <;> decide
      | right; ext x; fin_cases x <;> decide
  have hv_mem : ∀ v : Fin 3,
      ({v} : Finset (Fin 3)) ∈ simplexOfCard (cliqueComplex singleEdgeThreeGraphᶜ) 1 :=
    fun v ↦ (mem_simplexOfCard _).mpr ⟨by omega, Finset.card_singleton v,
      (cliqueComplex singleEdgeThreeGraphᶜ).singleton_mem v⟩
  let v0 : SimplexOfCard (cliqueComplex singleEdgeThreeGraphᶜ) 1 := ⟨{0}, hv_mem 0⟩
  let v1 : SimplexOfCard (cliqueComplex singleEdgeThreeGraphᶜ) 1 := ⟨{1}, hv_mem 1⟩
  have hb_eval : ∀ (a b c : Fin 3), b < c →
      boundaryCoeff ({a} : Finset (Fin 3)) ({b, c} : Finset (Fin 3)) =
        if a = b then -1 else if a = c then 1 else 0 := fun _ _ _ hbc ↦
    boundaryCoeff_singleton_pair hbc
  have hker_bot :
      LinearMap.ker (lowerBoundaryOp (cliqueComplex singleEdgeThreeGraphᶜ) 1).toLinearMap = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have h0 : (lowerBoundaryOp (cliqueComplex singleEdgeThreeGraphᶜ) 1 x).ofLp v0 = 0 := by
      rw [ContinuousLinearMap.coe_coe] at hx; rw [hx]; rfl
    have h1 : (lowerBoundaryOp (cliqueComplex singleEdgeThreeGraphᶜ) 1 x).ofLp v1 = 0 := by
      rw [ContinuousLinearMap.coe_coe] at hx; rw [hx]; rfl
    have happly : ∀ v, (lowerBoundaryOp (cliqueComplex singleEdgeThreeGraphᶜ) 1 x).ofLp v =
        boundaryCoeff v.1 e02.1 * x.ofLp e02 + boundaryCoeff v.1 e12.1 * x.ofLp e12 := by
      intro v
      change (boundaryMatrix (cliqueComplex singleEdgeThreeGraphᶜ) 1 *ᵥ x.ofLp) v = _
      simp only [Matrix.mulVec, dotProduct, boundaryMatrix, Matrix.of_apply]
      rw [huniv_edges, Finset.sum_insert hnot02, Finset.sum_singleton]
    rw [happly] at h0 h1
    have hb0 : boundaryCoeff v0.1 e02.1 = -1 ∧ boundaryCoeff v0.1 e12.1 = 0 :=
      ⟨by simpa using hb_eval 0 0 2 (by decide), by simpa using hb_eval 0 1 2 (by decide)⟩
    have hb1 : boundaryCoeff v1.1 e02.1 = 0 ∧ boundaryCoeff v1.1 e12.1 = -1 :=
      ⟨by simpa using hb_eval 1 0 2 (by decide), by simpa using hb_eval 1 1 2 (by decide)⟩
    rw [hb0.1, hb0.2] at h0
    rw [hb1.1, hb1.2] at h1
    ext e
    have he : e ∈ ({e02, e12} : Finset _) := by rw [← huniv_edges]; exact Finset.mem_univ e
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · simp only [PiLp.zero_apply]; linear_combination -h0
    · simp only [PiLp.zero_apply]; linear_combination -h1
  rw [hker_bot, finrank_bot]

/-- Adjacency characterization for `singleEdgeThreeGraph`: only `{0, 1}` is an edge. -/
theorem singleEdgeThreeGraph_adj_iff (u v : Fin 3) :
    singleEdgeThreeGraph.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) :=
  Iff.rfl

/-- `singleEdgeThreeGraph` has exactly one 1-simplex (`|S_1(G)| = 1`). -/
theorem card_kSimplices_singleEdgeThree_one :
    (kSimplices (cliqueComplex singleEdgeThreeGraph) 1).card = 1 := by
  have heq : kSimplices (cliqueComplex singleEdgeThreeGraph) 1 = {({0, 1} : Finset (Fin 3))} := by
    ext s
    rw [mem_kSimplices, mem_cliqueComplex_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hcard, _, hclq⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
      have hadj := hclq (by simp) (by simp) hab
      fin_cases a <;> fin_cases b <;> simp [singleEdgeThreeGraph] at hadj
      · ext x; fin_cases x <;> decide
      · ext x; fin_cases x <;> decide
    · rintro rfl
      refine ⟨by decide, by decide, ?_⟩
      intro u hu v hv huv
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        simp_all [singleEdgeThreeGraph]
  rw [heq, Finset.card_singleton]

end Papers.arxiv_2403_04686
