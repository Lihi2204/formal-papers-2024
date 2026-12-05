module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihyun Kang, Michael Missethan, Dominik
   Schmid, "Bootstrap Percolation on the High-Dimensional Hamming Graph", arXiv:2406.13341,
   https://arxiv.org/abs/2406.13341v1, DOI: https://doi.org/10.1137/24m1670937. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.Defs
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import PaperLib.Probability.Percolation.DisjointOccurrence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Sym.Sym2

import Mathlib.Data.Fintype.Powerset

/-!
# Core Definitions for Bootstrap Percolation on the High-Dimensional Hamming Graph

This module sets up the canonical definitions and basic API used throughout the formalization of
Kang, Missethan, and Schmid (*Bootstrap percolation on the high-dimensional Hamming graph*,
`arXiv:2406.13341v1`):

1. **Product graphs, Hamming graphs, projections, and set distances**: bridges
   `SimpleGraph.uniformHammingGraph n k` with `SimpleGraph.piBoxProd`, defines projections
   `projSubcube`, `IsProjection`, `projFreeCoords`, `projDim`, and vertex-set distance
   `vertexSetDist`.
2. **2-neighbor bootstrap closure, internal spanning, and random model**: builds `bpClosure`,
   `IsBpClosed`, `IsInternallySpanned`, `AreDisjointlyInternallySpanned`, `percolatesEvent`,
   `percolatesProb`, `critProb`, and `phiProb` on `SimpleGraph.neighborBootstrapSet` and
   `ProbabilityTheory.bernoulliHomMeasure`.
3. **Lower-threshold and upper-threshold parameters & counting objects**: defines `tCrit`, `lCrit`,
   `pLower`, `pUpper`, `cSeq`, `Phi`, `candQuads`, `U_count`, `admissibleIndices` (plus
   `admissibleIndicesLiteral` for the source counterexample), `fFunc`, `IsSeqSpanningSet`,
   `IsSeqSpanningSeq`, `seqSpanSet`, and `seqOverlapSet`.

## Source correspondence
Corresponds to `Hamming_graph_percolation.tex` (`arXiv:2406.13341v1`,
Sections 1–5): `\label{def:Cartesianproduct}`, and equations `(544)`,
`(567)`, `(836)`.

## Formalization Notes
- `admissibleIndicesLiteral` records the literal `i + d < ℓ` condition from lines 544 and 836,
  while `admissibleIndices` uses the repaired condition `i + d ≤ ℓ` matching the surrounding prose.
-/

public section

open Finset Function MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped BigOperators

namespace Papers.arxiv_2406_13341

section GraphAndProjections

/-- Canonical isomorphism identifying `SimpleGraph.uniformHammingGraph n k` with the $n$-fold
Cartesian box product $\square_{i=1}^n K_k$ (`SimpleGraph.piBoxProd`). -/
def uniformHammingGraphIsoBoxProdTop (n k : ℕ) :
    uniformHammingGraph n k ≃g piBoxProd (fun _ : Fin n ↦ (⊤ : SimpleGraph (Fin k))) where
  toEquiv := Equiv.refl (Fin n → Fin k)
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_refl, id_eq, piBoxProd_adj, top_adj, ne_eq, uniformHammingGraph_adj]

@[simp]
theorem uniformHammingGraphIsoBoxProdTop_apply (n k : ℕ) (x : Fin n → Fin k) :
    uniformHammingGraphIsoBoxProdTop n k x = x := by
  unfold uniformHammingGraphIsoBoxProdTop
  rfl

@[simp]
theorem uniformHammingGraphIsoBoxProdTop_symm_apply (n k : ℕ) (x : Fin n → Fin k) :
    (uniformHammingGraphIsoBoxProdTop n k).symm x = x := by
  unfold uniformHammingGraphIsoBoxProdTop
  rfl

/-- The projection (subcube) of `Fin n → Fin k` with free coordinate set `free` and fixed
coordinate values `base` on `freeᶜ`. -/
def projSubcube {n k : ℕ} (free : Finset (Fin n)) (base : Fin n → Fin k) :
    Finset (Fin n → Fin k) :=
  Finset.univ.filter fun x ↦ ∀ i, i ∉ free → x i = base i

theorem projSubcube_def {n k : ℕ} (free : Finset (Fin n)) (base : Fin n → Fin k) :
    projSubcube free base = Finset.univ.filter fun x ↦ ∀ i, i ∉ free → x i = base i := by
  unfold projSubcube
  rfl

@[simp]
theorem mem_projSubcube {n k : ℕ} {free : Finset (Fin n)} {base x : Fin n → Fin k} :
    x ∈ projSubcube free base ↔ ∀ i, i ∉ free → x i = base i := by
  simp [projSubcube_def]

/-- Base vertex belongs to `projSubcube free base`. -/
theorem base_mem_projSubcube {n k : ℕ} (free : Finset (Fin n)) (base : Fin n → Fin k) :
    base ∈ projSubcube free base :=
  mem_projSubcube.mpr fun _ _ ↦ rfl

/-- Updating a free coordinate stays inside `projSubcube`. -/
theorem update_mem_projSubcube {n k : ℕ} {free : Finset (Fin n)} {base x : Fin n → Fin k}
    (hx : x ∈ projSubcube free base) {i : Fin n} (hi : i ∈ free) (a : Fin k) :
    Function.update x i a ∈ projSubcube free base := by
  refine mem_projSubcube.mpr fun j hj ↦ ?_
  have hji : j ≠ i := fun h ↦ hj (h ▸ hi)
  rw [Function.update_of_ne hji]
  exact mem_projSubcube.mp hx j hj

/-- Every `projSubcube` is nonempty (given any `base : Fin n → Fin k`). -/
theorem projSubcube_nonempty {n k : ℕ} (free : Finset (Fin n))
    (base : Fin n → Fin k) : (projSubcube free base).Nonempty :=
  ⟨base, base_mem_projSubcube free base⟩

/-- Cardinality of `projSubcube free base` is `k ^ free.card`. -/
theorem card_projSubcube {n k : ℕ} (free : Finset (Fin n)) (base : Fin n → Fin k) :
    (projSubcube free base).card = k ^ free.card := by
  classical
  let e : (Fin n → Fin k) ≃
      ((i : {j : Fin n // j ∈ free}) → Fin k) ×
        ((i : {j : Fin n // ¬ j ∈ free}) → Fin k) :=
    Equiv.piEquivPiSubtypeProd (· ∈ free) (fun _ : Fin n ↦ Fin k)
  have hmem : ∀ x : Fin n → Fin k,
      x ∈ projSubcube free base ↔ (e x).2 = fun j ↦ base j.1 := by
    intro x
    rw [mem_projSubcube, funext_iff]
    refine ⟨fun h j ↦ h j.1 j.2, fun h i hi ↦ h ⟨i, hi⟩⟩
  have hcard : (projSubcube free base).card =
      ((Finset.univ : Finset (((i : {j : Fin n // j ∈ free}) → Fin k) ×
        ((i : {j : Fin n // ¬ j ∈ free}) → Fin k))).filter
        fun p ↦ p.2 = fun j ↦ base j.1).card := by
    refine Finset.card_bij (fun x _ ↦ e x) (fun x hx ↦ ?_)
      (fun x₁ _ x₂ _ h ↦ e.injective h) (fun p hp ↦ ?_)
    · simp only [mem_filter, mem_univ, true_and]
      exact (hmem x).mp hx
    · simp only [mem_filter, mem_univ, true_and] at hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      rw [hmem, e.apply_symm_apply]
      exact hp
  rw [hcard]
  have hset : (Finset.univ.filter fun p :
      ((i : {j : Fin n // j ∈ free}) → Fin k) ×
        ((i : {j : Fin n // ¬ j ∈ free}) → Fin k) ↦
        p.2 = fun j ↦ base j.1) =
      Finset.univ.map ⟨fun f : ((i : {j : Fin n // j ∈ free}) → Fin k) ↦
          (f, fun j ↦ base j.1),
        fun f₁ f₂ h ↦ congrArg Prod.fst h⟩ := by
    ext ⟨f, g⟩
    simp only [mem_filter, mem_univ, true_and, mem_map]
    exact ⟨fun hg ↦ ⟨f, Prod.ext rfl hg.symm⟩, fun ⟨f', hf'⟩ ↦
      (congrArg Prod.snd hf').symm⟩
  rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_coe, Fintype.card_fin]

/-- Predicate asserting that `H : Finset (Fin n → Fin k)` is a projection of
$\square_{i=1}^n K_k$ (`def:projection`). -/
def IsProjection (n k : ℕ) (H : Finset (Fin n → Fin k)) : Prop :=
  ∃ (free : Finset (Fin n)) (base : Fin n → Fin k), H = projSubcube free base

theorem isProjection_iff {n k : ℕ} {H : Finset (Fin n → Fin k)} :
    IsProjection n k H ↔ ∃ (free : Finset (Fin n)) (base : Fin n → Fin k),
      H = projSubcube free base := Iff.rfl

/-- Bridge to the product-of-factors definition (`def:projection`): `H` is a projection iff `H`
is a Cartesian product `Set.pi Set.univ S` where each `S i` is `Set.univ` or `{v_i}`. -/
theorem isProjection_iff_pi {n k : ℕ} (hk : 1 ≤ k) {H : Finset (Fin n → Fin k)} :
    IsProjection n k H ↔ ∃ (S : Fin n → Set (Fin k)),
      (∀ i, S i = Set.univ ∨ ∃ v : Fin k, S i = {v}) ∧
        (H : Set (Fin n → Fin k)) = Set.pi Set.univ S := by
  classical
  constructor
  · rintro ⟨free, base, rfl⟩
    refine ⟨fun i ↦ if i ∈ free then Set.univ else {base i}, fun i ↦ ?_, ?_⟩
    · by_cases hi : i ∈ free <;> simp [hi]
    · ext x
      simp only [Finset.mem_coe, mem_projSubcube, Set.mem_pi, Set.mem_univ, forall_true_left]
      refine ⟨fun hx i ↦ ?_, fun hx i hi ↦ ?_⟩
      · by_cases hi : i ∈ free
        · simp [hi]
        · simp [hi, hx i hi]
      · have hxi := hx i
        simp only [hi, ↓reduceIte, Set.mem_singleton_iff] at hxi
        exact hxi
  · rintro ⟨S, hS, hH⟩
    let free : Finset (Fin n) := Finset.univ.filter fun i ↦ S i = Set.univ
    have hbase : ∀ i, ∃ v : Fin k, v ∈ S i := fun i ↦ by
      rcases hS i with huniv | ⟨v, hv⟩
      · exact ⟨⟨0, hk⟩, huniv ▸ Set.mem_univ _⟩
      · exact ⟨v, hv ▸ Set.mem_singleton v⟩
    let base : Fin n → Fin k := fun i ↦ (hbase i).choose
    refine ⟨free, base, ?_⟩
    ext x
    have hxH : x ∈ H ↔ x ∈ Set.pi Set.univ S := by rw [← Finset.mem_coe, hH]
    rw [hxH, mem_projSubcube]
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, free, mem_filter]
    refine ⟨fun hx i hi ↦ ?_, fun hx i ↦ ?_⟩
    · have hi' : S i ≠ Set.univ := fun huniv ↦ hi ⟨Finset.mem_univ i, huniv⟩
      rcases hS i with huniv | ⟨v, hv⟩
      · exact (hi' huniv).elim
      · have hb : base i ∈ S i := (hbase i).choose_spec
        rw [hv, Set.mem_singleton_iff] at hb
        have hxi := hx i
        rw [hv, Set.mem_singleton_iff] at hxi
        exact hxi.trans hb.symm
    · by_cases hi : S i = Set.univ
      · rw [hi]; exact Set.mem_univ _
      · rcases hS i with huniv | ⟨v, hv⟩
        · exact (hi huniv).elim
        · have hb : base i ∈ S i := (hbase i).choose_spec
          rw [hv, Set.mem_singleton_iff] at hb
          rw [hv, Set.mem_singleton_iff, ← hb]
          exact hx i (fun ⟨_, huniv⟩ ↦ hi huniv)

/-- Every `projSubcube free base` is a projection. -/
theorem isProjection_projSubcube {n k : ℕ} (free : Finset (Fin n)) (base : Fin n → Fin k) :
    IsProjection n k (projSubcube free base) := ⟨free, base, rfl⟩

/-- Every singleton `{v}` is a projection. -/
theorem isProjection_singleton {n k : ℕ} (v : Fin n → Fin k) :
    IsProjection n k {v} := by
  refine ⟨∅, v, ?_⟩
  ext x
  simp [funext_iff]

/-- The full vertex set `Finset.univ` is a projection whenever `1 ≤ k`. -/
theorem isProjection_univ (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    IsProjection n k (Finset.univ : Finset (Fin n → Fin k)) := by
  refine ⟨Finset.univ, fun _ ↦ ⟨0, hk⟩, ?_⟩
  ext x
  simp

/-- The set of non-trivial (varying) coordinates of a projection `H`. -/
noncomputable def projFreeCoords {n k : ℕ} (H : Finset (Fin n → Fin k)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i ↦ ∃ x ∈ H, ∃ y ∈ H, x i ≠ y i

theorem mem_projFreeCoords {n k : ℕ} {H : Finset (Fin n → Fin k)} {i : Fin n} :
    i ∈ projFreeCoords H ↔ ∃ x ∈ H, ∃ y ∈ H, x i ≠ y i := by
  classical simp [projFreeCoords]

/-- The dimension of a projection `H`, defined as the number of non-trivial coordinates. -/
noncomputable def projDim {n k : ℕ} (H : Finset (Fin n → Fin k)) : ℕ :=
  (projFreeCoords H).card

theorem projDim_def {n k : ℕ} (H : Finset (Fin n → Fin k)) :
    projDim H = (projFreeCoords H).card := by
  unfold projDim
  rfl

@[simp]
theorem projDim_singleton {n k : ℕ} (v : Fin n → Fin k) :
    projDim ({v} : Finset (Fin n → Fin k)) = 0 := by
  have hempty : projFreeCoords ({v} : Finset (Fin n → Fin k)) = ∅ := by
    ext i
    simp [mem_projFreeCoords]
  rw [projDim_def, hempty, Finset.card_empty]

/-- When `2 ≤ k`, `projFreeCoords (projSubcube free base) = free`. -/
@[simp]
theorem projFreeCoords_projSubcube {n k : ℕ} (hk : 2 ≤ k) (free : Finset (Fin n))
    (base : Fin n → Fin k) : projFreeCoords (projSubcube free base) = free := by
  ext i
  rw [mem_projFreeCoords]
  refine ⟨?_, fun hi ↦ ?_⟩
  · rintro ⟨x, hx, y, hy, hne⟩
    by_contra hi
    exact hne ((mem_projSubcube.mp hx i hi).trans (mem_projSubcube.mp hy i hi).symm)
  · have hdiff : ∃ a : Fin k, base i ≠ a := by
      let a0 : Fin k := ⟨0, by omega⟩
      let a1 : Fin k := ⟨1, by omega⟩
      by_cases h0 : base i = a0
      · exact ⟨a1, fun h ↦ by have := congrArg Fin.val (h0.symm.trans h); simp [a0, a1] at this⟩
      · exact ⟨a0, h0⟩
    obtain ⟨a, ha⟩ := hdiff
    refine ⟨base, base_mem_projSubcube free base, Function.update base i a,
      update_mem_projSubcube (base_mem_projSubcube free base) hi a, ?_⟩
    simpa using ha

/-- When `2 ≤ k`, `projDim (projSubcube free base) = free.card`. -/
@[simp]
theorem projDim_projSubcube {n k : ℕ} (hk : 2 ≤ k) (free : Finset (Fin n))
    (base : Fin n → Fin k) : projDim (projSubcube free base) = free.card := by
  rw [projDim_def, projFreeCoords_projSubcube hk free base]

/-- Every projection `H` (with `2 ≤ k`) equals `projSubcube (projFreeCoords H) v` for any
`v ∈ H`. -/
theorem eq_projSubcube_of_mem {n k : ℕ} (hk : 2 ≤ k) {H : Finset (Fin n → Fin k)}
    (hH : IsProjection n k H) {v : Fin n → Fin k} (hv : v ∈ H) :
    H = projSubcube (projFreeCoords H) v := by
  obtain ⟨free, base, rfl⟩ := hH
  rw [projFreeCoords_projSubcube hk free base]
  ext x
  simp only [mem_projSubcube] at hv ⊢
  exact ⟨fun hx i hi ↦ (hx i hi).trans (hv i hi).symm,
    fun hx i hi ↦ (hx i hi).trans (hv i hi)⟩

/-- Every projection `H` is nonempty when `1 ≤ k`. -/
theorem IsProjection.nonempty {n k : ℕ} {H : Finset (Fin n → Fin k)}
    (hH : IsProjection n k H) : H.Nonempty := by
  obtain ⟨free, base, rfl⟩ := hH
  exact projSubcube_nonempty free base

/-- Cardinality of a projection `H` (with `2 ≤ k`) is `k ^ projDim H`. -/
theorem IsProjection.card_eq {n k : ℕ} (hk : 2 ≤ k) {H : Finset (Fin n → Fin k)}
    (hH : IsProjection n k H) : H.card = k ^ projDim H := by
  obtain ⟨free, base, rfl⟩ := hH
  rw [card_projSubcube, projDim_projSubcube hk]

/-- Any two projections with `H₁ ⊆ H₂` satisfy `projFreeCoords H₁ ⊆ projFreeCoords H₂` and
`projDim H₁ ≤ projDim H₂`. -/
theorem projFreeCoords_mono {n k : ℕ} {U W : Finset (Fin n → Fin k)} (hUW : U ⊆ W) :
    projFreeCoords U ⊆ projFreeCoords W := by
  intro i hi
  obtain ⟨x, hx, y, hy, hne⟩ := mem_projFreeCoords.mp hi
  exact mem_projFreeCoords.mpr ⟨x, hUW hx, y, hUW hy, hne⟩

theorem projDim_mono {n k : ℕ} {U W : Finset (Fin n → Fin k)} (hUW : U ⊆ W) :
    projDim U ≤ projDim W :=
  Finset.card_le_card (projFreeCoords_mono hUW)

/-- Strict inclusion of projections increases dimension when `2 ≤ k`. -/
theorem IsProjection.projDim_lt_of_ssubset {n k : ℕ} (hk : 2 ≤ k)
    {H₁ H₂ : Finset (Fin n → Fin k)} (h₁ : IsProjection n k H₁) (h₂ : IsProjection n k H₂)
    (hsub : H₁ ⊂ H₂) : projDim H₁ < projDim H₂ := by
  have hk1 : 1 ≤ k := by omega
  have hlt : H₁.card < H₂.card := Finset.card_lt_card hsub
  rw [h₁.card_eq hk, h₂.card_eq hk] at hlt
  by_contra hnot
  have hle : projDim H₂ ≤ projDim H₁ := Nat.le_of_not_lt hnot
  have hp : k ^ projDim H₂ ≤ k ^ projDim H₁ := Nat.pow_le_pow_right hk1 hle
  omega

/-- If `H₁ ⊆ H₂` are projections with `projDim H₁ = projDim H₂` and `2 ≤ k`, then `H₁ = H₂`. -/
theorem IsProjection.eq_of_subset_of_projDim_eq {n k : ℕ} (hk : 2 ≤ k)
    {H₁ H₂ : Finset (Fin n → Fin k)} (h₁ : IsProjection n k H₁) (h₂ : IsProjection n k H₂)
    (hsub : H₁ ⊆ H₂) (hdim : projDim H₁ = projDim H₂) : H₁ = H₂ := by
  by_contra hne
  have hlt := h₁.projDim_lt_of_ssubset hk h₂ (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  omega

/-- The set-to-set shortest-path distance $\mathrm{dist}(U, W) = \min_{u \in U, v \in W}
\mathrm{dist}(u, v)$ in a simple graph `G` (takes default `0` if either set is empty). -/
noncomputable def vertexSetDist {V : Type*} (G : SimpleGraph V) (U W : Finset V) : ℕ :=
  sInf {d : ℕ | ∃ u ∈ U, ∃ v ∈ W, G.dist u v = d}

theorem vertexSetDist_def {V : Type*} (G : SimpleGraph V) (U W : Finset V) :
    vertexSetDist G U W = sInf {d : ℕ | ∃ u ∈ U, ∃ v ∈ W, G.dist u v = d} := by
  unfold vertexSetDist
  rfl

theorem vertexSetDist_le {V : Type*} (G : SimpleGraph V) {U W : Finset V} {u v : V}
    (hu : u ∈ U) (hv : v ∈ W) : vertexSetDist G U W ≤ G.dist u v :=
  Nat.sInf_le ⟨u, hu, v, hv, rfl⟩

theorem le_vertexSetDist {V : Type*} (G : SimpleGraph V) {U W : Finset V}
    (hU : U.Nonempty) (hW : W.Nonempty) {d : ℕ}
    (hd : ∀ u ∈ U, ∀ v ∈ W, d ≤ G.dist u v) : d ≤ vertexSetDist G U W := by
  obtain ⟨u₀, hu₀⟩ := hU
  obtain ⟨v₀, hv₀⟩ := hW
  exact le_csInf ⟨G.dist u₀ v₀, ⟨u₀, hu₀, v₀, hv₀, rfl⟩⟩ fun m ⟨u, hu, v, hv, hm⟩ ↦
    hm ▸ hd u hu v hv

theorem exists_mem_dist_eq_vertexSetDist {V : Type*} (G : SimpleGraph V) {U W : Finset V}
    (hU : U.Nonempty) (hW : W.Nonempty) :
    ∃ u ∈ U, ∃ v ∈ W, G.dist u v = vertexSetDist G U W := by
  obtain ⟨u₀, hu₀⟩ := hU
  obtain ⟨v₀, hv₀⟩ := hW
  rw [vertexSetDist_def]
  exact Nat.sInf_mem (s := {d : ℕ | ∃ u ∈ U, ∃ v ∈ W, G.dist u v = d})
    ⟨G.dist u₀ v₀, u₀, hu₀, v₀, hv₀, rfl⟩

theorem vertexSetDist_comm {V : Type*} (G : SimpleGraph V) (U W : Finset V) :
    vertexSetDist G U W = vertexSetDist G W U := by
  simp only [vertexSetDist_def]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨u, hu, v, hv, hd⟩ ↦ ⟨v, hv, u, hu, (G.dist_comm (u := v) (v := u)).trans hd⟩,
    fun ⟨v, hv, u, hu, hd⟩ ↦ ⟨u, hu, v, hv, (G.dist_comm (u := u) (v := v)).trans hd⟩⟩

@[simp]
theorem vertexSetDist_singleton {V : Type*} (G : SimpleGraph V) (u v : V) :
    vertexSetDist G {u} {v} = G.dist u v := by
  refine le_antisymm (vertexSetDist_le G (Finset.mem_singleton_self u)
    (Finset.mem_singleton_self v)) ?_
  exact le_vertexSetDist G ⟨u, Finset.mem_singleton_self u⟩ ⟨v, Finset.mem_singleton_self v⟩
    fun x hx y hy ↦ by simp_all

theorem vertexSetDist_eq_zero_of_inter {V : Type*} (G : SimpleGraph V) {U W : Finset V}
    {v : V} (hvU : v ∈ U) (hvW : v ∈ W) : vertexSetDist G U W = 0 :=
  Nat.eq_zero_of_le_zero ((vertexSetDist_le G hvU hvW).trans (by simp))

/-- In `uniformHammingGraph n k`, distance between nonempty `U, W` is `0` iff `¬ Disjoint U W`. -/
theorem vertexSetDist_uniformHammingGraph_eq_zero_iff {n k : ℕ}
    {U W : Finset (Fin n → Fin k)} (hU : U.Nonempty) (hW : W.Nonempty) :
    vertexSetDist (uniformHammingGraph n k) U W = 0 ↔ ¬ Disjoint U W := by
  constructor
  · intro h
    obtain ⟨u, hu, v, hv, hdist⟩ := exists_mem_dist_eq_vertexSetDist (uniformHammingGraph n k) hU hW
    rw [h, dist_uniformHammingGraph, hammingDist_eq_zero] at hdist
    subst hdist
    exact Finset.not_disjoint_iff.mpr ⟨u, hu, hv⟩
  · intro hnd
    obtain ⟨v, hvU, hvW⟩ := Finset.not_disjoint_iff.mp hnd
    exact vertexSetDist_eq_zero_of_inter (uniformHammingGraph n k) hvU hvW

end GraphAndProjections

section BootstrapAndRandomModel

/-- The `r`-neighbor bootstrap closure `[A]` of `A` in a finite simple graph `G` (`def:closure`). -/
noncomputable def bpClosure {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (A : Finset V) : Finset V :=
  G.neighborBootstrapSet r A (Fintype.card V)

theorem bpClosure_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (A : Finset V) :
    bpClosure G r A = G.neighborBootstrapSet r A (Fintype.card V) := by
  unfold bpClosure
  rfl

/-- Stabilization lemma: for `t ≥ Fintype.card V`, `G.neighborBootstrapSet r A t` no longer
grows (`neighborBootstrapStep` reaches a fixed point by step `Fintype.card V`). -/
theorem neighborBootstrapSet_eq_bpClosure_of_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) (A : Finset V) {t : ℕ} (ht : Fintype.card V ≤ t) :
    G.neighborBootstrapSet r A t = bpClosure G r A := by
  have hstep : G.neighborBootstrapStep r (bpClosure G r A) = bpClosure G r A := by
    by_contra hne
    have hlt : ∀ s : ℕ, s ≤ Fintype.card V →
        G.neighborBootstrapSet r A s ⊂ G.neighborBootstrapSet r A (s + 1) := by
      intro s hs
      refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_neighborBootstrapStep r _, fun hEq ↦ ?_⟩
      have hconst : ∀ m : ℕ, G.neighborBootstrapSet r A (s + m) = G.neighborBootstrapSet r A s := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          change G.neighborBootstrapStep r (G.neighborBootstrapSet r A (s + m)) = _
          rw [ih]; exact hEq.symm
      have hcard_eq : Fintype.card V = s + (Fintype.card V - s) := by omega
      have h1 : bpClosure G r A = G.neighborBootstrapSet r A s := by
        rw [bpClosure_def, hcard_eq, hconst]
      have h2 : G.neighborBootstrapStep r (bpClosure G r A) = bpClosure G r A := by
        rw [h1]; exact hEq.symm
      exact hne h2
    have hcard : ∀ s : ℕ, s ≤ Fintype.card V + 1 →
        s ≤ (G.neighborBootstrapSet r A s).card := by
      intro s
      induction s with
      | zero => intro _; exact Nat.zero_le _
      | succ s ih =>
        intro hs
        have ihs := ih (Nat.le_of_succ_le hs)
        have hlt_s := Finset.card_lt_card (hlt s (by omega))
        omega
    have hfull : (G.neighborBootstrapSet r A (Fintype.card V)).card = Fintype.card V :=
      le_antisymm (Finset.card_le_univ _) (hcard (Fintype.card V) (Nat.le_succ _))
    have huniv : bpClosure G r A = Finset.univ := Finset.eq_univ_of_card _ hfull
    rw [huniv, neighborBootstrapStep_univ] at hne
    exact hne rfl
  have hfix : ∀ m : ℕ, G.neighborBootstrapSet r A (Fintype.card V + m) = bpClosure G r A := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      change G.neighborBootstrapStep r (G.neighborBootstrapSet r A (Fintype.card V + m)) = _
      rw [ih]; exact hstep
  have ht_eq : t = Fintype.card V + (t - Fintype.card V) := by omega
  rw [ht_eq, hfix]

theorem neighborBootstrapSet_subset_bpClosure {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) (A : Finset V) (t : ℕ) :
    G.neighborBootstrapSet r A t ⊆ bpClosure G r A := by
  by_cases ht : t ≤ Fintype.card V
  · exact neighborBootstrapSet_mono_time r A ht
  · rw [neighborBootstrapSet_eq_bpClosure_of_le G r A (by omega)]

@[simp]
theorem neighborBootstrapStep_bpClosure {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) (A : Finset V) :
    G.neighborBootstrapStep r (bpClosure G r A) = bpClosure G r A := by
  have h := neighborBootstrapSet_eq_bpClosure_of_le G r A (Nat.le_succ (Fintype.card V))
  exact h

theorem subset_bpClosure {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) (A : Finset V) : A ⊆ bpClosure G r A :=
  subset_neighborBootstrapSet r A (Fintype.card V)

theorem bpClosure_mono {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) {A B : Finset V} (hAB : A ⊆ B) :
    bpClosure G r A ⊆ bpClosure G r B :=
  neighborBootstrapSet_mono_set r hAB (Fintype.card V)

/-- Every percolating set reaches `Finset.univ` at `bpClosure`, and vice versa. -/
theorem isNeighborPercolating_iff_bpClosure_eq_univ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) (A : Finset V) :
    G.IsNeighborPercolating r A ↔ bpClosure G r A = Finset.univ := by
  refine ⟨fun ⟨t, ht⟩ ↦ Finset.Subset.antisymm (Finset.subset_univ _)
      (ht ▸ neighborBootstrapSet_subset_bpClosure G r A t),
    fun h ↦ ⟨Fintype.card V, h⟩⟩

/-- A vertex set `A` is closed (`[A] = A`, `def:closure` (1)). -/
def IsBpClosed {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : ℕ)
    (A : Finset V) : Prop :=
  bpClosure G r A = A

theorem isBpClosed_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : ℕ}
    {A : Finset V} : IsBpClosed G r A ↔ bpClosure G r A = A := Iff.rfl

/-- Characterization of closed sets: `A` is `r`-closed iff every vertex outside `A` has strictly
fewer than `r` neighbors in `A`. -/
theorem isBpClosed_iff_forall_lt {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} {A : Finset V} :
    IsBpClosed G r A ↔ ∀ v, v ∉ A → #{w ∈ A | G.Adj v w} < r := by
  constructor
  · intro hA v hv
    by_contra hge
    have hstep : v ∈ G.neighborBootstrapStep r A :=
      mem_neighborBootstrapStep.mpr (Or.inr (Nat.le_of_not_lt hge))
    have hsub : G.neighborBootstrapStep r A ⊆ bpClosure G r A := by
      rw [← neighborBootstrapSet_zero (G := G) r A, ← neighborBootstrapSet_succ (G := G) r A 0]
      exact neighborBootstrapSet_subset_bpClosure G r A 1
    rw [hA] at hsub
    exact hv (hsub hstep)
  · intro hlt
    have hstep : G.neighborBootstrapStep r A = A := by
      refine Finset.Subset.antisymm (fun v hv ↦ ?_) (subset_neighborBootstrapStep r A)
      rcases mem_neighborBootstrapStep.mp hv with hvA | hr
      · exact hvA
      · by_contra hvA
        exact absurd hr (Nat.not_le_of_lt (hlt v hvA))
    have hiter : ∀ t : ℕ, G.neighborBootstrapSet r A t = A := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => rw [neighborBootstrapSet_succ, ih, hstep]
    exact hiter (Fintype.card V)

@[simp]
theorem isBpClosed_bpClosure {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (A : Finset V) : IsBpClosed G r (bpClosure G r A) := by
  classical
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  rw [isBpClosed_iff_forall_lt]
  intro v hv
  by_contra hge
  have hmem : v ∈ G.neighborBootstrapStep r (bpClosure G r A) :=
    mem_neighborBootstrapStep.mpr (Or.inr (Nat.le_of_not_lt hge))
  rw [neighborBootstrapStep_bpClosure] at hmem
  exact hv hmem

@[simp]
theorem bpClosure_idem {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (A : Finset V) : bpClosure G r (bpClosure G r A) = bpClosure G r A :=
  isBpClosed_bpClosure G r A

theorem bpClosure_subset_of_isBpClosed {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : ℕ} {A C : Finset V} (hAC : A ⊆ C) (hC : IsBpClosed G r C) :
    bpClosure G r A ⊆ C :=
  (bpClosure_mono G r hAC).trans_eq hC

/-- `U` is internally spanned by `A` (`def:closure` (2)): `U = [A ∩ U]` (which implies `U` is
closed). -/
def IsInternallySpanned {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : ℕ)
    (A U : Finset V) : Prop :=
  U = bpClosure G r (A ∩ U)

theorem isInternallySpanned_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {r : ℕ} {A U : Finset V} :
    IsInternallySpanned G r A U ↔ U = bpClosure G r (A ∩ U) := Iff.rfl

theorem IsInternallySpanned.isBpClosed {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : ℕ} {A U : Finset V} (h : IsInternallySpanned G r A U) :
    IsBpClosed G r U := by
  rw [isBpClosed_iff]
  conv_lhs => rw [h]
  rw [bpClosure_idem, ← h]

theorem IsInternallySpanned.mono {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : ℕ} {A B U : Finset V} (hAB : A ⊆ B)
    (h : IsInternallySpanned G r A U) : IsInternallySpanned G r B U := by
  have hU_closed : IsBpClosed G r U := h.isBpClosed
  rw [isInternallySpanned_iff] at h ⊢
  refine Finset.Subset.antisymm ?_ ?_
  · calc
      U = bpClosure G r (A ∩ U) := h
      _ ⊆ bpClosure G r (B ∩ U) := bpClosure_mono G r (Finset.inter_subset_inter_right hAB)
  · exact bpClosure_subset_of_isBpClosed Finset.inter_subset_right hU_closed

/-- Two sets `U, W` are disjointly internally spanned by `A` (`def:closure` (3)): there exist
disjoint `A_U, A_W ⊆ A` internally spanning `U` and `W`, respectively. -/
def AreDisjointlyInternallySpanned {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (A U W : Finset V) : Prop :=
  ∃ A_U A_W : Finset V, A_U ⊆ A ∧ A_W ⊆ A ∧ Disjoint A_U A_W ∧
    IsInternallySpanned G r A_U U ∧ IsInternallySpanned G r A_W W

theorem areDisjointlyInternallySpanned_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : ℕ} {A U W : Finset V} :
    AreDisjointlyInternallySpanned G r A U W ↔
      ∃ A_U A_W : Finset V, A_U ⊆ A ∧ A_W ⊆ A ∧ Disjoint A_U A_W ∧
        IsInternallySpanned G r A_U U ∧ IsInternallySpanned G r A_W W := Iff.rfl

/-- An arbitrary family of subsets indexed by `K` is disjointly internally spanned by `A`. -/
def FamilyDisjointlyInternallySpanned {V ι : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) (A : Finset V) (U : ι → Finset V) : Prop :=
  ∃ fam : ι → Finset V, (∀ i, fam i ⊆ A) ∧ Pairwise (Function.onFun Disjoint fam) ∧
    ∀ i, IsInternallySpanned G r (fam i) (U i)

theorem familyDisjointlyInternallySpanned_iff {V ι : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : ℕ} {A : Finset V} {U : ι → Finset V} :
    FamilyDisjointlyInternallySpanned G r A U ↔
      ∃ fam : ι → Finset V, (∀ i, fam i ⊆ A) ∧ Pairwise (Function.onFun Disjoint fam) ∧
        ∀ i, IsInternallySpanned G r (fam i) (U i) := Iff.rfl

/-- The finite set of initially infected vertices encoded by a Boolean configuration `ω`. -/
def infectedSet {V : Type*} [Fintype V] (ω : V → Bool) : Finset V :=
  Finset.univ.filter fun v ↦ ω v = true

@[simp]
theorem mem_infectedSet {V : Type*} [Fintype V] {ω : V → Bool} {v : V} :
    v ∈ infectedSet ω ↔ ω v = true := by
  simp [infectedSet]

theorem infectedSet_mono {V : Type*} [Fintype V] {ω ω' : V → Bool} (h : ω ≤ ω') :
    infectedSet ω ⊆ infectedSet ω' := fun v hv ↦ by
  rw [mem_infectedSet] at hv ⊢
  exact Bool.eq_true_of_true_le (hv ▸ h v)

@[simp]
theorem infectedSet_indicatorConfig {V : Type*} [Fintype V] (K : Set V) :
    (infectedSet (indicatorConfig K) : Set V) = K := by
  ext v
  simp [mem_infectedSet]

/-- Event that subset `U` is internally spanned by `A_p`. -/
def internallySpannedEvent {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (U : Finset V) : Set (V → Bool) :=
  {ω | IsInternallySpanned G r (infectedSet ω) U}

@[simp]
theorem mem_internallySpannedEvent {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {r : ℕ} {U : Finset V} {ω : V → Bool} :
    ω ∈ internallySpannedEvent G r U ↔ IsInternallySpanned G r (infectedSet ω) U := Iff.rfl

theorem isUpperSet_internallySpannedEvent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) (U : Finset V) :
    IsUpperSet (internallySpannedEvent G r U) :=
  fun _ _ hle hω ↦ hω.mono (infectedSet_mono hle)

/-- Event that `U` and `W` are disjointly internally spanned by `A_p`. -/
def disjointlyInternallySpannedEvent {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (U W : Finset V) : Set (V → Bool) :=
  {ω | AreDisjointlyInternallySpanned G r (infectedSet ω) U W}

@[simp]
theorem mem_disjointlyInternallySpannedEvent {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : ℕ} {U W : Finset V} {ω : V → Bool} :
    ω ∈ disjointlyInternallySpannedEvent G r U W ↔
      AreDisjointlyInternallySpanned G r (infectedSet ω) U W := Iff.rfl

/-- Exact bridge: `disjointlyInternallySpannedEvent` equals `ProbabilityTheory.disjointOccur` of
the two `internallySpannedEvent`s. -/
theorem disjointlyInternallySpannedEvent_eq_disjointOccur {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) (U W : Finset V) :
    disjointlyInternallySpannedEvent G r U W =
      disjointOccur (internallySpannedEvent G r U) (internallySpannedEvent G r W) := by
  classical
  ext ω
  rw [mem_disjointlyInternallySpannedEvent,
    mem_disjointOccur_iff_of_isUpperSet (isUpperSet_internallySpannedEvent G r U)
      (isUpperSet_internallySpannedEvent G r W)]
  constructor
  · rintro ⟨A_U, A_W, hAU, hAW, hdisj, hU, hW⟩
    have hA_U : infectedSet (indicatorConfig (A_U : Set V)) = A_U :=
      Finset.coe_inj.mp (infectedSet_indicatorConfig (A_U : Set V))
    have hA_W : infectedSet (indicatorConfig (A_W : Set V)) = A_W :=
      Finset.coe_inj.mp (infectedSet_indicatorConfig (A_W : Set V))
    refine ⟨(A_U : Set V), (A_W : Set V), fun v hv ↦ ?_, fun v hv ↦ ?_,
      Finset.disjoint_coe.mpr hdisj, ?_, ?_⟩
    · simp only [mem_openCoords, ← mem_infectedSet]; exact hAU hv
    · simp only [mem_openCoords, ← mem_infectedSet]; exact hAW hv
    · rw [mem_internallySpannedEvent, hA_U]; exact hU
    · rw [mem_internallySpannedEvent, hA_W]; exact hW
  · rintro ⟨K, L, hK, hL, hdisj, hU, hW⟩
    have hKeq : infectedSet (indicatorConfig K) = K.toFinset := by
      ext v; rw [← Finset.mem_coe, infectedSet_indicatorConfig, Set.mem_toFinset]
    have hLeq : infectedSet (indicatorConfig L) = L.toFinset := by
      ext v; rw [← Finset.mem_coe, infectedSet_indicatorConfig, Set.mem_toFinset]
    refine ⟨K.toFinset, L.toFinset, fun v hv ↦ ?_, fun v hv ↦ ?_,
      Finset.disjoint_coe.mp ((Set.coe_toFinset K).symm ▸ (Set.coe_toFinset L).symm ▸ hdisj),
      ?_, ?_⟩
    · rw [mem_infectedSet]; exact mem_openCoords.mp (hK (Set.mem_toFinset.mp hv))
    · rw [mem_infectedSet]; exact mem_openCoords.mp (hL (Set.mem_toFinset.mp hv))
    · rw [mem_internallySpannedEvent, hKeq] at hU; exact hU
    · rw [mem_internallySpannedEvent, hLeq] at hW; exact hW

/-- Event that graph `G` percolates under `r`-neighbor bootstrap percolation (`[A_p] = V`). -/
def percolatesEvent {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) : Set (V → Bool) :=
  {ω | G.IsNeighborPercolating r (infectedSet ω)}

@[simp]
theorem mem_percolatesEvent {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {r : ℕ} {ω : V → Bool} :
    ω ∈ percolatesEvent G r ↔ G.IsNeighborPercolating r (infectedSet ω) := Iff.rfl

theorem percolatesEvent_eq_internallySpannedEvent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) :
    percolatesEvent G r = internallySpannedEvent G r Finset.univ := by
  ext ω
  simp only [mem_percolatesEvent, mem_internallySpannedEvent,
    isNeighborPercolating_iff_bpClosure_eq_univ, isInternallySpanned_iff, Finset.inter_univ,
    eq_comm]

/-- Probability $\mathbb{P}_p[G \text{ percolates}]$ for `G = □_{i=1}^n K_k`, `r = 2`. -/
noncomputable def percolatesProb (n k : ℕ) (p : unitInterval) : ℝ :=
  (bernoulliHomMeasure (Fin n → Fin k) p).real (percolatesEvent (uniformHammingGraph n k) 2)

theorem percolatesProb_def (n k : ℕ) (p : unitInterval) :
    percolatesProb n k p =
      (bernoulliHomMeasure (Fin n → Fin k) p).real
        (percolatesEvent (uniformHammingGraph n k) 2) := by
  unfold percolatesProb
  rfl

/-- Critical probability $p_c(G, r) = \inf \{p \in (0, 1) \mid \mathbb{P}[A_p \text{ spans } G]
\ge 1/2\}$ (`subsec:Motivation`). -/
noncomputable def critProb {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) : ℝ :=
  sInf {x : ℝ | 0 < x ∧ x < 1 ∧ ∃ hx : x ∈ unitInterval,
    (1 / 2 : ℝ) ≤ (bernoulliHomMeasure V ⟨x, hx⟩).real (percolatesEvent G r)}

theorem critProb_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : ℕ) :
    critProb G r = sInf {x : ℝ | 0 < x ∧ x < 1 ∧ ∃ hx : x ∈ unitInterval,
      (1 / 2 : ℝ) ≤ (bernoulliHomMeasure V ⟨x, hx⟩).real (percolatesEvent G r)} := by
  unfold critProb
  rfl

/-- Probability $\varphi(m) = \mathbb{P}_p[H_m \in \mathcal{H}]$, defined canonically via the
$m$-dimensional Hamming graph percolation probability (shown equal to `(bernoulliHomMeasure _
p).real (internallySpannedEvent _ 2 H)` for every `m`-dimensional projection `H`). -/
noncomputable def phiProb (k : ℕ) (p : unitInterval) (m : ℕ) : ℝ :=
  percolatesProb m k p

theorem phiProb_def (k : ℕ) (p : unitInterval) (m : ℕ) :
    phiProb k p m = percolatesProb m k p := by
  unfold phiProb
  rfl

@[simp]
theorem phiProb_nonneg (k : ℕ) (p : unitInterval) (m : ℕ) : 0 ≤ phiProb k p m :=
  measureReal_nonneg

theorem phiProb_le_one (k : ℕ) (p : unitInterval) (m : ℕ) : phiProb k p m ≤ 1 := by
  rw [phiProb_def, percolatesProb_def]
  exact measureReal_le_one

end BootstrapAndRandomModel

section LowerAndUpperParameters

/-- Critical dimension $t_* = \lfloor 2 \sqrt{n} \rfloor - 2$. -/
noncomputable def tCrit (n : ℕ) : ℕ := Nat.floor (2 * Real.sqrt n) - 2

theorem tCrit_def (n : ℕ) : tCrit n = Nat.floor (2 * Real.sqrt n) - 2 := by
  unfold tCrit
  rfl

/-- Critical sequence length $\ell^* = \lfloor n / 2 \rfloor$. -/
def lCrit (n : ℕ) : ℕ := n / 2

theorem lCrit_def (n : ℕ) : lCrit n = n / 2 := by
  unfold lCrit
  rfl

/-- Lower threshold density $p_* = n^{-2} k^{-2\sqrt{n} + 1}$. -/
noncomputable def pLower (n k : ℕ) : ℝ :=
  (n : ℝ) ^ (-2 : ℝ) * (k : ℝ) ^ (-2 * Real.sqrt n + 1)

theorem pLower_def (n k : ℕ) :
    pLower n k = (n : ℝ) ^ (-2 : ℝ) * (k : ℝ) ^ (-2 * Real.sqrt n + 1) := by
  unfold pLower
  rfl

/-- Upper threshold density $p^* = 200\, n^{-2} k^{-2\sqrt{n} + 1}$. -/
noncomputable def pUpper (n k : ℕ) : ℝ := 200 * pLower n k

theorem pUpper_def (n k : ℕ) : pUpper n k = 200 * pLower n k := by
  unfold pUpper
  rfl

/-- Auxiliary constant sequence $c_m$ (`lem:probintspanupperbound`). -/
noncomputable def cSeq (n k : ℕ) : ℕ → ℝ
  | 0 => 1
  | m + 1 =>
    if m + 1 ≤ 14 then
      (1 / 2 : ℝ) * (9 * Real.sqrt 2 / 10) ^ (m + 1)
    else
      cSeq n k m * (1 + (k : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) - 11) / 2)) * (1 + 4 / (n : ℝ))

@[simp]
theorem cSeq_zero (n k : ℕ) : cSeq n k 0 = 1 := by
  rw [cSeq]

theorem cSeq_le_fourteen (n k : ℕ) {m : ℕ} (hm1 : 1 ≤ m) (hm14 : m ≤ 14) :
    cSeq n k m = (1 / 2 : ℝ) * (9 * Real.sqrt 2 / 10) ^ m := by
  cases m with
  | zero => omega
  | succ m =>
    rw [cSeq]
    simp [hm14]

theorem cSeq_ge_fifteen (n k : ℕ) {m : ℕ} (hm15 : 15 ≤ m) :
    cSeq n k m = cSeq n k (m - 1) *
      (1 + (k : ℝ) ^ (-((m : ℝ) - 11) / 2)) * (1 + 4 / (n : ℝ)) := by
  cases m with
  | zero => omega
  | succ m =>
    rw [cSeq]
    have hnot : ¬ (m + 1 ≤ 14) := by omega
    simp [hnot]

/-- Upper bound function $\Phi(m)$ (`eq:expectednumberSS` / `def:upboundcubeintspan`). -/
noncomputable def Phi (n k : ℕ) (p : ℝ) (m : ℕ) : ℝ :=
  cSeq n k m * p ^ ((m : ℝ) / 2 + 1) * (Nat.factorial m : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / 2) *
    ((k : ℝ) - 1) ^ m * (k : ℝ) ^ (((m : ℝ) ^ 2 + 2 * (m : ℝ)) / 4)

theorem Phi_def (n k : ℕ) (p : ℝ) (m : ℕ) :
    Phi n k p m = cSeq n k m * p ^ ((m : ℝ) / 2 + 1) * (Nat.factorial m : ℝ) *
      (2 : ℝ) ^ (-(m : ℝ) / 2) * ((k : ℝ) - 1) ^ m *
      (k : ℝ) ^ (((m : ℝ) ^ 2 + 2 * (m : ℝ)) / 4) := by
  unfold Phi
  rfl

@[simp]
theorem Phi_zero (n k : ℕ) (p : ℝ) : Phi n k p 0 = p := by
  simp [Phi_def]

/-- Candidate quadruple `(H_l, {H_i, H_j}, d)` inside a projection `H` at threshold `t`:
encoded as `(Hl, pair, d)` where `pair` is a 2-element set `{Hi, Hj}` (`pair.card = 2`,
unordered so `i = j` carries the `(1/2)` symmetry factor) with `t ≤ dim Hl`, `dim Hj ≤ dim Hi < t`,
`dist(Hi, Hj) = d ∈ {0, 1, 2}`, and `[Hi ∪ Hj] = Hl`. -/
noncomputable def candQuads (n k : ℕ) (H : Finset (Fin n → Fin k)) (t : ℕ) :
    Finset (Finset (Fin n → Fin k) × Finset (Finset (Fin n → Fin k)) × ℕ) := by
  classical
  let P := H.powerset.filter (IsProjection n k)
  exact (P ×ˢ (P.powersetCard 2) ×ˢ ({0, 1, 2} : Finset ℕ)).filter fun q ↦
    ∃ Hi Hj : Finset (Fin n → Fin k),
      q.2.1 = {Hi, Hj} ∧ Hi ≠ Hj ∧
      t ≤ projDim q.1 ∧ projDim Hj ≤ projDim Hi ∧ projDim Hi < t ∧
      vertexSetDist (uniformHammingGraph n k) Hi Hj = q.2.2 ∧
      bpClosure (uniformHammingGraph n k) 2 (Hi ∪ Hj) = q.1

theorem mem_candQuads {n k : ℕ} {H Hl : Finset (Fin n → Fin k)}
    {pair : Finset (Finset (Fin n → Fin k))} {d t : ℕ} :
    (Hl, pair, d) ∈ candQuads n k H t ↔
      IsProjection n k Hl ∧ Hl ⊆ H ∧
      (∃ Hi Hj : Finset (Fin n → Fin k),
        IsProjection n k Hi ∧ Hi ⊆ H ∧ IsProjection n k Hj ∧ Hj ⊆ H ∧
        pair = {Hi, Hj} ∧ Hi ≠ Hj ∧
        t ≤ projDim Hl ∧ projDim Hj ≤ projDim Hi ∧ projDim Hi < t ∧
        vertexSetDist (uniformHammingGraph n k) Hi Hj = d ∧
        bpClosure (uniformHammingGraph n k) 2 (Hi ∪ Hj) = Hl) ∧
      d ∈ ({0, 1, 2} : Finset ℕ) := by
  classical
  simp only [candQuads, mem_filter, mem_product, mem_powerset, mem_powersetCard,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨⟨hHlsub, hHl⟩, ⟨hpSub, _⟩, hd⟩, Hi, Hj, rfl, hne, h1, h2, h3, h4, h5⟩
    have hHiMem := hpSub (Finset.mem_insert_self Hi {Hj})
    have hHjMem := hpSub (Finset.mem_insert_of_mem (Finset.mem_singleton_self Hj))
    simp only [mem_filter, mem_powerset] at hHiMem hHjMem
    exact ⟨hHl, hHlsub, ⟨Hi, Hj, hHiMem.2, hHiMem.1, hHjMem.2, hHjMem.1,
      rfl, hne, h1, h2, h3, h4, h5⟩, hd⟩
  · rintro ⟨hHl, hHlsub, ⟨Hi, Hj, hHi, hHisub, hHj, hHjsub, rfl, hne, h1, h2, h3, h4, h5⟩, hd⟩
    refine ⟨⟨⟨hHlsub, hHl⟩, ⟨fun X hX ↦ ?_, Finset.card_pair hne⟩, hd⟩,
      Hi, Hj, rfl, hne, h1, h2, h3, h4, h5⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl
    · exact mem_filter.mpr ⟨mem_powerset.mpr hHisub, hHi⟩
    · exact mem_filter.mpr ⟨mem_powerset.mpr hHjsub, hHj⟩

/-- Number of candidate quadruples `U_{H, t}(ℓ, i, j, d)` with given dimensions `ℓ, i, j` and
distance `d` (`eq:def:candidatequad`). -/
noncomputable def U_count (n k : ℕ) (H : Finset (Fin n → Fin k)) (t l i j d : ℕ) : ℕ := by
  classical
  exact ((candQuads n k H t).filter fun q ↦
    projDim q.1 = l ∧ j ≤ i ∧
    (∃ Hi Hj, q.2.1 = {Hi, Hj} ∧ projDim Hi = i ∧ projDim Hj = j) ∧
    q.2.2 = d).card

theorem U_count_def (n k : ℕ) (H : Finset (Fin n → Fin k)) (t l i j d : ℕ)
    [DecidablePred fun q : Finset (Fin n → Fin k) × Finset (Finset (Fin n → Fin k)) × ℕ ↦
      projDim q.1 = l ∧ j ≤ i ∧
      (∃ Hi Hj, q.2.1 = {Hi, Hj} ∧ projDim Hi = i ∧ projDim Hj = j) ∧
      q.2.2 = d] :
    U_count n k H t l i j d =
      ((candQuads n k H t).filter fun q ↦
        projDim q.1 = l ∧ j ≤ i ∧
        (∃ Hi Hj, q.2.1 = {Hi, Hj} ∧ projDim Hi = i ∧ projDim Hj = j) ∧
        q.2.2 = d).card := by
  unfold U_count
  congr 1
  ext q
  simp only [Finset.mem_filter]

/-- Repaired admissible index set $I_{H, t}$ (`i + d ≤ ℓ`) matching the surrounding text
(`Hamming_graph_percolation.tex:542,992`). -/
def admissibleIndices (m t l i j d : ℕ) : Prop :=
  t ≤ l ∧ l ≤ min (i + j + d) m ∧ j ≤ i ∧ i < t ∧ i + d ≤ l ∧ d ∈ ({0, 1, 2} : Finset ℕ)

theorem admissibleIndices_iff {m t l i j d : ℕ} :
    admissibleIndices m t l i j d ↔
      t ≤ l ∧ l ≤ min (i + j + d) m ∧ j ≤ i ∧ i < t ∧ i + d ≤ l ∧
      d ∈ ({0, 1, 2} : Finset ℕ) := Iff.rfl

/-- Literal admissible index predicate from lines 544 and 836 (`i + d < ℓ`), preserved solely to
record the Case-1 counterexamples in `lem:perc_unionbound_reformulation` and
`lem:U()computation`. -/
def admissibleIndicesLiteral (m t l i j d : ℕ) : Prop :=
  t ≤ l ∧ l ≤ min (i + j + d) m ∧ j ≤ i ∧ i < t ∧ i + d < l ∧ d ∈ ({0, 1, 2} : Finset ℕ)

theorem admissibleIndicesLiteral_iff {m t l i j d : ℕ} :
    admissibleIndicesLiteral m t l i j d ↔
      t ≤ l ∧ l ≤ min (i + j + d) m ∧ j ≤ i ∧ i < t ∧ i + d < l ∧
      d ∈ ({0, 1, 2} : Finset ℕ) := Iff.rfl

/-- Real-valued candidate-quadruple weight $f_{H, t}(\ell, i, j, d) =
U_{H, t}(\ell, i, j, d) \Phi(i) \Phi(j)$ (`eq:def:ffunc`, `def:ffunc2`). -/
noncomputable def fFunc (n k : ℕ) (p : ℝ) (H : Finset (Fin n → Fin k)) (t l i j d : ℕ) : ℝ :=
  (U_count n k H t l i j d : ℝ) * Phi n k p i * Phi n k p j

theorem fFunc_def (n k : ℕ) (p : ℝ) (H : Finset (Fin n → Fin k)) (t l i j d : ℕ) :
    fFunc n k p H t l i j d = (U_count n k H t l i j d : ℝ) * Phi n k p i * Phi n k p j := by
  unfold fFunc
  rfl

/-- Prefix of a sequence `v : Fin (ℓ + 1) → V` up to index `r` (exclusively `< r`). -/
def seqPrefix {V : Type*} [DecidableEq V] {ℓ : ℕ} (v : Fin (ℓ + 1) → V) (r : ℕ) : Finset V :=
  (Finset.univ.filter fun j : Fin (ℓ + 1) ↦ j.1 < r).image v

@[simp]
theorem mem_seqPrefix {V : Type*} [DecidableEq V] {ℓ : ℕ} {v : Fin (ℓ + 1) → V} {r : ℕ}
    {x : V} : x ∈ seqPrefix v r ↔ ∃ j : Fin (ℓ + 1), j.1 < r ∧ v j = x := by
  unfold seqPrefix
  simp

/-- Full vertex image `{v_0, …, v_ℓ}` of a sequence `v : Fin (ℓ + 1) → V`. -/
def seqVertices {V : Type*} [DecidableEq V] {ℓ : ℕ} (v : Fin (ℓ + 1) → V) : Finset V :=
  Finset.univ.image v

@[simp]
theorem mem_seqVertices {V : Type*} [DecidableEq V] {ℓ : ℕ} {v : Fin (ℓ + 1) → V} {x : V} :
    x ∈ seqVertices v ↔ ∃ j : Fin (ℓ + 1), v j = x := by
  unfold seqVertices
  simp

/-- Predicate for a sequentially spanning sequence `(v_0, …, v_ℓ)` (`def:seqspanningsequences`):
each vertex `v_i` (`i ≥ 1`) lies at distance `2` from `[v_0, …, v_{i-1}]`. -/
noncomputable def IsSeqSpanningSeq {n k ℓ : ℕ}
    (v : Fin (ℓ + 1) → (Fin n → Fin k)) : Prop :=
  ∀ i : Fin (ℓ + 1), 0 < i.1 →
    vertexSetDist (uniformHammingGraph n k)
      (bpClosure (uniformHammingGraph n k) 2 (seqPrefix v i.1)) {v i} = 2

theorem isSeqSpanningSeq_iff {n k ℓ : ℕ} {v : Fin (ℓ + 1) → (Fin n → Fin k)} :
    IsSeqSpanningSeq v ↔ ∀ i : Fin (ℓ + 1), 0 < i.1 →
      vertexSetDist (uniformHammingGraph n k)
        (bpClosure (uniformHammingGraph n k) 2 (seqPrefix v i.1)) {v i} = 2 := Iff.rfl

/-- Predicate for a sequentially spanning set `U ⊆ V` (`def:sequentiallyspanning`): `U` admits an
ordering `(v_0, …, v_{|U|-1})` satisfying `IsSeqSpanningSeq`. -/
def IsSeqSpanningSet (n k : ℕ) (U : Finset (Fin n → Fin k)) : Prop :=
  U.Nonempty ∧ ∃ (ℓ : ℕ) (v : Fin (ℓ + 1) → (Fin n → Fin k)),
    U.card = ℓ + 1 ∧ seqVertices v = U ∧ IsSeqSpanningSeq v

theorem isSeqSpanningSet_iff {n k : ℕ} {U : Finset (Fin n → Fin k)} :
    IsSeqSpanningSet n k U ↔ U.Nonempty ∧ ∃ (ℓ : ℕ) (v : Fin (ℓ + 1) → (Fin n → Fin k)),
      U.card = ℓ + 1 ∧ seqVertices v = U ∧ IsSeqSpanningSeq v := Iff.rfl

/-- The finset $S_\ell$ of all sequentially spanning sequences of length $\ell$ in $H(n, k)$
(`sec:UpperBound`). -/
noncomputable def seqSpanSet (n k ℓ : ℕ) : Finset (Fin (ℓ + 1) → (Fin n → Fin k)) := by
  classical
  exact Finset.univ.filter IsSeqSpanningSeq

@[simp]
theorem mem_seqSpanSet {n k ℓ : ℕ} {v : Fin (ℓ + 1) → (Fin n → Fin k)} :
    v ∈ seqSpanSet n k ℓ ↔ IsSeqSpanningSeq v := by
  classical simp [seqSpanSet]

/-- Number of infected sequentially spanning sequences $X_\ell$ in a configuration `ω`. -/
noncomputable def seqSpanNum (n k ℓ : ℕ) (ω : (Fin n → Fin k) → Bool) : ℕ :=
  ((seqSpanSet n k ℓ).filter fun v ↦ seqVertices v ⊆ infectedSet ω).card

theorem seqSpanNum_def (n k ℓ : ℕ) (ω : (Fin n → Fin k) → Bool) :
    seqSpanNum n k ℓ ω =
      ((seqSpanSet n k ℓ).filter fun v ↦ seqVertices v ⊆ infectedSet ω).card := by
  unfold seqSpanNum
  rfl

/-- Unordered pairs `Y_ℓ(i)` (`Sym2`) of sequentially spanning sequences of length `ℓ` whose
vertex images intersect in exactly `i` vertices (`eq:def:seqoverlap`). -/
noncomputable def seqOverlapSet (n k ℓ i : ℕ) :
    Finset (Sym2 (Fin (ℓ + 1) → (Fin n → Fin k))) := by
  classical
  exact (seqSpanSet n k ℓ).sym2.filter
    (Sym2.lift ⟨fun v w ↦ ((seqVertices v ∩ seqVertices w).card = i),
      fun v w ↦ by dsimp only; rw [Finset.inter_comm]⟩)

@[simp]
theorem mem_seqOverlapSet {n k ℓ i : ℕ} {v w : Fin (ℓ + 1) → (Fin n → Fin k)} :
    s(v, w) ∈ seqOverlapSet n k ℓ i ↔
      v ∈ seqSpanSet n k ℓ ∧ w ∈ seqSpanSet n k ℓ ∧
        (seqVertices v ∩ seqVertices w).card = i := by
  classical
  simp [seqOverlapSet, Finset.mem_sym2_iff, and_assoc]

end LowerAndUpperParameters

end Papers.arxiv_2406_13341
