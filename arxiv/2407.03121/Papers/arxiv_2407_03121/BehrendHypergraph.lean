module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dhruv Mubayi and Jacques Verstraëte, "Erdős-Rogers functions for arbitrary pairs of graphs",
arXiv:2407.03121 (v1), https://arxiv.org/abs/2407.03121. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-!
# Behrend-Type Linear Triangle-Free Uniform Hypergraphs

This module formalizes the linear and triangle-free uniform hypergraph predicates and the
Behrend–Erdős–Frankl–Rödl hypergraph construction from Section 2 and Appendix Proposition A of
Dhruv Mubayi and Jacques Verstraëte, *Erdős-Rogers functions for arbitrary pairs of graphs*
(`arXiv:2407.03121v1`):

1. **Linear and triangle-free uniform hypergraphs**: `IsLinear` (distinct hyperedges share at most
   one vertex) and `IsTriangleFree` (any three pairwise distinct hyperedges with pairwise
   single-vertex intersections share a common vertex), together with pair-packing edge bounds
   (`card_edges_mul_choose_two_le_of_isLinear`, `card_edges_lt_sq_of_isLinear`) and equivalence with
   `Hypergraph.IsLinear` (`isLinear_iff_toHypergraph_isLinear`).
2. **Behrend–Erdős–Frankl–Rödl hypergraph construction**:
   `exists_linear_triangleFree_uniformHypergraph`, proving that for all $R, N \ge 3$ with
   $N \ge R \ge \log N$, there exists a linear triangle-free $R$-uniform hypergraph on `Fin N` with
   at least $N^2 / R^{8\sqrt{\log_R N}}$ hyperedges, built from dense integer spheres
   `Behrend.sphere` in $\mathbb{N}^d$ and strict Euclidean sphere convexity.

## Main declarations

- `IsLinear`, `isLinear_def`, `isLinear_iff`, `isLinear_iff_toHypergraph_isLinear`,
  `card_edges_mul_choose_two_le_of_isLinear`, `card_edges_lt_sq_of_isLinear`
- `IsTriangleFree`, `isTriangleFree_def`, `isTriangleFree_iff`
- `exists_linear_triangleFree_uniformHypergraph`

## Source correspondence

- `main.tex` (`arXiv:2407.03121v1`, Section 2 and Appendix):
  - Lines 187–190 (definitions of linear and triangle-free uniform hypergraphs):
    `IsLinear`, `IsTriangleFree`.
  - `\label{thmEFR}` (Theorem 4, lines 183–192) and `\label{efr-theorem}` (Appendix Proposition A,
    lines 459–483): `exists_linear_triangleFree_uniformHypergraph`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2407_03121

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Linear and Triangle-Free Uniform Hypergraphs -/

section Predicates

variable {R : ℕ} {V : Type*} [DecidableEq V]

/-- An `R`-uniform hypergraph `H` on `V` is **linear** if any two distinct hyperedges share at most
one vertex. -/
def IsLinear (H : UniformHypergraph R V) : Prop :=
  ∀ ⦃e⦄, e ∈ H.edges → ∀ ⦃f⦄, f ∈ H.edges → e ≠ f → #(e ∩ f) ≤ 1

/-- Definitional unfolding of `IsLinear`. -/
lemma isLinear_def (H : UniformHypergraph R V) :
    IsLinear H = ∀ ⦃e⦄, e ∈ H.edges → ∀ ⦃f⦄, f ∈ H.edges → e ≠ f → #(e ∩ f) ≤ 1 := by rfl

/-- Characterization of `IsLinear H`. -/
@[simp, grind =]
lemma isLinear_iff {H : UniformHypergraph R V} :
    IsLinear H ↔ ∀ ⦃e⦄, e ∈ H.edges → ∀ ⦃f⦄, f ∈ H.edges → e ≠ f → #(e ∩ f) ≤ 1 := Iff.rfl

/-- An `R`-uniform hypergraph `H` is linear if and only if its set-based bridge `H.toHypergraph` is
linear. -/
theorem isLinear_iff_toHypergraph_isLinear {H : UniformHypergraph R V} :
    IsLinear H ↔ H.toHypergraph.IsLinear := by
  rw [isLinear_iff, Hypergraph.isLinear_def]
  refine ⟨fun h e₁ he₁ e₂ he₂ hne ↦ ?_, fun h e he f hf hne ↦ ?_⟩
  · rw [toHypergraph_edgeSet] at he₁ he₂
    rcases he₁ with ⟨f₁, hf₁, rfl⟩
    rcases he₂ with ⟨f₂, hf₂, rfl⟩
    have hne' : f₁ ≠ f₂ := fun hEq ↦ hne (congrArg (fun s : Finset V ↦ (s : Set V)) hEq)
    rw [← coe_inter]
    exact card_le_one.mp (h hf₁ hf₂ hne')
  · rw [card_le_one]
    intro x hx y hy
    have hsub := h (coe_mem_toHypergraph_edgeSet.mpr he) (coe_mem_toHypergraph_edgeSet.mpr hf)
      (Finset.coe_injective.ne hne)
    exact hsub ⟨(mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
      ⟨(mem_inter.mp hy).1, (mem_inter.mp hy).2⟩

/-- The empty `R`-uniform hypergraph is linear. -/
lemma isLinear_empty : IsLinear (empty R V) := by
  intro _ he
  rw [edges_empty] at he
  exact absurd he (notMem_empty _)

/-- Pair-packing edge bound for a linear `R`-uniform hypergraph on a finite vertex type `V`:
`#H.edges * R.choose 2 ≤ (Fintype.card V).choose 2`. -/
theorem card_edges_mul_choose_two_le_of_isLinear [Fintype V] {H : UniformHypergraph R V}
    (hH : IsLinear H) :
    #H.edges * R.choose 2 ≤ (Fintype.card V).choose 2 := by
  have hdisj : (H.edges : Set (Finset V)).PairwiseDisjoint (fun e ↦ e.powersetCard 2) := by
    intro e he f hf hne
    refine disjoint_left.mpr fun p hpe hpf ↦ ?_
    rcases mem_powersetCard.mp hpe with ⟨hp_e, hp_card⟩
    rcases mem_powersetCard.mp hpf with ⟨hp_f, -⟩
    have hle : #p ≤ #(e ∩ f) := card_le_card (subset_inter hp_e hp_f)
    have hlin := hH he hf hne
    omega
  have hcard_eq : #(H.edges.biUnion fun e ↦ e.powersetCard 2) = #H.edges * R.choose 2 := by
    rw [card_biUnion hdisj]
    have hcongr : ∀ e ∈ H.edges, #(e.powersetCard 2) = R.choose 2 := fun e he ↦ by
      rw [card_powersetCard, H.edge_card e he]
    rw [sum_congr rfl hcongr, sum_const, smul_eq_mul]
  have hsub : H.edges.biUnion (fun e ↦ e.powersetCard 2) ⊆ univ.powersetCard 2 := by
    intro p hp
    rcases mem_biUnion.mp hp with ⟨e, -, hpe⟩
    exact mem_powersetCard.mpr ⟨subset_univ p, (mem_powersetCard.mp hpe).2⟩
  calc #H.edges * R.choose 2
      = #(H.edges.biUnion fun e ↦ e.powersetCard 2) := hcard_eq.symm
    _ ≤ #(univ.powersetCard 2 : Finset (Finset V)) := card_le_card hsub
    _ = (Fintype.card V).choose 2 := by rw [card_powersetCard, card_univ]

/-- On a nonempty finite vertex type `V`, any linear `R`-uniform hypergraph with `2 ≤ R` satisfies
the strict quadratic bound `#H.edges < (Fintype.card V) ^ 2`. -/
theorem card_edges_lt_sq_of_isLinear [Fintype V] [Nonempty V] {H : UniformHypergraph R V}
    (hH : IsLinear H) (hR : 2 ≤ R) :
    #H.edges < (Fintype.card V) ^ 2 := by
  have hchoose_pos : 1 ≤ R.choose 2 := by
    calc 1 = (2 : ℕ).choose 2 := by decide
      _ ≤ R.choose 2 := Nat.choose_le_choose 2 hR
  have hle : #H.edges ≤ (Fintype.card V).choose 2 := by
    calc #H.edges = #H.edges * 1 := (Nat.mul_one _).symm
      _ ≤ #H.edges * R.choose 2 := Nat.mul_le_mul_left _ hchoose_pos
      _ ≤ (Fintype.card V).choose 2 := card_edges_mul_choose_two_le_of_isLinear hH
  have hNpos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hchoose_lt : (Fintype.card V).choose 2 < (Fintype.card V) ^ 2 := by
    rw [Nat.choose_two_right]
    have hdiv := Nat.div_le_self (Fintype.card V * (Fintype.card V - 1)) 2
    have hmul : Fintype.card V * (Fintype.card V - 1) < (Fintype.card V) ^ 2 := by
      rw [sq]
      exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hNpos Nat.one_pos) hNpos
    exact hdiv.trans_lt hmul
  exact hle.trans_lt hchoose_lt

/-- An `R`-uniform hypergraph `H` on `V` is **triangle-free** (contains no loose triangle) if for
any three pairwise distinct hyperedges `e, f, g ∈ H.edges` satisfying
`#(e ∩ f) = #(f ∩ g) = #(g ∩ e) = 1`, all three share a common vertex (`#(e ∩ f ∩ g) = 1`). -/
def IsTriangleFree (H : UniformHypergraph R V) : Prop :=
  ∀ ⦃e⦄, e ∈ H.edges → ∀ ⦃f⦄, f ∈ H.edges → ∀ ⦃g⦄, g ∈ H.edges →
    e ≠ f → f ≠ g → g ≠ e → #(e ∩ f) = 1 → #(f ∩ g) = 1 → #(g ∩ e) = 1 → #(e ∩ f ∩ g) = 1

/-- Definitional unfolding of `IsTriangleFree`. -/
lemma isTriangleFree_def (H : UniformHypergraph R V) :
    IsTriangleFree H =
      (∀ ⦃e⦄, e ∈ H.edges → ∀ ⦃f⦄, f ∈ H.edges → ∀ ⦃g⦄, g ∈ H.edges →
        e ≠ f → f ≠ g → g ≠ e →
        #(e ∩ f) = 1 → #(f ∩ g) = 1 → #(g ∩ e) = 1 → #(e ∩ f ∩ g) = 1) := by rfl

/-- Characterization of `IsTriangleFree H`. -/
@[simp, grind =]
lemma isTriangleFree_iff {H : UniformHypergraph R V} :
    IsTriangleFree H ↔
      ∀ ⦃e⦄, e ∈ H.edges → ∀ ⦃f⦄, f ∈ H.edges → ∀ ⦃g⦄, g ∈ H.edges →
        e ≠ f → f ≠ g → g ≠ e →
        #(e ∩ f) = 1 → #(f ∩ g) = 1 → #(g ∩ e) = 1 → #(e ∩ f ∩ g) = 1 := Iff.rfl

/-- The empty `R`-uniform hypergraph is triangle-free. -/
lemma isTriangleFree_empty : IsTriangleFree (empty R V) := by
  intro _ he
  rw [edges_empty] at he
  exact absurd he (notMem_empty _)

end Predicates

/-! ### 2. Behrend–Erdős–Frankl–Rödl Hypergraph Construction -/

section BehrendConstruction

/-- Pushforward of an `R`-uniform hypergraph along a vertex embedding `φ : U ↪ V`. -/
private def mapEmbedding {R : ℕ} {U V : Type*} (φ : U ↪ V) (H : UniformHypergraph R U) :
    UniformHypergraph R V where
  edges := H.edges.map (Finset.mapEmbedding φ).toEmbedding
  edge_card e he := by
    rcases Finset.mem_map.mp he with ⟨f, hf, rfl⟩
    simpa using H.edge_card f hf

private lemma card_edges_mapEmbedding {R : ℕ} {U V : Type*} (φ : U ↪ V)
    (H : UniformHypergraph R U) : #(mapEmbedding φ H).edges = #H.edges := by
  simp [mapEmbedding]

private lemma isLinear_mapEmbedding {R : ℕ} {U V : Type*} [DecidableEq U] [DecidableEq V]
    (φ : U ↪ V) {H : UniformHypergraph R U} (hH : IsLinear H) :
    IsLinear (mapEmbedding φ H) := by
  intro e he f hf hne
  rcases Finset.mem_map.mp he with ⟨e₀, he₀, rfl⟩
  rcases Finset.mem_map.mp hf with ⟨f₀, hf₀, rfl⟩
  have hne₀ : e₀ ≠ f₀ := fun hEq ↦ hne (congrArg (Finset.mapEmbedding φ) hEq)
  change #(e₀.map φ ∩ f₀.map φ) ≤ 1
  rw [← map_inter, card_map]
  exact hH he₀ hf₀ hne₀

private lemma isTriangleFree_mapEmbedding {R : ℕ} {U V : Type*} [DecidableEq U] [DecidableEq V]
    (φ : U ↪ V) {H : UniformHypergraph R U} (hH : IsTriangleFree H) :
    IsTriangleFree (mapEmbedding φ H) := by
  intro e he f hf g hg hef hfg hge h12 h23 h31
  rcases Finset.mem_map.mp he with ⟨e₀, he₀, rfl⟩
  rcases Finset.mem_map.mp hf with ⟨f₀, hf₀, rfl⟩
  rcases Finset.mem_map.mp hg with ⟨g₀, hg₀, rfl⟩
  have hef₀ : e₀ ≠ f₀ := fun hEq ↦ hef (congrArg (Finset.mapEmbedding φ) hEq)
  have hfg₀ : f₀ ≠ g₀ := fun hEq ↦ hfg (congrArg (Finset.mapEmbedding φ) hEq)
  have hge₀ : g₀ ≠ e₀ := fun hEq ↦ hge (congrArg (Finset.mapEmbedding φ) hEq)
  change #(e₀.map φ ∩ f₀.map φ) = 1 at h12
  change #(f₀.map φ ∩ g₀.map φ) = 1 at h23
  change #(g₀.map φ ∩ e₀.map φ) = 1 at h31
  rw [← map_inter, card_map] at h12 h23 h31
  change #(e₀.map φ ∩ f₀.map φ ∩ g₀.map φ) = 1
  rw [← map_inter, ← map_inter, card_map]
  exact hH he₀ hf₀ hg₀ hef₀ hfg₀ hge₀ h12 h23 h31

/-- Three points `a, b, c` on the integer sphere `Behrend.sphere d r k` cannot satisfy a nontrivial
zero-sum relation `(m - i) • a + (i - j) • b + (j - m) • c = 0` with `i ≠ j` and `m ≠ i` unless
`a = b`. -/
private lemma eq_of_mem_sphere_of_linear_comb {d r k i j m : ℕ} {a b c : Fin d → ℕ}
    (ha : a ∈ Behrend.sphere d r k) (hb : b ∈ Behrend.sphere d r k) (hc : c ∈ Behrend.sphere d r k)
    (hij : i ≠ j) (hmi : m ≠ i)
    (hcomb : ∀ t : Fin d,
      ((m : ℝ) - (i : ℝ)) * (a t : ℝ) + ((i : ℝ) - (j : ℝ)) * (b t : ℝ) +
        ((j : ℝ) - (m : ℝ)) * (c t : ℝ) = 0) :
    a = b := by
  have ha_sq : ∑ t : Fin d, (a t : ℝ) ^ 2 = (k : ℝ) := by exact_mod_cast (mem_filter.mp ha).2
  have hb_sq : ∑ t : Fin d, (b t : ℝ) ^ 2 = (k : ℝ) := by exact_mod_cast (mem_filter.mp hb).2
  have hc_sq : ∑ t : Fin d, (c t : ℝ) ^ 2 = (k : ℝ) := by exact_mod_cast (mem_filter.mp hc).2
  set α : ℝ := (m : ℝ) - (i : ℝ)
  set β : ℝ := (i : ℝ) - (j : ℝ)
  set γ : ℝ := (j : ℝ) - (m : ℝ)
  have hα : α ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmi)
  have hβ : β ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hij)
  have hpt : ∀ t : Fin d,
      α * β * ((a t : ℝ) - (b t : ℝ)) ^ 2 =
        (-γ * α) * (a t : ℝ) ^ 2 + (-γ * β) * (b t : ℝ) ^ 2 + (-γ ^ 2) * (c t : ℝ) ^ 2 := by
    intro t
    have hsum : α + β + γ = 0 := by simp [α, β, γ]
    have ht : α * (a t : ℝ) + β * (b t : ℝ) = -γ * (c t : ℝ) := by linarith [hcomb t]
    have hab : α + β = -γ := by linarith
    calc α * β * ((a t : ℝ) - (b t : ℝ)) ^ 2
        = (α + β) * (α * (a t : ℝ) ^ 2 + β * (b t : ℝ) ^ 2) -
            (α * (a t : ℝ) + β * (b t : ℝ)) ^ 2 := by ring
      _ = (-γ) * (α * (a t : ℝ) ^ 2 + β * (b t : ℝ) ^ 2) - (-γ * (c t : ℝ)) ^ 2 := by rw [hab, ht]
      _ = (-γ * α) * (a t : ℝ) ^ 2 + (-γ * β) * (b t : ℝ) ^ 2 + (-γ ^ 2) * (c t : ℝ) ^ 2 := by
          ring
  have hsum_sq : α * β * ∑ t : Fin d, ((a t : ℝ) - (b t : ℝ)) ^ 2 = 0 := by
    rw [mul_sum, sum_congr rfl fun t _ ↦ hpt t, sum_add_distrib, sum_add_distrib, ← mul_sum,
      ← mul_sum, ← mul_sum, ha_sq, hb_sq, hc_sq]
    have hsum : α + β + γ = 0 := by simp [α, β, γ]
    linear_combination (-γ * (k : ℝ)) * hsum
  have hzero : ∑ t : Fin d, ((a t : ℝ) - (b t : ℝ)) ^ 2 = 0 :=
    (mul_eq_zero.mp hsum_sq).resolve_left (mul_ne_zero hα hβ)
  have hall := (sum_eq_zero_iff_of_nonneg fun t _ ↦ sq_nonneg ((a t : ℝ) - (b t : ℝ))).mp hzero
  ext t
  exact_mod_cast sub_eq_zero.mp (sq_eq_zero_iff.mp (hall t (mem_univ t)))

/-- Core grid construction on `Fin R × (Fin d → Fin L)` from
`Behrend.box d M ×ˢ Behrend.sphere d r k`. -/
private def behrendGridHypergraph {R d L M r k : ℕ} (hR : 3 ≤ R)
    (hbound : ∀ ⦃x₀ a : Fin d → ℕ⦄, x₀ ∈ Behrend.box d M → a ∈ Behrend.sphere d r k →
      ∀ (j : Fin R) (t : Fin d), x₀ t + j.val * a t < L) :
    UniformHypergraph R (Fin R × (Fin d → Fin L)) := by
  let P := ↥(Behrend.box d M ×ˢ Behrend.sphere d r k)
  let vert : P → Fin R → Fin R × (Fin d → Fin L) := fun p j ↦
    (j, fun t ↦ ⟨p.1.1 t + j.val * p.1.2 t,
      hbound (mem_product.mp p.2).1 (mem_product.mp p.2).2 j t⟩)
  have hvert_inj : ∀ p : P, Function.Injective (vert p) := fun _ _ _ h ↦ congrArg Prod.fst h
  let edge : P → Finset (Fin R × (Fin d → Fin L)) := fun p ↦ univ.map ⟨vert p, hvert_inj p⟩
  have hmem_edge : ∀ (p : P) (w : Fin R × (Fin d → Fin L)),
      w ∈ edge p ↔ ∀ t : Fin d, (w.2 t).val = p.1.1 t + w.1.val * p.1.2 t := by
    intro p w
    rw [Finset.mem_map]
    refine ⟨?_, fun h ↦ ⟨w.1, mem_univ w.1, Prod.ext rfl (funext fun t ↦ Fin.ext (h t).symm)⟩⟩
    rintro ⟨j, -, rfl⟩ t
    rfl
  have hedge_inj : Function.Injective edge := by
    intro p q hpq
    let j₀ : Fin R := ⟨0, by omega⟩
    let j₁ : Fin R := ⟨1, by omega⟩
    have h0 : vert p j₀ ∈ edge q := hpq ▸ mem_map_of_mem ⟨vert p, hvert_inj p⟩ (mem_univ j₀)
    have h1 : vert p j₁ ∈ edge q := hpq ▸ mem_map_of_mem ⟨vert p, hvert_inj p⟩ (mem_univ j₁)
    rw [hmem_edge] at h0 h1
    have hx : p.1.1 = q.1.1 := by
      ext t; have ht := h0 t; dsimp [vert, j₀] at ht; omega
    have ha : p.1.2 = q.1.2 := by
      ext t; have ht := h1 t; have hxt := congrFun hx t; dsimp [vert, j₁] at ht; omega
    exact Subtype.ext (Prod.ext hx ha)
  exact
    { edges := univ.map ⟨edge, hedge_inj⟩
      edge_card := fun e he ↦ by
        rcases Finset.mem_map.mp he with ⟨p, -, rfl⟩
        simp [edge] }

private lemma behrendGridHypergraph_spec {R d L M r k : ℕ} (hR : 3 ≤ R)
    (hbound : ∀ ⦃x₀ a : Fin d → ℕ⦄, x₀ ∈ Behrend.box d M → a ∈ Behrend.sphere d r k →
      ∀ (j : Fin R) (t : Fin d), x₀ t + j.val * a t < L) :
    #(behrendGridHypergraph hR hbound).edges = M ^ d * #(Behrend.sphere d r k) ∧
      IsLinear (behrendGridHypergraph hR hbound) ∧
      IsTriangleFree (behrendGridHypergraph hR hbound) := by
  set H := behrendGridHypergraph hR hbound
  let P := ↥(Behrend.box d M ×ˢ Behrend.sphere d r k)
  let vert : P → Fin R → Fin R × (Fin d → Fin L) := fun p j ↦
    (j, fun t ↦ ⟨p.1.1 t + j.val * p.1.2 t,
      hbound (mem_product.mp p.2).1 (mem_product.mp p.2).2 j t⟩)
  have hvert_inj : ∀ p : P, Function.Injective (vert p) := fun _ _ _ h ↦ congrArg Prod.fst h
  let edge : P → Finset (Fin R × (Fin d → Fin L)) := fun p ↦ univ.map ⟨vert p, hvert_inj p⟩
  have hmem_edge : ∀ (p : P) (w : Fin R × (Fin d → Fin L)),
      w ∈ edge p ↔ ∀ t : Fin d, (w.2 t).val = p.1.1 t + w.1.val * p.1.2 t := by
    intro p w; rw [Finset.mem_map]
    refine ⟨fun ⟨_, _, h⟩ t ↦ by subst h; rfl,
      fun h ↦ ⟨w.1, mem_univ w.1, Prod.ext rfl (funext fun t ↦ Fin.ext (h t).symm)⟩⟩
  have hH_edges : ∀ e, e ∈ H.edges ↔ ∃ p : P, edge p = e := fun e ↦ by
    dsimp only [H, behrendGridHypergraph]
    rw [Finset.mem_map]; simp only [mem_univ, true_and]; rfl
  have hfst_inj : ∀ {p : P} {u v : Fin R × (Fin d → Fin L)},
      u ∈ edge p → v ∈ edge p → u.1 = v.1 → u = v := fun hu hv hfst ↦ by
    rw [hmem_edge] at hu hv
    exact Prod.ext hfst (funext fun t ↦ Fin.ext (by rw [hu t, hv t, hfst]))
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [H, behrendGridHypergraph]
    rw [card_map, card_univ, Fintype.card_coe, card_product, Behrend.card_box]
  · intro e he f hf hne
    rcases (hH_edges e).mp he with ⟨p, rfl⟩
    rcases (hH_edges f).mp hf with ⟨q, rfl⟩
    by_contra! hgt
    obtain ⟨w₁, hw₁, w₂, hw₂, hwne⟩ := one_lt_card.mp hgt
    rcases mem_inter.mp hw₁ with ⟨hw₁p, hw₁q⟩
    rcases mem_inter.mp hw₂ with ⟨hw₂p, hw₂q⟩
    have hval_ne : w₁.1.val ≠ w₂.1.val :=
      Fin.val_ne_of_ne fun hEq ↦ hwne (hfst_inj hw₁p hw₂p hEq)
    rw [hmem_edge] at hw₁p hw₁q hw₂p hw₂q
    have ha : p.1.2 = q.1.2 := by
      ext t
      have h1 := (hw₁p t).symm.trans (hw₁q t)
      have h2 := (hw₂p t).symm.trans (hw₂q t)
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt'
      · have hsc := Nat.sub_add_cancel hlt.le
        exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hlt) (by nlinarith only [h1, h2, hsc])
      · have hsc := Nat.sub_add_cancel hgt'.le
        exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hgt') (by nlinarith only [h1, h2, hsc])
    have hx : p.1.1 = q.1.1 := by
      ext t; have h1 := (hw₁p t).symm.trans (hw₁q t); rw [congrFun ha t] at h1; omega
    exact hne (congrArg edge (Subtype.ext (Prod.ext hx ha)))
  · intro e he f hf g hg hef _ _ h12 h23 h31
    rcases (hH_edges e).mp he with ⟨p, rfl⟩
    rcases (hH_edges f).mp hf with ⟨q, rfl⟩
    rcases (hH_edges g).mp hg with ⟨s, rfl⟩
    by_contra hne1
    obtain ⟨u, hu_eq⟩ := card_eq_one.mp h12
    obtain ⟨v, hv_eq⟩ := card_eq_one.mp h23
    obtain ⟨w, hw_eq⟩ := card_eq_one.mp h31
    have hu_mem : u ∈ edge p ∩ edge q := hu_eq ▸ mem_singleton_self u
    have hv_mem : v ∈ edge q ∩ edge s := hv_eq ▸ mem_singleton_self v
    have hw_mem : w ∈ edge s ∩ edge p := hw_eq ▸ mem_singleton_self w
    rcases mem_inter.mp hu_mem with ⟨hup, huq⟩
    rcases mem_inter.mp hv_mem with ⟨hvq, hvs⟩
    rcases mem_inter.mp hw_mem with ⟨hws, hwp⟩
    have huv_ne : u ≠ v := fun hEq ↦ hne1 (by
      subst hEq; rw [Subset.antisymm (hu_eq ▸ inter_subset_left)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hu_mem, hvs⟩)), card_singleton])
    have hwu_ne : w ≠ u := fun hEq ↦ hne1 (by
      subst hEq; rw [Subset.antisymm (hu_eq ▸ inter_subset_left)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hu_mem, hws⟩)), card_singleton])
    have hij : u.1.val ≠ v.1.val := Fin.val_ne_of_ne fun hEq ↦ huv_ne (hfst_inj huq hvq hEq)
    have hmi : w.1.val ≠ u.1.val := Fin.val_ne_of_ne fun hEq ↦ hwu_ne (hfst_inj hwp hup hEq)
    rw [hmem_edge] at hup huq hvq hvs hws hwp
    have hcomb : ∀ t : Fin d,
        ((w.1.val : ℝ) - (u.1.val : ℝ)) * (p.1.2 t : ℝ) +
          ((u.1.val : ℝ) - (v.1.val : ℝ)) * (q.1.2 t : ℝ) +
          ((v.1.val : ℝ) - (w.1.val : ℝ)) * (s.1.2 t : ℝ) = 0 := fun t ↦ by
      have h1 : (p.1.1 t : ℝ) + (u.1.val : ℝ) * (p.1.2 t : ℝ) =
          (q.1.1 t : ℝ) + (u.1.val : ℝ) * (q.1.2 t : ℝ) :=
        by exact_mod_cast (hup t).symm.trans (huq t)
      have h2 : (q.1.1 t : ℝ) + (v.1.val : ℝ) * (q.1.2 t : ℝ) =
          (s.1.1 t : ℝ) + (v.1.val : ℝ) * (s.1.2 t : ℝ) :=
        by exact_mod_cast (hvq t).symm.trans (hvs t)
      have h3 : (s.1.1 t : ℝ) + (w.1.val : ℝ) * (s.1.2 t : ℝ) =
          (p.1.1 t : ℝ) + (w.1.val : ℝ) * (p.1.2 t : ℝ) :=
        by exact_mod_cast (hws t).symm.trans (hwp t)
      linarith
    have hab : p.1.2 = q.1.2 :=
      eq_of_mem_sphere_of_linear_comb (mem_product.mp p.2).2 (mem_product.mp q.2).2
        (mem_product.mp s.2).2 hij hmi hcomb
    have hx : p.1.1 = q.1.1 := by
      ext t; have h1 := (hup t).symm.trans (huq t); rw [congrFun hab t] at h1; omega
    exact hef (congrArg edge (Subtype.ext (Prod.ext hx hab)))

/-- Large-exponent (`16 < log_R N`) case of `exists_linear_triangleFree_uniformHypergraph`. -/
private lemma exists_linear_triangleFree_of_gt_sixteen {R N : ℕ} (hR : 3 ≤ R) (hN : 3 ≤ N)
    (hlog : Real.log (N : ℝ) ≤ (R : ℝ)) (hx16 : 16 < Real.logb (R : ℝ) (N : ℝ)) :
    ∃ H : UniformHypergraph R (Fin N),
      IsLinear H ∧ IsTriangleFree H ∧
        (N : ℝ) ^ 2 / (R : ℝ) ^ (8 * Real.sqrt (Real.logb (R : ℝ) (N : ℝ))) ≤ (#H.edges : ℝ) := by
  obtain ⟨x, hx_eq⟩ : ∃ x : ℝ, x = Real.logb (R : ℝ) (N : ℝ) := ⟨_, rfl⟩
  rw [← hx_eq] at hx16 ⊢
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  have hR_gt1 : (1 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 1 < R)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hx_nonneg : 0 ≤ x := by linarith
  have hRx : (R : ℝ) ^ x = (N : ℝ) := hx_eq ▸ Real.rpow_logb hR_pos hR_gt1.ne' hN_pos
  have hR_rpow_pos : (0 : ℝ) < (R : ℝ) ^ (8 * Real.sqrt x) := Real.rpow_pos_of_pos hR_pos _
  have hlogR_gt1 : 1 < Real.log (R : ℝ) := (Real.lt_log_iff_exp_lt hR_pos).mpr
    ((Real.exp_one_lt_d9.trans_le (by norm_num : (2.7182818286 : ℝ) ≤ 3)).trans_le
      (by exact_mod_cast hR))
  have hx_lt_R : x < (R : ℝ) := by
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hdiv : x < Real.log (N : ℝ) := by
      rw [hx_eq, Real.logb]
      simpa using div_lt_div_of_pos_left hlogN_pos zero_lt_one hlogR_gt1
    exact hdiv.trans_le hlog
  have hR17 : 17 ≤ R := Nat.succ_le_of_lt (by exact_mod_cast (hx16.trans hx_lt_R))
  obtain ⟨d, hd_eq⟩ : ∃ d : ℕ, d = ⌊Real.sqrt x⌋₊ := ⟨_, rfl⟩
  have hsqrt16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_gt4 : 4 < Real.sqrt x := hsqrt16 ▸ Real.sqrt_lt_sqrt (by norm_num) hx16
  have hd4 : 4 ≤ d := hd_eq ▸ Nat.le_floor hsqrt_gt4.le
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd_le_sqrt : (d : ℝ) ≤ Real.sqrt x := hd_eq ▸ Nat.floor_le (Real.sqrt_nonneg x)
  have hsqrt_lt_d1 : Real.sqrt x < (d : ℝ) + 1 := hd_eq ▸ Nat.lt_floor_add_one (Real.sqrt x)
  have hd_le_R : (d : ℝ) ≤ (R : ℝ) := by
    have hsq := Real.mul_self_sqrt hx_nonneg
    have : Real.sqrt x < x := by nlinarith only [hsqrt_gt4, hsq]
    linarith
  obtain ⟨y, hy_eq⟩ : ∃ y : ℝ, y = ((N : ℝ) / (R : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) := ⟨_, rfl⟩
  have hy_pos : 0 < y := hy_eq ▸ by positivity
  have hy_eq_R : y = (R : ℝ) ^ ((x - 1) / (d : ℝ)) := by
    rw [hy_eq, ← hRx, ← Real.rpow_sub_one hR_pos.ne' x, ← Real.rpow_mul hR_pos.le]; ring_nf
  have hy_pow_d : y ^ d = (N : ℝ) / (R : ℝ) := by
    rw [hy_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hd_pos.ne', Real.rpow_one]
  have hy_ge_R3 : (R : ℝ) ^ 3 ≤ y := by
    have hsq := Real.mul_self_sqrt hx_nonneg
    have hd_sq_le : (d : ℝ) ^ 2 ≤ x := by nlinarith only [hd_le_sqrt, hsq, hd_pos]
    have hd4_real : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
    have h3_le : (3 : ℝ) ≤ (x - 1) / (d : ℝ) :=
      (le_div_iff₀ hd_pos).mpr (by nlinarith only [hd_sq_le, hd4_real])
    exact hy_eq_R ▸ (Real.rpow_ofNat (R : ℝ) 3).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le hR_gt1.le h3_le)
  have hy2_le : y ^ 2 ≤ (R : ℝ) ^ (2 * d + 4) := by
    have hsq := Real.mul_self_sqrt hx_nonneg; have hsnn := Real.sqrt_nonneg x
    have hx_lt : x < ((d : ℝ) + 1) ^ 2 := by nlinarith only [hsqrt_lt_d1, hsq, hsnn]
    have hexp_le : 2 * ((x - 1) / (d : ℝ)) ≤ ((2 * d + 4 : ℕ) : ℝ) := by
      push_cast; rw [mul_div_assoc', div_le_iff₀ hd_pos]; linarith
    calc y ^ 2 = ((R : ℝ) ^ ((x - 1) / (d : ℝ))) ^ (2 : ℕ) := by rw [hy_eq_R]
      _ = (R : ℝ) ^ (2 * ((x - 1) / (d : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]; ring_nf
      _ ≤ (R : ℝ) ^ ((2 * d + 4 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hR_gt1.le hexp_le
      _ = (R : ℝ) ^ (2 * d + 4) := Real.rpow_natCast (R : ℝ) (2 * d + 4)
  obtain ⟨L, hL_eq⟩ : ∃ L : ℕ, L = ⌊y⌋₊ := ⟨_, rfl⟩
  have hR3_le_L : R ^ 3 ≤ L := hL_eq ▸ Nat.le_floor (by exact_mod_cast hy_ge_R3)
  have hL_le_y : (L : ℝ) ≤ y := hL_eq ▸ Nat.floor_le hy_pos.le
  have hy_lt_L1 : y < (L : ℝ) + 1 := hL_eq ▸ Nat.lt_floor_add_one y
  have hRLd_le_N : R * L ^ d ≤ N := by
    have hreal : ((R * L ^ d : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast; calc (R : ℝ) * (L : ℝ) ^ d ≤ (R : ℝ) * y ^ d := by gcongr
        _ = (N : ℝ) := by rw [hy_pow_d, mul_div_cancel₀ _ hR_pos.ne']
    exact_mod_cast hreal
  obtain ⟨M, hM_eq⟩ : ∃ M : ℕ, M = (L + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨r, hr_eq⟩ : ∃ r : ℕ, r = L / (2 * R) := ⟨_, rfl⟩
  have hR3_ge : 4913 ≤ R ^ 3 := (show 4913 = 17 ^ 3 by norm_num) ▸ Nat.pow_le_pow_left hR17 3
  have h289R_le_R3 : 289 * R ≤ R ^ 3 := by
    calc 289 * R = 17 ^ 2 * R := by norm_num
      _ ≤ R ^ 2 * R := Nat.mul_le_mul_right R (Nat.pow_le_pow_left hR17 2)
      _ = R ^ 3 := by ring
  have hr_ge2 : 2 ≤ r := by
    rw [hr_eq, Nat.le_div_iff_mul_le (by omega)]; have := h289R_le_R3.trans hR3_le_L; omega
  have hy_le_3M : y ≤ 3 * (M : ℝ) := by
    have hL_le_2M : (L : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (by omega : L ≤ 2 * M)
    have : (4913 : ℝ) ≤ y := (by exact_mod_cast hR3_ge : (4913 : ℝ) ≤ (R : ℝ) ^ 3).trans hy_ge_R3
    linarith
  have hy_le_3Rr : y ≤ 3 * (R : ℝ) * (r : ℝ) := by
    have hL_lt : (L : ℝ) < 2 * (R : ℝ) * ((r : ℝ) + 1) := by
      exact_mod_cast (hr_eq ▸ Nat.lt_mul_div_succ L (by omega) : L < 2 * R * (r + 1))
    have : 289 * (R : ℝ) ≤ y :=
      (by exact_mod_cast h289R_le_R3 : 289 * (R : ℝ) ≤ (R : ℝ) ^ 3).trans hy_ge_R3
    have : (17 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR17
    linarith
  obtain ⟨k, hk_sphere⟩ := Behrend.exists_large_sphere d r
  have h2M_ub : 2 * M ≤ L + 1 := hM_eq ▸ Nat.mul_div_le (L + 1) 2
  have h2Rr_ub : 2 * (R * r) ≤ L := by rw [← Nat.mul_assoc]; exact hr_eq ▸ Nat.mul_div_le L (2 * R)
  have hgrid_bound : ∀ ⦃x₀ a : Fin d → ℕ⦄, x₀ ∈ Behrend.box d M → a ∈ Behrend.sphere d r k →
      ∀ (j : Fin R) (t : Fin d), x₀ t + j.val * a t < L := fun x₀ a hx₀ ha j t ↦ by
    have hx_lt := Behrend.mem_box.mp hx₀ t
    have ha_lt := Behrend.mem_box.mp (Behrend.sphere_subset_box ha) t
    have hja_lt : j.val * a t < R * r :=
      (Nat.mul_le_mul (Nat.le_sub_one_of_lt j.isLt) (Nat.le_sub_one_of_lt ha_lt)).trans_lt
        ((Nat.mul_le_mul_left (R - 1) (Nat.sub_le r 1)).trans_lt
          (Nat.mul_lt_mul_of_pos_right (by omega) (by omega)))
    omega
  have hcard_U : Fintype.card (Fin R × (Fin d → Fin L)) ≤ N := by
    simpa [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin] using hRLd_le_N
  let φ : Fin R × (Fin d → Fin L) ↪ Fin N :=
    (Fintype.equivFin (Fin R × (Fin d → Fin L))).toEmbedding.trans (Fin.castLEEmb hcard_U)
  let H₀ := behrendGridHypergraph hR hgrid_bound
  obtain ⟨hH₀_card, hH₀_lin, hH₀_tri⟩ := behrendGridHypergraph_spec hR hgrid_bound
  let H : UniformHypergraph R (Fin N) := mapEmbedding φ H₀
  refine ⟨H, isLinear_mapEmbedding φ hH₀_lin, isTriangleFree_mapEmbedding φ hH₀_tri, ?_⟩
  rw [div_le_iff₀ hR_rpow_pos]
  have hH_card : (#H.edges : ℝ) = (M : ℝ) ^ d * (#(Behrend.sphere d r k) : ℝ) := by
    exact_mod_cast (card_edges_mapEmbedding φ H₀).trans hH₀_card
  have hr_sphere : (r : ℝ) ^ (d - 2) ≤ (d : ℝ) * (#(Behrend.sphere d r k) : ℝ) := by
    have hk' := (div_le_iff₀ (by positivity : (0 : ℝ) < ((d * r ^ 2 : ℕ) : ℝ))).mp hk_sphere
    push_cast at hk'
    rw [show (r : ℝ) ^ d = (r : ℝ) ^ (d - 2) * (r : ℝ) ^ 2 by
      rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ d)]] at hk'
    exact le_of_mul_le_mul_right (by linarith) (by positivity : (0 : ℝ) < (r : ℝ) ^ 2)
  have hyd_le : y ^ d ≤ (3 : ℝ) ^ d * (M : ℝ) ^ d :=
    (pow_le_pow_left₀ hy_pos.le hy_le_3M d).trans_eq (mul_pow 3 (M : ℝ) d)
  have hyd2_le : y ^ (d - 2) ≤
      (3 : ℝ) ^ (d - 2) * (R : ℝ) ^ (d - 2) * (d : ℝ) * (#(Behrend.sphere d r k) : ℝ) := by
    calc y ^ (d - 2)
        ≤ (3 * (R : ℝ) * (r : ℝ)) ^ (d - 2) := pow_le_pow_left₀ hy_pos.le hy_le_3Rr (d - 2)
      _ = (3 : ℝ) ^ (d - 2) * (R : ℝ) ^ (d - 2) * (r : ℝ) ^ (d - 2) := by rw [mul_pow, mul_pow]
      _ ≤ (3 : ℝ) ^ (d - 2) * (R : ℝ) ^ (d - 2) * ((d : ℝ) * (#(Behrend.sphere d r k) : ℝ)) := by
          gcongr
      _ = (3 : ℝ) ^ (d - 2) * (R : ℝ) ^ (d - 2) * (d : ℝ) * (#(Behrend.sphere d r k) : ℝ) := by
          ring
  have hN2_eq : (N : ℝ) ^ 2 = (R : ℝ) ^ 2 * y ^ d * (y ^ (d - 2) * y ^ 2) := by
    have hyd_sum : y ^ (d - 2) * y ^ 2 = y ^ d := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ d)]
    have hRy : (R : ℝ) * y ^ d = (N : ℝ) := by rw [hy_pow_d, mul_div_cancel₀ _ hR_pos.ne']
    rw [hyd_sum]; linear_combination ((N : ℝ) + (R : ℝ) * y ^ d) * hRy.symm
  have h3_bound : (3 : ℝ) ^ d * (3 : ℝ) ^ (d - 2) ≤ (R : ℝ) ^ d := by
    have hR9_real : (9 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 9 ≤ R)
    calc (3 : ℝ) ^ d * (3 : ℝ) ^ (d - 2)
        ≤ (3 : ℝ) ^ d * (3 : ℝ) ^ d := mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by norm_num) (Nat.sub_le d 2)) (by positivity)
      _ = (9 : ℝ) ^ d := by rw [← mul_pow]; norm_num
      _ ≤ (R : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) hR9_real d
  have hR_pow_eq : (R : ℝ) ^ (d - 2) * (R : ℝ) ^ 2 = (R : ℝ) ^ d := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ d)]
  have hN2_le_4d5 : (N : ℝ) ^ 2 ≤ (#H.edges : ℝ) * (R : ℝ) ^ (4 * d + 5) := by
    calc (N : ℝ) ^ 2 = (R : ℝ) ^ 2 * y ^ d * (y ^ (d - 2) * y ^ 2) := hN2_eq
      _ ≤ (R : ℝ) ^ 2 * ((3 : ℝ) ^ d * (M : ℝ) ^ d) *
            (((3 : ℝ) ^ (d - 2) * (R : ℝ) ^ (d - 2) * (d : ℝ) *
              (#(Behrend.sphere d r k) : ℝ)) * y ^ 2) := by gcongr
      _ = ((M : ℝ) ^ d * (#(Behrend.sphere d r k) : ℝ)) *
            (((3 : ℝ) ^ d * (3 : ℝ) ^ (d - 2)) * ((R : ℝ) ^ (d - 2) * (R : ℝ) ^ 2) *
              (d : ℝ) * y ^ 2) := by ring
      _ ≤ (#H.edges : ℝ) * ((R : ℝ) ^ d * (R : ℝ) ^ d * (R : ℝ) * (R : ℝ) ^ (2 * d + 4)) := by
          rw [← hH_card, hR_pow_eq]; gcongr
      _ = (#H.edges : ℝ) * (R : ℝ) ^ (4 * d + 5) := by
          congr 1; have hexp : d + d + 1 + (2 * d + 4) = 4 * d + 5 := by omega
          simp only [← hexp, pow_add, pow_one, mul_assoc]
  have h4d5_le_rpow : (R : ℝ) ^ (4 * d + 5) ≤ (R : ℝ) ^ (8 * Real.sqrt x) :=
    (pow_le_pow_right₀ hR_gt1.le (by omega : 4 * d + 5 ≤ 8 * d)).trans
      ((Real.rpow_natCast (R : ℝ) (8 * d)).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le hR_gt1.le (by push_cast; linarith)))
  exact hN2_le_4d5.trans (mul_le_mul_of_nonneg_left h4d5_le_rpow (Nat.cast_nonneg _))

/-- Behrend–Erdős–Frankl–Rödl hypergraph construction: for all natural numbers `R, N ≥ 3` with
`R ≤ N` and `Real.log N ≤ R`, there exists a linear triangle-free `R`-uniform hypergraph `H` on
`Fin N` with at least `N ^ 2 / R ^ (8 * √(log_R N))` hyperedges. -/
theorem exists_linear_triangleFree_uniformHypergraph {R N : ℕ} (hR : 3 ≤ R) (hN : 3 ≤ N)
    (hRN : R ≤ N) (hlog : Real.log (N : ℝ) ≤ (R : ℝ)) :
    ∃ H : UniformHypergraph R (Fin N),
      IsLinear H ∧ IsTriangleFree H ∧
        (N : ℝ) ^ 2 / (R : ℝ) ^ (8 * Real.sqrt (Real.logb (R : ℝ) (N : ℝ))) ≤ (#H.edges : ℝ) := by
  by_cases hx16 : Real.logb (R : ℝ) (N : ℝ) ≤ 16
  · obtain ⟨x, hx_eq⟩ : ∃ x : ℝ, x = Real.logb (R : ℝ) (N : ℝ) := ⟨_, rfl⟩
    rw [← hx_eq] at hx16 ⊢
    have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
    have hR_gt1 : (1 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 1 < R)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos hR_gt1
    have hx_nonneg : 0 ≤ x := by
      rw [hx_eq, Real.logb]
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) hlogR_pos.le
    have hRx : (R : ℝ) ^ x = (N : ℝ) := hx_eq ▸ Real.rpow_logb hR_pos hR_gt1.ne' hN_pos
    obtain ⟨e₀, -, he₀_card⟩ :=
      exists_subset_card_eq (s := (univ : Finset (Fin N))) (by simpa using hRN)
    let H : UniformHypergraph R (Fin N) :=
      ⟨{e₀}, fun e he ↦ by rw [mem_singleton.mp he]; exact he₀_card⟩
    refine ⟨H, ?_, ?_, ?_⟩
    · intro e he f hf hne
      exact absurd ((mem_singleton.mp he).trans (mem_singleton.mp hf).symm) hne
    · intro e he f hf _ _ hef _ _ _ _ _
      exact absurd ((mem_singleton.mp he).trans (mem_singleton.mp hf).symm) hef
    · simp only [H, card_singleton, Nat.cast_one]
      rw [div_le_one (Real.rpow_pos_of_pos hR_pos _)]
      have hsqrt16 : Real.sqrt 16 = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hsqrt_le : Real.sqrt x ≤ 4 := hsqrt16 ▸ Real.sqrt_le_sqrt hx16
      have hsq := Real.mul_self_sqrt hx_nonneg
      have hsnn := Real.sqrt_nonneg x
      have hexp_le : 2 * x ≤ 8 * Real.sqrt x := by nlinarith only [hsqrt_le, hsq, hsnn]
      calc (N : ℝ) ^ 2 = ((R : ℝ) ^ x) ^ (2 : ℕ) := by rw [hRx]
        _ = (R : ℝ) ^ (2 * x) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]; ring_nf
        _ ≤ (R : ℝ) ^ (8 * Real.sqrt x) := Real.rpow_le_rpow_of_exponent_le hR_gt1.le hexp_le
  · push Not at hx16
    exact exists_linear_triangleFree_of_gt_sixteen hR hN hlog hx16

end BehrendConstruction

end Papers.arxiv_2407_03121
