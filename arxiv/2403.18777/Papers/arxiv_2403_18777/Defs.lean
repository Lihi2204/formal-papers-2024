module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Blais, Cameron Seth, "New Graph and
   Hypergraph Container Lemmas with Applications in Property Testing", arXiv:2403.18777,
   https://arxiv.org/abs/2403.18777. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.PropertyTesting.DenseGraph.Basic
public import CslibFrontier.Computability.PropertyTesting.DenseGraph.Canonical
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Powerset
public import PaperLib.Combinatorics.Hypergraph.Defs
public import TauCeti.Combinatorics.Hypergraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.SymmDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Graph/Hypergraph Containers and Property Testing

This module defines the combinatorial objects, distance notions, and property-testing complexity
measures from Section 2 (Preliminaries) of Eric Blais and Cameron Seth, *New Graph and Hypergraph
Container Lemmas with Applications in Property Testing* (`arXiv:2403.18777`).

## Main definitions

* `Papers.arxiv_2403_18777.inducedEdges`, `Papers.arxiv_2403_18777.hDegIn`,
  `Papers.arxiv_2403_18777.IsHyperIndepSet`, `Papers.arxiv_2403_18777.IsHyperColorable`,
  `Papers.arxiv_2403_18777.hyperEditDist`, `Papers.arxiv_2403_18777.IsHyperFar`: induced
  subhypergraphs, degrees, independent sets, proper `k`-colorability, and `ε`-farness on
  `TauCeti.UniformHypergraph`.
* `Papers.arxiv_2403_18777.UniformCSP`: `q`-uniform constraint satisfaction problems over a
  `k`-element alphabet, with restriction, pullback, satisfiability, and `ε`-farness.
* `Papers.arxiv_2403_18777.SemiHomogeneousPartitionProp`: semi-homogeneous `k`-partition
  graph properties (`k`-SHPP) with `{0, 1}` density bounds.
* `Papers.arxiv_2403_18777.HasRhoIndepSet`: the `ρ`-independent set graph property.
* `Papers.arxiv_2403_18777.IsCanonicalCSPTester`, `Papers.arxiv_2403_18777.cspSampleComplexity`,
  `Papers.arxiv_2403_18777.IsCanonicalHyperTester`,
  `Papers.arxiv_2403_18777.hyperSampleComplexity`,
  `Papers.arxiv_2403_18777.IsTwoSidedGraphTester`,
  `Papers.arxiv_2403_18777.graphSampleComplexity`,
  `Papers.arxiv_2403_18777.graphQueryComplexity`: canonical sample complexity and general dense
  graph query complexity measures.

## Main results

* `Papers.arxiv_2403_18777.UniformCSP.isFar_iff_forall_falsified`: a `q`-uniform CSP is
  `ε`-far from satisfiable iff every assignment falsifies at least `ε * C(n, q)` constraints.
* `Papers.arxiv_2403_18777.SemiHomogeneousPartitionProp.satisfies_iff_exists_coloring`:
  equivalence between the `{0, 1}` edge-density partition definition of `k`-SHPP and pairwise
  adjacency constraints.
* `Papers.arxiv_2403_18777.card_inducedEdges_ge_of_isFar_hasRhoIndepSet`: every `ε`-far graph
  from `ρ`-IndepSet has at least `ε * n^2` edges inside every vertex subset of size `≥ ρ n`.

## References

* Eric Blais and Cameron Seth, *New Graph and Hypergraph Container Lemmas with Applications in
  Property Testing*, `arXiv:2403.18777`, 2024.
-/

public section

namespace Papers.arxiv_2403_18777

open Finset SimpleGraph TauCeti Cslib Cslib.DenseGraphTesting

/-! ### 1. Uniform Hypergraphs: Induced Subhypergraphs, Degrees, Independent Sets & Colorings -/

section UniformHypergraphDefs

variable {q : ℕ} {V : Type*}

/-- The edge set of the subhypergraph of `H` induced on `U ⊆ V`: all `q`-edges of `H` contained
in `U`. -/
noncomputable def inducedEdges (H : UniformHypergraph q V) (U : Finset V) : Finset (Finset V) := by
  classical
  exact H.edges.filter fun e => e ⊆ U

/-- The subhypergraph of `H` induced on `U ⊆ V` (retaining ambient vertex type `V`, with only edges
contained in `U`). -/
noncomputable def inducedSub (H : UniformHypergraph q V) (U : Finset V) :
    UniformHypergraph q V where
  edges := inducedEdges H U
  edge_card e he := by
    classical
    unfold inducedEdges at he
    exact H.edge_card e (Finset.mem_filter.mp he).1

/-- Pullback of a `q`-uniform hypergraph `H` along an embedding `f : U ↪ V`. -/
noncomputable def comapHyper {U : Type*} [Fintype U] (H : UniformHypergraph q V) (f : U ↪ V) :
    UniformHypergraph q U := by
  classical
  exact
    { edges := (Finset.univ.powersetCard q).filter fun e => e.map f ∈ H.edges
      edge_card := fun _ he => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2 }

/-- Degree of vertex `v` in the induced subhypergraph `H[U]`. -/
noncomputable def hDegIn (H : UniformHypergraph q V) (U : Finset V) (v : V) : ℕ := by
  classical
  exact #(H.edges.filter fun e => e ⊆ U ∧ v ∈ e)

/-- A vertex set `I` is an independent set in `H` if it contains no hyperedge of `H`. -/
def IsHyperIndepSet (H : UniformHypergraph q V) (I : Finset V) : Prop :=
  ∀ e ∈ H.edges, ¬ e ⊆ I

/-- Proper `k`-colorability of a `q`-uniform hypergraph `H` via `Hypergraph.IsProperColoring`. -/
def IsHyperColorable (H : UniformHypergraph q V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, H.toHypergraph.IsProperColoring c

/-- Edit distance between two `q`-uniform hypergraphs on `V`: the number of hyperedges in their
symmetric difference. -/
noncomputable def hyperEditDist (H H' : UniformHypergraph q V) : ℕ := by
  classical
  exact #(symmDiff H.edges H'.edges)

/-- A `q`-uniform hypergraph `H` on `V` is `ε`-far from a property `P` if at least
`ε * C(|V|, q)` edges must be added or removed to obtain a hypergraph with property `P`. -/
def IsHyperFar [Fintype V] (H : UniformHypergraph q V) (P : UniformHypergraph q V → Prop)
    (ε : ℝ) : Prop :=
  ∀ H', P H' → ε * ((Fintype.card V).choose q : ℝ) ≤ (hyperEditDist H H' : ℝ)

theorem mem_inducedEdges {H : UniformHypergraph q V} {U e : Finset V} :
    e ∈ inducedEdges H U ↔ e ∈ H.edges ∧ e ⊆ U := by
  classical
  simp [inducedEdges]

theorem edges_inducedSub (H : UniformHypergraph q V) (U : Finset V) :
    (inducedSub H U).edges = inducedEdges H U := by
  unfold inducedSub; rfl

theorem isHyperIndepSet_iff {H : UniformHypergraph q V} {I : Finset V} :
    IsHyperIndepSet H I ↔ ∀ e ∈ H.edges, ¬ e ⊆ I := Iff.rfl

theorem isHyperFar_iff [Fintype V] {H : UniformHypergraph q V}
    {P : UniformHypergraph q V → Prop} {ε : ℝ} :
    IsHyperFar H P ε ↔
      ∀ H', P H' → ε * ((Fintype.card V).choose q : ℝ) ≤ (hyperEditDist H H' : ℝ) :=
  Iff.rfl

theorem hyperEditDist_eq_card [DecidableEq V] (H H' : UniformHypergraph q V) :
    hyperEditDist H H' = #(symmDiff H.edges H'.edges) := by
  unfold hyperEditDist
  congr 1
  ext e
  simp [Finset.mem_symmDiff]

theorem inducedEdges_subset {H : UniformHypergraph q V} {U : Finset V} :
    inducedEdges H U ⊆ H.edges := by
  classical
  exact Finset.filter_subset _ _

theorem inducedEdges_mono {H : UniformHypergraph q V} {U₁ U₂ : Finset V} (h : U₁ ⊆ U₂) :
    inducedEdges H U₁ ⊆ inducedEdges H U₂ := by
  intro e he
  rw [mem_inducedEdges] at he ⊢
  exact ⟨he.1, he.2.trans h⟩

theorem mem_comapHyper_edges {U : Type*} [Fintype U] {H : UniformHypergraph q V} {f : U ↪ V}
    {e : Finset U} : e ∈ (comapHyper H f).edges ↔ e.map f ∈ H.edges := by
  classical
  simp only [comapHyper, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hc := H.edge_card (e.map f) h
  simpa using hc

theorem hDegIn_eq_card (H : UniformHypergraph q V) (U : Finset V) (v : V) [DecidableEq V] :
    hDegIn H U v = #(H.edges.filter fun e => e ⊆ U ∧ v ∈ e) := by
  unfold hDegIn
  congr 1
  ext e
  simp

theorem hDegIn_mono {H : UniformHypergraph q V} {U₁ U₂ : Finset V} (h : U₁ ⊆ U₂) (v : V) :
    hDegIn H U₁ v ≤ hDegIn H U₂ v := by
  classical
  rw [hDegIn_eq_card, hDegIn_eq_card]
  exact Finset.card_le_card fun e he => by
    simp only [Finset.mem_filter] at he ⊢
    exact ⟨he.1, he.2.1.trans h, he.2.2⟩

theorem hDegIn_eq_zero_of_notMem {H : UniformHypergraph q V} {U : Finset V} {v : V}
    (hv : v ∉ U) : hDegIn H U v = 0 := by
  classical
  rw [hDegIn_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _ h
  exact hv (h.1 h.2)

theorem hDegIn_le_choose (H : UniformHypergraph q V) (U : Finset V) (v : V) :
    hDegIn H U v ≤ (U.card - 1).choose (q - 1) := by
  classical
  by_cases hv : v ∈ U
  · rw [hDegIn_eq_card]
    let S := H.edges.filter fun e => e ⊆ U ∧ v ∈ e
    have hinj : Set.InjOn (fun e : Finset V => e.erase v) (S : Set (Finset V)) := by
      intro e₁ he₁ e₂ he₂ heq
      dsimp only at heq
      have h1 : v ∈ e₁ := (Finset.mem_filter.mp he₁).2.2
      have h2 : v ∈ e₂ := (Finset.mem_filter.mp he₂).2.2
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
    have himg : S.image (fun e => e.erase v) ⊆ (U.erase v).powersetCard (q - 1) := by
      intro f hf
      rcases Finset.mem_image.mp hf with ⟨e, he, rfl⟩
      rcases Finset.mem_filter.mp he with ⟨heH, heU, hve⟩
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset_erase v heU, ?_⟩
      rw [Finset.card_erase_of_mem hve, H.edge_card e heH]
    calc #S = #(S.image fun e => e.erase v) := (Finset.card_image_of_injOn hinj).symm
      _ ≤ #((U.erase v).powersetCard (q - 1)) := Finset.card_le_card himg
      _ = (U.erase v).card.choose (q - 1) := Finset.card_powersetCard _ _
      _ = (U.card - 1).choose (q - 1) := by rw [Finset.card_erase_of_mem hv]
  · rw [hDegIn_eq_zero_of_notMem hv]
    exact Nat.zero_le _

/-- Handshaking identity for the induced subhypergraph `H[U]`. -/
theorem sum_hDegIn_eq_mul_card_inducedEdges (H : UniformHypergraph q V) (U : Finset V) :
    ∑ v ∈ U, hDegIn H U v = q * #(inducedEdges H U) := by
  classical
  have h1 : ∀ v ∈ U, hDegIn H U v = ∑ e ∈ inducedEdges H U, if v ∈ e then 1 else 0 := by
    intro v _
    rw [hDegIn_eq_card, ← Finset.card_filter]
    congr 1
    ext e
    simp [inducedEdges, and_assoc]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ e ∈ inducedEdges H U, (∑ v ∈ U, if v ∈ e then 1 else 0) = q := by
    intro e he
    rw [mem_inducedEdges] at he
    rw [← Finset.card_filter]
    have hfilt : U.filter (· ∈ e) = e := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨he.2 h, h⟩⟩
    rw [hfilt, H.edge_card e he.1]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

theorem isHyperColorable_iff {H : UniformHypergraph q V} {k : ℕ} :
    IsHyperColorable H k ↔
      ∃ c : V → Fin k, ∀ e ∈ H.edges, ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun e he => ?_⟩
    have he' : (e : Set V) ∈ H.toHypergraph.edgeSet :=
      (UniformHypergraph.coe_mem_toHypergraph_edgeSet).mpr he
    obtain ⟨u, hu, v, hv, huv⟩ := hc (e : Set V) he'
    exact ⟨u, Finset.mem_coe.mp hu, v, Finset.mem_coe.mp hv, huv⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, fun e he => ?_⟩
    rw [UniformHypergraph.toHypergraph_edgeSet] at he
    rcases he with ⟨f, hf, rfl⟩
    obtain ⟨u, hu, v, hv, huv⟩ := hc f hf
    exact ⟨u, Finset.mem_coe.mpr hu, v, Finset.mem_coe.mpr hv, huv⟩

theorem isHyperIndepSet_subset {H : UniformHypergraph q V} {I J : Finset V}
    (hI : IsHyperIndepSet H I) (hJI : J ⊆ I) : IsHyperIndepSet H J :=
  fun e he hsub => hI e he (hsub.trans hJI)

end UniformHypergraphDefs

/-! ### 2. `q`-Uniform Constraint Satisfaction Problems (`(q,k)-SAT`) -/

/-- A `q`-uniform constraint satisfaction problem (CSP) on variable type `V` over alphabet `Fin k`,
with at most one constraint per `q`-element subset of variables (Section 2 & Section 3.3 of
`arXiv:2403.18777`). -/
@[ext]
structure UniformCSP (q : ℕ) (V : Type*) (k : ℕ) where
  /-- Predicate stating whether the constraint on variable set `e` is satisfied by `a`. -/
  accepts : Finset V → (V → Fin k) → Prop
  /-- Each constraint depends only on the values assigned to variables in its scope `e`. -/
  local_ext : ∀ e a b, (∀ v ∈ e, a v = b v) → (accepts e a ↔ accepts e b)
  /-- Non-`q`-element subsets carry no nontrivial constraint. -/
  uniform : ∀ e, e.card ≠ q → ∀ a, accepts e a

namespace UniformCSP

variable {q : ℕ} {V : Type*} {k : ℕ}

/-- Restriction `φ[S]` of a CSP `φ` to a subset `S` of variables: keeps only constraints whose
variables all lie in `S`. -/
def restrict (φ : UniformCSP q V k) (S : Finset V) : UniformCSP q V k where
  accepts e a := e ⊆ S → φ.accepts e a
  local_ext e a b hab := imp_congr_right fun _ => φ.local_ext e a b hab
  uniform e he a _ := φ.uniform e he a

/-- Pullback of a CSP `φ` along an embedding `f : U ↪ V`. -/
def comap {U : Type*} (φ : UniformCSP q V k) (f : U ↪ V) : UniformCSP q U k where
  accepts e a := ∀ b : V → Fin k, (∀ u ∈ e, b (f u) = a u) → φ.accepts (e.map f) b
  local_ext e a₁ a₂ h := by
    constructor <;> intro hacc b hb
    · exact hacc b fun u hu => (hb u hu).trans (h u hu).symm
    · exact hacc b fun u hu => (hb u hu).trans (h u hu)
  uniform e he a b _ := φ.uniform (e.map f) (by simpa using he) b

/-- Removing a set `D` of constraints from `φ`. -/
def removeConstraints (φ : UniformCSP q V k) (D : Finset (Finset V)) : UniformCSP q V k where
  accepts e a := e ∈ D ∨ φ.accepts e a
  local_ext e a b hab := or_congr_right (φ.local_ext e a b hab)
  uniform e he a := Or.inr (φ.uniform e he a)

/-- An assignment `a : V → Fin k` satisfies `φ` if it satisfies every constraint of `φ`. -/
def Satisfies (φ : UniformCSP q V k) (a : V → Fin k) : Prop :=
  ∀ e : Finset V, φ.accepts e a

/-- A CSP `φ` is satisfiable if some assignment satisfies all its constraints. -/
def IsSatisfiable (φ : UniformCSP q V k) : Prop :=
  ∃ a : V → Fin k, φ.Satisfies a

/-- The set of `q`-variable constraints of `φ` falsified by assignment `a`. -/
noncomputable def falsified [Fintype V] (φ : UniformCSP q V k) (a : V → Fin k) :
    Finset (Finset V) := by
  classical
  exact (Finset.univ.powersetCard q).filter fun e => ¬ φ.accepts e a

/-- A `q`-uniform CSP `φ` on `n = |V|` variables is `ε`-far from satisfiable if at least
`ε * C(n, q)` constraints must be removed to make it satisfiable. -/
def IsFar [Fintype V] (φ : UniformCSP q V k) (ε : ℝ) : Prop :=
  ∀ D : Finset (Finset V), (φ.removeConstraints D).IsSatisfiable →
    ε * ((Fintype.card V).choose q : ℝ) ≤ (D.card : ℝ)

theorem accepts_restrict (φ : UniformCSP q V k) (S e : Finset V) (a : V → Fin k) :
    (φ.restrict S).accepts e a ↔ (e ⊆ S → φ.accepts e a) := Iff.rfl

theorem accepts_comap {U : Type*} (φ : UniformCSP q V k) (f : U ↪ V) (e : Finset U)
    (a : U → Fin k) :
    (φ.comap f).accepts e a ↔
      ∀ b : V → Fin k, (∀ u ∈ e, b (f u) = a u) → φ.accepts (e.map f) b := Iff.rfl

theorem accepts_removeConstraints (φ : UniformCSP q V k) (D : Finset (Finset V)) (e : Finset V)
    (a : V → Fin k) :
    (φ.removeConstraints D).accepts e a ↔ e ∈ D ∨ φ.accepts e a := Iff.rfl

theorem satisfies_iff {φ : UniformCSP q V k} {a : V → Fin k} :
    φ.Satisfies a ↔ ∀ e : Finset V, φ.accepts e a := Iff.rfl

theorem isSatisfiable_iff {φ : UniformCSP q V k} :
    φ.IsSatisfiable ↔ ∃ a : V → Fin k, φ.Satisfies a := Iff.rfl

theorem isFar_iff [Fintype V] {φ : UniformCSP q V k} {ε : ℝ} :
    φ.IsFar ε ↔
      ∀ D : Finset (Finset V), (φ.removeConstraints D).IsSatisfiable →
        ε * ((Fintype.card V).choose q : ℝ) ≤ (D.card : ℝ) := Iff.rfl

theorem mem_falsified [Fintype V] {φ : UniformCSP q V k} {a : V → Fin k} {e : Finset V} :
    e ∈ φ.falsified a ↔ e.card = q ∧ ¬ φ.accepts e a := by
  classical
  simp [falsified, Finset.mem_powersetCard]

theorem isSatisfiable_restrict {φ : UniformCSP q V k} (h : φ.IsSatisfiable) (S : Finset V) :
    (φ.restrict S).IsSatisfiable := by
  rcases h with ⟨a, ha⟩
  exact ⟨a, fun e _ => ha e⟩

theorem isSatisfiable_comap_iff_restrict {U : Type*} [Fintype U] [Nonempty (Fin k)]
    (φ : UniformCSP q V k) (f : U ↪ V) :
    (φ.comap f).IsSatisfiable ↔ (φ.restrict (Finset.univ.map f)).IsSatisfiable := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    let d : Fin k := Classical.arbitrary (Fin k)
    let b : V → Fin k := fun v =>
      if hv : ∃ u : U, f u = v then a hv.choose else d
    have hbf : ∀ u : U, b (f u) = a u := fun u => by
      have hex : ∃ u' : U, f u' = f u := ⟨u, rfl⟩
      simp only [b, dite_eq_left, hex]
      exact congrArg a (f.injective hex.choose_spec)
    refine ⟨b, fun e he => ?_⟩
    have hpre : ∃ e₀ : Finset U, e₀.map f = e := by
      refine ⟨Finset.univ.filter fun u => f u ∈ e, ?_⟩
      ext v
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hu
      · intro hv
        rcases Finset.mem_map.mp (he hv) with ⟨u, _, rfl⟩
        exact ⟨u, hv, rfl⟩
    rcases hpre with ⟨e₀, rfl⟩
    exact ha e₀ b fun u _ => hbf u
  · rintro ⟨b, hb⟩
    refine ⟨fun u => b (f u), fun e c hc => ?_⟩
    have hesub : e.map f ⊆ Finset.univ.map f := Finset.map_subset_map.mpr (Finset.subset_univ e)
    have hacc := hb (e.map f) hesub
    refine (φ.local_ext (e.map f) b c ?_).mp hacc
    intro v hv
    rcases Finset.mem_map.mp hv with ⟨u, hu, rfl⟩
    exact (hc u hu).symm

/-- `φ` is `ε`-far from satisfiable iff every assignment falsifies at least `ε * C(|V|, q)`
constraints. -/
theorem isFar_iff_forall_falsified [Fintype V] {φ : UniformCSP q V k} {ε : ℝ} :
    φ.IsFar ε ↔
      ∀ a : V → Fin k, ε * ((Fintype.card V).choose q : ℝ) ≤ ((φ.falsified a).card : ℝ) := by
  constructor
  · intro hfar a
    apply hfar (φ.falsified a)
    refine ⟨a, fun e => ?_⟩
    by_cases hcard : e.card = q
    · by_cases hacc : φ.accepts e a
      · exact Or.inr hacc
      · exact Or.inl (mem_falsified.mpr ⟨hcard, hacc⟩)
    · exact Or.inr (φ.uniform e hcard a)
  · intro h D ⟨a, ha⟩
    have hsub : φ.falsified a ⊆ D := by
      intro e he
      rcases mem_falsified.mp he with ⟨_, hnacc⟩
      rcases ha e with hmem | hacc
      · exact hmem
      · exact absurd hacc hnacc
    exact (h a).trans (by exact_mod_cast Finset.card_le_card hsub)

theorem not_isSatisfiable_of_isFar [Fintype V] {φ : UniformCSP q V k} {ε : ℝ}
    (hfar : φ.IsFar ε) (hε : 0 < ε) (hqn : q ≤ Fintype.card V) : ¬ φ.IsSatisfiable := by
  rintro ⟨a, ha⟩
  have h0 : φ.falsified a = ∅ := by
    ext e
    simp [mem_falsified, ha e]
  have hle := isFar_iff_forall_falsified.mp hfar a
  rw [h0, Finset.card_empty, Nat.cast_zero] at hle
  have hpos : (0 : ℝ) < ε * ((Fintype.card V).choose q : ℝ) := by
    have hch : 0 < (Fintype.card V).choose q := Nat.choose_pos hqn
    positivity
  linarith

end UniformCSP

/-! ### 3. Semi-Homogeneous Graph Partition Properties (`k`-SHPP) -/

/-- A semi-homogeneous `k`-partition graph property (`k`-SHPP) specified by symmetric `{0, 1}`
lower and upper density bounds `ℓ_{i,j} ≤ u_{i,j}` for `i, j ∈ Fin k` (Section 2 of
`arXiv:2403.18777`). `false` encodes density bound `0` and `true` encodes `1`. -/
@[ext]
structure SemiHomogeneousPartitionProp (k : ℕ) where
  /-- Lower density bound `ℓ_{i,j} ∈ {0, 1}`. -/
  lower : Fin k → Fin k → Bool
  /-- Upper density bound `u_{i,j} ∈ {0, 1}`. -/
  upper : Fin k → Fin k → Bool
  /-- `ℓ_{i,j} ≤ u_{i,j}` for all parts `i, j`. -/
  le_upper : ∀ i j, lower i j = true → upper i j = true
  /-- Symmetry of lower density bounds for undirected graphs. -/
  lower_symm : ∀ i j, lower i j = lower j i
  /-- Symmetry of upper density bounds for undirected graphs. -/
  upper_symm : ∀ i j, upper i j = upper j i

namespace SemiHomogeneousPartitionProp

/-- Number of edges of `G` between parts `A` and `B` (ordered pairs `(u, v) ∈ A × B` with
`G.Adj u v`, matching `e_G(V_i, V_j)` when `A, B` are disjoint). -/
noncomputable def crossEdgeCount {V : Type*} (G : SimpleGraph V) (A B : Finset V) : ℕ := by
  classical
  exact #((A ×ˢ B).filter fun p => G.Adj p.1 p.2)

/-- Number of edges of `G` inside a subset `A ⊆ V` (unordered edges in `G[A]`). -/
noncomputable def inducedEdgeCount {V : Type*} [Fintype V] (G : SimpleGraph V) (A : Finset V) :
    ℕ := by
  classical
  exact #(G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ A)

theorem crossEdgeCount_eq_card {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    crossEdgeCount G A B = #((A ×ˢ B).filter fun p => G.Adj p.1 p.2) := by
  unfold crossEdgeCount
  congr 1
  ext p
  simp

theorem inducedEdgeCount_eq_card {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) :
    inducedEdgeCount G A = #(G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ A) := by
  unfold inducedEdgeCount
  congr 1
  ext e
  simp

/-- A graph `G` satisfies a semi-homogeneous `k`-partition property `Φ` if there is a partition
`c : V → Fin k` satisfying the `{0, 1}` lower and upper edge-density bounds on every pair of
parts (written in multiplicative form to avoid `0 / 0` when a part has size `0` or `1`). -/
def Satisfies {k : ℕ} (Φ : SemiHomogeneousPartitionProp k) {V : Type*} [Fintype V]
    (G : SimpleGraph V) : Prop :=
  ∃ c : V → Fin k,
    let part : Fin k → Finset V := fun i => Finset.univ.filter fun v => c v = i
    (∀ i j : Fin k, i ≠ j →
      (if Φ.lower i j then #(part i) * #(part j) else 0) ≤ crossEdgeCount G (part i) (part j) ∧
      crossEdgeCount G (part i) (part j) ≤
        (if Φ.upper i j then #(part i) * #(part j) else 0)) ∧
    (∀ i : Fin k,
      (if Φ.lower i i then (#(part i)).choose 2 else 0) ≤ inducedEdgeCount G (part i) ∧
      inducedEdgeCount G (part i) ≤
        (if Φ.upper i i then (#(part i)).choose 2 else 0))

/-- Equivalence between `Φ.Satisfies G` and the pairwise adjacency condition on vertex labels
(Section 3.5, proof of Corollary 3 in `arXiv:2403.18777`). -/
theorem satisfies_iff_exists_coloring {k : ℕ} (Φ : SemiHomogeneousPartitionProp k)
    {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Φ.Satisfies G ↔
      ∃ c : V → Fin k, ∀ u v : V, u ≠ v →
        (G.Adj u v → Φ.upper (c u) (c v) = true) ∧
        (¬ G.Adj u v → Φ.lower (c u) (c v) = false) := by
  classical
  have hcross_card : ∀ A B : Finset V,
      crossEdgeCount G A B ≤ #A * #B := fun A B => by
    unfold crossEdgeCount
    calc #((A ×ˢ B).filter fun p => G.Adj p.1 p.2) ≤ #(A ×ˢ B) := Finset.card_filter_le _ _
      _ = #A * #B := Finset.card_product A B
  have hcross_eq_mul : ∀ A B : Finset V,
      #A * #B ≤ crossEdgeCount G A B ↔ ∀ u ∈ A, ∀ v ∈ B, G.Adj u v := fun A B => by
    unfold crossEdgeCount
    rw [← Finset.card_product A B]
    constructor
    · intro h u hu v hv
      have hsub := Finset.filter_subset (fun p : V × V => G.Adj p.1 p.2) (A ×ˢ B)
      have heq := Finset.eq_of_subset_of_card_le hsub h
      have hmem : (u, v) ∈ (A ×ˢ B).filter fun p => G.Adj p.1 p.2 := by
        rw [heq]; exact Finset.mem_product.mpr ⟨hu, hv⟩
      exact (Finset.mem_filter.mp hmem).2
    · intro h
      have heq : (A ×ˢ B).filter (fun p => G.Adj p.1 p.2) = A ×ˢ B :=
        Finset.filter_true_of_mem fun p hp =>
          h p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2
      rw [heq]
  have hcross_eq_zero : ∀ A B : Finset V,
      crossEdgeCount G A B ≤ 0 ↔ ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := fun A B => by
    unfold crossEdgeCount
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro h u hu v hv; exact h (x := (u, v)) (Finset.mem_product.mpr ⟨hu, hv⟩)
    · intro h p hp; exact h p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2
  have hind_card_eq : ∀ A : Finset V,
      inducedEdgeCount G A = #((A.powersetCard 2).filter fun s =>
        ∃ u v, s = {u, v} ∧ G.Adj u v) := fun A => by
    unfold inducedEdgeCount
    refine Finset.card_bij (fun e _ => e.toFinset) ?_ ?_ ?_
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heG, heA⟩
      rw [SimpleGraph.mem_edgeFinset] at heG
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := heG
        have hne : u ≠ v := huv.ne
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨?_, ?_⟩, u, v, ?_, huv⟩
        · intro x hx
          rw [Sym2.mem_toFinset] at hx
          exact heA x hx
        · have : s(u, v).toFinset = {u, v} := by
            ext x; simp [Sym2.mem_toFinset]
          rw [this, Finset.card_pair hne]
        · ext x; simp [Sym2.mem_toFinset]
    · intro e₁ he₁ e₂ he₂ heq
      have h1 := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he₁).1
      have h2 := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he₂).1
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          have hs1 : s(u₁, v₁).toFinset = {u₁, v₁} := by ext x; simp [Sym2.mem_toFinset]
          have hs2 : s(u₂, v₂).toFinset = {u₂, v₂} := by ext x; simp [Sym2.mem_toFinset]
          rw [hs1, hs2] at heq
          have hu1 : u₁ ∈ ({u₂, v₂} : Finset V) := by rw [← heq]; simp
          have hv1 : v₁ ∈ ({u₂, v₂} : Finset V) := by rw [← heq]; simp
          have hne1 : u₁ ≠ v₁ := G.ne_of_adj h1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hv1
          rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl
          · exact absurd rfl hne1
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hne1
    · intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hsA, u, v, rfl, huv⟩
      refine ⟨s(u, v), ?_, by ext x; simp [Sym2.mem_toFinset]⟩
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      refine ⟨huv, fun x hx => ?_⟩
      have hsub := (Finset.mem_powersetCard.mp hsA).1
      apply hsub
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
  have hind_eq_choose : ∀ A : Finset V,
      (#A).choose 2 ≤ inducedEdgeCount G A ↔ ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v := fun A => by
    rw [hind_card_eq, ← Finset.card_powersetCard 2 A]
    constructor
    · intro h u hu v hv hne
      have hsub := Finset.filter_subset
        (fun s : Finset V => ∃ a b, s = {a, b} ∧ G.Adj a b) (A.powersetCard 2)
      have heq := Finset.eq_of_subset_of_card_le hsub h
      have hmem : ({u, v} : Finset V) ∈ (A.powersetCard 2).filter
          (fun s => ∃ a b, s = {a, b} ∧ G.Adj a b) := by
        rw [heq, Finset.mem_powersetCard]
        refine ⟨fun x hx => ?_, Finset.card_pair hne⟩
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hu
        · rw [Finset.mem_singleton.mp hx']; exact hv
      rcases (Finset.mem_filter.mp hmem).2 with ⟨a, b, hab, hAdj⟩
      have hau : a ∈ ({u, v} : Finset V) := by rw [hab]; simp
      have hbu : b ∈ ({u, v} : Finset V) := by rw [hab]; simp
      have hneab : a ≠ b := hAdj.ne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hau hbu
      rcases hau with rfl | rfl <;> rcases hbu with rfl | rfl
      · exact absurd rfl hneab
      · exact hAdj
      · exact hAdj.symm
      · exact absurd rfl hneab
    · intro h
      have heq : (A.powersetCard 2).filter (fun s => ∃ a b, s = {a, b} ∧ G.Adj a b) =
          A.powersetCard 2 := by
        refine Finset.filter_true_of_mem fun s hs => ?_
        rcases Finset.mem_powersetCard.mp hs with ⟨hsA, hcard⟩
        rcases Finset.card_eq_two.mp hcard with ⟨a, b, hne, rfl⟩
        exact ⟨a, b, rfl, h a (hsA (by simp)) b (hsA (by simp)) hne⟩
      rw [heq]
  have hind_eq_zero : ∀ A : Finset V,
      inducedEdgeCount G A ≤ 0 ↔ ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ¬ G.Adj u v := fun A => by
    rw [hind_card_eq, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro h u hu v hv hne hadj
      apply h (x := ({u, v} : Finset V))
      · rw [Finset.mem_powersetCard]
        exact ⟨fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hu
          · rw [Finset.mem_singleton.mp hx']; exact hv, Finset.card_pair hne⟩
      · exact ⟨u, v, rfl, hadj⟩
    · rintro h s hs ⟨a, b, rfl, hadj⟩
      have hsub := (Finset.mem_powersetCard.mp hs).1
      exact h a (hsub (by simp)) b (hsub (by simp)) hadj.ne hadj
  constructor
  · rintro ⟨c, hcross, hind⟩
    refine ⟨c, fun u v huv => ?_⟩
    set part : Fin k → Finset V := fun i => Finset.univ.filter fun w => c w = i
    have hu : u ∈ part (c u) := by simp [part]
    have hv : v ∈ part (c v) := by simp [part]
    by_cases hcij : c u = c v
    · have hpart := hind (c u)
      rw [← hcij] at hv ⊢
      constructor
      · intro hadj
        by_contra hup
        have hupf : Φ.upper (c u) (c u) = false := Bool.eq_false_iff.mpr hup
        have hzero : inducedEdgeCount G (part (c u)) ≤ 0 := by simpa [hupf] using hpart.2
        exact (hind_eq_zero _).mp hzero u hu v hv huv hadj
      · intro hnadj
        by_contra hlo
        have hlot : Φ.lower (c u) (c u) = true := Bool.eq_true_of_not_eq_false hlo
        have hfull : (#(part (c u))).choose 2 ≤ inducedEdgeCount G (part (c u)) := by
          simpa [hlot] using hpart.1
        exact hnadj ((hind_eq_choose _).mp hfull u hu v hv huv)
    · have hpart := hcross (c u) (c v) hcij
      constructor
      · intro hadj
        by_contra hup
        have hupf : Φ.upper (c u) (c v) = false := Bool.eq_false_iff.mpr hup
        have hzero : crossEdgeCount G (part (c u)) (part (c v)) ≤ 0 := by
          simpa [hupf] using hpart.2
        exact (hcross_eq_zero _ _).mp hzero u hu v hv hadj
      · intro hnadj
        by_contra hlo
        have hlot : Φ.lower (c u) (c v) = true := Bool.eq_true_of_not_eq_false hlo
        have hfull : #(part (c u)) * #(part (c v)) ≤
            crossEdgeCount G (part (c u)) (part (c v)) := by
          simpa [hlot] using hpart.1
        exact hnadj ((hcross_eq_mul _ _).mp hfull u hu v hv)
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_, ?_⟩
    · intro i j hij
      set part : Fin k → Finset V := fun l => Finset.univ.filter fun w => c w = l
      constructor
      · cases hlo : Φ.lower i j
        · simp
        · simp only [↓reduceIte]
          rw [hcross_eq_mul]
          intro u hu v hv
          have hcu : c u = i := (Finset.mem_filter.mp hu).2
          have hcv : c v = j := (Finset.mem_filter.mp hv).2
          have huv : u ≠ v := fun h => hij (hcu.symm.trans (congrArg c h |>.trans hcv))
          by_contra hnadj
          have hf := (hc u v huv).2 hnadj
          rw [hcu, hcv, hlo] at hf
          exact Bool.noConfusion hf
      · cases hup : Φ.upper i j
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hcross_eq_zero]
          intro u hu v hv hadj
          have hcu : c u = i := (Finset.mem_filter.mp hu).2
          have hcv : c v = j := (Finset.mem_filter.mp hv).2
          have huv : u ≠ v := hadj.ne
          have ht := (hc u v huv).1 hadj
          rw [hcu, hcv, hup] at ht
          exact Bool.noConfusion ht
        · simp only [↓reduceIte]
          exact hcross_card _ _
    · intro i
      set part : Fin k → Finset V := fun l => Finset.univ.filter fun w => c w = l
      constructor
      · cases hlo : Φ.lower i i
        · simp
        · simp only [↓reduceIte]
          rw [hind_eq_choose]
          intro u hu v hv huv
          have hcu : c u = i := (Finset.mem_filter.mp hu).2
          have hcv : c v = i := (Finset.mem_filter.mp hv).2
          by_contra hnadj
          have hf := (hc u v huv).2 hnadj
          rw [hcu, hcv, hlo] at hf
          exact Bool.noConfusion hf
      · cases hup : Φ.upper i i
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hind_eq_zero]
          intro u hu v hv huv hadj
          have hcu : c u = i := (Finset.mem_filter.mp hu).2
          have hcv : c v = i := (Finset.mem_filter.mp hv).2
          have ht := (hc u v huv).1 hadj
          rw [hcu, hcv, hup] at ht
          exact Bool.noConfusion ht
        · simp only [↓reduceIte]
          rw [hind_card_eq, ← Finset.card_powersetCard 2 (part i)]
          exact Finset.card_filter_le _ _

theorem isInvariant_satisfies {k n : ℕ} (Φ : SemiHomogeneousPartitionProp k) :
    IsInvariant (fun G : SimpleGraph (Fin n) => Φ.Satisfies G) := by
  rw [isInvariant_iff]
  intro π G hG
  rw [satisfies_iff_exists_coloring] at hG ⊢
  rcases hG with ⟨c, hc⟩
  refine ⟨c ∘ π, fun u v huv => ?_⟩
  simpa [SimpleGraph.comap_adj] using hc (π u) (π v) (π.injective.ne huv)

theorem satisfies_comap {k : ℕ} (Φ : SemiHomogeneousPartitionProp k) {U V : Type*}
    [Fintype U] [Fintype V] {G : SimpleGraph V} (hG : Φ.Satisfies G) (f : U ↪ V) :
    Φ.Satisfies (G.comap f) := by
  rw [satisfies_iff_exists_coloring] at hG ⊢
  rcases hG with ⟨c, hc⟩
  refine ⟨c ∘ f, fun u v huv => ?_⟩
  simpa [SimpleGraph.comap_adj] using hc (f u) (f v) (f.injective.ne huv)

end SemiHomogeneousPartitionProp

/-! ### 4. The `ρ`-Independent Set Graph Property (`ρ`-IndepSet) -/

/-- A graph `G` on `n = |V|` vertices has the `ρ`-IndepSet property if it contains an independent
set of size at least `ρ * n`. -/
def HasRhoIndepSet {V : Type*} [Fintype V] (ρ : ℝ) (G : SimpleGraph V) : Prop :=
  ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ ρ * (Fintype.card V : ℝ) ≤ (I.card : ℝ)

theorem hasRhoIndepSet_iff {V : Type*} [Fintype V] {ρ : ℝ} {G : SimpleGraph V} :
    HasRhoIndepSet ρ G ↔
      ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ ρ * (Fintype.card V : ℝ) ≤ (I.card : ℝ) :=
  Iff.rfl

/-- Every graph `G` that is `ε`-far from `HasRhoIndepSet ρ` (either under `Cslib.DenseGraphTesting`
strict `<` or under `≤`) has at least `ε * n^2` edges inside every vertex subset of size `≥ ρ n`. -/
theorem card_inducedEdgeCount_ge_of_isFar_hasRhoIndepSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} {ρ ε : ℝ}
    (hfar : ∀ H : SimpleGraph V, HasRhoIndepSet ρ H →
      ε * ((Fintype.card V : ℝ) ^ 2) ≤ (editDist G H : ℝ))
    {S : Finset V} (hS : ρ * (Fintype.card V : ℝ) ≤ (S.card : ℝ)) :
    ε * ((Fintype.card V : ℝ) ^ 2) ≤
      (SemiHomogeneousPartitionProp.inducedEdgeCount G S : ℝ) := by
  classical
  let E_S : Finset (Sym2 V) := G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S
  have hsub : E_S ⊆ G.edgeFinset := Finset.filter_subset _ _
  let H : SimpleGraph V := G.deleteEdges (E_S : Set (Sym2 V))
  have hH : HasRhoIndepSet ρ H := by
    refine ⟨S, ?_, hS⟩
    intro u hu v hv huv hadj
    have hmem : s(u, v) ∈ H.edgeSet := hadj
    rw [SimpleGraph.edgeSet_deleteEdges] at hmem
    apply hmem.2
    rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    refine ⟨hmem.1, fun x hx => ?_⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact hu
    · exact hv
  have hdist : editDist G H = #E_S := editDist_deleteEdges G hsub
  have h1 := hfar H hH
  rw [hdist] at h1
  simpa [SemiHomogeneousPartitionProp.inducedEdgeCount, E_S] using h1

theorem isFar_imp_le_editDist {V : Type*} [Fintype V] {G : SimpleGraph V}
    {P : SimpleGraph V → Prop} {ε : ℝ} (h : IsFar G P ε) :
    ∀ H, P H → ε * ((Fintype.card V : ℝ) ^ 2) ≤ (editDist G H : ℝ) := by
  intro H hH
  have hlt := (isFar_iff.mp h) H hH
  exact_mod_cast hlt.le

/-! ### 5. Property Testing Models: Canonical Sample Complexity & General Query Complexity -/

/-- Acceptance probability of a canonical CSP tester on `Fin n` with sample size `s ≤ n` and
decision predicate `D`: the fraction of `s`-subsets `S ⊆ Fin n` where `D (φ.restrict S)` holds. -/
noncomputable def canonicalCSPAcceptProb (q k n s : ℕ) (φ : UniformCSP q (Fin n) k)
    (D : UniformCSP q (Fin n) k → Prop) : ℝ := by
  classical
  exact (#((Finset.univ.powersetCard s).filter fun S => D (φ.restrict S)) : ℝ) / (n.choose s : ℝ)

/-- A canonical `(c₀, c₁)`-tester of sample complexity `s ≤ n` for `(q,k)-SAT` on `n` variables
with proximity `ε`. -/
structure IsCanonicalCSPTester (q k n s : ℕ) (ε c₀ c₁ : ℝ)
    (D : UniformCSP q (Fin n) k → Prop) : Prop where
  /-- Sample size does not exceed `n`. -/
  sample_le : s ≤ n
  /-- Valid soundness/completeness separation `0 ≤ c₀ < c₁ ≤ 1`. -/
  zero_le_c0 : 0 ≤ c₀
  /-- Strict gap `c₀ < c₁`. -/
  c0_lt_c1 : c₀ < c₁
  /-- `c₁ ≤ 1`. -/
  c1_le_one : c₁ ≤ 1
  /-- Completeness: satisfiable CSPs are accepted with probability at least `c₁`. -/
  accept : ∀ φ : UniformCSP q (Fin n) k, φ.IsSatisfiable →
    c₁ ≤ canonicalCSPAcceptProb q k n s φ D
  /-- Soundness: `ε`-far CSPs are accepted with probability at most `c₀`. -/
  reject : ∀ φ : UniformCSP q (Fin n) k, φ.IsFar ε →
    canonicalCSPAcceptProb q k n s φ D ≤ c₀

/-- Sample complexity `S_{(q,k)-SAT}(n, ε)` (one-sided `(1/3, 1)` canonical testers; Section 2). -/
noncomputable def cspSampleComplexity (q k n : ℕ) (ε : ℝ) : ℕ :=
  sInf {s : ℕ | ∃ D, IsCanonicalCSPTester q k n s ε (1 / 3) 1 D}

theorem canonicalCSPAcceptProb_eq (q k n s : ℕ) (φ : UniformCSP q (Fin n) k)
    (D : UniformCSP q (Fin n) k → Prop) [DecidablePred fun S : Finset (Fin n) => D (φ.restrict S)] :
    canonicalCSPAcceptProb q k n s φ D =
      (#((Finset.univ.powersetCard s).filter fun S => D (φ.restrict S)) : ℝ) /
        (n.choose s : ℝ) := by
  unfold canonicalCSPAcceptProb
  congr 3
  ext S
  simp

theorem cspSampleComplexity_le {q k n s : ℕ} {ε : ℝ} {D : UniformCSP q (Fin n) k → Prop}
    (h : IsCanonicalCSPTester q k n s ε (1 / 3) 1 D) :
    cspSampleComplexity q k n ε ≤ s :=
  Nat.sInf_le ⟨D, h⟩

/-- Acceptance probability of a canonical `q`-uniform hypergraph tester on `Fin n` with sample
size `s ≤ n` and decision predicate `D`. -/
noncomputable def canonicalHyperAcceptProb (q n s : ℕ) (H : UniformHypergraph q (Fin n))
    (D : UniformHypergraph q (Fin n) → Prop) : ℝ := by
  classical
  exact (#((Finset.univ.powersetCard s).filter fun S => D (inducedSub H S)) : ℝ) / (n.choose s : ℝ)

theorem canonicalHyperAcceptProb_eq (q n s : ℕ) (H : UniformHypergraph q (Fin n))
    (D : UniformHypergraph q (Fin n) → Prop)
    [DecidablePred fun S : Finset (Fin n) => D (inducedSub H S)] :
    canonicalHyperAcceptProb q n s H D =
      (#((Finset.univ.powersetCard s).filter fun S => D (inducedSub H S)) : ℝ) /
        (n.choose s : ℝ) := by
  unfold canonicalHyperAcceptProb
  congr 3
  ext S
  simp

/-- A canonical `(c₀, c₁)`-tester of sample complexity `s ≤ n` for a `q`-uniform hypergraph
property `P` on `Fin n` with proximity `ε`. -/
structure IsCanonicalHyperTester (q n s : ℕ) (P : UniformHypergraph q (Fin n) → Prop)
    (ε c₀ c₁ : ℝ) (D : UniformHypergraph q (Fin n) → Prop) : Prop where
  /-- Sample size does not exceed `n`. -/
  sample_le : s ≤ n
  /-- `0 ≤ c₀`. -/
  zero_le_c0 : 0 ≤ c₀
  /-- `c₀ < c₁`. -/
  c0_lt_c1 : c₀ < c₁
  /-- `c₁ ≤ 1`. -/
  c1_le_one : c₁ ≤ 1
  /-- Completeness. -/
  accept : ∀ H, P H → c₁ ≤ canonicalHyperAcceptProb q n s H D
  /-- Soundness. -/
  reject : ∀ H, IsHyperFar H P ε → canonicalHyperAcceptProb q n s H D ≤ c₀

/-- Sample complexity `S_P(n, ε)` for a `q`-uniform hypergraph property `P` (one-sided `(1/3, 1)`
canonical testers). -/
noncomputable def hyperSampleComplexity (q n : ℕ) (P : UniformHypergraph q (Fin n) → Prop)
    (ε : ℝ) : ℕ :=
  sInf {s : ℕ | ∃ D, IsCanonicalHyperTester q n s P ε (1 / 3) 1 D}

theorem hyperSampleComplexity_le {q n s : ℕ} {P : UniformHypergraph q (Fin n) → Prop} {ε : ℝ}
    {D : UniformHypergraph q (Fin n) → Prop}
    (h : IsCanonicalHyperTester q n s P ε (1 / 3) 1 D) :
    hyperSampleComplexity q n P ε ≤ s :=
  Nat.sInf_le ⟨D, h⟩

/-- A general (possibly two-sided) `ε`-tester for a dense graph property `P` on `Fin n` with
acceptance thresholds `0 ≤ c₀ < c₁ ≤ 1` and worst-case query bound `q`, directly using
`Cslib.DenseGraphTesting.Tester` (Section 2 of `arXiv:2403.18777`). -/
structure IsTwoSidedGraphTester {n : ℕ} (T : Tester n) (P : SimpleGraph (Fin n) → Prop)
    (ε c₀ c₁ : ℝ) (q : ℕ) : Prop where
  /-- Every execution makes at most `q` adjacency queries. -/
  queryBounded : ProbOracleComp.IsQueryBounded T q
  /-- `0 ≤ c₀`. -/
  zero_le_c0 : 0 ≤ c₀
  /-- `c₀ < c₁`. -/
  c0_lt_c1 : c₀ < c₁
  /-- `c₁ ≤ 1`. -/
  c1_le_one : c₁ ≤ 1
  /-- Completeness: every graph in `P` is accepted with probability at least `c₁`. -/
  accept : ∀ G, P G → c₁ ≤ acceptProb T G
  /-- Soundness: every `ε`-far graph is accepted with probability at most `c₀`. -/
  reject : ∀ G, IsFar G P ε → acceptProb T G ≤ c₀

/-- Every one-sided dense graph tester in `Cslib.DenseGraphTesting` is a two-sided tester with
constants `(1/3, 1)`. -/
theorem IsOneSidedTester.toTwoSided {n : ℕ} {T : Tester n} {P : SimpleGraph (Fin n) → Prop}
    {ε : ℝ} {q : ℕ} (h : IsOneSidedTester T P ε q) :
    IsTwoSidedGraphTester T P ε (1 / 3) 1 q where
  queryBounded := h.queryBounded
  zero_le_c0 := by norm_num
  c0_lt_c1 := by norm_num
  c1_le_one := le_rfl
  accept G hG := (h.accept G hG).ge
  reject G hG := h.reject G hG

/-- Canonical sample complexity `S_P(n, ε)` for a graph property `P` on `Fin n` via
`Cslib.DenseGraphTesting.canonicalTester`. -/
noncomputable def graphSampleComplexity (n : ℕ) (P : SimpleGraph (Fin n) → Prop) (ε : ℝ) : ℕ :=
  sInf {s : ℕ | ∃ (hs : s ≤ n) (D : SimpleGraph (Fin s) → Prop) (_ : DecidablePred D),
    IsOneSidedTester (canonicalTester n s hs D) P ε (s.choose 2)}

theorem graphSampleComplexity_le {n s : ℕ} (hs : s ≤ n) {P : SimpleGraph (Fin n) → Prop} {ε : ℝ}
    (D : SimpleGraph (Fin s) → Prop) [DecidablePred D]
    (h : IsOneSidedTester (canonicalTester n s hs D) P ε (s.choose 2)) :
    graphSampleComplexity n P ε ≤ s :=
  Nat.sInf_le ⟨hs, D, inferInstance, h⟩

/-- General query complexity `Q_P(n, ε)` for a graph property `P` on `Fin n` (with fixed absolute
error constants `c₀ = 1/8 < c₁ = 1/4` as in Section 2 & Theorem 4 of `arXiv:2403.18777`). -/
noncomputable def graphQueryComplexity (n : ℕ) (P : SimpleGraph (Fin n) → Prop) (ε : ℝ) : ℕ :=
  sInf {q : ℕ | ∃ T : Tester n, IsTwoSidedGraphTester T P ε (1 / 8) (1 / 4) q}

theorem graphQueryComplexity_le {n q : ℕ} {P : SimpleGraph (Fin n) → Prop} {ε : ℝ}
    (T : Tester n) (h : IsTwoSidedGraphTester T P ε (1 / 8) (1 / 4) q) :
    graphQueryComplexity n P ε ≤ q :=
  Nat.sInf_le ⟨T, h⟩

end Papers.arxiv_2403_18777
