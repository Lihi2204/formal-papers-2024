module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Z. Kiss, Christian Bick, Péter L.
   Simon, "Decoding how higher-order network interactions shape complex contagion dynamics",
   arXiv:2410.15330 (v1), https://arxiv.org/abs/2410.15330, DOI:
   https://doi.org/10.1007/s00285-025-02247-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2410_15330.OnePopCubic
public import Papers.arxiv_2410_15330.OnePopQuartic
public import Papers.arxiv_2410_15330.TwoPopAsymmetric
public import Papers.arxiv_2410_15330.TwoPopSymmetric
public import TauCeti.Combinatorics.Hypergraph.Basic
public import TauCeti.Combinatorics.Hypergraph.Complex.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Higher-Order Complex Contagion Models and Low-Dimensional Reductions

Formalization in Lean under standard Lean axioms of Sections 1, 2, and 4.1 of Kiss, Bick, and
Simon, *Decoding how higher-order network interactions shape complex contagion dynamics*
(`arXiv:2410.15330v1`), using Mathlib's `Hypergraph`, `SimpleGraph`, and `TauCeti`'s
`UniformHypergraph` and `HypergraphComplex` carriers.

## Main declarations

- **Canonical hypergraph and simplicial complex IBMF models**: `hyperedgeFinset`,
  `uniformSubhypergraph`, `hypergraphComplexToHypergraph`, `hypergraphGeneralIBMF`,
  `hypergraphOrderIBMF`, `incidenceEntry`, `hypergraphOrderIBMF_eq_incidence_sum`,
  `cliqueComplexIBMF`, `cliqueComplexIBMF_eq_generalIBMF`, `cliqueComplexIBMF_eq_ordered_sum`.
- **Reduced polynomial vector fields & cross-module bridges**: `onePopPolyField`,
  `onePopQuarticField`, `modelAField`, `modelBField`, `modelCField`, `multiPopPolyField`,
  `symmTwoPopPolyField`, `symmTwoPopPolyDiagJacobian`, `twoPopTotalInfected`,
  `onePopPolyField_eq_telescoping`, `onePopQuarticField_eq_onePopPolyField`,
  `onePopQuarticField_eq_expanded`, `onePopQuarticField_eq_quarticField`,
  `onePopQuarticField_zero_fourBody_eq_cubicField`, `modelAField_eq_onePopPolyField`,
  `modelAField_three_eq_expanded`, `modelBField_eq_onePopPolyField`, `modelBField_eq_expanded`,
  `modelBField_table1_counterexample`, `modelCField_eq_onePopPolyField`,
  `modelCField_two_eq_cubicField`, `modelCField_three_eq_expanded`,
  `asymmTwoPopField_eq_twoPopField`,
  `asymmTwoPopJacobian_eq_twoPopJacobian`, `twoPopField_symm_eq_symmTwoPopPolyField`,
  `cubicField_eq_multiPopPolyField`, `twoPopField_eq_multiPopPolyField`,
  `symmTwoPopPolyField_swap`, `symmTwoPopPolyField_diag_eq`,
  `symmTwoPopPolyDiagJacobian_eigenvectors`, `twoPopTotalInfected_diag`,
  `twoPopTotalInfected_swap_eq`.
- **Synchrony & two-cluster ODE reductions**: `synchrony_hypergraphOrderIBMF_eq`,
  `synchrony_solves_hypergraphOrderIBMF_iff`, `twoCluster_hypergraphOrderIBMF_eq`,
  `twoCluster_solves_hypergraphOrderIBMF_iff`.

## Source correspondence

- Section 1 & Table 1 (`\label{eq:ex_iacopo}`–`\label{eq:ex_kiss_insights}`): `modelAField`,
  `modelAField_three_eq_expanded`,
  `modelBField`, `modelBField_eq_expanded`, `modelBField_table1_counterexample`, `modelCField`,
  `modelCField_three_eq_expanded`, `onePopPolyField`.
- Section 2.1: `hyperedgeFinset`, `uniformSubhypergraph`,
  `hypergraphComplexToHypergraph`, `hypergraphGeneralIBMF`, `hypergraphOrderIBMF`,
  `incidenceEntry`, `hypergraphOrderIBMF_eq_incidence_sum`, `cliqueComplexIBMF`,
  `cliqueComplexIBMF_eq_generalIBMF`, `cliqueComplexIBMF_eq_ordered_sum`.
- Section 2.2:
  `onePopQuarticField`, `onePopPolyField`, `onePopQuarticField_eq_quarticField`,
  `synchrony_hypergraphOrderIBMF_eq`, `synchrony_solves_hypergraphOrderIBMF_iff`.
- Section 2.3 & Section 4:
  `multiPopPolyField`,
  `symmTwoPopPolyField`, `symmTwoPopPolyDiagJacobian`, `twoPopTotalInfected`,
  `asymmTwoPopField_eq_twoPopField`, `asymmTwoPopJacobian_eq_twoPopJacobian`,
  `cubicField_eq_multiPopPolyField`, `twoPopField_eq_multiPopPolyField`,
  `twoPopField_symm_eq_symmTwoPopPolyField`, `symmTwoPopPolyField_swap`,
  `symmTwoPopPolyField_diag_eq`, `symmTwoPopPolyDiagJacobian_eigenvectors`,
  `twoPopTotalInfected_diag`, `twoPopTotalInfected_swap_eq`,
  `twoCluster_hypergraphOrderIBMF_eq`, `twoCluster_solves_hypergraphOrderIBMF_iff`.

## Formalization Notes

- Table 1, row B: expanding Equation
  `\eqref{eq:ex_degree}` yields linear coefficient `λ β_eff - 1` (`modelBField_eq_expanded`),
  whereas Table 1 prints `β_eff - 1` (`modelBField_table1_counterexample`).
-/

public section

open Finset
open scoped Hypergraph

namespace Papers.arxiv_2410_15330

/-! ### 1. Canonical Hypergraph Carriers and Individual-Based Mean-Field (IBMF) Models -/

/-- The finite collection of hyperedges of a `Hypergraph V` on a `Fintype V`. -/
@[expose] noncomputable def hyperedgeFinset {V : Type*} [Fintype V] (H : Hypergraph V) :
    Finset (Finset V) :=
  (Set.toFinite {e : Finset V | (e : Set V) ∈ E(H)}).toFinset

/-- Membership characterization for `hyperedgeFinset`. -/
@[simp, grind =]
theorem mem_hyperedgeFinset {V : Type*} [Fintype V] (H : Hypergraph V) (e : Finset V) :
    e ∈ hyperedgeFinset H ↔ (e : Set V) ∈ E(H) :=
  Set.Finite.mem_toFinset _

/-- The `k`-uniform subhypergraph `H^{(k)} = {e ∈ E(H) : |e| = k}` of a finite `Hypergraph V`
bundled as a `TauCeti.UniformHypergraph k V`. -/
@[expose] noncomputable def uniformSubhypergraph {V : Type*} [Fintype V]
    (H : Hypergraph V) (k : ℕ) : TauCeti.UniformHypergraph k V where
  edges := (hyperedgeFinset H).filter (·.card = k)
  edge_card _ he := (Finset.mem_filter.mp he).2

/-- Membership characterization for the edges of `uniformSubhypergraph H k`. -/
@[simp, grind =]
theorem mem_uniformSubhypergraph_edges {V : Type*} [Fintype V]
    (H : Hypergraph V) (k : ℕ) (e : Finset V) :
    e ∈ (uniformSubhypergraph H k).edges ↔ (e : Set V) ∈ E(H) ∧ e.card = k := by
  simp [uniformSubhypergraph]

/-- View a `TauCeti.HypergraphComplex r V` as a Mathlib `Hypergraph V` on `Set.univ`. -/
@[expose] def hypergraphComplexToHypergraph {r : ℕ} {V : Type*}
    (H : TauCeti.HypergraphComplex r V) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := {e : Set V | ∃ k : ℕ, ∃ hk : k ≤ r, ∃ f ∈ H.faces k hk, (f : Set V) = e}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional equation for `hypergraphComplexToHypergraph`. -/
lemma hypergraphComplexToHypergraph_def {r : ℕ} {V : Type*}
    (H : TauCeti.HypergraphComplex r V) :
    hypergraphComplexToHypergraph H = {
      vertexSet := Set.univ
      edgeSet := {e : Set V | ∃ k : ℕ, ∃ hk : k ≤ r, ∃ f ∈ H.faces k hk, (f : Set V) = e}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _
    } := rfl

/-- The vertex set of `hypergraphComplexToHypergraph H` is `Set.univ`. -/
@[simp, grind =]
theorem hypergraphComplexToHypergraph_vertexSet {r : ℕ} {V : Type*}
    (H : TauCeti.HypergraphComplex r V) :
    V(hypergraphComplexToHypergraph H) = Set.univ := rfl

/-- Membership of a finite vertex subset in `E(hypergraphComplexToHypergraph H)`. -/
@[simp, grind =]
theorem coe_mem_hypergraphComplexToHypergraph_edgeSet {r : ℕ} {V : Type*}
    (H : TauCeti.HypergraphComplex r V) (e : Finset V) :
    (e : Set V) ∈ E(hypergraphComplexToHypergraph H) ↔
      ∃ hk : e.card ≤ r, e ∈ H.faces e.card hk := by
  refine ⟨?_, fun ⟨hk, he⟩ ↦ ⟨e.card, hk, e, he, rfl⟩⟩
  rintro ⟨k, hk, f, hf, hfe⟩
  have hfeq : f = e := Finset.coe_injective hfe
  subst hfeq
  have hcard : f.card = k := H.face_card k hk f hf
  exact ⟨hcard ▸ hk, hcard ▸ hf⟩

/-- General individual-based mean-field (IBMF) SIS vector field on a finite `Hypergraph V` with
hyperedge-dependent transmission rates `τ : Set V → ℝ` and recovery rate `γ`. -/
@[expose] noncomputable def hypergraphGeneralIBMF {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (τ : Set V → ℝ) (γ : ℝ) (x : V → ℝ) (i : V) : ℝ :=
  (1 - x i) * (∑ e ∈ (hyperedgeFinset H).filter (i ∈ ·),
    τ (e : Set V) * ∏ j ∈ e.erase i, x j) - γ * x i

/-- Pointwise evaluation of `hypergraphGeneralIBMF`. -/
@[simp, grind =]
theorem hypergraphGeneralIBMF_apply {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (τ : Set V → ℝ) (γ : ℝ) (x : V → ℝ) (i : V) :
    hypergraphGeneralIBMF H τ γ x i =
      (1 - x i) * (∑ e ∈ (hyperedgeFinset H).filter (i ∈ ·),
        τ (e : Set V) * ∏ j ∈ e.erase i, x j) - γ * x i := rfl

/-- Order-dependent IBMF SIS vector field on a finite `Hypergraph V` where each hyperedge `e`
has infection rate `τ e.ncard` depending only on its cardinality. -/
@[expose] noncomputable def hypergraphOrderIBMF {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (τ : ℕ → ℝ) (γ : ℝ) (x : V → ℝ) (i : V) : ℝ :=
  hypergraphGeneralIBMF H (fun e ↦ τ e.ncard) γ x i

/-- Definitional equation for `hypergraphOrderIBMF`. -/
lemma hypergraphOrderIBMF_def {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (τ : ℕ → ℝ) (γ : ℝ) :
    hypergraphOrderIBMF H τ γ = hypergraphGeneralIBMF H (fun e ↦ τ e.ncard) γ := rfl

private theorem sum_filter_hyperedges_card_eq {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (k : ℕ) (τ : ℕ → ℝ) (x : V → ℝ) (i : V) :
    (∑ e ∈ ((hyperedgeFinset H).filter (i ∈ ·)).filter (·.card = k),
        τ (e : Set V).ncard * ∏ j ∈ e.erase i, x j) =
      τ k * (∑ e ∈ (uniformSubhypergraph H k).edges.filter (i ∈ ·), ∏ j ∈ e.erase i, x j) := by
  rw [Finset.mul_sum, Finset.filter_comm]
  change (∑ e ∈ (uniformSubhypergraph H k).edges.filter (i ∈ ·),
      τ (e : Set V).ncard * ∏ j ∈ e.erase i, x j) = _
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hcard : e.card = k := ((mem_uniformSubhypergraph_edges H k e).mp
    (Finset.mem_filter.mp he).1).2
  rw [Set.ncard_coe_finset, hcard]

/-- Decomposition of `hypergraphOrderIBMF` into 2-, 3-, and 4-body sums over
`uniformSubhypergraph H k` when all hyperedges of `H` have cardinality `2`, `3`, or `4`. -/
theorem hypergraphOrderIBMF_eq_uniform_sums {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (hord : ∀ e ∈ E(H), e.ncard = 2 ∨ e.ncard = 3 ∨ e.ncard = 4)
    (τ : ℕ → ℝ) (γ : ℝ) (x : V → ℝ) (i : V) :
    hypergraphOrderIBMF H τ γ x i =
      (1 - x i) *
        (τ 2 * (∑ e ∈ (uniformSubhypergraph H 2).edges.filter (i ∈ ·), ∏ j ∈ e.erase i, x j) +
         τ 3 * (∑ e ∈ (uniformSubhypergraph H 3).edges.filter (i ∈ ·), ∏ j ∈ e.erase i, x j) +
         τ 4 * (∑ e ∈ (uniformSubhypergraph H 4).edges.filter (i ∈ ·), ∏ j ∈ e.erase i, x j)) -
        γ * x i := by
  rw [hypergraphOrderIBMF, hypergraphGeneralIBMF_apply]
  set S := (hyperedgeFinset H).filter (i ∈ ·)
  have h23 : S.filter (fun e ↦ e.card = 2 ∨ e.card = 3) =
      S.filter (·.card = 2) ∪ S.filter (·.card = 3) := Finset.filter_or _ _ _
  have h234 : S = S.filter (fun e ↦ e.card = 2 ∨ e.card = 3) ∪ S.filter (·.card = 4) := by
    ext e
    simp only [S, Finset.mem_union, Finset.mem_filter, mem_hyperedgeFinset]
    refine ⟨fun ⟨heE, hi⟩ ↦ ?_, ?_⟩
    · rcases hord (e : Set V) heE with h2 | h3 | h4 <;>
        rw [Set.ncard_coe_finset] at * <;> tauto
    · rintro (⟨⟨heE, hi⟩, _⟩ | ⟨⟨heE, hi⟩, _⟩) <;> exact ⟨heE, hi⟩
  have hdisj23 : Disjoint (S.filter (·.card = 2)) (S.filter (·.card = 3)) :=
    Finset.disjoint_filter.mpr fun _ _ h2 h3 ↦ by omega
  have hdisj234 : Disjoint (S.filter (fun e ↦ e.card = 2 ∨ e.card = 3))
      (S.filter (·.card = 4)) :=
    Finset.disjoint_filter.mpr fun _ _ h23 h4 ↦ by omega
  rw [h234, Finset.sum_union hdisj234, h23, Finset.sum_union hdisj23,
    sum_filter_hyperedges_card_eq H 2 τ x i,
    sum_filter_hyperedges_card_eq H 3 τ x i,
    sum_filter_hyperedges_card_eq H 4 τ x i]

/-- Node-hyperedge incidence matrix entry `E_{i, e} ∈ {0, 1}` for a finite hyperedge collection
`E : Finset (Finset V)`. -/
@[expose] def incidenceEntry {V : Type*} [DecidableEq V] (E : Finset (Finset V)) (i : V) (e : E) :
    ℝ :=
  if i ∈ e.1 then 1 else 0

/-- Evaluation of `incidenceEntry`. -/
@[simp, grind =]
theorem incidenceEntry_apply {V : Type*} [DecidableEq V]
    (E : Finset (Finset V)) (i : V) (e : E) :
    incidenceEntry E i e = if i ∈ e.1 then 1 else 0 := rfl

private lemma mem_and_ne_of_erase_eq {α : Type*} [DecidableEq α]
    {e s : Finset α} {i x : α} (her : e.erase i = s) (hx : x ∈ s) : x ∈ e ∧ i ≠ x :=
  ⟨Finset.mem_of_mem_erase (her ▸ hx), fun h ↦ Finset.notMem_erase i e (her ▸ h ▸ hx)⟩

private theorem pair_eq_pair_of_lt {α : Type*} [LinearOrder α] {a b c d : α}
    (hab : a < b) (hcd : c < d) (h : ({a, b} : Finset α) = {c, d}) : a = c ∧ b = d := by
  have ha : a ∈ ({c, d} : Finset α) := h ▸ Finset.mem_insert_self a {b}
  have hb : b ∈ ({c, d} : Finset α) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have hc : c ∈ ({a, b} : Finset α) := h.symm ▸ Finset.mem_insert_self c {d}
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  rcases ha with rfl | rfl
  · exact ⟨rfl, by rcases hb with rfl | rfl <;> [exact (lt_irrefl _ hab).elim; rfl]⟩
  · rcases hc with rfl | rfl <;>
      [exact (lt_irrefl _ hcd).elim; exact (lt_irrefl _ (hab.trans hcd)).elim]

private theorem triple_eq_triple_of_lt {α : Type*} [LinearOrder α] {a₁ a₂ a₃ b₁ b₂ b₃ : α}
    (ha₁₂ : a₁ < a₂) (ha₂₃ : a₂ < a₃) (hb₁₂ : b₁ < b₂) (hb₂₃ : b₂ < b₃)
    (h : ({a₁, a₂, a₃} : Finset α) = {b₁, b₂, b₃}) : a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  have ha₁ : a₁ ∈ ({b₁, b₂, b₃} : Finset α) := h ▸ Finset.mem_insert_self a₁ {a₂, a₃}
  have hb₁ : b₁ ∈ ({a₁, a₂, a₃} : Finset α) := h.symm ▸ Finset.mem_insert_self b₁ {b₂, b₃}
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ hb₁
  have h1 : a₁ = b₁ := by
    rcases ha₁ with rfl | rfl | rfl <;> [rfl;
      (rcases hb₁ with hba | rfl | rfl <;> first | exact hba.symm |
        exact (lt_irrefl _ (hb₁₂.trans ha₁₂)).elim |
        exact (lt_irrefl _ (hb₁₂.trans (ha₁₂.trans ha₂₃))).elim);
      (rcases hb₁ with hba | rfl | rfl <;> first | exact hba.symm |
        exact (lt_irrefl _ ((hb₁₂.trans hb₂₃).trans ha₁₂)).elim |
        exact (lt_irrefl _ ((hb₁₂.trans hb₂₃).trans (ha₁₂.trans ha₂₃))).elim)]
  subst h1
  have ha_not : a₁ ∉ ({a₂, a₃} : Finset α) := by
    simp [ne_of_lt ha₁₂, ne_of_lt (ha₁₂.trans ha₂₃)]
  have hb_not : a₁ ∉ ({b₂, b₃} : Finset α) := by
    simp [ne_of_lt hb₁₂, ne_of_lt (hb₁₂.trans hb₂₃)]
  have her_eq : ({a₂, a₃} : Finset α) = {b₂, b₃} := by
    have h' := congrArg (fun s ↦ Finset.erase s a₁) h
    rwa [Finset.erase_insert ha_not, Finset.erase_insert hb_not] at h'
  obtain ⟨h2, h3⟩ := pair_eq_pair_of_lt ha₂₃ hb₂₃ her_eq
  exact ⟨rfl, h2, h3⟩

private theorem exists_sorted_triple {α : Type*} [LinearOrder α] (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ x y z : α, x < y ∧ y < z ∧ ({a, b, c} : Finset α) = {x, y, z} := by
  have hp1 : ∀ u v w : α, ({u, v, w} : Finset α) = {u, w, v} := fun u v w ↦ by
    ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hp2 : ∀ u v w : α, ({u, v, w} : Finset α) = {v, u, w} := fun u v w ↦ by
    ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
    rcases lt_or_gt_of_ne hac with h3 | h3
  · exact ⟨a, b, c, h1, h2, rfl⟩
  · exact (lt_irrefl _ (h3.trans (h1.trans h2))).elim
  · exact ⟨a, c, b, h3, h2, hp1 a b c⟩
  · exact ⟨c, a, b, h3, h1, (hp1 a b c).trans (hp2 a c b)⟩
  · exact ⟨b, a, c, h1, h3, hp2 a b c⟩
  · exact ⟨b, c, a, h2, h3, (hp2 a b c).trans (hp1 b a c)⟩
  · exact (lt_irrefl _ (h1.trans (h3.trans h2))).elim
  · exact ⟨c, b, a, h2, h1, (hp1 a b c).trans ((hp2 a c b).trans (hp1 c a b))⟩

private theorem sum_uniform2_filter_eq_incidence {N : ℕ}
    (E : TauCeti.UniformHypergraph 2 (Fin N)) (x : Fin N → ℝ) (i : Fin N) :
    (∑ e ∈ E.edges.filter (i ∈ ·), ∏ k ∈ e.erase i, x k) =
      ∑ j : E.edges, incidenceEntry E.edges i j *
        ∑ k : Fin N with k ≠ i, x k * incidenceEntry E.edges k j := by
  simp only [incidenceEntry_apply]
  rw [Finset.sum_coe_sort E.edges (fun e ↦
    (if i ∈ e then (1 : ℝ) else 0) * ∑ k : Fin N with k ≠ i, x k * (if k ∈ e then 1 else 0)),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun e heE ↦ ?_
  by_cases hi : i ∈ e <;> simp only [hi, ↓reduceIte, zero_mul, one_mul]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_erase_of_mem hi, E.edge_card e heE])
  obtain ⟨hwe, hiw⟩ := mem_and_ne_of_erase_eq hw (Finset.mem_singleton_self w)
  have huniq : ∀ k : Fin N, (k ≠ i ∧ k ∈ e) ↔ k = w := fun k ↦
    ⟨fun ⟨hki, hke⟩ ↦ Finset.mem_singleton.mp (hw ▸ Finset.mem_erase.mpr ⟨hki, hke⟩),
     fun h ↦ h ▸ ⟨hiw.symm, hwe⟩⟩
  rw [hw, Finset.prod_singleton, Finset.sum_filter]
  simp only [mul_ite, mul_one, mul_zero, ← ite_and, huniq, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

private theorem sum_uniform3_filter_eq_incidence {N : ℕ}
    (T : TauCeti.UniformHypergraph 3 (Fin N)) (x : Fin N → ℝ) (i : Fin N) :
    (∑ e ∈ T.edges.filter (i ∈ ·), ∏ u ∈ e.erase i, x u) =
      ∑ j : T.edges, incidenceEntry T.edges i j *
        ∑ k : Fin N, ∑ l : Fin N with k < l,
          if k ≠ i ∧ l ≠ i then x k * x l * incidenceEntry T.edges k j * incidenceEntry T.edges l j
          else 0 := by
  simp only [incidenceEntry_apply]
  rw [Finset.sum_coe_sort T.edges (fun e ↦
    (if i ∈ e then (1 : ℝ) else 0) * ∑ k : Fin N, ∑ l : Fin N with k < l,
      if k ≠ i ∧ l ≠ i then x k * x l * (if k ∈ e then 1 else 0) * (if l ∈ e then 1 else 0)
      else 0), Finset.sum_filter]
  refine Finset.sum_congr rfl fun e heT ↦ ?_
  by_cases hi : i ∈ e <;> simp only [hi, ↓reduceIte, zero_mul, one_mul]
  obtain ⟨a, b, hab, her⟩ := Finset.card_eq_two.mp
    (by rw [Finset.card_erase_of_mem hi, T.edge_card e heT])
  obtain ⟨hae, hia⟩ := mem_and_ne_of_erase_eq her (Finset.mem_insert_self a {b})
  obtain ⟨hbe, hib⟩ :=
    mem_and_ne_of_erase_eq her (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have hprod : ∀ u v, u < v → u ≠ i → v ≠ i → u ∈ e → v ∈ e →
      (∏ z ∈ e.erase i, x z) = x u * x v := fun u v huv hui hvi hue hve ↦ by
    have heruv : e.erase i = {u, v} := by
      ext z
      have hz1 : z ∈ e.erase i ↔ z = a ∨ z = b := by rw [her]; simp
      have hz2 : z ∈ ({u, v} : Finset (Fin N)) ↔ z = u ∨ z = v := by simp
      rw [hz1, hz2]
      have hu_ab : u = a ∨ u = b := by simpa [her] using Finset.mem_erase.mpr ⟨hui, hue⟩
      have hv_ab : v = a ∨ v = b := by simpa [her] using Finset.mem_erase.mpr ⟨hvi, hve⟩
      have huv_ne : u ≠ v := ne_of_lt huv
      rcases hu_ab with rfl | rfl <;> rcases hv_ab with rfl | rfl <;> tauto
    rw [heruv, Finset.prod_pair (ne_of_lt huv)]
  have hinner : ∀ u v (huv : u < v) (hui : u ≠ i) (hvi : v ≠ i) (hue : u ∈ e) (hve : v ∈ e),
      (∑ k : Fin N, ∑ l : Fin N with k < l,
        if k ≠ i ∧ l ≠ i then x k * x l * (if k ∈ e then 1 else 0) * (if l ∈ e then 1 else 0)
        else 0) = x u * x v := by
    intro u v huv hui hvi hue hve
    have huniq : ∀ k l : Fin N, (k < l ∧ (k ≠ i ∧ l ≠ i) ∧ k ∈ e ∧ l ∈ e) ↔ (k = u ∧ l = v) :=
      fun k l ↦ ⟨fun ⟨hkl, ⟨hki, hli⟩, hke, hle⟩ ↦ by
        have hk_uv : k = u ∨ k = v := by
          have : k ∈ e.erase i := Finset.mem_erase.mpr ⟨hki, hke⟩
          have hu_in : u ∈ e.erase i := Finset.mem_erase.mpr ⟨hui, hue⟩
          have hv_in : v ∈ e.erase i := Finset.mem_erase.mpr ⟨hvi, hve⟩
          rw [her] at this hu_in hv_in; simp at this hu_in hv_in; omega
        have hl_uv : l = u ∨ l = v := by
          have : l ∈ e.erase i := Finset.mem_erase.mpr ⟨hli, hle⟩
          have hu_in : u ∈ e.erase i := Finset.mem_erase.mpr ⟨hui, hue⟩
          have hv_in : v ∈ e.erase i := Finset.mem_erase.mpr ⟨hvi, hve⟩
          rw [her] at this hu_in hv_in; simp at this hu_in hv_in; omega
        omega, fun ⟨hk, hl⟩ ↦ ⟨hk ▸ hl ▸ huv, ⟨hk ▸ hui, hl ▸ hvi⟩, hk ▸ hue, hl ▸ hve⟩⟩
    rw [show (∑ k : Fin N, ∑ l : Fin N with k < l,
        if k ≠ i ∧ l ≠ i then x k * x l * (if k ∈ e then 1 else 0) * (if l ∈ e then 1 else 0)
        else 0) =
        ∑ p : Fin N × Fin N, if p.1 = u ∧ p.2 = v then x p.1 * x p.2 else 0 from by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hu' := huniq k l
      by_cases hc : k = u ∧ l = v
      · obtain ⟨rfl, rfl⟩ := hc
        simp [huv, hui, hvi, hue, hve]
      · simp only [hc, ↓reduceIte]
        split_ifs with hkl hne hke hle
        · exact absurd (hu'.mp ⟨hkl, hne, hke, hle⟩) hc
        all_goals simp]
    rw [Finset.sum_eq_single (u, v) (fun p _ hp ↦ by
      simp only [ite_eq_right_iff]
      exact fun ⟨h1, h2⟩ ↦ absurd (Prod.ext h1 h2) hp) (by simp)]
    simp
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rw [hprod a b hlt hia.symm hib.symm hae hbe, hinner a b hlt hia.symm hib.symm hae hbe]
  · rw [hprod b a hgt hib.symm hia.symm hbe hae, hinner b a hgt hib.symm hia.symm hbe hae]

private theorem sum_uniform4_filter_eq_incidence {N : ℕ}
    (S : TauCeti.UniformHypergraph 4 (Fin N)) (x : Fin N → ℝ) (i : Fin N) :
    (∑ e ∈ S.edges.filter (i ∈ ·), ∏ u ∈ e.erase i, x u) =
      ∑ j : S.edges, incidenceEntry S.edges i j *
        ∑ k : Fin N, ∑ l : Fin N with k < l, ∑ m : Fin N with l < m,
          if k ≠ i ∧ l ≠ i ∧ m ≠ i then
            x k * x l * x m * incidenceEntry S.edges k j *
              incidenceEntry S.edges l j * incidenceEntry S.edges m j
          else 0 := by
  simp only [incidenceEntry_apply]
  rw [Finset.sum_coe_sort S.edges (fun e ↦
    (if i ∈ e then (1 : ℝ) else 0) *
      ∑ k : Fin N, ∑ l : Fin N with k < l, ∑ m : Fin N with l < m,
        if k ≠ i ∧ l ≠ i ∧ m ≠ i then
          x k * x l * x m * (if k ∈ e then 1 else 0) *
            (if l ∈ e then 1 else 0) * (if m ∈ e then 1 else 0)
        else 0), Finset.sum_filter]
  refine Finset.sum_congr rfl fun e heS ↦ ?_
  by_cases hi : i ∈ e <;> simp only [hi, ↓reduceIte, zero_mul, one_mul]
  obtain ⟨a, b, c, hab, hac, hbc, herabc⟩ := Finset.card_eq_three.mp
    (by rw [Finset.card_erase_of_mem hi, S.edge_card e heS])
  obtain ⟨u, v, w, huv, hvw, her⟩ := exists_sorted_triple a b c hab hac hbc
  have heruvw : e.erase i = {u, v, w} := herabc.trans her
  obtain ⟨hue, hiu⟩ := mem_and_ne_of_erase_eq heruvw (Finset.mem_insert_self u {v, w})
  obtain ⟨hve, hiv⟩ :=
    mem_and_ne_of_erase_eq heruvw (Finset.mem_insert_of_mem (Finset.mem_insert_self v {w}))
  obtain ⟨hwe, hiw⟩ := mem_and_ne_of_erase_eq heruvw
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))
  rw [heruvw, Finset.prod_insert (by simp [ne_of_lt huv, ne_of_lt (huv.trans hvw)]),
    Finset.prod_pair (ne_of_lt hvw), ← mul_assoc]
  have huniq : ∀ k l m : Fin N,
      (k < l ∧ l < m ∧ (k ≠ i ∧ l ≠ i ∧ m ≠ i) ∧ k ∈ e ∧ l ∈ e ∧ m ∈ e) ↔
        (k = u ∧ l = v ∧ m = w) := fun k l m ↦ by
    refine ⟨fun ⟨hkl, hlm, ⟨hki, hli, hmi⟩, hke, hle, hme⟩ ↦ ?_,
      fun ⟨hk, hl, hm⟩ ↦ ⟨hk ▸ hl ▸ huv, hl ▸ hm ▸ hvw,
        ⟨hk ▸ hiu.symm, hl ▸ hiv.symm, hm ▸ hiw.symm⟩, hk ▸ hue, hl ▸ hve, hm ▸ hwe⟩⟩
    have hk_in : k ∈ ({u, v, w} : Finset (Fin N)) := heruvw ▸ Finset.mem_erase.mpr ⟨hki, hke⟩
    have hl_in : l ∈ ({u, v, w} : Finset (Fin N)) := heruvw ▸ Finset.mem_erase.mpr ⟨hli, hle⟩
    have hm_in : m ∈ ({u, v, w} : Finset (Fin N)) := heruvw ▸ Finset.mem_erase.mpr ⟨hmi, hme⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk_in hl_in hm_in
    omega
  symm
  have hinner_eq : ∀ k : Fin N,
      (∑ l : Fin N with k < l, ∑ m : Fin N with l < m,
        if k ≠ i ∧ l ≠ i ∧ m ≠ i then
          x k * x l * x m * (if k ∈ e then (1 : ℝ) else 0) *
            (if l ∈ e then 1 else 0) * (if m ∈ e then 1 else 0)
        else 0) =
      ∑ p : Fin N × Fin N,
        if k = u ∧ p.1 = v ∧ p.2 = w then x k * x p.1 * x p.2 else 0 := fun k ↦ by
    have hsp := Fintype.sum_prod_type (fun p : Fin N × Fin N ↦
      if k = u ∧ p.1 = v ∧ p.2 = w then x k * x p.1 * x p.2 else (0 : ℝ))
    rw [hsp]
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hkl : k < l
    · simp only [hkl, ↓reduceIte]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hu' := huniq k l m
      by_cases hc : k = u ∧ l = v ∧ m = w
      · obtain ⟨rfl, rfl, rfl⟩ := hc
        simp [hvw, hiu.symm, hiv.symm, hiw.symm, hue, hve, hwe]
      · simp only [hc, ↓reduceIte]
        split_ifs with hlm hne hke hle hme
        · exact absurd (hu'.mp ⟨hkl, hlm, hne, hke, hle, hme⟩) hc
        all_goals simp
    · simp only [hkl, ↓reduceIte]
      symm; refine Finset.sum_eq_zero fun m _ ↦ ?_
      simp only [ite_eq_right_iff]
      rintro ⟨rfl, rfl, rfl⟩
      exact absurd huv hkl
  simp_rw [hinner_eq]
  rw [show (∑ k : Fin N, ∑ p : Fin N × Fin N,
      if k = u ∧ p.1 = v ∧ p.2 = w then x k * x p.1 * x p.2 else 0) =
      ∑ t : Fin N × (Fin N × Fin N),
        if t.1 = u ∧ t.2.1 = v ∧ t.2.2 = w then x t.1 * x t.2.1 * x t.2.2 else 0 from
      (Fintype.sum_prod_type (fun t : Fin N × (Fin N × Fin N) ↦
        if t.1 = u ∧ t.2.1 = v ∧ t.2.2 = w then x t.1 * x t.2.1 * x t.2.2 else (0 : ℝ))).symm,
    Finset.sum_eq_single (u, (v, w)) (fun t _ ht ↦ by
      simp only [ite_eq_right_iff]
      exact fun ⟨h1, h2, h3⟩ ↦ absurd (Prod.ext h1 (Prod.ext h2 h3)) ht) (by simp)]
  simp

/-- Incidence-matrix ordered-sum representation of `hypergraphOrderIBMF` on `Fin N` for a
hypergraph whose hyperedges all have cardinality `2`, `3`, or `4`. -/
theorem hypergraphOrderIBMF_eq_incidence_sum {N : ℕ} (H : Hypergraph (Fin N))
    (hord : ∀ e ∈ E(H), e.ncard = 2 ∨ e.ncard = 3 ∨ e.ncard = 4)
    (τ : ℕ → ℝ) (γ : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    let E₂ := (uniformSubhypergraph H 2).edges
    let E₃ := (uniformSubhypergraph H 3).edges
    let E₄ := (uniformSubhypergraph H 4).edges
    hypergraphOrderIBMF H τ γ x i =
      τ 2 * (1 - x i) * (∑ j : E₂, incidenceEntry E₂ i j *
        ∑ k : Fin N with k ≠ i, x k * incidenceEntry E₂ k j) +
      τ 3 * (1 - x i) * (∑ j : E₃, incidenceEntry E₃ i j *
        ∑ k : Fin N, ∑ l : Fin N with k < l,
          if k ≠ i ∧ l ≠ i then x k * x l * incidenceEntry E₃ k j * incidenceEntry E₃ l j
          else 0) +
      τ 4 * (1 - x i) * (∑ j : E₄, incidenceEntry E₄ i j *
        ∑ k : Fin N, ∑ l : Fin N with k < l, ∑ m : Fin N with l < m,
          if k ≠ i ∧ l ≠ i ∧ m ≠ i then
            x k * x l * x m * incidenceEntry E₄ k j *
              incidenceEntry E₄ l j * incidenceEntry E₄ m j
          else 0) -
      γ * x i := by
  intro E₂ E₃ E₄
  rw [hypergraphOrderIBMF_eq_uniform_sums H hord τ γ x i,
    sum_uniform2_filter_eq_incidence (uniformSubhypergraph H 2) x i,
    sum_uniform3_filter_eq_incidence (uniformSubhypergraph H 3) x i,
    sum_uniform4_filter_eq_incidence (uniformSubhypergraph H 4) x i]
  ring

/-- Individual-based mean-field (IBMF) SIS vector field on the clique complex of a simple graph
`G`, with pairwise rate `τ₂`, triangle rate `τ₃`, 4-clique rate `τ₄`, and recovery rate `γ`. -/
@[expose] def cliqueComplexIBMF {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (τ₂ τ₃ τ₄ γ : ℝ) (x : V → ℝ) (i : V) : ℝ :=
  (1 - x i) * (τ₂ * (∑ e ∈ (G.cliqueFinset 2).filter (i ∈ ·), ∏ j ∈ e.erase i, x j) +
    τ₃ * (∑ e ∈ (G.cliqueFinset 3).filter (i ∈ ·), ∏ j ∈ e.erase i, x j) +
    τ₄ * (∑ e ∈ (G.cliqueFinset 4).filter (i ∈ ·), ∏ j ∈ e.erase i, x j)) - γ * x i

/-- Pointwise evaluation of `cliqueComplexIBMF`. -/
@[simp, grind =]
theorem cliqueComplexIBMF_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (τ₂ τ₃ τ₄ γ : ℝ) (x : V → ℝ) (i : V) :
    cliqueComplexIBMF G τ₂ τ₃ τ₄ γ x i =
      (1 - x i) * (τ₂ * (∑ e ∈ (G.cliqueFinset 2).filter (i ∈ ·), ∏ j ∈ e.erase i, x j) +
        τ₃ * (∑ e ∈ (G.cliqueFinset 3).filter (i ∈ ·), ∏ j ∈ e.erase i, x j) +
        τ₄ * (∑ e ∈ (G.cliqueFinset 4).filter (i ∈ ·), ∏ j ∈ e.erase i, x j)) - γ * x i := rfl

/-- Faces of cardinality `1 ≤ k ≤ 4` of the rank-4 `TauCeti.HypergraphComplex` associated with
`G.cliqueComplex` coincide with `G.cliqueFinset k`. -/
theorem faces_cliqueComplex_eq_cliqueFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    (TauCeti.HypergraphComplex.ofPreAbstractSimplicialComplex
      G.cliqueComplex.toPreAbstractSimplicialComplex (Set.toFinite _)).faces k hk4 =
      G.cliqueFinset k := by
  ext s
  rw [TauCeti.HypergraphComplex.mem_faces_ofPreAbstractSimplicialComplex,
    SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
  refine ⟨?_, fun ⟨hcl, hcard⟩ ↦
    ⟨Or.inr (SimpleGraph.mem_cliqueComplex_iff.mpr ⟨Finset.card_pos.mp (by omega), hcl⟩), hcard⟩⟩
  rintro ⟨rfl | hs, hcard⟩
  · simp only [card_empty] at hcard; omega
  · exact ⟨(SimpleGraph.mem_cliqueComplex_iff.mp hs).2, hcard⟩

/-- Equivalence between `cliqueComplexIBMF` on a simple graph `G` and `hypergraphOrderIBMF` on
the `Hypergraph V` associated with `G.cliqueComplex` when `τ 0 = 0` and `τ 1 = 0`. -/
theorem cliqueComplexIBMF_eq_generalIBMF {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℕ → ℝ) (h0 : τ 0 = 0) (h1 : τ 1 = 0)
    (γ : ℝ) (x : V → ℝ) (i : V) :
    let K := TauCeti.HypergraphComplex.ofPreAbstractSimplicialComplex (r := 4)
      G.cliqueComplex.toPreAbstractSimplicialComplex (Set.toFinite _)
    cliqueComplexIBMF G (τ 2) (τ 3) (τ 4) γ x i =
      hypergraphOrderIBMF (hypergraphComplexToHypergraph K) τ γ x i := by
  intro K
  rw [cliqueComplexIBMF_apply, hypergraphOrderIBMF, hypergraphGeneralIBMF_apply]
  set S := (hyperedgeFinset (hypergraphComplexToHypergraph K)).filter (i ∈ ·)
  have hmaps : ∀ e ∈ S, e.card ∈ Finset.Icc 0 4 := fun e he ↦ by
    simp only [S, Finset.mem_filter, mem_hyperedgeFinset,
      coe_mem_hypergraphComplexToHypergraph_edgeSet] at he
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, he.1.1⟩
  have hpart : (∑ e ∈ S, τ (e : Set V).ncard * ∏ j ∈ e.erase i, x j) =
      ∑ k ∈ Finset.Icc 0 4, ∑ e ∈ S.filter (·.card = k),
        τ (e : Set V).ncard * ∏ j ∈ e.erase i, x j :=
    (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  have hterm : ∀ k ∈ Finset.Icc 0 4,
      (∑ e ∈ S.filter (·.card = k), τ (e : Set V).ncard * ∏ j ∈ e.erase i, x j) =
        if 2 ≤ k then τ k * (∑ e ∈ (G.cliqueFinset k).filter (i ∈ ·), ∏ j ∈ e.erase i, x j)
        else 0 := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    by_cases hk2 : 2 ≤ k
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk2 h]
      have hf : S.filter (·.card = k) = (G.cliqueFinset k).filter (i ∈ ·) := by
        ext e
        simp only [S, Finset.mem_filter, mem_hyperedgeFinset,
          coe_mem_hypergraphComplexToHypergraph_edgeSet, and_assoc]
        rw [← faces_cliqueComplex_eq_cliqueFinset G k (by omega) hk.2]
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨_, he⟩, hi, rfl⟩
          exact ⟨he, hi⟩
        · rintro ⟨he, hi⟩
          have hcard : e.card = k := K.face_card k hk.2 e he
          exact ⟨⟨hcard ▸ hk.2, hcard.symm ▸ he⟩, hi, hcard⟩
      rw [hf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [Set.ncard_coe_finset, (SimpleGraph.mem_cliqueFinset_iff.mp
        (Finset.mem_filter.mp he).1).2]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk2]
      refine Finset.sum_eq_zero fun e he ↦ ?_
      rw [Finset.mem_filter] at he
      rcases he with ⟨_, rfl⟩
      obtain h01 : e.card = 0 ∨ e.card = 1 := by omega
      rcases h01 with hc | hc <;> simp [hc, h0, h1]
  rw [hpart, Finset.sum_congr rfl hterm, show Finset.Icc 0 4 = {0, 1, 2, 3, 4} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
    show ¬ (2 ≤ 0) by decide, show ¬ (2 ≤ 1) by decide, show (2 ≤ 2) by decide,
    show (2 ≤ 3) by decide, show (2 ≤ 4) by decide, ↓reduceIte, zero_add, add_assoc]

private theorem sum_twoClique_filter_eq {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (x : Fin N → ℝ) (i : Fin N) :
    (∑ e ∈ (G.cliqueFinset 2).filter (i ∈ ·), ∏ j ∈ e.erase i, x j) =
      ∑ j : Fin N, G.adjMatrix ℝ i j * x j := by
  rw [show (∑ j : Fin N, G.adjMatrix ℝ i j * x j) = ∑ j ∈ Finset.univ.filter (G.Adj i), x j from by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hadj : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, hadj]]
  symm; refine Finset.sum_bij (fun j _ ↦ ({i, j} : Finset (Fin N)))
    (fun j hj ↦ Finset.mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr
      ⟨by rw [Finset.coe_pair]
          exact SimpleGraph.isClique_pair.mpr fun _ ↦ (Finset.mem_filter.mp hj).2,
       Finset.card_pair (G.ne_of_adj (Finset.mem_filter.mp hj).2)⟩, by simp⟩)
    (fun j₁ hj₁ j₂ hj₂ h ↦ by
      have hi1 : i ∉ ({j₁} : Finset (Fin N)) := by
        simp [G.ne_of_adj (Finset.mem_filter.mp hj₁).2]
      have hi2 : i ∉ ({j₂} : Finset (Fin N)) := by
        simp [G.ne_of_adj (Finset.mem_filter.mp hj₂).2]
      have hsing : ({j₁} : Finset (Fin N)) = {j₂} := by
        have h' := congrArg (fun s ↦ Finset.erase s i) h
        rwa [Finset.erase_insert hi1, Finset.erase_insert hi2] at h'
      exact Finset.singleton_injective hsing)
    (fun e he ↦ by
      rcases Finset.mem_filter.mp he with ⟨hc, hi⟩
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp
        (by rw [Finset.card_erase_of_mem hi, (SimpleGraph.mem_cliqueFinset_iff.mp hc).2])
      obtain ⟨hje, hij⟩ := mem_and_ne_of_erase_eq hj (Finset.mem_singleton_self j)
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        (SimpleGraph.mem_cliqueFinset_iff.mp hc).1 hi hje hij⟩,
        by rw [← Finset.insert_erase hi, hj]⟩)
    (fun j hj ↦ by
      rw [Finset.erase_insert (by simp [G.ne_of_adj (Finset.mem_filter.mp hj).2]),
        Finset.prod_singleton])

private theorem sum_threeClique_filter_eq {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (x : Fin N → ℝ) (i : Fin N) :
    (∑ e ∈ (G.cliqueFinset 3).filter (i ∈ ·), ∏ u ∈ e.erase i, x u) =
      ∑ j : Fin N, ∑ k : Fin N with j < k,
        G.adjMatrix ℝ i j * G.adjMatrix ℝ i k * G.adjMatrix ℝ j k * (x j * x k) := by
  let S : Finset (Fin N × Fin N) :=
    Finset.univ.filter (fun p ↦ p.1 < p.2 ∧ G.Adj i p.1 ∧ G.Adj i p.2 ∧ G.Adj p.1 p.2)
  rw [show (∑ j : Fin N, ∑ k : Fin N with j < k,
      G.adjMatrix ℝ i j * G.adjMatrix ℝ i k * G.adjMatrix ℝ j k * (x j * x k)) =
      ∑ p ∈ S, x p.1 * x p.2 from by
    symm; rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hjk : j < k <;> by_cases hij : G.Adj i j <;>
      by_cases hik : G.Adj i k <;> by_cases hadj : G.Adj j k <;>
      simp [SimpleGraph.adjMatrix_apply, hjk, hij, hik, hadj]]
  symm; refine Finset.sum_bij (fun p _ ↦ ({i, p.1, p.2} : Finset (Fin N)))
    (fun p hp ↦ by
      rcases (Finset.mem_filter.mp hp).2 with ⟨hjk, hij, hik, hadj⟩
      exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr
        ⟨(SimpleGraph.is3Clique_triple_iff.mpr ⟨hij, hik, hadj⟩).isClique,
         by rw [Finset.card_insert_of_notMem (by simp [G.ne_of_adj hij, G.ne_of_adj hik]),
           Finset.card_pair (ne_of_lt hjk)]⟩, by simp⟩)
    (fun p hp q hq hpq ↦ by
      rcases (Finset.mem_filter.mp hp).2 with ⟨hpjk, hpij, hpik, _⟩
      rcases (Finset.mem_filter.mp hq).2 with ⟨hqjk, hqij, hqik, _⟩
      have hp_not : i ∉ ({p.1, p.2} : Finset (Fin N)) := by
        simp [G.ne_of_adj hpij, G.ne_of_adj hpik]
      have hq_not : i ∉ ({q.1, q.2} : Finset (Fin N)) := by
        simp [G.ne_of_adj hqij, G.ne_of_adj hqik]
      have her_eq : ({p.1, p.2} : Finset (Fin N)) = {q.1, q.2} := by
        have h' := congrArg (fun s ↦ Finset.erase s i) hpq
        rwa [Finset.erase_insert hp_not, Finset.erase_insert hq_not] at h'
      obtain ⟨h1, h2⟩ := pair_eq_pair_of_lt hpjk hqjk her_eq
      exact Prod.ext h1 h2)
    (fun e he ↦ by
      rcases Finset.mem_filter.mp he with ⟨hc, hi⟩
      obtain ⟨a, b, hab, herab⟩ := Finset.card_eq_two.mp
        (by rw [Finset.card_erase_of_mem hi, (SimpleGraph.mem_cliqueFinset_iff.mp hc).2])
      obtain ⟨hae, hia⟩ := mem_and_ne_of_erase_eq herab (Finset.mem_insert_self a {b})
      obtain ⟨hbe, hib⟩ :=
        mem_and_ne_of_erase_eq herab (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt,
          (SimpleGraph.mem_cliqueFinset_iff.mp hc).1 hi hae hia,
          (SimpleGraph.mem_cliqueFinset_iff.mp hc).1 hi hbe hib,
          (SimpleGraph.mem_cliqueFinset_iff.mp hc).1 hae hbe hab⟩,
          by rw [← Finset.insert_erase hi, herab]⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt,
          (SimpleGraph.mem_cliqueFinset_iff.mp hc).1 hi hbe hib,
          (SimpleGraph.mem_cliqueFinset_iff.mp hc).1 hi hae hia,
          (SimpleGraph.mem_cliqueFinset_iff.mp hc).1 hbe hae hab.symm⟩,
          by rw [← Finset.insert_erase hi, herab, Finset.pair_comm]⟩)
    (fun p hp ↦ by
      rcases (Finset.mem_filter.mp hp).2 with ⟨hjk, hij, hik, _⟩
      rw [Finset.erase_insert (by simp [G.ne_of_adj hij, G.ne_of_adj hik]),
        Finset.prod_pair (ne_of_lt hjk)])

private theorem sum_fourClique_filter_eq {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (x : Fin N → ℝ) (i : Fin N) :
    (∑ e ∈ (G.cliqueFinset 4).filter (i ∈ ·), ∏ u ∈ e.erase i, x u) =
      ∑ j : Fin N, ∑ k : Fin N with j < k, ∑ l : Fin N with k < l,
        G.adjMatrix ℝ i j * G.adjMatrix ℝ i k * G.adjMatrix ℝ i l *
          G.adjMatrix ℝ j k * G.adjMatrix ℝ j l * G.adjMatrix ℝ k l * (x j * x k * x l) := by
  let S : Finset (Fin N × Fin N × Fin N) := Finset.univ.filter (fun t ↦ t.1 < t.2.1 ∧
    t.2.1 < t.2.2 ∧ G.Adj i t.1 ∧ G.Adj i t.2.1 ∧ G.Adj i t.2.2 ∧
      G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2)
  rw [show (∑ j : Fin N, ∑ k : Fin N with j < k, ∑ l : Fin N with k < l,
      G.adjMatrix ℝ i j * G.adjMatrix ℝ i k * G.adjMatrix ℝ i l *
        G.adjMatrix ℝ j k * G.adjMatrix ℝ j l * G.adjMatrix ℝ k l * (x j * x k * x l)) =
      ∑ t ∈ S, x t.1 * x t.2.1 * x t.2.2 from by
    rw [Finset.sum_filter, ← @Finset.univ_product_univ (Fin N) (Fin N × Fin N), Finset.sum_product]
    simp only [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← @Finset.univ_product_univ (Fin N) (Fin N), Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hjk : j < k
    · simp only [hjk, ↓reduceIte]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hkl : k < l <;> by_cases hij : G.Adj i j <;> by_cases hik : G.Adj i k <;>
        by_cases hil : G.Adj i l <;> by_cases hadj1 : G.Adj j k <;>
        by_cases hadj2 : G.Adj j l <;> by_cases hadj3 : G.Adj k l <;>
        simp [SimpleGraph.adjMatrix_apply, hkl, hij, hik, hil, hadj1, hadj2, hadj3]
    · simp [hjk]]
  symm; refine Finset.sum_bij (fun t _ ↦ ({i, t.1, t.2.1, t.2.2} : Finset (Fin N)))
    (fun t ht ↦ by
      rcases (Finset.mem_filter.mp ht).2 with ⟨hjk, hkl, hij, hik, hil, hadj1, hadj2, hadj3⟩
      refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩, by simp⟩
      · rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton,
          SimpleGraph.isClique_insert]
        exact ⟨SimpleGraph.isClique_insert.mpr ⟨SimpleGraph.isClique_pair.mpr (fun _ ↦ hadj3),
          fun u hu _ ↦ by rcases hu with rfl | rfl <;> assumption⟩,
          fun u hu _ ↦ by rcases hu with rfl | rfl | rfl <;> assumption⟩
      · rw [Finset.card_insert_of_notMem
            (by simp [G.ne_of_adj hij, G.ne_of_adj hik, G.ne_of_adj hil]),
          Finset.card_insert_of_notMem (by simp [ne_of_lt hjk, ne_of_lt (hjk.trans hkl)]),
          Finset.card_pair (ne_of_lt hkl)])
    (fun t ht s hs hts ↦ by
      rcases (Finset.mem_filter.mp ht).2 with ⟨htjk, htkl, htij, htik, htil, _⟩
      rcases (Finset.mem_filter.mp hs).2 with ⟨hsjk, hskl, hsij, hsik, hsil, _⟩
      have ht_not : i ∉ ({t.1, t.2.1, t.2.2} : Finset (Fin N)) := by
        simp [G.ne_of_adj htij, G.ne_of_adj htik, G.ne_of_adj htil]
      have hs_not : i ∉ ({s.1, s.2.1, s.2.2} : Finset (Fin N)) := by
        simp [G.ne_of_adj hsij, G.ne_of_adj hsik, G.ne_of_adj hsil]
      have her_eq : ({t.1, t.2.1, t.2.2} : Finset (Fin N)) = {s.1, s.2.1, s.2.2} := by
        have h' := congrArg (fun u ↦ Finset.erase u i) hts
        rwa [Finset.erase_insert ht_not, Finset.erase_insert hs_not] at h'
      obtain ⟨h1, h2, h3⟩ := triple_eq_triple_of_lt htjk htkl hsjk hskl her_eq
      exact Prod.ext h1 (Prod.ext h2 h3))
    (fun e he ↦ by
      rcases Finset.mem_filter.mp he with ⟨hc, hi⟩
      obtain ⟨a, b, c, hab, hac, hbc, herabc⟩ := Finset.card_eq_three.mp
        (by rw [Finset.card_erase_of_mem hi, (SimpleGraph.mem_cliqueFinset_iff.mp hc).2])
      obtain ⟨j, k, l, hjk, hkl, hsort⟩ := exists_sorted_triple a b c hab hac hbc
      have herjkl : e.erase i = {j, k, l} := herabc.trans hsort
      obtain ⟨hje, hij⟩ := mem_and_ne_of_erase_eq herjkl (Finset.mem_insert_self j {k, l})
      obtain ⟨hke, hik⟩ :=
        mem_and_ne_of_erase_eq herjkl (Finset.mem_insert_of_mem (Finset.mem_insert_self k {l}))
      obtain ⟨hle, hil⟩ := mem_and_ne_of_erase_eq herjkl
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self l)))
      have hcl := (SimpleGraph.mem_cliqueFinset_iff.mp hc).1
      exact ⟨(j, k, l), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk, hkl,
        hcl hi hje hij, hcl hi hke hik, hcl hi hle hil,
        hcl hje hke (ne_of_lt hjk), hcl hje hle (ne_of_lt (hjk.trans hkl)),
        hcl hke hle (ne_of_lt hkl)⟩, by rw [← Finset.insert_erase hi, herjkl]⟩)
    (fun t ht ↦ by
      rcases (Finset.mem_filter.mp ht).2 with ⟨hjk, hkl, hij, hik, hil, _⟩
      rw [Finset.erase_insert (by simp [G.ne_of_adj hij, G.ne_of_adj hik, G.ne_of_adj hil]),
        Finset.prod_insert (by simp [ne_of_lt hjk, ne_of_lt (hjk.trans hkl)]),
        Finset.prod_pair (ne_of_lt hkl)]; ring)

/-- Ordered-sum representation of `cliqueComplexIBMF` on `Fin N` in terms of the adjacency matrix
`G.adjMatrix ℝ`. -/
theorem cliqueComplexIBMF_eq_ordered_sum {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (τ₂ τ₃ τ₄ γ : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    cliqueComplexIBMF G τ₂ τ₃ τ₄ γ x i =
      τ₂ * (1 - x i) * (∑ j : Fin N, G.adjMatrix ℝ i j * x j) +
      τ₃ * (1 - x i) * (∑ j : Fin N, ∑ k : Fin N with j < k,
        G.adjMatrix ℝ i j * G.adjMatrix ℝ i k * G.adjMatrix ℝ j k * (x j * x k)) +
      τ₄ * (1 - x i) * (∑ j : Fin N, ∑ k : Fin N with j < k, ∑ l : Fin N with k < l,
        G.adjMatrix ℝ i j * G.adjMatrix ℝ i k * G.adjMatrix ℝ i l *
          G.adjMatrix ℝ j k * G.adjMatrix ℝ j l * G.adjMatrix ℝ k l * (x j * x k * x l)) -
      γ * x i := by
  rw [cliqueComplexIBMF_apply, sum_twoClique_filter_eq, sum_threeClique_filter_eq,
    sum_fourClique_filter_eq]; ring

/-! ### 2. Reduced 1-Population, 2-Population, and Multi-Population Vector Fields -/

/-- General one-population polynomial SIS vector field of maximal interaction order `Q + 1`. -/
@[expose] def onePopPolyField (Q : ℕ) (C : ℕ → ℝ) (γ y : ℝ) : ℝ :=
  (1 - y) * (∑ q ∈ Finset.Icc 1 Q, C (q + 1) * y ^ q) - γ * y

/-- Pointwise evaluation of `onePopPolyField`. -/
@[simp, grind =]
theorem onePopPolyField_apply (Q : ℕ) (C : ℕ → ℝ) (γ y : ℝ) :
    onePopPolyField Q C γ y = (1 - y) * (∑ q ∈ Finset.Icc 1 Q, C (q + 1) * y ^ q) - γ * y := rfl

/-- Reduced one-population quartic SIS vector field up to four-body interactions. -/
@[expose] def onePopQuarticField (τ d β r δ q γ y : ℝ) : ℝ :=
  τ * d * (1 - y) * y + β * r * (1 - y) * y ^ 2 + δ * q * (1 - y) * y ^ 3 - γ * y

/-- Pointwise evaluation of `onePopQuarticField`. -/
@[simp, grind =]
theorem onePopQuarticField_apply (τ d β r δ q γ y : ℝ) :
    onePopQuarticField τ d β r δ q γ y =
      τ * d * (1 - y) * y + β * r * (1 - y) * y ^ 2 + δ * q * (1 - y) * y ^ 3 - γ * y := rfl

/-- Homogeneous simplicial contagion vector field with recovery rate `μ`, order-`ω` transmission
rates `β ω`, and generalized degrees `k ω`. -/
@[expose] def modelAField (L : ℕ) (β k : ℕ → ℝ) (μ y : ℝ) : ℝ :=
  -μ * y + ∑ ω ∈ Finset.Icc 1 L, β ω * k ω * y ^ ω * (1 - y)

/-- Pointwise evaluation of `modelAField`. -/
@[simp, grind =]
theorem modelAField_apply (L : ℕ) (β k : ℕ → ℝ) (μ y : ℝ) :
    modelAField L β k μ y = -μ * y + ∑ ω ∈ Finset.Icc 1 L, β ω * k ω * y ^ ω * (1 - y) := rfl

/-- Rescaled pairwise-plus-triangle contagion vector field with unit recovery rate, pairwise
factor `lam * βeff`, and three-body factor `γeff * βeff`. -/
@[expose] def modelBField (lam γeff βeff y : ℝ) : ℝ :=
  -y + lam * βeff * (1 - y) * y + γeff * βeff * (1 - y) * y ^ 2

/-- Pointwise evaluation of `modelBField`. -/
@[simp, grind =]
theorem modelBField_apply (lam γeff βeff y : ℝ) :
    modelBField lam γeff βeff y =
      -y + lam * βeff * (1 - y) * y + γeff * βeff * (1 - y) * y ^ 2 := rfl

/-- Factorial-normalized higher-order SIS contagion vector field up to order `M + 1` with
coefficients `s i / i!` and recovery rate `γ`. -/
@[expose] noncomputable def modelCField (M : ℕ) (s : ℕ → ℝ) (γ y : ℝ) : ℝ :=
  -γ * y + ∑ i ∈ Finset.Icc 1 M, (s i / (Nat.factorial i : ℝ)) * (1 - y) * y ^ i

/-- Pointwise evaluation of `modelCField`. -/
@[simp, grind =]
theorem modelCField_apply (M : ℕ) (s : ℕ → ℝ) (γ y : ℝ) :
    modelCField M s γ y =
      -γ * y + ∑ i ∈ Finset.Icc 1 M, (s i / (Nat.factorial i : ℝ)) * (1 - y) * y ^ i := rfl

/-- General `M`-population polynomial SIS vector field of maximal multi-index degree `L`. -/
@[expose] def multiPopPolyField (M L : ℕ) (C : Fin M → (Fin M → ℕ) → ℝ) (γ : ℝ)
    (y : Fin M → ℝ) (m : Fin M) : ℝ :=
  (∑ n ∈ (Fintype.piFinset fun _ : Fin M ↦ Finset.range (L + 1)).filter
    (fun n ↦ (∑ k : Fin M, n k) ≤ L), C m n * ∏ k : Fin M, y k ^ n k) - γ * y m

/-- Pointwise evaluation of `multiPopPolyField`. -/
@[simp, grind =]
theorem multiPopPolyField_apply (M L : ℕ) (C : Fin M → (Fin M → ℕ) → ℝ) (γ : ℝ)
    (y : Fin M → ℝ) (m : Fin M) :
    multiPopPolyField M L C γ y m =
      (∑ n ∈ (Fintype.piFinset fun _ : Fin M ↦ Finset.range (L + 1)).filter
        (fun n ↦ (∑ k : Fin M, n k) ≤ L), C m n * ∏ k : Fin M, y k ^ n k) - γ * y m := rfl

/-- General `ℤ₂`-symmetric cubic two-population polynomial vector field. -/
@[expose] def symmTwoPopPolyField (C₁ C₁' C₂ C₂' C₃ : ℝ) (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![C₁ * y 0 + C₁' * y 1 + C₂ * (y 0) ^ 2 + C₂' * y 0 * y 1 + C₃ * (y 0) ^ 3,
    C₁ * y 1 + C₁' * y 0 + C₂ * (y 1) ^ 2 + C₂' * y 1 * y 0 + C₃ * (y 1) ^ 3]

/-- Pointwise evaluation of `symmTwoPopPolyField`. -/
@[simp, grind =]
theorem symmTwoPopPolyField_apply (C₁ C₁' C₂ C₂' C₃ : ℝ) (y : Fin 2 → ℝ) :
    symmTwoPopPolyField C₁ C₁' C₂ C₂' C₃ y =
      ![C₁ * y 0 + C₁' * y 1 + C₂ * (y 0) ^ 2 + C₂' * y 0 * y 1 + C₃ * (y 0) ^ 3,
        C₁ * y 1 + C₁' * y 0 + C₂ * (y 1) ^ 2 + C₂' * y 1 * y 0 + C₃ * (y 1) ^ 3] := rfl

/-- Symmetric `2 × 2` Jacobian matrix `A^Δ` of `symmTwoPopPolyField` along the synchrony diagonal
`(y, y)`. -/
@[expose] def symmTwoPopPolyDiagJacobian (C₁ C₁' C₂ C₂' C₃ y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = j then C₁ + 2 * C₂ * y + C₂' * y + 3 * C₃ * y ^ 2 else C₁' + C₂' * y

/-- Entrywise evaluation of `symmTwoPopPolyDiagJacobian`. -/
@[simp, grind =]
theorem symmTwoPopPolyDiagJacobian_apply (C₁ C₁' C₂ C₂' C₃ y : ℝ) (i j : Fin 2) :
    symmTwoPopPolyDiagJacobian C₁ C₁' C₂ C₂' C₃ y i j =
      if i = j then C₁ + 2 * C₂ * y + C₂' * y + 3 * C₃ * y ^ 2 else C₁' + C₂' * y := rfl

/-- Total expected number of infected nodes `I = N₁ y₁ + N₂ y₂` in a two-population model. -/
@[expose] def twoPopTotalInfected (N₁ N₂ : ℕ) (y : Fin 2 → ℝ) : ℝ := (N₁ : ℝ) * y 0 + (N₂ : ℝ) * y 1

/-- Pointwise evaluation of `twoPopTotalInfected`. -/
@[simp, grind =]
theorem twoPopTotalInfected_apply (N₁ N₂ : ℕ) (y : Fin 2 → ℝ) :
    twoPopTotalInfected N₁ N₂ y = (N₁ : ℝ) * y 0 + (N₂ : ℝ) * y 1 := rfl

/-- Telescoping polynomial expansion of `onePopPolyField` for `1 ≤ Q`. -/
theorem onePopPolyField_eq_telescoping (Q : ℕ) (hQ : 1 ≤ Q) (C : ℕ → ℝ) (γ y : ℝ) :
    onePopPolyField Q C γ y =
      (C 2 - γ) * y + (∑ q ∈ Finset.Icc 2 Q, (C (q + 1) - C q) * y ^ q) -
        C (Q + 1) * y ^ (Q + 1) := by
  rw [onePopPolyField_apply, show (1 - y) * (∑ q ∈ Finset.Icc 1 Q, C (q + 1) * y ^ q) =
      (∑ q ∈ Finset.Icc 1 Q, C (q + 1) * y ^ q) - ∑ q ∈ Finset.Icc 2 (Q + 1), C q * y ^ q from by
    rw [sub_mul, one_mul, Finset.mul_sum]; congr 1
    exact Finset.sum_bij (fun q _ ↦ q + 1) (fun q hq ↦ by rw [Finset.mem_Icc] at hq ⊢; omega)
      (fun _ _ _ _ h ↦ by omega) (fun q hq ↦ ⟨q - 1, Finset.mem_Icc.mpr
        ⟨by rw [Finset.mem_Icc] at hq; omega, by rw [Finset.mem_Icc] at hq; omega⟩,
        by rw [Finset.mem_Icc] at hq; omega⟩) fun _ _ ↦ by ring,
    show Finset.Icc 1 Q = insert 1 (Finset.Icc 2 Q) from by ext; simp; omega,
    Finset.sum_insert (by simp),
    show Finset.Icc 2 (Q + 1) = insert (Q + 1) (Finset.Icc 2 Q) from by ext; simp; omega,
    Finset.sum_insert (by simp)]
  simp only [pow_one]
  calc C 2 * y + ∑ q ∈ Finset.Icc 2 Q, C (q + 1) * y ^ q -
        (C (Q + 1) * y ^ (Q + 1) + ∑ q ∈ Finset.Icc 2 Q, C q * y ^ q) - γ * y
      = (C 2 - γ) * y + (∑ q ∈ Finset.Icc 2 Q, C (q + 1) * y ^ q -
          ∑ q ∈ Finset.Icc 2 Q, C q * y ^ q) - C (Q + 1) * y ^ (Q + 1) := by ring
    _ = (C 2 - γ) * y + (∑ q ∈ Finset.Icc 2 Q, (C (q + 1) - C q) * y ^ q) -
          C (Q + 1) * y ^ (Q + 1) := by
      rw [← Finset.sum_sub_distrib]
      refine congrArg (fun s ↦ (C 2 - γ) * y + s - C (Q + 1) * y ^ (Q + 1))
        (Finset.sum_congr rfl fun q _ ↦ by ring)

/-- `onePopQuarticField` is the `Q = 3` case of `onePopPolyField`. -/
theorem onePopQuarticField_eq_onePopPolyField (τ d β r δ q γ y : ℝ) :
    onePopQuarticField τ d β r δ q γ y = onePopPolyField 3
      (fun n ↦ match n with | 2 => τ * d | 3 => β * r | 4 => δ * q | _ => 0) γ y := by
  rw [onePopQuarticField_apply, onePopPolyField_apply, show Finset.Icc 1 3 = {1, 2, 3} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]; ring

/-- Expanded degree-4 polynomial form of `onePopQuarticField`. -/
theorem onePopQuarticField_eq_expanded (τ d β r δ q γ y : ℝ) :
    onePopQuarticField τ d β r δ q γ y = (τ * d - γ) * y + (β * r - τ * d) * y ^ 2 +
      (δ * q - β * r) * y ^ 3 - δ * q * y ^ 4 := by rw [onePopQuarticField_apply]; ring

/-- Direct identification of `onePopQuarticField` with `quarticField`. -/
theorem onePopQuarticField_eq_quarticField (τ d β r δ q γ y : ℝ) :
    onePopQuarticField τ d β r δ q γ y = quarticField (τ * d) (β * r) (δ * q) γ y := by
  rw [onePopQuarticField_apply, quarticField_apply]; ring

/-- Without four-body interactions (`δ * q = 0`), `onePopQuarticField` reduces to `cubicField`. -/
theorem onePopQuarticField_zero_fourBody_eq_cubicField (τ d β r γ y : ℝ) :
    onePopQuarticField τ d β r 0 0 γ y = cubicField (τ * d) (β * r) γ y := by
  rw [onePopQuarticField_apply, cubicField_apply]; ring

/-- `modelAField` is a special case of `onePopPolyField` with `C (ω + 1) = β ω * k ω`. -/
theorem modelAField_eq_onePopPolyField (L : ℕ) (β k : ℕ → ℝ) (μ y : ℝ) :
    modelAField L β k μ y = onePopPolyField L (fun q ↦ β (q - 1) * k (q - 1)) μ y := by
  rw [modelAField_apply, onePopPolyField_apply, Finset.mul_sum, add_comm, sub_eq_add_neg]
  congr 1; · refine Finset.sum_congr rfl fun ω _ ↦ ?_; simp only [Nat.add_sub_cancel]; ring
  · ring

/-- `modelBField` is a special case of `onePopPolyField` with `Q = 2` and recovery rate `1`. -/
theorem modelBField_eq_onePopPolyField (lam γeff βeff y : ℝ) :
    modelBField lam γeff βeff y = onePopPolyField 2
      (fun q ↦ match q with | 2 => lam * βeff | 3 => γeff * βeff | _ => 0) 1 y := by
  rw [modelBField_apply, onePopPolyField_apply, show Finset.Icc 1 2 = {1, 2} by decide]
  simp only [Finset.sum_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true,
    Finset.sum_singleton]; ring

/-- `modelCField` is a special case of `onePopPolyField` with `C (i + 1) = s i / i!`. -/
theorem modelCField_eq_onePopPolyField (M : ℕ) (s : ℕ → ℝ) (γ y : ℝ) :
    modelCField M s γ y =
      onePopPolyField M (fun q ↦ s (q - 1) / (Nat.factorial (q - 1) : ℝ)) γ y := by
  rw [modelCField_apply, onePopPolyField_apply, Finset.mul_sum, add_comm, sub_eq_add_neg]
  congr 1; · refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [Nat.add_sub_cancel]; ring
  · ring

/-- For `M = 2`, `modelCField` coincides with `cubicField (s 1) (s 2 / 2) γ`. -/
theorem modelCField_two_eq_cubicField (s : ℕ → ℝ) (γ y : ℝ) :
    modelCField 2 s γ y = cubicField (s 1) (s 2 / 2) γ y := by
  rw [modelCField_apply, show Finset.Icc 1 2 = {1, 2} by decide]
  simp only [Finset.sum_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true,
    Finset.sum_singleton, cubicField_apply, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
    Nat.cast_ofNat, div_one, pow_one]
  ring

/-- Expanded degree-4 polynomial form of `modelAField` for `L = 3` (Table 1, row A). -/
theorem modelAField_three_eq_expanded (β k : ℕ → ℝ) (μ y : ℝ) :
    modelAField 3 β k μ y =
      (β 1 * k 1 - μ) * y + (β 2 * k 2 - β 1 * k 1) * y ^ 2 +
        (β 3 * k 3 - β 2 * k 2) * y ^ 3 - β 3 * k 3 * y ^ 4 := by
  rw [modelAField_apply, show Finset.Icc 1 3 = {1, 2, 3} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
  ring

/-- Expanded degree-3 polynomial form of `modelBField`, with linear coefficient `lam * βeff - 1`
(repairing `βeff - 1` in Table 1, row B). -/
theorem modelBField_eq_expanded (lam γeff βeff y : ℝ) :
    modelBField lam γeff βeff y =
      (lam * βeff - 1) * y + (γeff * βeff - lam * βeff) * y ^ 2 - γeff * βeff * y ^ 3 := by
  rw [modelBField_apply]; ring

/-- Explicit counterexample at `lam = 2, γeff = 1, βeff = 1, y = 1 / 2` showing
`modelBField 2 1 1 (1 / 2) = 1 / 8 ≠ -3 / 8`, refuting the omitted `lam` factor in the `y¹`
column (`β_eff - 1`) of Table 1, row B. -/
theorem modelBField_table1_counterexample :
    modelBField 2 1 1 (1 / 2) = 1 / 8 ∧
      modelBField 2 1 1 (1 / 2) ≠
        ((1 : ℝ) - 1) * (1 / 2) + (1 * 1 - 2 * 1) * (1 / 2) ^ 2 - 1 * 1 * (1 / 2) ^ 3 := by
  rw [modelBField_apply]; norm_num

/-- Expanded polynomial forms of `modelCField` for `M = 2` (cubic) and `M = 3` (quartic),
matching both options in Table 1, row C. -/
theorem modelCField_three_eq_expanded (s : ℕ → ℝ) (γ y : ℝ) :
    modelCField 2 s γ y =
      (s 1 - γ) * y + (s 2 / 2 - s 1) * y ^ 2 - (s 2 / 2) * y ^ 3 ∧
    modelCField 3 s γ y =
      (s 1 - γ) * y + (s 2 / 2 - s 1) * y ^ 2 + (s 3 / 6 - s 2 / 2) * y ^ 3 -
        (s 3 / 6) * y ^ 4 := by
  refine ⟨?_, ?_⟩
  · rw [modelCField_two_eq_cubicField, cubicField_apply]
  · rw [modelCField_apply, show Finset.Icc 1 3 = {1, 2, 3} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
    norm_num [Nat.factorial]
    ring

/-- Equality between `asymmTwoPopField` and `twoPopField` for all parameters. -/
theorem asymmTwoPopField_eq_twoPopField (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ : ℝ) :
    asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ = twoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ := by
  ext y i; fin_cases i <;> rfl

/-- Equality between `asymmTwoPopJacobian` and `twoPopJacobian` for all parameters. -/
theorem asymmTwoPopJacobian_eq_twoPopJacobian (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ : ℝ) :
    asymmTwoPopJacobian d₁ d₂ d₃ d₄ h₁ h₂ γ β τ = twoPopJacobian d₁ d₂ d₃ d₄ h₁ h₂ γ β τ := by
  ext y i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Specialization of `multiPopPolyField` at `M = 1, L = 3` to `cubicField`. -/
theorem cubicField_eq_multiPopPolyField (C₂ C₃ γ y : ℝ) :
    cubicField C₂ C₃ γ y = multiPopPolyField 1 3
      (fun _ n ↦ match n 0 with | 1 => C₂ | 2 => C₃ - C₂ | 3 => -C₃ | _ => 0)
      γ (fun _ ↦ y) 0 := by
  rw [cubicField_apply, multiPopPolyField_apply]
  have hset : (Fintype.piFinset fun _ : Fin 1 ↦ Finset.range 4).filter
      (fun n ↦ (∑ k : Fin 1, n k) ≤ 3) =
      {fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ 3} := by decide
  rw [hset]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    show ¬ ((fun _ : Fin 1 ↦ (0 : ℕ)) = fun _ ↦ 1) by decide,
    show ¬ ((fun _ : Fin 1 ↦ (0 : ℕ)) = fun _ ↦ 2) by decide,
    show ¬ ((fun _ : Fin 1 ↦ (0 : ℕ)) = fun _ ↦ 3) by decide,
    show ¬ ((fun _ : Fin 1 ↦ (1 : ℕ)) = fun _ ↦ 2) by decide,
    show ¬ ((fun _ : Fin 1 ↦ (1 : ℕ)) = fun _ ↦ 3) by decide,
    show ¬ ((fun _ : Fin 1 ↦ (2 : ℕ)) = fun _ ↦ 3) by decide,
    or_self, not_false_eq_true, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
  ring

/-- Specialization of `multiPopPolyField` at `M = 2, L = 3` to `twoPopField`. -/
theorem twoPopField_eq_multiPopPolyField (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ : ℝ) (y : Fin 2 → ℝ) (m : Fin 2) :
    twoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ y m = multiPopPolyField 2 3
      (fun i n ↦
        if i = 0 then
          match n 0, n 1 with
          | 1, 0 => τ * d₁
          | 0, 1 => τ * d₂
          | 2, 0 => β * h₁ - τ * d₁
          | 1, 1 => -τ * d₂
          | 3, 0 => -β * h₁
          | _, _ => 0
        else
          match n 0, n 1 with
          | 1, 0 => τ * d₃
          | 0, 1 => τ * d₄
          | 0, 2 => β * h₂ - τ * d₄
          | 1, 1 => -τ * d₃
          | 0, 3 => -β * h₂
          | _, _ => 0)
      γ y m := by
  rw [multiPopPolyField_apply]
  have hset : (Fintype.piFinset fun _ : Fin 2 ↦ Finset.range 4).filter
      (fun n ↦ (∑ k : Fin 2, n k) ≤ 3) =
      {![0, 0], ![1, 0], ![0, 1], ![2, 0], ![1, 1], ![0, 2], ![3, 0], ![2, 1], ![1, 2],
        ![0, 3]} := by decide
  rw [hset]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  fin_cases m <;> simp [twoPopField_zero, twoPopField_one] <;> ring

/-- Symmetrically coupled `twoPopField` (`d₄ = d₁`, `d₃ = d₂`, `h₂ = h₁`) coincides with
`symmTwoPopPolyField`. -/
theorem twoPopField_symm_eq_symmTwoPopPolyField (d₁ d₂ h₁ γ β τ : ℝ) (y : Fin 2 → ℝ) :
    twoPopField d₁ d₂ d₂ d₁ h₁ h₁ γ β τ y =
      symmTwoPopPolyField (τ * d₁ - γ) (τ * d₂) (-τ * d₁ + β * h₁) (-τ * d₂) (-β * h₁) y := by
  ext i; fin_cases i <;> simp [twoPopField_zero, twoPopField_one] <;> ring

/-- `ℤ₂` coordinate-swap equivariance of `symmTwoPopPolyField`. -/
theorem symmTwoPopPolyField_swap (C₁ C₁' C₂ C₂' C₃ : ℝ) (y : Fin 2 → ℝ) :
    symmTwoPopPolyField C₁ C₁' C₂ C₂' C₃ (fun i ↦ if i = 0 then y 1 else y 0) =
      fun i ↦ if i = 0 then symmTwoPopPolyField C₁ C₁' C₂ C₂' C₃ y 1
      else symmTwoPopPolyField C₁ C₁' C₂ C₂' C₃ y 0 := by
  ext i; fin_cases i <;> simp [symmTwoPopPolyField_apply]

/-- Diagonal reduction of `symmTwoPopPolyField` on `y = (u, u)` to the scalar cubic
`(C₁ + C₁') u + (C₂ + C₂') u² + C₃ u³`. -/
theorem symmTwoPopPolyField_diag_eq (C₁ C₁' C₂ C₂' C₃ u : ℝ) :
    symmTwoPopPolyField C₁ C₁' C₂ C₂' C₃ (fun _ ↦ u) =
      fun _ ↦ (C₁ + C₁') * u + (C₂ + C₂') * u ^ 2 + C₃ * u ^ 3 := by
  ext i; fin_cases i <;> simp [symmTwoPopPolyField_apply] <;> ring

/-- Diagonal Fréchet derivative, parallel (`![1, 1]`) and transverse (`![1, -1]`) eigenvectors,
and eigenvalue difference `2 * (C₁' + C₂' * y)` for `symmTwoPopPolyField`. -/
theorem symmTwoPopPolyDiagJacobian_eigenvectors (C₁ C₁' C₂ C₂' C₃ y : ℝ) :
    let A := symmTwoPopPolyDiagJacobian C₁ C₁' C₂ C₂' C₃ y
    let lamPar := (C₁ + C₁') + 2 * (C₂ + C₂') * y + 3 * C₃ * y ^ 2
    let lamPerp := (C₁ - C₁') + 2 * C₂ * y + 3 * C₃ * y ^ 2
    HasFDerivAt (symmTwoPopPolyField C₁ C₁' C₂ C₂' C₃)
      A.mulVecLin.toContinuousLinearMap (fun _ ↦ y) ∧
    A.mulVec ![1, 1] = lamPar • ![1, 1] ∧
    A.mulVec ![1, -1] = lamPerp • ![1, -1] ∧
    lamPar - lamPerp = 2 * (C₁' + C₂' * y) := by
  intro A lamPar lamPerp
  have hd : ∀ u v : (Fin 2 → ℝ) → ℝ, ∀ u' v' : (Fin 2 → ℝ) →L[ℝ] ℝ,
      u (fun _ ↦ y) = y → v (fun _ ↦ y) = y →
      HasFDerivAt u u' (fun _ ↦ y) → HasFDerivAt v v' (fun _ ↦ y) →
      HasFDerivAt
        (fun z ↦ C₁ * u z + C₁' * v z + C₂ * (u z) ^ 2 + C₂' * u z * v z + C₃ * (u z) ^ 3)
        ((C₁ + 2 * C₂ * y + C₂' * y + 3 * C₃ * y ^ 2) • u' + (C₁' + C₂' * y) • v')
        (fun _ ↦ y) := fun u v u' v' hu0 hv0 hu hv ↦ by
    have h1 := ((hu.const_mul C₁).fun_add (hv.const_mul C₁')).fun_add ((hu.pow 2).const_mul C₂)
    have h2 := (h1.fun_add ((hu.const_mul C₂').fun_mul hv)).fun_add ((hu.pow 3).const_mul C₃)
    refine h2.congr_fderiv ?_
    ext w
    simp only [add_apply, smul_apply, smul_eq_mul, hu0, hv0]
    ring
  refine ⟨hasFDerivAt_finTwo_symm_of_coords ?_ ?_, ?_, ?_, by dsimp [lamPar, lamPerp]; ring⟩
  · simpa [symmTwoPopPolyField_apply] using hd _ _ _ _ rfl rfl
      (hasFDerivAt_finTwo_coord_zero _) (hasFDerivAt_finTwo_coord_one _)
  · refine (hd _ _ _ _ rfl rfl
      (hasFDerivAt_finTwo_coord_one _) (hasFDerivAt_finTwo_coord_zero _)).congr_fderiv ?_
    ext w
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  · ext i; fin_cases i <;>
      simp [A, lamPar, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · ext i; fin_cases i <;>
      simp [A, lamPerp, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- On the synchrony diagonal `(u, u)`, total expected infected count equals `(N₁ + N₂) * u`. -/
theorem twoPopTotalInfected_diag (N₁ N₂ : ℕ) (u : ℝ) :
    twoPopTotalInfected N₁ N₂ (fun _ ↦ u) = ((N₁ + N₂ : ℕ) : ℝ) * u := by
  simp only [twoPopTotalInfected_apply, Nat.cast_add]; ring

/-- For equal population sizes `N`, `twoPopTotalInfected N N` is invariant under swapping the two
populations `(y 0, y 1) ↦ (y 1, y 0)`. -/
theorem twoPopTotalInfected_swap_eq (N : ℕ) (y : Fin 2 → ℝ) :
    twoPopTotalInfected N N (fun i ↦ if i = 0 then y 1 else y 0) = twoPopTotalInfected N N y := by
  simp only [twoPopTotalInfected_apply, ↓reduceIte, one_ne_zero]; ring

/-! ### 3. Homogeneous Synchrony and Two-Cluster ODE Reductions -/

private theorem sum_filter_prod_const {V : Type*} [DecidableEq V]
    (E : Finset (Finset V)) (k : ℕ) (hk : ∀ e ∈ E, e.card = k) (i : V) (y : ℝ) :
    (∑ e ∈ E.filter (i ∈ ·), ∏ _j ∈ e.erase i, y) =
      ((E.filter (i ∈ ·)).card : ℝ) * y ^ (k - 1) := by
  rw [Finset.sum_congr rfl fun e he ↦ by
      rcases Finset.mem_filter.mp he with ⟨heE, hi⟩
      rw [Finset.prod_const, Finset.card_erase_of_mem hi, hk e heE],
    Finset.sum_const, nsmul_eq_mul]

/-- Homogeneous synchrony reduction for `hypergraphOrderIBMF` on a canonical `Hypergraph V`
whose hyperedges have orders `2, 3, 4` with uniform vertex degrees `(d, r, q)`. -/
theorem synchrony_hypergraphOrderIBMF_eq {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (hord : ∀ e ∈ E(H), e.ncard = 2 ∨ e.ncard = 3 ∨ e.ncard = 4)
    (τ : ℕ → ℝ) (γ : ℝ) (d r q : ℕ)
    (hd : ∀ i : V, ((uniformSubhypergraph H 2).edges.filter (i ∈ ·)).card = d)
    (hr : ∀ i : V, ((uniformSubhypergraph H 3).edges.filter (i ∈ ·)).card = r)
    (hq : ∀ i : V, ((uniformSubhypergraph H 4).edges.filter (i ∈ ·)).card = q)
    (y : ℝ) (i : V) :
    hypergraphOrderIBMF H τ γ (fun _ : V ↦ y) i =
      onePopQuarticField (τ 2) d (τ 3) r (τ 4) q γ y := by
  rw [hypergraphOrderIBMF_eq_uniform_sums H hord τ γ (fun _ ↦ y) i,
    sum_filter_prod_const _ 2 (uniformSubhypergraph H 2).edge_card i y,
    sum_filter_prod_const _ 3 (uniformSubhypergraph H 3).edge_card i y,
    sum_filter_prod_const _ 4 (uniformSubhypergraph H 4).edge_card i y,
    hd i, hr i, hq i, onePopQuarticField_apply]
  ring

/-- A synchronized curve `t ↦ (fun _ : V ↦ y t)` solves `hypergraphOrderIBMF` if and only if
`y` solves `quarticField (τ 2 * d) (τ 3 * r) (τ 4 * q) γ`. -/
theorem synchrony_solves_hypergraphOrderIBMF_iff {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (H : Hypergraph V) (hord : ∀ e ∈ E(H), e.ncard = 2 ∨ e.ncard = 3 ∨ e.ncard = 4)
    (τ : ℕ → ℝ) (γ : ℝ) (d r q : ℕ)
    (hd : ∀ i : V, ((uniformSubhypergraph H 2).edges.filter (i ∈ ·)).card = d)
    (hr : ∀ i : V, ((uniformSubhypergraph H 3).edges.filter (i ∈ ·)).card = r)
    (hq : ∀ i : V, ((uniformSubhypergraph H 4).edges.filter (i ∈ ·)).card = q)
    (y : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (fun u ↦ (fun _ : V ↦ y u)) (hypergraphOrderIBMF H τ γ (fun _ : V ↦ y t)) t ↔
      HasDerivAt y (quarticField (τ 2 * d) (τ 3 * r) (τ 4 * q) γ (y t)) t := by
  rw [hasDerivAt_pi]
  simp_rw [synchrony_hypergraphOrderIBMF_eq H hord τ γ d r q hd hr hq (y t),
    onePopQuarticField_eq_quarticField]
  exact forall_const V

private theorem sum_filter_eq_card_mul {α : Type*} (S : Finset α) (f : α → ℝ) (c : ℝ)
    (h : ∀ x ∈ S, f x = c) : (∑ x ∈ S, f x) = (S.card : ℝ) * c := by
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]

private theorem sum_twoCluster_edges {V : Type*} [DecidableEq V]
    (E : Finset (Finset V)) (hcard : ∀ e ∈ E, e.card = 2)
    (p : V → Bool) (i : V) (hpi : p i = true) (x : V → ℝ) (y₀ y₁ : ℝ)
    (hp0 : ∀ v, p v = true → x v = y₀) (hp1 : ∀ v, p v = false → x v = y₁)
    (P : Finset V → Prop) [DecidablePred P] (hP : ∀ e, P e ↔ i ∈ e ∧ ∀ v ∈ e, p v = true) :
    (∑ e ∈ E.filter (i ∈ ·), ∏ v ∈ e.erase i, x v) =
      ((E.filter P).card : ℝ) * y₀ +
      ((E.filter (fun e ↦ i ∈ e ∧ ∃ v ∈ e, p v = false)).card : ℝ) * y₁ := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (E.filter (i ∈ ·))
    P (fun e ↦ ∏ v ∈ e.erase i, x v)
  have hf1 : (E.filter (i ∈ ·)).filter P = E.filter P := by
    ext e; simp only [Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, (hP e).mp h.2 |>.1⟩, h.2⟩⟩
  have hf2 : (E.filter (i ∈ ·)).filter (fun e ↦ ¬ P e) =
      E.filter (fun e ↦ i ∈ e ∧ ∃ v ∈ e, p v = false) := by
    ext e; simp only [Finset.mem_filter, hP, not_and, not_forall, Bool.not_eq_true]; tauto
  rw [← hsplit, hf1, hf2]
  refine congrArg₂ (· + ·) (sum_filter_eq_card_mul _ _ y₀ fun e he ↦ by
      rcases (hP e).mp (Finset.mem_filter.mp he).2 with ⟨hi, hp⟩
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp
        (by rw [Finset.card_erase_of_mem hi, hcard e (Finset.mem_filter.mp he).1])
      rw [hw, Finset.prod_singleton,
        hp0 w (hp w (Finset.mem_of_mem_erase (hw ▸ Finset.mem_singleton_self w)))])
    (sum_filter_eq_card_mul _ _ y₁ fun e he ↦ by
      rcases Finset.mem_filter.mp he with ⟨heE, hi, v, hv, hpf⟩
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hi, hcard e heE])
      obtain rfl : v = w := Finset.mem_singleton.mp (hw ▸ Finset.mem_erase.mpr
        ⟨fun h ↦ by subst h; rw [hpi] at hpf; simp at hpf, hv⟩)
      rw [hw, Finset.prod_singleton, hp1 v hpf])

private theorem sum_twoCluster_pure_triangles {V : Type*} [DecidableEq V]
    (E : Finset (Finset V)) (hcard : ∀ e ∈ E, e.card = 3)
    (i : V) (x : V → ℝ) (y : ℝ) (hpure : ∀ e ∈ E, i ∈ e → ∀ v ∈ e, x v = y) :
    (∑ e ∈ E.filter (i ∈ ·), ∏ v ∈ e.erase i, x v) =
      ((E.filter (i ∈ ·)).card : ℝ) * y ^ 2 :=
  sum_filter_eq_card_mul _ _ (y ^ 2) fun e he ↦ by
    rcases Finset.mem_filter.mp he with ⟨heE, hi⟩
    rw [Finset.prod_congr rfl fun v hv ↦ hpure e heE hi v (Finset.mem_of_mem_erase hv),
      Finset.prod_const, Finset.card_erase_of_mem hi, hcard e heE]

/-- Two-cluster ODE reduction for `hypergraphOrderIBMF` on `Hypergraph (V₁ ⊕ V₂)` with
homogeneous intra- and cross-cluster 2-edge counts `(d₁, d₂)` and `(d₃, d₄)`, intra-cluster
3-edge counts `h₁, h₂`, zero cross-cluster 3-edges, and zero 4-edges. -/
theorem twoCluster_hypergraphOrderIBMF_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (H : Hypergraph (V₁ ⊕ V₂))
    (hord : ∀ e ∈ E(H), e.ncard = 2 ∨ e.ncard = 3 ∨ e.ncard = 4)
    (τ : ℕ → ℝ) (γ : ℝ) (d₁ d₂ d₃ d₄ h₁ h₂ : ℕ)
    (hd₁ : ∀ i : V₁, ((uniformSubhypergraph H 2).edges.filter
      (fun e ↦ Sum.inl i ∈ e ∧ ∀ v ∈ e, Sum.isLeft v)).card = d₁)
    (hd₂ : ∀ i : V₁, ((uniformSubhypergraph H 2).edges.filter
      (fun e ↦ Sum.inl i ∈ e ∧ ∃ v ∈ e, Sum.isRight v)).card = d₂)
    (hd₃ : ∀ i : V₂, ((uniformSubhypergraph H 2).edges.filter
      (fun e ↦ Sum.inr i ∈ e ∧ ∃ v ∈ e, Sum.isLeft v)).card = d₃)
    (hd₄ : ∀ i : V₂, ((uniformSubhypergraph H 2).edges.filter
      (fun e ↦ Sum.inr i ∈ e ∧ ∀ v ∈ e, Sum.isRight v)).card = d₄)
    (hh₁ : ∀ i : V₁, ((uniformSubhypergraph H 3).edges.filter (Sum.inl i ∈ ·)).card = h₁)
    (hh₂ : ∀ i : V₂, ((uniformSubhypergraph H 3).edges.filter (Sum.inr i ∈ ·)).card = h₂)
    (hcross3 : ∀ e ∈ (uniformSubhypergraph H 3).edges,
      (∀ v ∈ e, Sum.isLeft v) ∨ (∀ v ∈ e, Sum.isRight v))
    (h4 : (uniformSubhypergraph H 4).edges = ∅) (y : Fin 2 → ℝ) :
    hypergraphOrderIBMF H τ γ (Sum.elim (fun _ : V₁ ↦ y 0) (fun _ : V₂ ↦ y 1)) =
      Sum.elim
        (fun _ : V₁ ↦ twoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ (τ 3) (τ 2) y 0)
        (fun _ : V₂ ↦ twoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ (τ 3) (τ 2) y 1) := by
  let x : V₁ ⊕ V₂ → ℝ := Sum.elim (fun _ ↦ y 0) (fun _ ↦ y 1)
  have hxL : ∀ v, Sum.isLeft v = true → x v = y 0 := by rintro (_ | _) h <;> [rfl; simp at h]
  have hxR : ∀ v, Sum.isLeft v = false → x v = y 1 := by rintro (_ | _) h <;> [simp at h; rfl]
  ext i; rcases i with i | i
  · have h2 := sum_twoCluster_edges (uniformSubhypergraph H 2).edges
      (uniformSubhypergraph H 2).edge_card
      Sum.isLeft (Sum.inl i) rfl x (y 0) (y 1) hxL hxR _ fun _ ↦ Iff.rfl
    have h3 := sum_twoCluster_pure_triangles (uniformSubhypergraph H 3).edges
      (uniformSubhypergraph H 3).edge_card
      (Sum.inl i) x (y 0) fun e he3 hi v hv ↦ by
        rcases v <;> [rfl; exact absurd ((hcross3 e he3).resolve_right
          (fun hr ↦ absurd (hr _ hi) (by simp)) _ hv) (by simp)]
    simp only [Sum.isLeft_eq_false] at h2
    rw [hypergraphOrderIBMF_eq_uniform_sums H hord τ γ x (Sum.inl i), twoPopField_zero, h2, h3]
    dsimp only [x]
    simp only [Sum.elim_inl, hd₁ i, hd₂ i, hh₁ i, h4, Finset.filter_empty, Finset.sum_empty]; ring
  · have h2 := sum_twoCluster_edges (uniformSubhypergraph H 2).edges
      (uniformSubhypergraph H 2).edge_card
      Sum.isRight (Sum.inr i) rfl x (y 1) (y 0)
      (fun v h ↦ hxR v (by simpa using h)) (fun v h ↦ hxL v (by simpa using h))
      _ fun _ ↦ Iff.rfl
    have h3 := sum_twoCluster_pure_triangles (uniformSubhypergraph H 3).edges
      (uniformSubhypergraph H 3).edge_card
      (Sum.inr i) x (y 1) fun e he3 hi v hv ↦ by
        rcases v <;> [exact absurd ((hcross3 e he3).resolve_left
          (fun hl ↦ absurd (hl _ hi) (by simp)) _ hv) (by simp); rfl]
    simp only [Sum.isRight_eq_false] at h2
    rw [hypergraphOrderIBMF_eq_uniform_sums H hord τ γ x (Sum.inr i), twoPopField_one, h2, h3]
    dsimp only [x]
    simp only [Sum.elim_inr, hd₃ i, hd₄ i, hh₂ i, h4, Finset.filter_empty, Finset.sum_empty]; ring

/-- A two-cluster trajectory `t ↦ Sum.elim (fun _ ↦ y t 0) (fun _ ↦ y t 1)` solves
`hypergraphOrderIBMF` if and only if `y` solves `twoPopField`. -/
theorem twoCluster_solves_hypergraphOrderIBMF_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [Nonempty V₁] [Nonempty V₂]
    (H : Hypergraph (V₁ ⊕ V₂))
    (hord : ∀ e ∈ E(H), e.ncard = 2 ∨ e.ncard = 3 ∨ e.ncard = 4)
    (τ : ℕ → ℝ) (γ : ℝ) (d₁ d₂ d₃ d₄ h₁ h₂ : ℕ)
    (hd₁ : ∀ i : V₁, ((uniformSubhypergraph H 2).edges.filter
      (fun e ↦ Sum.inl i ∈ e ∧ ∀ v ∈ e, Sum.isLeft v)).card = d₁)
    (hd₂ : ∀ i : V₁, ((uniformSubhypergraph H 2).edges.filter
      (fun e ↦ Sum.inl i ∈ e ∧ ∃ v ∈ e, Sum.isRight v)).card = d₂)
    (hd₃ : ∀ i : V₂, ((uniformSubhypergraph H 2).edges.filter
      (fun e ↦ Sum.inr i ∈ e ∧ ∃ v ∈ e, Sum.isLeft v)).card = d₃)
    (hd₄ : ∀ i : V₂, ((uniformSubhypergraph H 2).edges.filter
      (fun e ↦ Sum.inr i ∈ e ∧ ∀ v ∈ e, Sum.isRight v)).card = d₄)
    (hh₁ : ∀ i : V₁, ((uniformSubhypergraph H 3).edges.filter (Sum.inl i ∈ ·)).card = h₁)
    (hh₂ : ∀ i : V₂, ((uniformSubhypergraph H 3).edges.filter (Sum.inr i ∈ ·)).card = h₂)
    (hcross3 : ∀ e ∈ (uniformSubhypergraph H 3).edges,
      (∀ v ∈ e, Sum.isLeft v) ∨ (∀ v ∈ e, Sum.isRight v))
    (h4 : (uniformSubhypergraph H 4).edges = ∅) (y : ℝ → Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun u ↦ Sum.elim (fun _ : V₁ ↦ y u 0) (fun _ : V₂ ↦ y u 1))
      (hypergraphOrderIBMF H τ γ (Sum.elim (fun _ : V₁ ↦ y t 0) (fun _ : V₂ ↦ y t 1))) t ↔
      HasDerivAt y (twoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ (τ 3) (τ 2) (y t)) t := by
  rw [hasDerivAt_pi, twoCluster_hypergraphOrderIBMF_eq H hord τ γ d₁ d₂ d₃ d₄ h₁ h₂
    hd₁ hd₂ hd₃ hd₄ hh₁ hh₂ hcross3 h4 (y t), Sum.forall]
  simp only [Sum.elim_inl, Sum.elim_inr, forall_const]; rw [hasDerivAt_pi, Fin.forall_fin_two]

end Papers.arxiv_2410_15330

end
