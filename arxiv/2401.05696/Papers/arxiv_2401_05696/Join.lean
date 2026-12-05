module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vesna Iršič, Sandi Klavžar, Gregor Rus,
   James Tuite, "General position polynomials", arXiv:2401.05696,
   https://arxiv.org/abs/2401.05696. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05696.Basic
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.VertexSpan.Metric
import Mathlib.Tactic.Ring

/-!
# General Position Polynomials of Graph Joins

Formalization of the graph-join results in Section 3 (`sec:operations`, lines 295–304) of
`arXiv:2401.05696` (*General Position Polynomials* by Vesna Iršič, Sandi Klavžar, Gregor Rus,
and James Tuite) under standard Lean axioms:

1. **Clique polynomial (`cliquePoly`)**: generating polynomial of cliques of `G`, with
   coefficient characterization `cliquePoly_coeff` and constant term `cliquePoly_coeff_zero`.
2. **Independent union of cliques (`IsIndepUnionCliques`, `indepUnionCliquePoly`)**:
   characterization via induced `P_3`-freeness and equivalence
   `isIndepUnionCliques_iff_components_complete` showing every connected component of `G.induce S`
   is complete, together with coefficient formulas for `indepUnionCliquePoly`.
3. **Complete join (`G₁.completeJoin G₂`, Proposition 3.3)**: characterization of general position
   sets in `G₁.completeJoin G₂` for nonempty finite vertex types
   (`isGeneralPositionSet_completeJoin_iff`), the join polynomial formula
   (`generalPositionPoly_completeJoin`), and the sharpness counterexample
   (`generalPositionPoly_completeJoin_empty_left_ne`, `K_0 ∨ P_4`) showing why nonemptiness of
   both factors is required.

## Main declarations

- `Papers.arxiv_2401_05696.cliquePoly`,
  `Papers.arxiv_2401_05696.cliquePoly_def`,
  `Papers.arxiv_2401_05696.cliquePoly_coeff`,
  `Papers.arxiv_2401_05696.cliquePoly_coeff_zero`
- `Papers.arxiv_2401_05696.IsIndepUnionCliques`,
  `Papers.arxiv_2401_05696.isIndepUnionCliques_def`,
  `Papers.arxiv_2401_05696.isIndepUnionCliques_iff_reachable_adj`,
  `Papers.arxiv_2401_05696.isIndepUnionCliques_iff_components_complete`,
  `Papers.arxiv_2401_05696.indepUnionCliquePoly`,
  `Papers.arxiv_2401_05696.indepUnionCliquePoly_coeff`,
  `Papers.arxiv_2401_05696.indepUnionCliquePoly_coeff_zero`
- `Papers.arxiv_2401_05696.isGeneralPositionSet_completeJoin_iff`,
  `Papers.arxiv_2401_05696.generalPositionPoly_completeJoin`,
  `Papers.arxiv_2401_05696.generalPositionPoly_completeJoin_empty_left_ne`

## Source correspondence

- `main.tex`, Section 3 (`sec:operations`, Proposition 3.3,
  lines 295–304): `cliquePoly`, `IsIndepUnionCliques`, `indepUnionCliquePoly`,
  `isGeneralPositionSet_completeJoin_iff`, `generalPositionPoly_completeJoin`,
  `generalPositionPoly_completeJoin_empty_left_ne`.

## Formalization Notes

- In Proposition 3.3 (`main.tex`, line 301), the join formula implicitly requires both factor
  vertex sets `V₁` and `V₂` to be nonempty; for `K_0 ∨ P_4` it fails at the cubic coefficient
  (`0 ≠ 2`).
-/

public section

namespace Papers.arxiv_2401_05696

open Finset SimpleGraph

section CliquePoly

/-- The *clique polynomial* `C(G) = ∑ c_i x^i`, where `c_i` is the number of cliques of order `i`
in `G`. -/
noncomputable def cliquePoly {V : Type*} [Finite V] (G : SimpleGraph V) : Polynomial ℤ :=
  let _ : Fintype V := Fintype.ofFinite V
  ∑ S ∈ @Finset.filter (Finset V) (fun S : Finset V ↦ G.IsClique (S : Set V))
      (Classical.decPred _) Finset.univ, Polynomial.X ^ S.card

/-- Definitional unfolding of `cliquePoly`. -/
theorem cliquePoly_def {V : Type*} [Finite V] (G : SimpleGraph V) :
    cliquePoly G =
      let _ : Fintype V := Fintype.ofFinite V
      ∑ S ∈ @Finset.filter (Finset V) (fun S : Finset V ↦ G.IsClique (S : Set V))
          (Classical.decPred _) Finset.univ, Polynomial.X ^ S.card := by
  rfl

section CliqueFintype

variable {V : Type*} [Fintype V]

/-- Expression of `cliquePoly G` as a sum over `Finset.univ.filter` for any `Fintype V`
instance. -/
theorem cliquePoly_eq_sum_filter (G : SimpleGraph V)
    [DecidablePred (fun S : Finset V ↦ G.IsClique (S : Set V))] :
    cliquePoly G =
      ∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ G.IsClique (S : Set V)),
        Polynomial.X ^ S.card := by
  rw [cliquePoly_def]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext S
  simp

/-- The `k`-th coefficient of `cliquePoly G` counts cliques of size `k` using `Finset.filter`. -/
theorem cliquePoly_coeff_eq_card_filter (G : SimpleGraph V) (k : ℕ)
    [DecidablePred (fun S : Finset V ↦ G.IsClique (S : Set V) ∧ S.card = k)] :
    (cliquePoly G).coeff k =
      ((Finset.univ.filter (fun S : Finset V ↦ G.IsClique (S : Set V) ∧ S.card = k)).card : ℤ) :=
  by
  classical
  rw [cliquePoly_eq_sum_filter, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_filter]
  congr 2
  ext S
  simp [eq_comm, and_comm]

end CliqueFintype

variable {V : Type*} [Finite V]

/-- The `k`-th coefficient of `cliquePoly G` counts cliques of size `k` in `G`. -/
theorem cliquePoly_coeff (G : SimpleGraph V) (k : ℕ) :
    (cliquePoly G).coeff k =
      (Nat.card {S : Finset V // G.IsClique (S : Set V) ∧ S.card = k} : ℤ) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [cliquePoly_coeff_eq_card_filter, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The constant term of `cliquePoly G` is `1`. -/
@[simp]
theorem cliquePoly_coeff_zero (G : SimpleGraph V) : (cliquePoly G).coeff 0 = 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [cliquePoly_coeff_eq_card_filter]
  have heq :
      Finset.univ.filter (fun S : Finset V ↦ G.IsClique (S : Set V) ∧ S.card = 0) = {∅} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.card_eq_zero]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by simp [h], h⟩⟩
  rw [heq]
  simp

end CliquePoly

section IndepUnionCliques

variable {V : Type*} {G : SimpleGraph V}

/-- A vertex subset `S : Set V` is an *independent union of cliques* in `G` if no three distinct
vertices `u, v, w ∈ S` induce a path `u - w - v` (equivalently, every connected component of
`G.induce S` is complete). -/
def IsIndepUnionCliques (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃u v w : V⦄, u ∈ S → v ∈ S → w ∈ S → u ≠ v → u ≠ w → v ≠ w →
    G.Adj u w → G.Adj w v → G.Adj u v

/-- Definitional unfolding of `IsIndepUnionCliques`. -/
theorem isIndepUnionCliques_def (G : SimpleGraph V) (S : Set V) :
    IsIndepUnionCliques G S =
      (∀ ⦃u v w : V⦄, u ∈ S → v ∈ S → w ∈ S → u ≠ v → u ≠ w → v ≠ w →
        G.Adj u w → G.Adj w v → G.Adj u v) := by
  rfl

/-- The empty set is an independent union of cliques. -/
@[simp]
theorem isIndepUnionCliques_empty (G : SimpleGraph V) : IsIndepUnionCliques G ∅ := by
  rw [isIndepUnionCliques_def]
  exact fun _ _ _ hu ↦ False.elim hu

/-- Every singleton set is an independent union of cliques. -/
@[simp]
theorem isIndepUnionCliques_singleton (G : SimpleGraph V) (v : V) :
    IsIndepUnionCliques G {v} := by
  rw [isIndepUnionCliques_def]
  exact fun _ _ _ hu hv _ huv ↦ absurd (by simp_all) huv

/-- Every subset of an independent union of cliques is an independent union of cliques. -/
theorem IsIndepUnionCliques.subset {S T : Set V} (hT : IsIndepUnionCliques G T) (hST : S ⊆ T) :
    IsIndepUnionCliques G S := by
  rw [isIndepUnionCliques_def] at hT ⊢
  exact fun _ _ _ hu hv hw huv huw hvw huw' hwv' ↦
    hT (hST hu) (hST hv) (hST hw) huv huw hvw huw' hwv'

/-- Every clique is an independent union of cliques. -/
theorem IsClique.isIndepUnionCliques {S : Set V} (hS : G.IsClique S) :
    IsIndepUnionCliques G S := by
  rw [isIndepUnionCliques_def]
  exact fun _ _ _ hu hv _ huv _ _ _ _ ↦ hS hu hv huv

/-- Every independent set is an independent union of cliques. -/
theorem IsIndepSet.isIndepUnionCliques {S : Set V} (hS : G.IsIndepSet S) :
    IsIndepUnionCliques G S := by
  rw [isIndepUnionCliques_def]
  exact fun _ _ _ hu _ hw _ huw _ huw' _ ↦ False.elim (hS hu hw huw huw')

/-- Reachability equivalence for `IsIndepUnionCliques`: `S` is an independent union of cliques iff
every pair of distinct reachable vertices in `G.induce S` is adjacent in `G.induce S`. -/
theorem isIndepUnionCliques_iff_reachable_adj {S : Set V} :
    IsIndepUnionCliques G S ↔
      ∀ ⦃u v : S⦄, (G.induce S).Reachable u v → u ≠ v → (G.induce S).Adj u v := by
  rw [isIndepUnionCliques_def]
  refine ⟨fun hS u v hr huv ↦ ?_, fun hr u v w hu hv hw huv huw hvw huw' hwv' ↦ ?_⟩
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    by_contra hnadj
    have hlt : 1 < (G.induce S).dist u v := hr.one_lt_dist_of_ne_of_not_adj huv hnadj
    obtain ⟨x, a, b, hxa, hab, hnxb, hxb⟩ := Walk.exists_adj_adj_not_adj_ne hp hlt
    exact hnxb (hS x.2 b.2 a.2 (Subtype.coe_ne_coe.mpr hxb)
      (Subtype.coe_ne_coe.mpr ((G.induce S).ne_of_adj hxa))
      (Subtype.coe_ne_coe.mpr ((G.induce S).ne_of_adj hab)).symm hxa hab)
  · have huw_r : (G.induce S).Reachable ⟨u, hu⟩ ⟨w, hw⟩ :=
      Adj.reachable (show (G.induce S).Adj ⟨u, hu⟩ ⟨w, hw⟩ from huw')
    have hwv_r : (G.induce S).Reachable ⟨w, hw⟩ ⟨v, hv⟩ :=
      Adj.reachable (show (G.induce S).Adj ⟨w, hw⟩ ⟨v, hv⟩ from hwv')
    exact hr (huw_r.trans hwv_r) (Subtype.coe_ne_coe.mp huv)

/-- Component characterization of `IsIndepUnionCliques`: `S` is an independent union of
cliques iff every connected component of `G.induce S` induces a complete subgraph (a clique), so
`G[S]` is a disjoint union of pairwise non-adjacent cliques. -/
theorem isIndepUnionCliques_iff_components_complete {S : Set V} :
    IsIndepUnionCliques G S ↔
      ∀ C : (G.induce S).ConnectedComponent, (G.induce S).IsClique C.supp := by
  rw [isIndepUnionCliques_iff_reachable_adj]
  refine ⟨fun h C u hu v hv huv ↦
      h (ConnectedComponent.reachable_of_mem_supp C hu hv) huv,
    fun h u v hr huv ↦ ?_⟩
  let C := (G.induce S).connectedComponentMk u
  have huC : u ∈ C.supp := ConnectedComponent.connectedComponentMk_mem
  have hvC : v ∈ C.supp :=
    (ConnectedComponent.mem_supp_iff C v).mpr (ConnectedComponent.eq.mpr hr).symm
  exact h C huC hvC huv

/-- Vertices of `S` lying in distinct connected components of `G.induce S` are non-adjacent in
`G`. -/
theorem not_adj_of_ne_connectedComponent {S : Set V} {u v : S}
    (h : (G.induce S).connectedComponentMk u ≠ (G.induce S).connectedComponentMk v) :
    ¬ G.Adj u.1 v.1 := fun hadj ↦
  h (ConnectedComponent.connectedComponentMk_eq_of_adj hadj)

/-- The *independent union of cliques polynomial* `C_i(G) = ∑ c_i x^i`, where `c_i` is the
number of subsets of size `i` that induce an independent union of cliques in `G`. -/
noncomputable def indepUnionCliquePoly {V : Type*} [Finite V] (G : SimpleGraph V) :
    Polynomial ℤ :=
  let _ : Fintype V := Fintype.ofFinite V
  ∑ S ∈ @Finset.filter (Finset V) (fun S : Finset V ↦ IsIndepUnionCliques G (S : Set V))
      (Classical.decPred _) Finset.univ, Polynomial.X ^ S.card

/-- Definitional unfolding of `indepUnionCliquePoly`. -/
theorem indepUnionCliquePoly_def {V : Type*} [Finite V] (G : SimpleGraph V) :
    indepUnionCliquePoly G =
      let _ : Fintype V := Fintype.ofFinite V
      ∑ S ∈ @Finset.filter (Finset V) (fun S : Finset V ↦ IsIndepUnionCliques G (S : Set V))
          (Classical.decPred _) Finset.univ, Polynomial.X ^ S.card := by
  rfl

section IndepUnionFintype

variable {V' : Type*} [Fintype V']

/-- Expression of `indepUnionCliquePoly G` as a sum over `Finset.univ.filter` for any
`Fintype V'` instance. -/
theorem indepUnionCliquePoly_eq_sum_filter (G : SimpleGraph V')
    [DecidablePred (fun S : Finset V' ↦ IsIndepUnionCliques G (S : Set V'))] :
    indepUnionCliquePoly G =
      ∑ S ∈ Finset.univ.filter (fun S : Finset V' ↦ IsIndepUnionCliques G (S : Set V')),
        Polynomial.X ^ S.card := by
  rw [indepUnionCliquePoly_def]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext S
  simp

/-- The `k`-th coefficient of `indepUnionCliquePoly G` counts independent unions of cliques of
size `k` using `Finset.filter`. -/
theorem indepUnionCliquePoly_coeff_eq_card_filter (G : SimpleGraph V') (k : ℕ)
    [DecidablePred (fun S : Finset V' ↦ IsIndepUnionCliques G (S : Set V') ∧ S.card = k)] :
    (indepUnionCliquePoly G).coeff k =
      ((Finset.univ.filter (fun S : Finset V' ↦
        IsIndepUnionCliques G (S : Set V') ∧ S.card = k)).card : ℤ) := by
  classical
  rw [indepUnionCliquePoly_eq_sum_filter, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_filter]
  congr 2
  ext S
  simp [eq_comm, and_comm]

end IndepUnionFintype

/-- The `k`-th coefficient of `indepUnionCliquePoly G` counts subsets of size `k` inducing an
independent union of cliques. -/
theorem indepUnionCliquePoly_coeff [Finite V] (G : SimpleGraph V) (k : ℕ) :
    (indepUnionCliquePoly G).coeff k =
      (Nat.card {S : Finset V // IsIndepUnionCliques G (S : Set V) ∧ S.card = k} : ℤ) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [indepUnionCliquePoly_coeff_eq_card_filter, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The constant term of `indepUnionCliquePoly G` is `1`. -/
@[simp]
theorem indepUnionCliquePoly_coeff_zero [Finite V] (G : SimpleGraph V) :
    (indepUnionCliquePoly G).coeff 0 = 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [indepUnionCliquePoly_coeff_eq_card_filter]
  have heq :
      Finset.univ.filter (fun S : Finset V ↦
        IsIndepUnionCliques G (S : Set V) ∧ S.card = 0) = {∅} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.card_eq_zero]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by simp [h], h⟩⟩
  rw [heq]
  simp

end IndepUnionCliques

section CompleteJoinProp33

private lemma reachable_completeJoin {V₁ V₂ : Type*} [Nonempty V₁] [Nonempty V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (x y : V₁ ⊕ V₂) :
    (G₁.completeJoin G₂).Reachable x y := by
  obtain ⟨v₀⟩ := ‹Nonempty V₁›
  obtain ⟨w₀⟩ := ‹Nonempty V₂›
  rcases x with u | u <;> rcases y with v | v
  · exact (Adj.reachable (completeJoin_adj_inl_inr G₁ G₂ u w₀)).trans
      (Adj.reachable (completeJoin_adj_inr_inl G₁ G₂ w₀ v))
  · exact Adj.reachable (completeJoin_adj_inl_inr G₁ G₂ u v)
  · exact Adj.reachable (completeJoin_adj_inr_inl G₁ G₂ u v)
  · exact (Adj.reachable (completeJoin_adj_inr_inl G₁ G₂ u v₀)).trans
      (Adj.reachable (completeJoin_adj_inl_inr G₁ G₂ v₀ v))

private lemma dist_completeJoin_le_two {V₁ V₂ : Type*} [Nonempty V₁] [Nonempty V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (x y : V₁ ⊕ V₂) :
    (G₁.completeJoin G₂).dist x y ≤ 2 := by
  obtain ⟨v₀⟩ := ‹Nonempty V₁›
  obtain ⟨w₀⟩ := ‹Nonempty V₂›
  rcases x with u | u <;> rcases y with v | v
  · exact (dist_le (Walk.cons (completeJoin_adj_inl_inr G₁ G₂ u w₀)
      (Walk.cons (completeJoin_adj_inr_inl G₁ G₂ w₀ v) .nil))).trans (by simp)
  · exact (dist_le (Walk.cons (completeJoin_adj_inl_inr G₁ G₂ u v) .nil)).trans (by simp)
  · exact (dist_le (Walk.cons (completeJoin_adj_inr_inl G₁ G₂ u v) .nil)).trans (by simp)
  · exact (dist_le (Walk.cons (completeJoin_adj_inr_inl G₁ G₂ u v₀)
      (Walk.cons (completeJoin_adj_inl_inr G₁ G₂ v₀ v) .nil))).trans (by simp)

private lemma isGeneralPositionSet_completeJoin_iff_indepUnionCliques
    {V₁ V₂ : Type*} [Nonempty V₁] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {S : Set (V₁ ⊕ V₂)} :
    IsGeneralPositionSet (G₁.completeJoin G₂) S ↔
      IsIndepUnionCliques (G₁.completeJoin G₂) S := by
  rw [isGeneralPositionSet_iff_dist, isIndepUnionCliques_def]
  refine ⟨fun h u v w hu hv hw huv huw hvw huw' hwv' ↦ ?_,
    fun h u v w hu hv hw huv huw hvw ⟨hr, hd⟩ ↦ ?_⟩
  · by_contra hnadj
    have h1 : (G₁.completeJoin G₂).dist u w = 1 := dist_eq_one_iff_adj.mpr huw'
    have h2 : (G₁.completeJoin G₂).dist w v = 1 := dist_eq_one_iff_adj.mpr hwv'
    have hgt : 1 < (G₁.completeJoin G₂).dist u v :=
      (reachable_completeJoin G₁ G₂ u v).one_lt_dist_of_ne_of_not_adj huv hnadj
    have hle : (G₁.completeJoin G₂).dist u v ≤ 2 := dist_completeJoin_le_two G₁ G₂ u v
    exact h hu hv hw huv huw hvw ⟨reachable_completeJoin G₁ G₂ u v, by omega⟩
  · have hpos1 : 0 < (G₁.completeJoin G₂).dist u w :=
      (reachable_completeJoin G₁ G₂ u w).pos_dist_of_ne huw
    have hpos2 : 0 < (G₁.completeJoin G₂).dist w v :=
      (reachable_completeJoin G₁ G₂ w v).pos_dist_of_ne hvw.symm
    have hle : (G₁.completeJoin G₂).dist u v ≤ 2 := dist_completeJoin_le_two G₁ G₂ u v
    have h1 : (G₁.completeJoin G₂).dist u w = 1 := by omega
    have h2 : (G₁.completeJoin G₂).dist w v = 1 := by omega
    have h3 : (G₁.completeJoin G₂).dist u v = 2 := by omega
    have hadj : (G₁.completeJoin G₂).Adj u v :=
      h hu hv hw huv huw hvw (dist_eq_one_iff_adj.mp h1) (dist_eq_one_iff_adj.mp h2)
    have h3' : (G₁.completeJoin G₂).dist u v = 1 := dist_eq_one_iff_adj.mpr hadj
    omega

/-- Characterization of general position sets in the complete join `G₁.completeJoin G₂` when
both `V₁` and `V₂` are nonempty. -/
theorem isGeneralPositionSet_completeJoin_iff {V₁ V₂ : Type*} [Nonempty V₁] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {S : Set (V₁ ⊕ V₂)} :
    IsGeneralPositionSet (G₁.completeJoin G₂) S ↔
      (G₁.IsClique (Sum.inl ⁻¹' S) ∧ G₂.IsClique (Sum.inr ⁻¹' S)) ∨
        (Sum.inr ⁻¹' S = ∅ ∧ IsIndepUnionCliques G₁ (Sum.inl ⁻¹' S)) ∨
        (Sum.inl ⁻¹' S = ∅ ∧ IsIndepUnionCliques G₂ (Sum.inr ⁻¹' S)) := by
  rw [isGeneralPositionSet_completeJoin_iff_indepUnionCliques]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases h1 : (Sum.inl ⁻¹' S).Nonempty
    · by_cases h2 : (Sum.inr ⁻¹' S).Nonempty
      · refine Or.inl ⟨fun u hu v hv huv ↦ ?_, fun u hu v hv huv ↦ ?_⟩
        · obtain ⟨w₂, hw₂⟩ := h2
          exact h hu hv hw₂ (fun e ↦ huv (Sum.inl.inj e)) (by simp) (by simp)
            (completeJoin_adj_inl_inr G₁ G₂ u w₂) (completeJoin_adj_inr_inl G₁ G₂ w₂ v)
        · obtain ⟨w₁, hw₁⟩ := h1
          exact h hu hv hw₁ (fun e ↦ huv (Sum.inr.inj e)) (by simp) (by simp)
            (completeJoin_adj_inr_inl G₁ G₂ u w₁) (completeJoin_adj_inl_inr G₁ G₂ w₁ v)
      · rw [Set.not_nonempty_iff_eq_empty] at h2
        refine Or.inr (Or.inl ⟨h2, fun u v w hu hv hw huv huw hvw huw' hwv' ↦ ?_⟩)
        exact h hu hv hw (fun e ↦ huv (Sum.inl.inj e)) (fun e ↦ huw (Sum.inl.inj e))
          (fun e ↦ hvw (Sum.inl.inj e)) huw' hwv'
    · rw [Set.not_nonempty_iff_eq_empty] at h1
      refine Or.inr (Or.inr ⟨h1, fun u v w hu hv hw huv huw hvw huw' hwv' ↦ ?_⟩)
      exact h hu hv hw (fun e ↦ huv (Sum.inr.inj e)) (fun e ↦ huw (Sum.inr.inj e))
        (fun e ↦ hvw (Sum.inr.inj e)) huw' hwv'
  · rw [isIndepUnionCliques_def]
    intro x y z hx hy hz hxy hxz hyz hxz' hzy'
    rcases x with u | u <;> rcases y with v | v
    · have hu : u ∈ Sum.inl ⁻¹' S := hx
      have hv : v ∈ Sum.inl ⁻¹' S := hy
      have huv : u ≠ v := fun e ↦ hxy (congrArg Sum.inl e)
      rcases h with ⟨hC₁, _⟩ | ⟨hR, hU₁⟩ | ⟨hL, _⟩
      · exact hC₁ hu hv huv
      · rcases z with w | w
        · exact hU₁ hu hv hz huv (fun e ↦ hxz (congrArg Sum.inl e))
            (fun e ↦ hyz (congrArg Sum.inl e)) hxz' hzy'
        · have : w ∈ Sum.inr ⁻¹' S := hz
          rw [hR] at this
          exact False.elim this
      · have : u ∈ Sum.inl ⁻¹' S := hx
        rw [hL] at this
        exact False.elim this
    · exact completeJoin_adj_inl_inr G₁ G₂ u v
    · exact completeJoin_adj_inr_inl G₁ G₂ u v
    · have hu : u ∈ Sum.inr ⁻¹' S := hx
      have hv : v ∈ Sum.inr ⁻¹' S := hy
      have huv : u ≠ v := fun e ↦ hxy (congrArg Sum.inr e)
      rcases h with ⟨_, hC₂⟩ | ⟨hR, _⟩ | ⟨hL, hU₂⟩
      · exact hC₂ hu hv huv
      · have : u ∈ Sum.inr ⁻¹' S := hx
        rw [hR] at this
        exact False.elim this
      · rcases z with w | w
        · have : w ∈ Sum.inl ⁻¹' S := hz
          rw [hL] at this
          exact False.elim this
        · exact hU₂ hu hv hz huv (fun e ↦ hxz (congrArg Sum.inr e))
            (fun e ↦ hyz (congrArg Sum.inr e)) hxz' hzy'

private def finsetSumEquivJoin {V W : Type*} :
    Finset (V ⊕ W) ≃ Finset V × Finset W where
  toFun S := (S.toLeft, S.toRight)
  invFun p := p.1.disjSum p.2
  left_inv S := by ext x; cases x <;> simp
  right_inv p := by ext x <;> simp

/-- For nonempty finite simple graphs `G₁` and `G₂`,
`ψ(G₁ ∨ G₂) = (C(G₁) - 1)(C(G₂) - 1) + C_i(G₁) + C_i(G₂) - 1`. -/
theorem generalPositionPoly_completeJoin {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    [Nonempty V₁] [Nonempty V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    generalPositionPoly (G₁.completeJoin G₂) =
      (cliquePoly G₁ - 1) * (cliquePoly G₂ - 1) +
        indepUnionCliquePoly G₁ + indepUnionCliquePoly G₂ - 1 := by
  classical
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  let _ : Fintype V₂ := Fintype.ofFinite V₂
  rw [generalPositionPoly_eq_sum_filter, cliquePoly_eq_sum_filter, cliquePoly_eq_sum_filter,
    indepUnionCliquePoly_eq_sum_filter, indepUnionCliquePoly_eq_sum_filter]
  simp only [Finset.sum_filter]
  rw [Fintype.sum_equiv finsetSumEquivJoin _ (fun p : Finset V₁ × Finset V₂ ↦
      if (G₁.IsClique (p.1 : Set V₁) ∧ G₂.IsClique (p.2 : Set V₂)) ∨
          ((p.2 : Set V₂) = ∅ ∧ IsIndepUnionCliques G₁ (p.1 : Set V₁)) ∨
          ((p.1 : Set V₁) = ∅ ∧ IsIndepUnionCliques G₂ (p.2 : Set V₂)) then
        Polynomial.X ^ (p.1.card + p.2.card)
      else 0) (fun S ↦ by
    have hL : Sum.inl ⁻¹' (S : Set (V₁ ⊕ V₂)) = (S.toLeft : Set V₁) := by ext u; simp
    have hR : Sum.inr ⁻¹' (S : Set (V₁ ⊕ V₂)) = (S.toRight : Set V₂) := by ext v; simp
    simp [finsetSumEquivJoin, isGeneralPositionSet_completeJoin_iff, hL, hR,
      Finset.card_toLeft_add_card_toRight])]
  have hlhs :
      (∑ p : Finset V₁ × Finset V₂,
        if (G₁.IsClique (p.1 : Set V₁) ∧ G₂.IsClique (p.2 : Set V₂)) ∨
            ((p.2 : Set V₂) = ∅ ∧ IsIndepUnionCliques G₁ (p.1 : Set V₁)) ∨
            ((p.1 : Set V₁) = ∅ ∧ IsIndepUnionCliques G₂ (p.2 : Set V₂)) then
          (Polynomial.X : Polynomial ℤ) ^ (p.1.card + p.2.card)
        else 0) =
      1 +
        (∑ S₂ ∈ Finset.univ.erase (∅ : Finset V₂),
          if IsIndepUnionCliques G₂ (S₂ : Set V₂) then Polynomial.X ^ S₂.card else 0) +
        ((∑ S₁ ∈ Finset.univ.erase (∅ : Finset V₁),
          if IsIndepUnionCliques G₁ (S₁ : Set V₁) then Polynomial.X ^ S₁.card else 0) +
        (∑ S₁ ∈ Finset.univ.erase (∅ : Finset V₁),
            if G₁.IsClique (S₁ : Set V₁) then Polynomial.X ^ S₁.card else 0) *
          ∑ S₂ ∈ Finset.univ.erase (∅ : Finset V₂),
            if G₂.IsClique (S₂ : Set V₂) then Polynomial.X ^ S₂.card else 0) := by
    rw [Fintype.sum_prod_type]
    have hsplit1 : ∀ f : Finset V₁ → Polynomial ℤ,
        ∑ S : Finset V₁, f S = f ∅ + ∑ S ∈ Finset.univ.erase ∅, f S := fun f ↦
      (Finset.add_sum_erase Finset.univ f (Finset.mem_univ ∅)).symm
    have hsplit2 : ∀ g : Finset V₂ → Polynomial ℤ,
        ∑ S : Finset V₂, g S = g ∅ + ∑ S ∈ Finset.univ.erase ∅, g S := fun g ↦
      (Finset.add_sum_erase Finset.univ g (Finset.mem_univ ∅)).symm
    rw [hsplit1]
    simp_rw [hsplit2, Finset.sum_add_distrib]
    have h00 :
        (if (G₁.IsClique ((∅ : Finset V₁) : Set V₁) ∧
                G₂.IsClique ((∅ : Finset V₂) : Set V₂)) ∨
            (((∅ : Finset V₂) : Set V₂) = ∅ ∧
                IsIndepUnionCliques G₁ ((∅ : Finset V₁) : Set V₁)) ∨
            (((∅ : Finset V₁) : Set V₁) = ∅ ∧
                IsIndepUnionCliques G₂ ((∅ : Finset V₂) : Set V₂)) then
          (Polynomial.X : Polynomial ℤ) ^ ((∅ : Finset V₁).card + (∅ : Finset V₂).card)
        else 0) = 1 := by
      simp
    have h0_right :
        ∑ S₂ ∈ Finset.univ.erase (∅ : Finset V₂),
          (if (G₁.IsClique ((∅ : Finset V₁) : Set V₁) ∧ G₂.IsClique (S₂ : Set V₂)) ∨
              ((S₂ : Set V₂) = ∅ ∧ IsIndepUnionCliques G₁ ((∅ : Finset V₁) : Set V₁)) ∨
              (((∅ : Finset V₁) : Set V₁) = ∅ ∧ IsIndepUnionCliques G₂ (S₂ : Set V₂)) then
            (Polynomial.X : Polynomial ℤ) ^ ((∅ : Finset V₁).card + S₂.card)
          else 0) =
        ∑ S₂ ∈ Finset.univ.erase (∅ : Finset V₂),
          (if IsIndepUnionCliques G₂ (S₂ : Set V₂) then Polynomial.X ^ S₂.card else 0) := by
      refine Finset.sum_congr rfl fun S₂ hS₂ ↦ ?_
      have hne : (S₂ : Set V₂) ≠ ∅ := by
        simpa [Finset.coe_eq_empty] using (Finset.mem_erase.mp hS₂).1
      simp only [Finset.coe_empty, isClique_empty, true_and, Finset.card_empty, zero_add]
      by_cases hU : IsIndepUnionCliques G₂ (S₂ : Set V₂)
      · simp [hU]
      · have hnc : ¬ G₂.IsClique (S₂ : Set V₂) := fun hc ↦ hU (IsClique.isIndepUnionCliques hc)
        simp [hU, hnc, hne]
    have h0_left :
        ∑ S₁ ∈ Finset.univ.erase (∅ : Finset V₁),
          (if (G₁.IsClique (S₁ : Set V₁) ∧ G₂.IsClique ((∅ : Finset V₂) : Set V₂)) ∨
              (((∅ : Finset V₂) : Set V₂) = ∅ ∧ IsIndepUnionCliques G₁ (S₁ : Set V₁)) ∨
              ((S₁ : Set V₁) = ∅ ∧ IsIndepUnionCliques G₂ ((∅ : Finset V₂) : Set V₂)) then
            (Polynomial.X : Polynomial ℤ) ^ (S₁.card + (∅ : Finset V₂).card)
          else 0) =
        ∑ S₁ ∈ Finset.univ.erase (∅ : Finset V₁),
          (if IsIndepUnionCliques G₁ (S₁ : Set V₁) then Polynomial.X ^ S₁.card else 0) := by
      refine Finset.sum_congr rfl fun S₁ hS₁ ↦ ?_
      have hne : (S₁ : Set V₁) ≠ ∅ := by
        simpa [Finset.coe_eq_empty] using (Finset.mem_erase.mp hS₁).1
      simp only [Finset.coe_empty, isClique_empty, and_true, Finset.card_empty, add_zero]
      by_cases hU : IsIndepUnionCliques G₁ (S₁ : Set V₁)
      · simp [hU]
      · have hnc : ¬ G₁.IsClique (S₁ : Set V₁) := fun hc ↦ hU (IsClique.isIndepUnionCliques hc)
        simp [hU, hnc, hne]
    have h12 :
        ∑ S₁ ∈ Finset.univ.erase (∅ : Finset V₁),
          ∑ S₂ ∈ Finset.univ.erase (∅ : Finset V₂),
            (if (G₁.IsClique (S₁ : Set V₁) ∧ G₂.IsClique (S₂ : Set V₂)) ∨
                ((S₂ : Set V₂) = ∅ ∧ IsIndepUnionCliques G₁ (S₁ : Set V₁)) ∨
                ((S₁ : Set V₁) = ∅ ∧ IsIndepUnionCliques G₂ (S₂ : Set V₂)) then
              (Polynomial.X : Polynomial ℤ) ^ (S₁.card + S₂.card)
            else 0) =
        (∑ S₁ ∈ Finset.univ.erase (∅ : Finset V₁),
            (if G₁.IsClique (S₁ : Set V₁) then Polynomial.X ^ S₁.card else 0)) *
          (∑ S₂ ∈ Finset.univ.erase (∅ : Finset V₂),
            (if G₂.IsClique (S₂ : Set V₂) then Polynomial.X ^ S₂.card else 0)) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun S₁ hS₁ ↦ Finset.sum_congr rfl fun S₂ hS₂ ↦ ?_
      have hne1 : (S₁ : Set V₁) ≠ ∅ := by
        simpa [Finset.coe_eq_empty] using (Finset.mem_erase.mp hS₁).1
      have hne2 : (S₂ : Set V₂) ≠ ∅ := by
        simpa [Finset.coe_eq_empty] using (Finset.mem_erase.mp hS₂).1
      by_cases hc1 : G₁.IsClique (S₁ : Set V₁) <;> by_cases hc2 : G₂.IsClique (S₂ : Set V₂) <;>
        simp [hne1, hne2, hc1, hc2, pow_add]
    rw [h00, h0_right, h0_left, h12]
  have hc1_sum :
      (∑ S : Finset V₁,
          if G₁.IsClique (S : Set V₁) then (Polynomial.X : Polynomial ℤ) ^ S.card else 0) =
        1 + ∑ S ∈ Finset.univ.erase (∅ : Finset V₁),
          (if G₁.IsClique (S : Set V₁) then Polynomial.X ^ S.card else 0) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset V₁))]
    simp
  have hc2_sum :
      (∑ S : Finset V₂,
          if G₂.IsClique (S : Set V₂) then (Polynomial.X : Polynomial ℤ) ^ S.card else 0) =
        1 + ∑ S ∈ Finset.univ.erase (∅ : Finset V₂),
          (if G₂.IsClique (S : Set V₂) then Polynomial.X ^ S.card else 0) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset V₂))]
    simp
  have hi1_sum :
      (∑ S : Finset V₁,
          if IsIndepUnionCliques G₁ (S : Set V₁) then
            (Polynomial.X : Polynomial ℤ) ^ S.card else 0) =
        1 + ∑ S ∈ Finset.univ.erase (∅ : Finset V₁),
          (if IsIndepUnionCliques G₁ (S : Set V₁) then Polynomial.X ^ S.card else 0) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset V₁))]
    simp
  have hi2_sum :
      (∑ S : Finset V₂,
          if IsIndepUnionCliques G₂ (S : Set V₂) then
            (Polynomial.X : Polynomial ℤ) ^ S.card else 0) =
        1 + ∑ S ∈ Finset.univ.erase (∅ : Finset V₂),
          (if IsIndepUnionCliques G₂ (S : Set V₂) then Polynomial.X ^ S.card else 0) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset V₂))]
    simp
  rw [hlhs, hc1_sum, hc2_sum, hi1_sum, hi2_sum]
  ring

/-- Empty-factor counterexample (`K_0 ∨ P_4`): `generalPositionPoly (K_0 ∨ P_4)` differs from
`(C(K_0) - 1)(C(P_4) - 1) + C_i(K_0) + C_i(P_4) - 1`, since the left-hand side is `1 + 4x + 6x^2`
while the right-hand side evaluates to `C_i(P_4)` with positive cubic coefficient. -/
theorem generalPositionPoly_completeJoin_empty_left_ne :
    generalPositionPoly ((⊥ : SimpleGraph Empty).completeJoin (pathGraph 4)) ≠
      (cliquePoly (⊥ : SimpleGraph Empty) - 1) * (cliquePoly (pathGraph 4) - 1) +
        indepUnionCliquePoly (⊥ : SimpleGraph Empty) +
        indepUnionCliquePoly (pathGraph 4) - 1 := by
  have e : (⊥ : SimpleGraph Empty).completeJoin (pathGraph 4) ≃g pathGraph 4 :=
    { toFun := Sum.elim Empty.elim id
      invFun := Sum.inr
      left_inv := fun | .inl x => Empty.elim x | .inr _ => rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        rintro (x | u) (y | v)
        · exact Empty.elim x
        · exact Empty.elim x
        · exact Empty.elim y
        · rfl }
  have hLHS :
      (generalPositionPoly ((⊥ : SimpleGraph Empty).completeJoin (pathGraph 4))).coeff 3 = 0 := by
    classical
    rw [Iso.generalPositionPoly_eq e, generalPositionPoly_coeff_eq_card_filter]
    have heq :
        Finset.univ.filter (fun S : Finset (Fin 4) ↦
          IsGeneralPositionSet (pathGraph 4) (S : Set (Fin 4)) ∧ S.card = 3) = ∅ := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      intro hS hcard
      let f := S.orderEmbOfFin hcard
      have ha : f 0 ∈ S := S.orderEmbOfFin_mem hcard 0
      have hb : f 1 ∈ S := S.orderEmbOfFin_mem hcard 1
      have hc : f 2 ∈ S := S.orderEmbOfFin_mem hcard 2
      have hab : f 0 < f 1 := f.strictMono (by decide)
      have hbc : f 1 < f 2 := f.strictMono (by decide)
      rw [isGeneralPositionSet_iff_dist] at hS
      refine hS ha hc hb (hab.trans hbc).ne hab.ne hbc.ne.symm
        ⟨preconnected_pathGraph 4 (f 0) (f 2), ?_⟩
      rw [dist_pathGraph_eq_natDist, dist_pathGraph_eq_natDist, dist_pathGraph_eq_natDist]
      have ha' : (f 0).val < (f 1).val := hab
      have hb' : (f 1).val < (f 2).val := hbc
      simp only [Nat.dist]
      omega
    rw [heq]
    simp
  have hC0 : cliquePoly (⊥ : SimpleGraph Empty) = 1 := by
    classical
    rw [cliquePoly_eq_sum_filter]
    have heq :
        Finset.univ.filter (fun S : Finset Empty ↦
          (⊥ : SimpleGraph Empty).IsClique (S : Set Empty)) = {∅} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim S ∅, fun h ↦ by simp [h]⟩
    rw [heq]
    simp
  have hCi0 : indepUnionCliquePoly (⊥ : SimpleGraph Empty) = 1 := by
    classical
    rw [indepUnionCliquePoly_eq_sum_filter]
    have heq :
        Finset.univ.filter (fun S : Finset Empty ↦
          IsIndepUnionCliques (⊥ : SimpleGraph Empty) (S : Set Empty)) = {∅} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim S ∅, fun h ↦ by simp [h]⟩
    rw [heq]
    simp
  have hS013 :
      IsIndepUnionCliques (pathGraph 4) (({0, 1, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
    rw [isIndepUnionCliques_def]
    intro u v w hu hv hw huv huw hvw huw' hwv'
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv hw
    simp only [pathGraph_adj] at huw' hwv' ⊢
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      rcases hw with rfl | rfl | rfl <;> omega
  have hRHS_pos :
      0 < ((cliquePoly (⊥ : SimpleGraph Empty) - 1) * (cliquePoly (pathGraph 4) - 1) +
        indepUnionCliquePoly (⊥ : SimpleGraph Empty) +
        indepUnionCliquePoly (pathGraph 4) - 1).coeff 3 := by
    rw [hC0, hCi0, sub_self, zero_mul, zero_add, add_sub_cancel_left]
    classical
    rw [indepUnionCliquePoly_coeff_eq_card_filter]
    have hmem : ({0, 1, 3} : Finset (Fin 4)) ∈
        Finset.univ.filter (fun S : Finset (Fin 4) ↦
          IsIndepUnionCliques (pathGraph 4) (S : Set (Fin 4)) ∧ S.card = 3) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS013, by decide⟩
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨{0, 1, 3}, hmem⟩)
  intro heq
  have h3 := congrArg (fun P : Polynomial ℤ ↦ P.coeff 3) heq
  omega

end CompleteJoinProp33

end Papers.arxiv_2401_05696
