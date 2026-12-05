module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07881.DiagramDecomposition
public import Papers.arxiv_2404_07881.MethodOfMoments

import Mathlib.Analysis.MeanInequalities
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Asymptotic Joint Moments, Normality, and Asymptotic Independence

Formalizes scalar $\eqinf$ closure properties, isolated double-edge component removal, and the
asymptotic normality and independence results from Section 4.2 (`results-statement.tex`,
`app-classification.tex`) of Jones and Pesenti, *"Fourier Analysis of Iterative Algorithms"*
(`arXiv:2404.07881`):

- `oneBranchTree_tendstoInDistribution_gaussian`,
  `unlabeledTree_tendstoInDistribution_gaussian` (`lem:Ztau-normal`)
- `oneBranch_unlabeledTree_asymptoticallyIndependent` (`lem:Ztau-indpt`)
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2404_07881

/-! ### Section 1: Scalar $\eqinf$ Algebra and Isolated Double-Edge Removal -/

private theorem scalar_finset_toList_map_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

theorem IsOrderAtMostOneScalarExpr.const (c : ℝ) :
    IsOrderAtMostOneScalarExpr (fun _ _ ↦ c) := by
  refine ⟨[(fun _ ↦ c, ScalarDiagram.empty)], ?_, fun n _ A _ ↦ ?_⟩
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    refine ⟨0, coeffDecayHalf_const c, ?_⟩
    have hiso0 : ScalarDiagram.empty.isolatedSet = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v; exact Fin.elim0 v
    change (ScalarDiagram.empty.numVerts : ℤ) - (ScalarDiagram.empty.edgeWeight : ℤ) +
        (ScalarDiagram.empty.isolatedSet.card : ℤ) ≤ 0
    rw [hiso0, Finset.card_empty]
    rw [ScalarDiagram.edgeWeight_eq, ScalarDiagram.empty_edges1, ScalarDiagram.empty_edges2,
      Multiset.card_zero, ScalarDiagram.empty_numVerts]
    norm_num
  · simp

theorem IsOrderAtMostOneScalarExpr.add {x y : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hx : IsOrderAtMostOneScalarExpr x) (hy : IsOrderAtMostOneScalarExpr y) :
    IsOrderAtMostOneScalarExpr (fun n A ↦ x n A + y n A) := by
  obtain ⟨L₁, h1, heq1⟩ := hx
  obtain ⟨L₂, h2, heq2⟩ := hy
  refine ⟨L₁ ++ L₂, fun t ht ↦ (List.mem_append.mp ht).elim (h1 t) (h2 t), fun n hn A hA ↦ ?_⟩
  dsimp only
  rw [List.map_append, List.sum_append, heq1 n hn A hA, heq2 n hn A hA]

theorem IsOrderAtMostOneScalarExpr.mul {x y : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hx : IsOrderAtMostOneScalarExpr x) (hy : IsOrderAtMostOneScalarExpr y) :
    IsOrderAtMostOneScalarExpr (fun n A ↦ x n A * y n A) := by
  classical
  obtain ⟨L₁, h1, heq1⟩ := hx
  obtain ⟨L₂, h2, heq2⟩ := hy
  let mulPair (t₁ t₂ : (ℕ → ℝ) × ScalarDiagram) : List ((ℕ → ℝ) × ScalarDiagram) :=
    let f : Fin 2 → ScalarDiagram := ![t₁.2, t₂.2]
    (Finset.univ : Finset (ScalarIntersectionPattern f)).toList.map
      (fun P ↦ (fun n ↦ t₁.1 n * t₂.1 n, (ScalarDiagram.disjointUnion f).quotientBy P.1))
  refine ⟨L₁.flatMap (fun t₁ ↦ L₂.flatMap (fun t₂ ↦ mulPair t₁ t₂)), ?_, ?_⟩
  · intro s hs
    obtain ⟨t₁, ht₁, hs1⟩ := List.mem_flatMap.mp hs
    obtain ⟨t₂, ht₂, hs2⟩ := List.mem_flatMap.mp hs1
    obtain ⟨P, _, rfl⟩ := List.mem_map.mp hs2
    obtain ⟨m₁, hd₁, he₁⟩ := h1 t₁ ht₁
    obtain ⟨m₂, hd₂, he₂⟩ := h2 t₂ ht₂
    refine ⟨m₁ + m₂, coeffDecayHalf_mul hd₁ hd₂, ?_⟩
    have hle := ScalarDiagram.quotientBy_disjointUnion_combExponent_le ![t₁.2, t₂.2] P
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
    dsimp only
    omega
  · intro n hn A hA
    dsimp only
    rw [heq1 n hn A hA, heq2 n hn A hA]
    clear h1 h2 heq1 heq2 x y
    induction L₁ with
    | nil => simp
    | cons t₁ l₁ ih₁ =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
        List.sum_append, add_mul, ih₁]
      congr 1
      clear ih₁ l₁
      induction L₂ with
      | nil => simp
      | cons t₂ l₂ ih₂ =>
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
          List.sum_append, mul_add, ih₂]
        congr 1
        dsimp only [mulPair]
        rw [List.map_map]
        have hsum := scalar_finset_toList_map_sum
          (Finset.univ : Finset (ScalarIntersectionPattern ![t₁.2, t₂.2]))
          (fun P ↦ t₁.1 n * t₂.1 n *
            ((ScalarDiagram.disjointUnion ![t₁.2, t₂.2]).quotientBy P.1).evalScalar A)
        change _ = (Finset.univ.toList.map fun P : ScalarIntersectionPattern ![t₁.2, t₂.2] ↦
            t₁.1 n * t₂.1 n *
              ((ScalarDiagram.disjointUnion ![t₁.2, t₂.2]).quotientBy P.1).evalScalar A).sum
        rw [hsum, ← Finset.mul_sum,
          ← prod_evalScalar_eq_sum_intersectionPattern ![t₁.2, t₂.2] A]
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring

theorem scalarDiagramEqInf_mul
    {x₁ y₁ x₂ y₂ : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → ℝ}
    (h₁ : ScalarDiagramEqInf x₁ y₁) (h₂ : ScalarDiagramEqInf x₂ y₂)
    (hy₁ : IsOrderAtMostOneScalarExpr y₁) (hx₂ : IsOrderAtMostOneScalarExpr x₂) :
    ScalarDiagramEqInf (fun n A ↦ x₁ n A * x₂ n A) (fun n A ↦ y₁ n A * y₂ n A) := by
  have hd₁ : ScalarDiagramEqInf (fun n A ↦ x₁ n A - y₁ n A) (fun _ _ ↦ 0) := by
    obtain ⟨L, hn, heq⟩ := h₁
    exact ⟨L, hn, fun n h A hA ↦ by rw [sub_zero]; exact heq n h A hA⟩
  have hd₂ : ScalarDiagramEqInf (fun n A ↦ x₂ n A - y₂ n A) (fun _ _ ↦ 0) := by
    obtain ⟨L, hn, heq⟩ := h₂
    exact ⟨L, hn, fun n h A hA ↦ by rw [sub_zero]; exact heq n h A hA⟩
  have hm₁ := scalarDiagramEqInf_mul_scalar_zero_left hd₁ hx₂
  have hm₂ := scalarDiagramEqInf_mul_scalar_zero_left hd₂ hy₁
  obtain ⟨L, hneg, heq⟩ := hm₁.add hm₂
  refine ⟨L, hneg, fun n hn A hA ↦ ?_⟩
  have h := heq n hn A hA
  simp only [add_zero, sub_zero] at h
  rw [← h]; ring

theorem scalarDiagramEqInf_prod {ι : Type*} (s : Finset ι)
    {x y : ι → ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hx : ∀ j ∈ s, IsOrderAtMostOneScalarExpr (x j))
    (hy : ∀ j ∈ s, IsOrderAtMostOneScalarExpr (y j))
    (hxy : ∀ j ∈ s, ScalarDiagramEqInf (x j) (y j)) :
    IsOrderAtMostOneScalarExpr (fun n A ↦ ∏ j ∈ s, x j n A) ∧
    IsOrderAtMostOneScalarExpr (fun n A ↦ ∏ j ∈ s, y j n A) ∧
    ScalarDiagramEqInf (fun n A ↦ ∏ j ∈ s, x j n A) (fun n A ↦ ∏ j ∈ s, y j n A) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨IsOrderAtMostOneScalarExpr.const 1, IsOrderAtMostOneScalarExpr.const 1,
      ScalarDiagramEqInf.refl (fun _ _ ↦ 1)⟩
  | @insert a s ha ih =>
    have ih' := ih (fun j hj ↦ hx j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hy j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hxy j (Finset.mem_insert_of_mem hj))
    have ha_x := hx a (Finset.mem_insert_self a s)
    have ha_y := hy a (Finset.mem_insert_self a s)
    have ha_xy := hxy a (Finset.mem_insert_self a s)
    refine ⟨?_, ?_, ?_⟩
    · simpa [Finset.prod_insert ha] using ha_x.mul ih'.1
    · simpa [Finset.prod_insert ha] using ha_y.mul ih'.2.1
    · simpa [Finset.prod_insert ha] using scalarDiagramEqInf_mul ha_xy ih'.2.2 ha_y ih'.1

/-- Predicate that `{u, w}` forms an isolated 2-vertex double-edge component in a scalar
diagram $\alpha$. -/
@[expose] def ScalarDiagram.IsIsolatedDoubleEdge (α : ScalarDiagram)
    (u w : Fin α.numVerts) : Prop :=
  u ≠ w ∧
  α.edges1.count s(u, w) = 2 ∧
  (∀ e ∈ α.edges1, (u ∈ e ∨ w ∈ e) → e = s(u, w)) ∧
  (∀ e ∈ α.edges2, u ∉ e ∧ w ∉ e)

private lemma scalar_double_edge_count_ge_two_equiv {m : ℕ} (u w : Fin m) :
    Fintype.card { v : Fin m // v ≠ u ∧ v ≠ w } = m - (if u = w then 1 else 2) := by
  classical
  have heq : Fintype.card { v : Fin m // v ≠ u ∧ v ≠ w } =
      (Finset.univ \ {u, w} : Finset (Fin m)).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun v ↦ ⟨v.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
          simp [Finset.mem_insert, Finset.mem_singleton, v.2.1, v.2.2]⟩⟩
        invFun := fun v ↦ ⟨v.1, by
          have hv := (Finset.mem_sdiff.mp v.2).2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
          exact hv⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
  by_cases h : u = w
  · subst h; simp
  · rw [ite_eq_right h, Finset.card_pair h]

/-- Removing a 2-vertex isolated double-edge component `{u, w}` from a scalar diagram `α`. -/
abbrev ScalarDiagram.removeIsolatedDoubleEdge (α : ScalarDiagram) (u w : Fin α.numVerts)
    (h : α.IsIsolatedDoubleEdge u w) : ScalarDiagram :=
  have hcard : Fintype.card { v : Fin α.numVerts // v ≠ u ∧ v ≠ w } = α.numVerts - 2 := by
    rw [scalar_double_edge_count_ge_two_equiv, ite_eq_right h.1]
  let eDel : { v : Fin α.numVerts // v ≠ u ∧ v ≠ w } ≃ Fin (α.numVerts - 2) :=
    Fintype.equivFinOfCardEq hcard
  { numVerts := α.numVerts - 2
    edges1 :=
      if hne : 0 < α.numVerts - 2 then
        let mapV' : Fin α.numVerts → Fin (α.numVerts - 2) := fun v ↦
          if hv : v ≠ u ∧ v ≠ w then eDel ⟨v, hv⟩ else ⟨0, hne⟩
        ((α.edges1.erase s(u, w)).erase s(u, w)).map (Sym2.map mapV')
      else 0
    edges2 :=
      if hne : 0 < α.numVerts - 2 then
        let mapV' : Fin α.numVerts → Fin (α.numVerts - 2) := fun v ↦
          if hv : v ≠ u ∧ v ≠ w then eDel ⟨v, hv⟩ else ⟨0, hne⟩
        α.edges2.map (Sym2.map mapV')
      else 0
    no_isolated := by
      intro x
      have hne : 0 < α.numVerts - 2 := Nat.lt_of_le_of_lt (Nat.zero_le x.1) x.2
      let mapV' : Fin α.numVerts → Fin (α.numVerts - 2) := fun v ↦
        if hv : v ≠ u ∧ v ≠ w then eDel ⟨v, hv⟩ else ⟨0, hne⟩
      obtain ⟨⟨v, hv⟩, hvx⟩ := eDel.surjective x
      obtain ⟨e, he, hve⟩ := α.no_isolated v
      have he_ne : e ≠ s(u, w) := by
        intro heq; subst heq
        rcases Sym2.mem_iff.mp hve with hvu | hvw
        · exact hv.1 hvu
        · exact hv.2 hvw
      have hmapv : mapV' v = x := by dsimp only [mapV']; rw [dite_eq_left hv, hvx]
      refine ⟨e.map mapV', ?_, Sym2.mem_map.mpr ⟨v, hve, hmapv⟩⟩
      rcases Multiset.mem_add.mp he with h1 | h2
      · refine Multiset.mem_add.mpr (Or.inl ?_)
        simp only [hne, ↓reduceDIte]
        exact Multiset.mem_map_of_mem _
          ((Multiset.mem_erase_of_ne he_ne).mpr ((Multiset.mem_erase_of_ne he_ne).mpr h1))
      · refine Multiset.mem_add.mpr (Or.inr ?_)
        simp only [hne, ↓reduceDIte]
        exact Multiset.mem_map_of_mem _ h2 }

theorem ScalarDiagram.removeIsolatedDoubleEdge_numVerts (α : ScalarDiagram)
    (u w : Fin α.numVerts) (h : α.IsIsolatedDoubleEdge u w) :
    (α.removeIsolatedDoubleEdge u w h).numVerts = α.numVerts - 2 := rfl

theorem ScalarDiagram.removeIsolatedDoubleEdge_edges1 (α : ScalarDiagram)
    (u w : Fin α.numVerts) (h : α.IsIsolatedDoubleEdge u w) :
    (α.removeIsolatedDoubleEdge u w h).edges1 =
      if hne : 0 < α.numVerts - 2 then
        let hcard : Fintype.card { v : Fin α.numVerts // v ≠ u ∧ v ≠ w } = α.numVerts - 2 := by
          rw [scalar_double_edge_count_ge_two_equiv, ite_eq_right h.1]
        let eDel : { v : Fin α.numVerts // v ≠ u ∧ v ≠ w } ≃ Fin (α.numVerts - 2) :=
          Fintype.equivFinOfCardEq hcard
        let mapV' : Fin α.numVerts → Fin (α.numVerts - 2) := fun v ↦
          if hv : v ≠ u ∧ v ≠ w then eDel ⟨v, hv⟩ else ⟨0, hne⟩
        ((α.edges1.erase s(u, w)).erase s(u, w)).map (Sym2.map mapV')
      else 0 := rfl

theorem ScalarDiagram.removeIsolatedDoubleEdge_edges2 (α : ScalarDiagram)
    (u w : Fin α.numVerts) (h : α.IsIsolatedDoubleEdge u w) :
    (α.removeIsolatedDoubleEdge u w h).edges2 =
      if hne : 0 < α.numVerts - 2 then
        let hcard : Fintype.card { v : Fin α.numVerts // v ≠ u ∧ v ≠ w } = α.numVerts - 2 := by
          rw [scalar_double_edge_count_ge_two_equiv, ite_eq_right h.1]
        let eDel : { v : Fin α.numVerts // v ≠ u ∧ v ≠ w } ≃ Fin (α.numVerts - 2) :=
          Fintype.equivFinOfCardEq hcard
        let mapV' : Fin α.numVerts → Fin (α.numVerts - 2) := fun v ↦
          if hv : v ≠ u ∧ v ≠ w then eDel ⟨v, hv⟩ else ⟨0, hne⟩
        α.edges2.map (Sym2.map mapV')
      else 0 := rfl

/-- Replacing a 2-vertex isolated double-edge component `{u, w}` by a single 2-labeled edge
gives a negligible term when scaled by `n⁻¹`. -/
abbrev ScalarDiagram.replaceIsolatedDoubleEdge (α : ScalarDiagram) (u w : Fin α.numVerts)
    (_h : α.IsIsolatedDoubleEdge u w) : ScalarDiagram where
  numVerts := α.numVerts
  edges1 := (α.edges1.erase s(u, w)).erase s(u, w)
  edges2 := s(u, w) ::ₘ α.edges2
  no_isolated := by
    intro v
    by_cases hvu : v = u
    · refine ⟨s(u, w), Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)), ?_⟩
      rw [hvu]; exact Sym2.mem_mk_left u w
    · by_cases hvw : v = w
      · refine ⟨s(u, w), Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)), ?_⟩
        rw [hvw]; exact Sym2.mem_mk_right u w
      · obtain ⟨e, he, hmem⟩ := α.no_isolated v
        have heq : e ≠ s(u, w) := by
          intro h1; subst h1
          rcases Sym2.mem_iff.mp hmem with h2 | h2
          · exact hvu h2
          · exact hvw h2
        refine ⟨e, ?_, hmem⟩
        rcases Multiset.mem_add.mp he with h1 | h2
        · exact Multiset.mem_add.mpr (Or.inl
            ((Multiset.mem_erase_of_ne heq).mpr ((Multiset.mem_erase_of_ne heq).mpr h1)))
        · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h2))

theorem ScalarDiagram.remove_isolated_double_edge_eqInf {b : ℕ → ℝ} {α : ScalarDiagram}
    (hb : ∃ m : ℕ, CoeffDecayHalf b m ∧ α.combExponent ≤ (m : ℤ) + 2)
    {u w : Fin α.numVerts} (h : α.IsIsolatedDoubleEdge u w) :
    ScalarDiagramEqInf
      (fun n A ↦ (b n * (n : ℝ)⁻¹) * α.evalScalar A)
      (fun n A ↦ b n * (α.removeIsolatedDoubleEdge u w h).evalScalar A) := by
  classical
  obtain ⟨m, hdec, hexp⟩ := hb
  let α₀ := α.removeIsolatedDoubleEdge u w h
  let α₂ := α.replaceIsolatedDoubleEdge u w h
  have h2le : 2 ≤ α.numVerts := by
    have hlt : 1 < α.numVerts := by
      simpa using Fintype.one_lt_card_iff.mpr ⟨u, w, h.1⟩
    omega
  have hmem1 : s(u, w) ∈ α.edges1 := Multiset.count_pos.mp (by rw [h.2.1]; omega)
  have hmem2 : s(u, w) ∈ α.edges1.erase s(u, w) := by
    rw [← Multiset.count_pos, Multiset.count_erase_self, h.2.1]; omega
  have h1_split : α.edges1 = s(u, w) ::ₘ s(u, w) ::ₘ ((α.edges1.erase s(u, w)).erase s(u, w)) :=
    calc α.edges1 = s(u, w) ::ₘ α.edges1.erase s(u, w) := (Multiset.cons_erase hmem1).symm
      _ = s(u, w) ::ₘ s(u, w) ::ₘ ((α.edges1.erase s(u, w)).erase s(u, w)) :=
          congrArg (Multiset.cons s(u, w)) (Multiset.cons_erase hmem2).symm
  let rem1 := (α.edges1.erase s(u, w)).erase s(u, w)
  have hrem_no : ∀ e ∈ rem1 + α.edges2, u ∉ e ∧ w ∉ e := by
    intro e he
    rcases Multiset.mem_add.mp he with h1 | h2
    · have h1' : e ∈ α.edges1 := Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase h1)
      have he_ne : e ≠ s(u, w) := by
        intro hEq; subst hEq
        have hc : rem1.count s(u, w) = 0 := by
          dsimp only [rem1]; rw [Multiset.count_erase_self, Multiset.count_erase_self, h.2.1]
        exact Multiset.count_eq_zero.mp hc h1
      exact ⟨fun hu ↦ he_ne (h.2.2.1 e h1' (Or.inl hu)),
        fun hw ↦ he_ne (h.2.2.1 e h1' (Or.inr hw))⟩
    · exact h.2.2.2 e h2
  have h2_exp : α₂.combExponent ≤ α.combExponent - 2 := by
    have hV : α₂.numVerts = α.numVerts := rfl
    have hE : α₂.edgeWeight = α.edgeWeight := by
      dsimp only [ScalarDiagram.edgeWeight_eq, α₂, ScalarDiagram.replaceIsolatedDoubleEdge]
      conv_rhs => rw [h1_split]
      simp only [Multiset.card_cons]; omega
    have hu_in : u ∈ α.isolatedSet := by
      simp only [ScalarDiagram.isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      intro e he hmem
      rcases Multiset.mem_add.mp he with he1 | he2
      · have heq := h.2.2.1 e he1 (Or.inl hmem)
        subst heq; right; dsimp only [ScalarDiagram.allEdges_eq]
        rw [Multiset.count_add, h.2.1]; omega
      · exact absurd hmem (h.2.2.2 e he2).1
    have hw_in : w ∈ α.isolatedSet := by
      simp only [ScalarDiagram.isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      intro e he hmem
      rcases Multiset.mem_add.mp he with he1 | he2
      · have heq := h.2.2.1 e he1 (Or.inr hmem)
        subst heq; right; dsimp only [ScalarDiagram.allEdges_eq]
        rw [Multiset.count_add, h.2.1]; omega
      · exact absurd hmem (h.2.2.2 e he2).2
    have hnot_rem1 : s(u, w) ∉ rem1 := by
      rw [← Multiset.count_eq_zero]
      dsimp only [rem1]; rw [Multiset.count_erase_self, Multiset.count_erase_self, h.2.1]
    have hnot_e2 : s(u, w) ∉ α.edges2 := fun hm ↦ (h.2.2.2 _ hm).1 (Sym2.mem_mk_left u w)
    have hu_not : u ∉ α₂.isolatedSet := by
      simp only [ScalarDiagram.isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and,
        not_forall]
      refine ⟨s(u, w), Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)),
        Sym2.mem_mk_left u w, ?_⟩
      push Not
      refine ⟨by rw [Sym2.mk_isDiag_iff]; exact h.1, ?_⟩
      dsimp only [ScalarDiagram.allEdges_eq, α₂, ScalarDiagram.replaceIsolatedDoubleEdge]
      rw [Multiset.count_add, Multiset.count_eq_zero.mpr hnot_rem1, Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr hnot_e2]; omega
    have hw_not : w ∉ α₂.isolatedSet := by
      simp only [ScalarDiagram.isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and,
        not_forall]
      refine ⟨s(u, w), Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)),
        Sym2.mem_mk_right u w, ?_⟩
      push Not
      refine ⟨by rw [Sym2.mk_isDiag_iff]; exact h.1, ?_⟩
      dsimp only [ScalarDiagram.allEdges_eq, α₂, ScalarDiagram.replaceIsolatedDoubleEdge]
      rw [Multiset.count_add, Multiset.count_eq_zero.mpr hnot_rem1, Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr hnot_e2]; omega
    have hsub : α₂.isolatedSet ⊆ (α.isolatedSet.erase u).erase w := by
      intro v hv
      refine Finset.mem_erase.mpr ⟨fun hvw ↦ hw_not (hvw ▸ hv),
        Finset.mem_erase.mpr ⟨fun hvu ↦ hu_not (hvu ▸ hv), ?_⟩⟩
      simp only [ScalarDiagram.isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      intro e he hmem
      by_cases heq : e = s(u, w)
      · subst heq; right; dsimp only [ScalarDiagram.allEdges_eq]
        rw [Multiset.count_add, h.2.1]; omega
      · have he' : e ∈ α₂.allEdges := by
          rcases Multiset.mem_add.mp he with he1 | he2
          · exact Multiset.mem_add.mpr (Or.inl
              ((Multiset.mem_erase_of_ne heq).mpr ((Multiset.mem_erase_of_ne heq).mpr he1)))
          · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem he2))
        rcases hv e he' hmem with hd | hcnt
        · exact Or.inl hd
        · right
          dsimp only [ScalarDiagram.allEdges_eq, α₂, ScalarDiagram.replaceIsolatedDoubleEdge]
            at hcnt ⊢
          rw [Multiset.count_add, Multiset.count_erase_of_ne heq, Multiset.count_erase_of_ne heq,
            Multiset.count_cons_of_ne heq] at hcnt
          rw [Multiset.count_add]; exact hcnt
    have hcard_lt : α₂.isolatedSet.card + 2 ≤ α.isolatedSet.card := by
      have h1 := Finset.card_le_card hsub
      have hw_er : w ∈ α.isolatedSet.erase u := Finset.mem_erase.mpr ⟨h.1.symm, hw_in⟩
      rw [Finset.card_erase_of_mem hw_er, Finset.card_erase_of_mem hu_in] at h1
      have : 1 ≤ α.isolatedSet.card := Finset.card_pos.mpr ⟨u, hu_in⟩
      have : 2 ≤ α.isolatedSet.card := by
        exact Finset.one_lt_card.mpr ⟨u, hu_in, w, hw_in, h.1⟩
      omega
    dsimp only [ScalarDiagram.combExponent_eq]
    omega
  have h0_exp : α₀.combExponent = α.combExponent - 2 := by
    have hV : α₀.numVerts + 2 = α.numVerts := by dsimp only [α₀]; omega
    by_cases hne : 0 < α.numVerts - 2
    · have hE : α₀.edgeWeight + 2 = α.edgeWeight := by
        dsimp only [ScalarDiagram.edgeWeight_eq, α₀, ScalarDiagram.removeIsolatedDoubleEdge]
        simp only [hne, ↓reduceDIte, Multiset.card_map]
        conv_rhs => rw [h1_split]
        simp only [Multiset.card_cons]; omega
      have hcard : Fintype.card { v : Fin α.numVerts // v ≠ u ∧ v ≠ w } = α.numVerts - 2 := by
        rw [scalar_double_edge_count_ge_two_equiv, ite_eq_right h.1]
      let eDel : { v : Fin α.numVerts // v ≠ u ∧ v ≠ w } ≃ Fin (α.numVerts - 2) :=
        Fintype.equivFinOfCardEq hcard
      let mapV' : Fin α.numVerts → Fin α₀.numVerts := fun v ↦
        if hv : v ≠ u ∧ v ≠ w then eDel ⟨v, hv⟩ else ⟨0, hne⟩
      have hmap_inj : ∀ e₁ ∈ rem1 + α.edges2, ∀ e₂ ∈ rem1 + α.edges2,
          e₁.map mapV' = e₂.map mapV' → e₁ = e₂ := by
        intro e₁ he₁ e₂ he₂ heq
        induction e₁ using Sym2.ind with | _ a b =>
        induction e₂ using Sym2.ind with | _ c d =>
        have ha : a ≠ u ∧ a ≠ w := ⟨fun ha' ↦ (hrem_no _ he₁).1 (ha' ▸ Sym2.mem_mk_left a b),
          fun ha' ↦ (hrem_no _ he₁).2 (ha' ▸ Sym2.mem_mk_left a b)⟩
        have hb : b ≠ u ∧ b ≠ w := ⟨fun hb' ↦ (hrem_no _ he₁).1 (hb' ▸ Sym2.mem_mk_right a b),
          fun hb' ↦ (hrem_no _ he₁).2 (hb' ▸ Sym2.mem_mk_right a b)⟩
        have hc : c ≠ u ∧ c ≠ w := ⟨fun hc' ↦ (hrem_no _ he₂).1 (hc' ▸ Sym2.mem_mk_left c d),
          fun hc' ↦ (hrem_no _ he₂).2 (hc' ▸ Sym2.mem_mk_left c d)⟩
        have hd : d ≠ u ∧ d ≠ w := ⟨fun hd' ↦ (hrem_no _ he₂).1 (hd' ▸ Sym2.mem_mk_right c d),
          fun hd' ↦ (hrem_no _ he₂).2 (hd' ▸ Sym2.mem_mk_right c d)⟩
        simp only [Sym2.map_mk, mapV', dite_eq_left ha, dite_eq_left hb, dite_eq_left hc,
          dite_eq_left hd, Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hac : a = c := congrArg Subtype.val (eDel.injective (Fin.ext (congrArg Fin.val h1)))
          have hbd : b = d := congrArg Subtype.val (eDel.injective (Fin.ext (congrArg Fin.val h2)))
          rw [hac, hbd]
        · have had : a = d := congrArg Subtype.val (eDel.injective (Fin.ext (congrArg Fin.val h1)))
          have hbc : b = c := congrArg Subtype.val (eDel.injective (Fin.ext (congrArg Fin.val h2)))
          rw [had, hbc, Sym2.eq_swap]
      have hall_α₀ : α₀.allEdges = (rem1 + α.edges2).map (Sym2.map mapV') := by
        dsimp only [ScalarDiagram.allEdges_eq, α₀, ScalarDiagram.removeIsolatedDoubleEdge]
        simp only [hne, ↓reduceDIte, Multiset.map_add]
        rfl
      have hcount_eq : ∀ e ∈ rem1 + α.edges2,
          α₀.allEdges.count (e.map mapV') = (rem1 + α.edges2).count e := by
        intro e he
        rw [hall_α₀, Multiset.count_map]
        have hfilt : (rem1 + α.edges2).filter (fun e' ↦ e.map mapV' = e'.map mapV') =
            (rem1 + α.edges2).filter (fun e' ↦ e = e') :=
          Multiset.filter_congr fun e' he' ↦
            ⟨fun hEq ↦ hmap_inj e he e' he' hEq, fun hEq ↦ hEq ▸ rfl⟩
        rw [hfilt, Multiset.count_eq_card_filter_eq]
      have hu_in : u ∈ α.isolatedSet := by
        simp only [ScalarDiagram.isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and]
        intro e he hmem
        rcases Multiset.mem_add.mp he with he1 | he2
        · have heq := h.2.2.1 e he1 (Or.inl hmem)
          subst heq; right; dsimp only [ScalarDiagram.allEdges_eq]
          rw [Multiset.count_add, h.2.1]; omega
        · exact absurd hmem (h.2.2.2 e he2).1
      have hw_in : w ∈ α.isolatedSet := by
        simp only [ScalarDiagram.isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and]
        intro e he hmem
        rcases Multiset.mem_add.mp he with he1 | he2
        · have heq := h.2.2.1 e he1 (Or.inr hmem)
          subst heq; right; dsimp only [ScalarDiagram.allEdges_eq]
          rw [Multiset.count_add, h.2.1]; omega
        · exact absurd hmem (h.2.2.2 e he2).2
      have hbij : α₀.isolatedSet.card = ((α.isolatedSet.erase u).erase w).card := by
        refine Finset.card_bij (fun x _ ↦ (eDel.symm x).1) ?_ ?_ ?_
        · intro x hx
          simp only [ScalarDiagram.isolatedSet_eq, Finset.mem_filter, Finset.mem_univ,
            true_and] at hx
          refine Finset.mem_erase.mpr ⟨(eDel.symm x).2.2,
            Finset.mem_erase.mpr ⟨(eDel.symm x).2.1, ?_⟩⟩
          simp only [ScalarDiagram.isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and]
          intro e he hmem
          by_cases heq : e = s(u, w)
          · subst heq; right; dsimp only [ScalarDiagram.allEdges_eq]
            rw [Multiset.count_add, h.2.1]; omega
          · have he_rem : e ∈ rem1 + α.edges2 := by
              rcases Multiset.mem_add.mp he with h1 | h2
              · exact Multiset.mem_add.mpr (Or.inl
                  ((Multiset.mem_erase_of_ne heq).mpr ((Multiset.mem_erase_of_ne heq).mpr h1)))
              · exact Multiset.mem_add.mpr (Or.inr h2)
            have hmap_x : mapV' (eDel.symm x).1 = x := by
              dsimp only [mapV']; rw [dite_eq_left (eDel.symm x).2, eDel.apply_symm_apply]
            have he_img : e.map mapV' ∈ α₀.allEdges := by
              rw [hall_α₀]; exact Multiset.mem_map_of_mem _ he_rem
            rcases hx (e.map mapV') he_img (Sym2.mem_map.mpr ⟨_, hmem, hmap_x⟩) with hd | hcnt
            · left
              induction e using Sym2.ind with | _ a b =>
              have ha : a ≠ u ∧ a ≠ w :=
                ⟨fun h' ↦ (hrem_no _ he_rem).1 (h' ▸ Sym2.mem_mk_left a b),
                 fun h' ↦ (hrem_no _ he_rem).2 (h' ▸ Sym2.mem_mk_left a b)⟩
              have hb : b ≠ u ∧ b ≠ w :=
                ⟨fun h' ↦ (hrem_no _ he_rem).1 (h' ▸ Sym2.mem_mk_right a b),
                 fun h' ↦ (hrem_no _ he_rem).2 (h' ▸ Sym2.mem_mk_right a b)⟩
              simp only [Sym2.map_mk, Sym2.mk_isDiag_iff, mapV', dite_eq_left ha,
                dite_eq_left hb] at hd ⊢
              exact congrArg Subtype.val (eDel.injective (Fin.ext (congrArg Fin.val hd)))
            · right
              rw [hcount_eq e he_rem] at hcnt
              dsimp only [ScalarDiagram.allEdges_eq, rem1] at hcnt ⊢
              rw [Multiset.count_add, Multiset.count_erase_of_ne heq,
                Multiset.count_erase_of_ne heq] at hcnt
              rw [Multiset.count_add]; exact hcnt
        · intro x₁ _ x₂ _ heq
          exact Fin.ext (congrArg Fin.val (Equiv.injective eDel.symm (Subtype.ext heq)))
        · intro v hv
          obtain ⟨hvw, hv'⟩ := Finset.mem_erase.mp hv
          obtain ⟨hvu, hv_iso⟩ := Finset.mem_erase.mp hv'
          simp only [ScalarDiagram.isolatedSet_eq, Finset.mem_filter, Finset.mem_univ,
            true_and] at hv_iso
          refine ⟨(eDel ⟨v, hvu, hvw⟩ : Fin α₀.numVerts), ?_, by simp⟩
          simp only [ScalarDiagram.isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and]
          intro e' he' hmem'
          rw [hall_α₀] at he'
          obtain ⟨e, he_rem, rfl⟩ := Multiset.mem_map.mp he'
          have hv_mem : v ∈ e := by
            obtain ⟨a, hae, hmapa⟩ := Sym2.mem_map.mp hmem'
            have ha : a ≠ u ∧ a ≠ w :=
              ⟨fun h' ↦ (hrem_no _ he_rem).1 (h' ▸ hae),
               fun h' ↦ (hrem_no _ he_rem).2 (h' ▸ hae)⟩
            dsimp only [mapV'] at hmapa; rw [dite_eq_left ha] at hmapa
            have hav : a = v :=
              congrArg Subtype.val (eDel.injective (Fin.ext (congrArg Fin.val hmapa)))
            rwa [← hav]
          have he_all : e ∈ α.allEdges := by
            rcases Multiset.mem_add.mp he_rem with h1 | h2
            · exact Multiset.mem_add.mpr (Or.inl
                (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase h1)))
            · exact Multiset.mem_add.mpr (Or.inr h2)
          have he_ne : e ≠ s(u, w) := fun heq ↦ by
            subst heq; exact (hrem_no _ he_rem).1 (Sym2.mem_mk_left u w)
          rcases hv_iso e he_all hv_mem with hd | hcnt
          · left
            induction e using Sym2.ind with | _ a b =>
            simp only [Sym2.mk_isDiag_iff, Sym2.map_mk] at hd ⊢; rw [hd]
          · right
            rw [hcount_eq e he_rem]
            dsimp only [ScalarDiagram.allEdges_eq, rem1] at hcnt ⊢
            rw [Multiset.count_add, Multiset.count_erase_of_ne he_ne,
              Multiset.count_erase_of_ne he_ne]
            rw [Multiset.count_add] at hcnt; exact hcnt
      have hw_er : w ∈ α.isolatedSet.erase u := Finset.mem_erase.mpr ⟨h.1.symm, hw_in⟩
      rw [Finset.card_erase_of_mem hw_er, Finset.card_erase_of_mem hu_in] at hbij
      have : 2 ≤ α.isolatedSet.card := Finset.one_lt_card.mpr ⟨u, hu_in, w, hw_in, h.1⟩
      have hI : α₀.isolatedSet.card + 2 = α.isolatedSet.card := by omega
      have hc0 : α₀.combExponent =
          (α₀.numVerts : ℤ) - (α₀.edgeWeight : ℤ) + (α₀.isolatedSet.card : ℤ) := rfl
      have hc : α.combExponent =
          (α.numVerts : ℤ) - (α.edgeWeight : ℤ) + (α.isolatedSet.card : ℤ) := rfl
      omega
    · have hnum2 : α.numVerts = 2 := by omega
      have h0 : α₀.numVerts = 0 := by dsimp only [α₀]; omega
      have huw_univ : ∀ v : Fin α.numVerts, v = u ∨ v = w := by
        intro v
        by_contra hnot
        push Not at hnot
        have hlt : 2 < Fintype.card (Fin α.numVerts) := by
          rw [← Finset.card_univ]
          have hsub : ({v, u, w} : Finset (Fin α.numVerts)) ⊆ Finset.univ := Finset.subset_univ _
          have hc3 : ({v, u, w} : Finset (Fin α.numVerts)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hnot.1, hnot.2]), Finset.card_pair h.1]
          have := Finset.card_le_card hsub; linarith
        simp at hlt; omega
      have h1_eq : α.edges1 = {s(u, w), s(u, w)} := by
        rw [h1_split]
        have hrem0 : rem1 = 0 := by
          rw [Multiset.eq_zero_iff_forall_notMem]
          intro e he
          induction e using Sym2.ind with | _ a b =>
          rcases huw_univ a with rfl | rfl
          · exact (hrem_no _ (Multiset.mem_add.mpr (Or.inl he))).1 (Sym2.mem_mk_left _ _)
          · exact (hrem_no _ (Multiset.mem_add.mpr (Or.inl he))).2 (Sym2.mem_mk_left _ _)
        change s(u, w) ::ₘ s(u, w) ::ₘ rem1 = _
        rw [hrem0]; rfl
      have h2_eq : α.edges2 = 0 := by
        rw [Multiset.eq_zero_iff_forall_notMem]
        intro e he
        induction e using Sym2.ind with | _ a b =>
        rcases huw_univ a with rfl | rfl
        · exact (h.2.2.2 _ he).1 (Sym2.mem_mk_left _ _)
        · exact (h.2.2.2 _ he).2 (Sym2.mem_mk_left _ _)
      have hα_exp : α.combExponent = 2 := by
        have hiso : α.isolatedSet = Finset.univ := by
          ext v; simp only [ScalarDiagram.isolatedSet_eq, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]
          intro e he _
          have he' : e = s(u, w) := by
            have : e ∈ α.edges1 := by simpa [ScalarDiagram.allEdges_eq, h2_eq] using he
            rw [h1_eq] at this
            simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at this
            rcases this with rfl | rfl <;> rfl
          subst he'; right
          dsimp only [ScalarDiagram.allEdges_eq]; rw [Multiset.count_add, h.2.1]; omega
        dsimp only [ScalarDiagram.combExponent_eq, ScalarDiagram.edgeWeight_eq]
        rw [hiso, Finset.card_univ, Fintype.card_fin, h1_eq, h2_eq]
        simp [hnum2]
      have hα0_exp : α₀.combExponent = 0 := by
        have hiso0 : α₀.isolatedSet = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro v; exact Fin.elim0 (h0 ▸ v)
        have he10 : α₀.edges1 = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun e _ ↦ by
          induction e using Sym2.ind with | _ a _ => exact Fin.elim0 (h0 ▸ a)
        have he20 : α₀.edges2 = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun e _ ↦ by
          induction e using Sym2.ind with | _ a _ => exact Fin.elim0 (h0 ▸ a)
        dsimp only [ScalarDiagram.combExponent_eq, ScalarDiagram.edgeWeight_eq]
        rw [hiso0, Finset.card_empty, he10, he20, h0]; simp
      omega
  -- Exact syntactic relation between `α.evalScalar A`, `α₀.evalScalar A`, and `α₂.evalScalar A`
  have hsynt : ∀ {n : ℕ}, 0 < n → ∀ A : Matrix (Fin n) (Fin n) ℝ,
      (n : ℝ)⁻¹ * α.evalScalar A =
        (n : ℝ)⁻¹ * α₂.evalScalar A +
          (((n - (α.numVerts - 2) : ℕ) * (n - (α.numVerts - 1) : ℕ) : ℕ) : ℝ) /
            ((n : ℝ) ^ 2) * α₀.evalScalar A := by
    intro n hn A
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hsplit : α.evalScalar A =
        α₂.evalScalar A +
        (n : ℝ)⁻¹ * ∑ φ : Fin α.numVerts ↪ Fin n,
          (rem1.map (fun e ↦ sym2Entry A (e.map φ))).prod *
          (α.edges2.map (fun e ↦ sym2Entry A (e.map φ) ^ 2 - (n : ℝ)⁻¹)).prod := by
      simp only [ScalarDiagram.evalScalar_eq]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      dsimp only [α₂, ScalarDiagram.replaceIsolatedDoubleEdge]
      conv_lhs => rw [h1_split]
      simp only [Multiset.map_cons, Multiset.prod_cons]; ring
    rw [hsplit, mul_add]
    congr 1
    have hcard : Fintype.card { v : Fin α.numVerts // v ≠ u ∧ v ≠ w } = α.numVerts - 2 := by
      rw [scalar_double_edge_count_ge_two_equiv, ite_eq_right h.1]
    let eDel : { v : Fin α.numVerts // v ≠ u ∧ v ≠ w } ≃ Fin (α.numVerts - 2) :=
      Fintype.equivFinOfCardEq hcard
    let restrict : (Fin α.numVerts ↪ Fin n) → (Fin (α.numVerts - 2) ↪ Fin n) :=
      fun φ ↦ ⟨fun x ↦ φ (eDel.symm x).1, fun x₁ x₂ hx ↦
        eDel.symm.injective (Subtype.ext (φ.injective hx))⟩
    have hprod_eq : ∀ φ : Fin α.numVerts ↪ Fin n,
        (rem1.map (fun e ↦ sym2Entry A (e.map φ))).prod *
          (α.edges2.map (fun e ↦ sym2Entry A (e.map φ) ^ 2 - (n : ℝ)⁻¹)).prod =
        (α₀.edges1.map (fun e ↦ sym2Entry A (e.map (restrict φ)))).prod *
          (α₀.edges2.map (fun e ↦ sym2Entry A (e.map (restrict φ)) ^ 2 - (n : ℝ)⁻¹)).prod := by
      intro φ
      by_cases hne : 0 < α.numVerts - 2
      · let mapV' : Fin α.numVerts → Fin (α.numVerts - 2) := fun v ↦
          if hv : v ≠ u ∧ v ≠ w then eDel ⟨v, hv⟩ else ⟨0, hne⟩
        dsimp only [α₀, ScalarDiagram.removeIsolatedDoubleEdge]
        simp only [hne, ↓reduceDIte]
        rw [Multiset.map_map, Multiset.map_map]
        have hcomp : ∀ e ∈ rem1 + α.edges2, (e.map mapV').map (restrict φ) = e.map φ := by
          intro e he
          induction e using Sym2.ind with | _ a b =>
          have ha : a ≠ u ∧ a ≠ w :=
            ⟨fun h' ↦ (hrem_no _ he).1 (h' ▸ Sym2.mem_mk_left a b),
             fun h' ↦ (hrem_no _ he).2 (h' ▸ Sym2.mem_mk_left a b)⟩
          have hb : b ≠ u ∧ b ≠ w :=
            ⟨fun h' ↦ (hrem_no _ he).1 (h' ▸ Sym2.mem_mk_right a b),
             fun h' ↦ (hrem_no _ he).2 (h' ▸ Sym2.mem_mk_right a b)⟩
          simp only [Sym2.map_mk, mapV', dite_eq_left ha, dite_eq_left hb]
          change s(φ (eDel.symm (eDel ⟨a, ha⟩)).1, φ (eDel.symm (eDel ⟨b, hb⟩)).1) = s(φ a, φ b)
          simp
        congr 1
        · congr 1
          refine Multiset.map_congr rfl fun e he ↦ ?_
          dsimp only [Function.comp_apply]
          exact congrArg (sym2Entry A) (hcomp e (Multiset.mem_add.mpr (Or.inl he))).symm
        · congr 1
          refine Multiset.map_congr rfl fun e he ↦ ?_
          dsimp only [Function.comp_apply]
          exact congrArg (fun x ↦ sym2Entry A x ^ 2 - (n : ℝ)⁻¹)
            (hcomp e (Multiset.mem_add.mpr (Or.inr he))).symm
      · have hnum2 : α.numVerts = 2 := by omega
        have huw_univ : ∀ v : Fin α.numVerts, v = u ∨ v = w := by
          intro v; by_contra hnot; push Not at hnot
          have hlt : 2 < Fintype.card (Fin α.numVerts) := by
            rw [← Finset.card_univ]
            have hsub : ({v, u, w} : Finset (Fin α.numVerts)) ⊆ Finset.univ := Finset.subset_univ _
            have hc3 : ({v, u, w} : Finset (Fin α.numVerts)).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hnot.1, hnot.2]), Finset.card_pair h.1]
            linarith [Finset.card_le_card hsub]
          simp at hlt; omega
        have hrem0 : rem1 = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun e he ↦ by
          induction e using Sym2.ind with | _ a _ =>
          rcases huw_univ a with rfl | rfl
          · exact (hrem_no _ (Multiset.mem_add.mpr (Or.inl he))).1 (Sym2.mem_mk_left _ _)
          · exact (hrem_no _ (Multiset.mem_add.mpr (Or.inl he))).2 (Sym2.mem_mk_left _ _)
        have h20 : α.edges2 = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun e he ↦ by
          induction e using Sym2.ind with | _ a _ =>
          rcases huw_univ a with rfl | rfl
          · exact (h.2.2.2 _ he).1 (Sym2.mem_mk_left _ _)
          · exact (h.2.2.2 _ he).2 (Sym2.mem_mk_left _ _)
        dsimp only [α₀, ScalarDiagram.removeIsolatedDoubleEdge]
        simp only [hne, ↓reduceDIte, hrem0, h20, Multiset.map_zero, Multiset.prod_zero, mul_one]
    have hsum_eq :
        (∑ φ : Fin α.numVerts ↪ Fin n,
          (rem1.map (fun e ↦ sym2Entry A (e.map φ))).prod *
          (α.edges2.map (fun e ↦ sym2Entry A (e.map φ) ^ 2 - (n : ℝ)⁻¹)).prod) =
        (((n - (α.numVerts - 2) : ℕ) * (n - (α.numVerts - 1) : ℕ) : ℕ) : ℝ) *
          α₀.evalScalar A := by
      simp only [ScalarDiagram.evalScalar_eq]
      rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (g := restrict) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun ψ _ ↦ ?_
      have hconst : ∀ φ ∈ Finset.univ.filter (fun φ : Fin α.numVerts ↪ Fin n ↦ restrict φ = ψ),
          (rem1.map (fun e ↦ sym2Entry A (e.map φ))).prod *
            (α.edges2.map (fun e ↦ sym2Entry A (e.map φ) ^ 2 - (n : ℝ)⁻¹)).prod =
          (α₀.edges1.map (fun e ↦ sym2Entry A (e.map ψ))).prod *
            (α₀.edges2.map (fun e ↦ sym2Entry A (e.map ψ) ^ 2 - (n : ℝ)⁻¹)).prod := by
        intro φ hφ; rw [hprod_eq φ, (Finset.mem_filter.mp hφ).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      congr 1; norm_cast
      let Avail := Finset.univ.filter (fun y : Fin n ↦ y ∉ Set.range ψ)
      have hfib : (Finset.univ.filter (fun φ : Fin α.numVerts ↪ Fin n ↦ restrict φ = ψ)).card =
          (Finset.univ.filter (fun p : Fin n × Fin n ↦
            p.1 ≠ p.2 ∧ p.1 ∈ Avail ∧ p.2 ∈ Avail)).card := by
        refine Finset.card_bij (fun φ _ ↦ (φ u, φ w)) ?_ ?_ ?_
        · intro φ hφ
          have hreq : restrict φ = ψ := (Finset.mem_filter.mp hφ).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun heq ↦ h.1 (φ.injective heq), ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rintro ⟨x, hx⟩; rw [← hreq] at hx
            exact (eDel.symm x).2.1 (φ.injective hx)
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rintro ⟨x, hx⟩; rw [← hreq] at hx
            exact (eDel.symm x).2.2 (φ.injective hx)
        · intro φ₁ hφ₁ φ₂ hφ₂ heq
          have hreq1 : restrict φ₁ = ψ := (Finset.mem_filter.mp hφ₁).2
          have hreq2 : restrict φ₂ = ψ := (Finset.mem_filter.mp hφ₂).2
          ext v
          by_cases hvu : v = u
          · subst hvu; exact congrArg Fin.val (congrArg Prod.fst heq)
          · by_cases hvw : v = w
            · subst hvw; exact congrArg Fin.val (congrArg Prod.snd heq)
            · have h1 := congrFun (congrArg DFunLike.coe hreq1) (eDel ⟨v, hvu, hvw⟩)
              have h2 := congrFun (congrArg DFunLike.coe hreq2) (eDel ⟨v, hvu, hvw⟩)
              change φ₁ (eDel.symm (eDel ⟨v, hvu, hvw⟩)).1 = ψ _ at h1
              change φ₂ (eDel.symm (eDel ⟨v, hvu, hvw⟩)).1 = ψ _ at h2
              rw [eDel.symm_apply_apply] at h1 h2
              exact congrArg Fin.val (h1.trans h2.symm)
        · intro ⟨y₁, y₂⟩ hp
          obtain ⟨hne, hy₁, hy₂⟩ := (Finset.mem_filter.mp hp).2
          have hy1_not : y₁ ∉ Set.range ψ := (Finset.mem_filter.mp hy₁).2
          have hy2_not : y₂ ∉ Set.range ψ := (Finset.mem_filter.mp hy₂).2
          let φ : Fin α.numVerts ↪ Fin n :=
            ⟨fun v ↦ if hv : v = u then y₁ else if hv' : v = w then y₂
                else ψ (eDel ⟨v, hv, hv'⟩), by
              intro a b hab
              dsimp only at hab
              by_cases hau : a = u <;> by_cases hbu : b = u
              · rw [hau, hbu]
              · by_cases hbw : b = w
                · rw [dite_eq_left hau, dite_eq_right hbu, dite_eq_left hbw] at hab
                  exact False.elim (hne hab)
                · rw [dite_eq_left hau, dite_eq_right hbu, dite_eq_right hbw] at hab
                  exact False.elim (hy1_not ⟨eDel ⟨b, hbu, hbw⟩, hab.symm⟩)
              · by_cases haw : a = w
                · rw [dite_eq_right hau, dite_eq_left haw, dite_eq_left hbu] at hab
                  exact False.elim (hne hab.symm)
                · rw [dite_eq_right hau, dite_eq_right haw, dite_eq_left hbu] at hab
                  exact False.elim (hy1_not ⟨eDel ⟨a, hau, haw⟩, hab⟩)
              · by_cases haw : a = w <;> by_cases hbw : b = w
                · rw [haw, hbw]
                · rw [dite_eq_right hau, dite_eq_left haw, dite_eq_right hbu,
                    dite_eq_right hbw] at hab
                  exact False.elim (hy2_not ⟨eDel ⟨b, hbu, hbw⟩, hab.symm⟩)
                · rw [dite_eq_right hau, dite_eq_right haw, dite_eq_right hbu,
                    dite_eq_left hbw] at hab
                  exact False.elim (hy2_not ⟨eDel ⟨a, hau, haw⟩, hab⟩)
                · rw [dite_eq_right hau, dite_eq_right haw, dite_eq_right hbu,
                    dite_eq_right hbw] at hab
                  exact congrArg Subtype.val (eDel.injective (ψ.injective hab))⟩
          have hφr : restrict φ = ψ := by
            apply Function.Embedding.ext; intro x
            change (if hv : (eDel.symm x).1 = u then y₁ else if hv' : (eDel.symm x).1 = w then y₂
                else ψ (eDel ⟨(eDel.symm x).1, hv, hv'⟩)) = ψ x
            rw [dite_eq_right (eDel.symm x).2.1, dite_eq_right (eDel.symm x).2.2,
              eDel.apply_symm_apply]
          refine ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφr⟩, ?_⟩
          ext <;> dsimp only [φ]
          · simp
          · simp [h.1.symm]
      rw [hfib]
      have hcard_avail : Avail.card = n - (α.numVerts - 2) := by
        have hrange_card : (Finset.univ.image ψ).card = α.numVerts - 2 := by
          rw [Finset.card_image_of_injective _ ψ.injective, Finset.card_fin]
        have hfilt_eq : Avail = Finset.univ \ Finset.univ.image ψ := by
          ext y; simp [Avail, Set.mem_range]
        rw [hfilt_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_fin, hrange_card]
      have hcard_pairs :
          (Finset.univ.filter (fun p : Fin n × Fin n ↦
            p.1 ≠ p.2 ∧ p.1 ∈ Avail ∧ p.2 ∈ Avail)).card =
          Avail.card * (Avail.card - 1) := by
        have h1 : (Finset.univ.filter (fun p : Fin n × Fin n ↦
            p.1 ≠ p.2 ∧ p.1 ∈ Avail ∧ p.2 ∈ Avail)) = Finset.offDiag Avail := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag]
          tauto
        rw [h1, Finset.offDiag_card]
        cases Avail.card with
        | zero => simp
        | succ k =>
          have hid : (k + 1) * (k + 1) - (k + 1) = (k + 1) * k := by
            have : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
            omega
          simp only [hid, Nat.add_sub_cancel]
      rw [hcard_pairs, hcard_avail]
      congr 1
      omega
    rw [hsum_eq]; field_simp [hn0]
  refine ⟨[(fun n ↦ b n * (n : ℝ)⁻¹, α₂),
    (fun n ↦ b n * ((((n - (α.numVerts - 2) : ℕ) * (n - (α.numVerts - 1) : ℕ) : ℕ) : ℝ) /
      ((n : ℝ) ^ 2) - 1), α₀)], ?_, ?_⟩
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · refine ⟨m + 2, coeffDecayHalf_mul hdec coeffDecayHalf_inv_n, ?_⟩
      dsimp only; omega
    · refine ⟨m + 2, coeffDecayHalf_mul hdec ?_, ?_⟩
      · refine ⟨2 * (α.numVerts : ℝ) + 1, by positivity, fun n hn ↦ ?_⟩
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hpow2 : -((2 : ℕ) : ℝ) / 2 = -1 := by norm_num
        rw [hpow2, Real.rpow_neg_one]
        by_cases hle : α.numVerts - 1 ≤ n
        · have hle2 : α.numVerts - 2 ≤ n := le_trans (by omega) hle
          have hid : ((((n - (α.numVerts - 2) : ℕ) * (n - (α.numVerts - 1) : ℕ) : ℕ) : ℝ) /
              ((n : ℝ) ^ 2) - 1) =
              -(((((α.numVerts - 2 : ℕ) : ℝ) + ((α.numVerts - 1 : ℕ) : ℝ)) * (n : ℝ) -
                ((α.numVerts - 2 : ℕ) : ℝ) * ((α.numVerts - 1 : ℕ) : ℝ)) / ((n : ℝ) ^ 2)) := by
            push_cast [hle, hle2]; field_simp [hn_pos.ne']; ring
          dsimp only
          rw [hid, abs_neg, abs_div, abs_of_pos (sq_pos_of_pos hn_pos)]
          have hnum_nn : 0 ≤ (((α.numVerts - 2 : ℕ) : ℝ) + ((α.numVerts - 1 : ℕ) : ℝ)) *
              (n : ℝ) := by positivity
          have hsub_bd : |(((α.numVerts - 2 : ℕ) : ℝ) + ((α.numVerts - 1 : ℕ) : ℝ)) * (n : ℝ) -
              ((α.numVerts - 2 : ℕ) : ℝ) * ((α.numVerts - 1 : ℕ) : ℝ)| ≤
              2 * (α.numVerts : ℝ) * (n : ℝ) := by
            have ha : ((α.numVerts - 2 : ℕ) : ℝ) ≤ (α.numVerts : ℝ) := by
              exact_mod_cast (show α.numVerts - 2 ≤ α.numVerts by omega)
            have hb' : ((α.numVerts - 1 : ℕ) : ℝ) ≤ (α.numVerts : ℝ) := by
              exact_mod_cast (show α.numVerts - 1 ≤ α.numVerts by omega)
            have hp : ((α.numVerts - 2 : ℕ) : ℝ) * ((α.numVerts - 1 : ℕ) : ℝ) ≤
                (((α.numVerts - 2 : ℕ) : ℝ) + ((α.numVerts - 1 : ℕ) : ℝ)) * (n : ℝ) := by
              have hle_n : ((α.numVerts - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
              nlinarith
            rw [abs_of_nonneg (by linarith)]
            nlinarith
          calc _ / (n : ℝ) ^ 2 ≤ (2 * (α.numVerts : ℝ) * (n : ℝ)) / (n : ℝ) ^ 2 :=
                div_le_div_of_nonneg_right hsub_bd (sq_nonneg _)
            _ = (2 * (α.numVerts : ℝ)) * (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']
            _ ≤ (2 * (α.numVerts : ℝ) + 1) * (n : ℝ)⁻¹ := by
                gcongr; linarith
        · have hlt_n : n < α.numVerts - 1 := by omega
          have hzero : (n - (α.numVerts - 1) : ℕ) = 0 := Nat.sub_eq_zero_of_le hlt_n.le
          simp only [hzero, mul_zero, Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_one]
          have hinv : (1 : ℝ) ≤ (α.numVerts : ℝ) * (n : ℝ)⁻¹ := by
            rw [le_mul_inv_iff₀ hn_pos, one_mul]
            exact_mod_cast (show n ≤ α.numVerts by omega)
          nlinarith [inv_nonneg.mpr hn_pos.le]
      · dsimp only; omega
  · intro n hn A _
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [mul_assoc (b n) (n : ℝ)⁻¹ _, hsynt hn A]
    ring

/-! ### Section 2: Tree Edge Counts and General Entry Moment Bounds -/

theorem VectorDiagram.IsTree.edges1_card {α : VectorDiagram} (hα : α.IsTree) :
    α.edges1.card = α.numNonRoot := by
  classical
  have htree := hα.2
  have hprop := hα.1
  have hcard := htree.card_edgeFinset
  have heq : α.underlyingGraph.edgeFinset = α.edges1.toFinset := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset]
    induction e using Sym2.ind with | _ u v =>
    change (u ≠ v ∧ s(u, v) ∈ α.allEdges) ↔ s(u, v) ∈ α.edges1.toFinset
    rw [Multiset.mem_toFinset]
    simp only [VectorDiagram.allEdges_eq, hprop.1, add_zero]
    exact ⟨And.right, fun h ↦ ⟨fun heq ↦ hprop.2.2 _ h (by rw [heq]; simp), h⟩⟩
  rw [heq, Multiset.toFinset_card_of_nodup hprop.2.1, Fintype.card_fin] at hcard
  omega

theorem ScalarDiagram.IsTree.edges1_card_add_one {α : ScalarDiagram} (hα : α.IsTree) :
    α.edges1.card + 1 = α.numVerts ∧ 0 < α.numVerts := by
  classical
  have htree := hα.2
  have hprop := hα.1
  have hpos : 0 < α.numVerts := by
    have := htree.connected.nonempty
    simpa using Fintype.card_pos_iff.mpr this
  have hcard := htree.card_edgeFinset
  have heq : α.underlyingGraph.edgeFinset = α.edges1.toFinset := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset]
    induction e using Sym2.ind with | _ u v =>
    change (u ≠ v ∧ s(u, v) ∈ α.allEdges) ↔ s(u, v) ∈ α.edges1.toFinset
    rw [Multiset.mem_toFinset]
    simp only [ScalarDiagram.allEdges_eq, hprop.1, add_zero]
    exact ⟨And.right, fun h ↦ ⟨fun heq ↦ hprop.2.2 _ h (by rw [heq]; simp), h⟩⟩
  rw [heq, Multiset.toFinset_card_of_nodup hprop.2.1, Fintype.card_fin] at hcard
  exact ⟨hcard, hpos⟩

private lemma wigner_integral_abs_pow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) (e : Sym2 (Fin n)) (k : ℕ) :
    Integrable (fun ω ↦ |Real.sqrt (n : ℝ) * sym2Entry (A ω) e| ^ k) P ∧
      ∫ ω, |Real.sqrt (n : ℝ) * sym2Entry (A ω) e| ^ k ∂P ≤ wignerMomentBound μ μ₀ k := by
  have hmeas_e : Measurable (fun ω ↦ Real.sqrt (n : ℝ) * sym2Entry (A ω) e) :=
    measurable_const.mul (wigner_sym2Entry_measurable hA e)
  have hmap := wigner_sym2Entry_map_scaled hA e
  by_cases hd : e.IsDiag
  · rw [ite_eq_left hd] at hmap
    have hintν : Integrable (fun x : ℝ ↦ |x| ^ k) μ₀ := (hA.2.2.1.2.choose_spec.2 k).1
    have hcomp : Integrable (fun ω ↦ |Real.sqrt (n : ℝ) * sym2Entry (A ω) e| ^ k) P := by
      rw [← hmap] at hintν; exact hintν.comp_measurable hmeas_e
    have heq : ∫ ω, |Real.sqrt (n : ℝ) * sym2Entry (A ω) e| ^ k ∂P =
        ∫ x : ℝ, |x| ^ k ∂μ₀ := by
      rw [← hmap, integral_map hmeas_e.aemeasurable (by fun_prop)]
    exact ⟨hcomp, heq ▸ le_max_right _ _⟩
  · rw [ite_eq_right hd] at hmap
    have hintν : Integrable (fun x : ℝ ↦ |x| ^ k) μ := (hA.2.1.2.choose_spec.2 k).1
    have hcomp : Integrable (fun ω ↦ |Real.sqrt (n : ℝ) * sym2Entry (A ω) e| ^ k) P := by
      rw [← hmap] at hintν; exact hintν.comp_measurable hmeas_e
    have heq : ∫ ω, |Real.sqrt (n : ℝ) * sym2Entry (A ω) e| ^ k ∂P =
        ∫ x : ℝ, |x| ^ k ∂μ := by
      rw [← hmap, integral_map hmeas_e.aemeasurable (by fun_prop)]
    exact ⟨hcomp, heq ▸ le_max_left _ _⟩

theorem wigner_integral_prod_sym2Entry_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ μ₀ : Measure ℝ} {n : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A) (E : Multiset (Sym2 (Fin n))) :
    |∫ ω, (E.map (fun e ↦ sym2Entry (A ω) e)).prod ∂P| ≤
      wignerMomentBound μ μ₀ E.card * (n : ℝ) ^ (-(E.card : ℝ) / 2) := by
  have : IsProbabilityMeasure P := hA.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  rcases Nat.eq_zero_or_pos E.card with h0 | hpos
  · have hE0 : E = 0 := Multiset.card_eq_zero.mp h0
    subst hE0
    simp only [Multiset.map_zero, Multiset.prod_zero, integral_const, probReal_univ, one_smul,
      abs_one, Multiset.card_zero, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one]
    dsimp only [wignerMomentBound_eq]
    have : IsProbabilityMeasure μ := hA.2.1.1
    simp only [pow_zero, integral_const, probReal_univ, one_smul, le_max_left]
  · let D := E.card
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hpos
    have hpt : ∀ ω, |(E.map (fun e ↦ sym2Entry (A ω) e)).prod| ≤
        (n : ℝ) ^ (-(D : ℝ) / 2) *
          ((D : ℝ)⁻¹ * (E.map (fun e ↦ |Real.sqrt (n : ℝ) * sym2Entry (A ω) e| ^ D)).sum) := by
      intro ω
      have hscale :
          |(E.map (fun e ↦ sym2Entry (A ω) e)).prod| =
            (n : ℝ) ^ (-(D : ℝ) / 2) *
              (E.map (fun e ↦ |Real.sqrt (n : ℝ) * sym2Entry (A ω) e|)).prod := by
        have h1 : (E.map (fun e ↦ |Real.sqrt (n : ℝ) * sym2Entry (A ω) e|)).prod =
            (Real.sqrt (n : ℝ)) ^ D * |(E.map (fun e ↦ sym2Entry (A ω) e)).prod| := by
          have habs : ∀ F : Multiset (Sym2 (Fin n)),
              |(F.map (fun e ↦ sym2Entry (A ω) e)).prod| =
              (F.map (fun e ↦ |sym2Entry (A ω) e|)).prod := fun F ↦ by
            induction F using Multiset.induction_on with
            | empty => simp
            | cons a s ih' => simp only [Multiset.map_cons, Multiset.prod_cons, abs_mul, ih']
          rw [habs E]
          have hmul : ∀ F : Multiset (Sym2 (Fin n)),
              (F.map (fun e ↦ |Real.sqrt (n : ℝ) * sym2Entry (A ω) e|)).prod =
              (F.map (fun _ ↦ Real.sqrt (n : ℝ))).prod *
                (F.map (fun e ↦ |sym2Entry (A ω) e|)).prod := fun F ↦ by
            induction F using Multiset.induction_on with
            | empty => simp
            | cons a s ih' =>
              rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
                Multiset.map_cons, Multiset.prod_cons, abs_mul, abs_of_pos hsq_pos, ih']
              ring
          rw [hmul E, Multiset.map_const', Multiset.prod_replicate]
        have hinv : (n : ℝ) ^ (-(D : ℝ) / 2) * (Real.sqrt (n : ℝ)) ^ D = 1 := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
            ← Real.rpow_add hn_pos]
          have : -(D : ℝ) / 2 + 1 / 2 * (D : ℝ) = 0 := by ring
          rw [this, Real.rpow_zero]
        rw [h1, ← mul_assoc, hinv, one_mul]
      rw [hscale]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hn_pos.le _)
      obtain ⟨L, rfl⟩ := Quotient.exists_rep E
      have hlen : L.length = D := rfl
      have hsum_w : ∑ j : Fin L.length, ((D : ℝ)⁻¹ : ℝ) = 1 := by
        simp [hlen, mul_inv_cancel₀ hD_pos.ne']
      have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ
        (fun _ : Fin L.length ↦ (D : ℝ)⁻¹)
        (fun j : Fin L.length ↦ |Real.sqrt (n : ℝ) * sym2Entry (A ω) (L.get j)| ^ D)
        (fun _ _ ↦ inv_nonneg.mpr hD_pos.le) hsum_w
        (fun j _ ↦ pow_nonneg (abs_nonneg _) D)
      have hlist_prod : ∀ (L' : List (Sym2 (Fin n))) (f : Sym2 (Fin n) → ℝ),
          (∏ j : Fin L'.length, f (L'.get j)) = (L'.map f).prod := fun L' f ↦ by
        induction L' with
        | nil => simp
        | cons a l ih' =>
          change (∏ j : Fin (l.length + 1), f ((a :: l).get j)) = _
          rw [Fin.prod_univ_succ, List.map_cons, List.prod_cons, ← ih']; rfl
      have hlist_sum : ∀ (L' : List (Sym2 (Fin n))) (f : Sym2 (Fin n) → ℝ),
          (∑ j : Fin L'.length, f (L'.get j)) = (L'.map f).sum := fun L' f ↦ by
        induction L' with
        | nil => simp
        | cons a l ih' =>
          change (∑ j : Fin (l.length + 1), f ((a :: l).get j)) = _
          rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← ih']; rfl
      have hlhs : (∏ j : Fin L.length,
          (|Real.sqrt (n : ℝ) * sym2Entry (A ω) (L.get j)| ^ D) ^ (D : ℝ)⁻¹) =
          ((Multiset.ofList L).map (fun e ↦ |Real.sqrt (n : ℝ) * sym2Entry (A ω) e|)).prod := by
        have hterm : ∀ j : Fin L.length,
            (|Real.sqrt (n : ℝ) * sym2Entry (A ω) (L.get j)| ^ D) ^ (D : ℝ)⁻¹ =
              |Real.sqrt (n : ℝ) * sym2Entry (A ω) (L.get j)| := fun j ↦ by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ hD_pos.ne',
            Real.rpow_one]
        simp_rw [hterm]
        exact hlist_prod L (fun e ↦ |Real.sqrt (n : ℝ) * sym2Entry (A ω) e|)
      have hrhs : (∑ j : Fin L.length,
          (D : ℝ)⁻¹ * |Real.sqrt (n : ℝ) * sym2Entry (A ω) (L.get j)| ^ D) =
          (D : ℝ)⁻¹ *
            ((Multiset.ofList L).map
              (fun e ↦ |Real.sqrt (n : ℝ) * sym2Entry (A ω) e| ^ D)).sum := by
        rw [← Finset.mul_sum]; congr 1
        exact hlist_sum L (fun e ↦ |Real.sqrt (n : ℝ) * sym2Entry (A ω) e| ^ D)
      rw [hlhs, hrhs] at ham
      exact ham
    have hint_ms : ∀ F : Multiset (Sym2 (Fin n)),
        Integrable (fun ω ↦ (F.map (fun e ↦ |Real.sqrt (n : ℝ) * sym2Entry (A ω) e| ^ D)).sum) P ∧
        ∫ ω, (F.map (fun e ↦ |Real.sqrt (n : ℝ) * sym2Entry (A ω) e| ^ D)).sum ∂P =
          (F.map (fun e ↦ ∫ ω, |Real.sqrt (n : ℝ) * sym2Entry (A ω) e| ^ D ∂P)).sum := by
      intro F
      induction F using Multiset.induction_on with
      | empty => exact ⟨by simp, by simp⟩
      | cons a s ih' =>
        simp only [Multiset.map_cons, Multiset.sum_cons]
        have ha := (wigner_integral_abs_pow_le hA a D).1
        refine ⟨ha.add ih'.1, ?_⟩
        rw [integral_add ha ih'.1, ih'.2]
    have hint_rhs : Integrable (fun ω ↦ (n : ℝ) ^ (-(D : ℝ) / 2) *
        ((D : ℝ)⁻¹ * (E.map (fun e ↦ |Real.sqrt (n : ℝ) * sym2Entry (A ω) e| ^ D)).sum)) P :=
      ((hint_ms E).1.const_mul _).const_mul _
    have hint_lhs : Integrable (fun ω ↦ |(E.map (fun e ↦ sym2Entry (A ω) e)).prod|) P := by
      have hmeas : AEStronglyMeasurable
          (fun ω ↦ (E.map (fun e ↦ sym2Entry (A ω) e)).prod) P := by
        clear hint_ms hint_rhs hpt hpos hD_pos D
        induction E using Multiset.induction_on with
        | empty =>
          simp only [Multiset.map_zero, Multiset.prod_zero]
          exact aestronglyMeasurable_const
        | cons a s ih' =>
          simp only [Multiset.map_cons, Multiset.prod_cons]
          exact (wigner_sym2Entry_measurable hA a).aestronglyMeasurable.mul ih'
      exact hint_rhs.mono' hmeas.norm (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt ω)
    calc |∫ ω, (E.map (fun e ↦ sym2Entry (A ω) e)).prod ∂P|
      _ ≤ ∫ ω, |(E.map (fun e ↦ sym2Entry (A ω) e)).prod| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, (n : ℝ) ^ (-(D : ℝ) / 2) *
            ((D : ℝ)⁻¹ * (E.map (fun e ↦ |Real.sqrt (n : ℝ) * sym2Entry (A ω) e| ^ D)).sum) ∂P :=
          integral_mono hint_lhs hint_rhs hpt
      _ = (n : ℝ) ^ (-(D : ℝ) / 2) * ((D : ℝ)⁻¹ *
            (E.map (fun e ↦ ∫ ω, |Real.sqrt (n : ℝ) * sym2Entry (A ω) e| ^ D ∂P)).sum) := by
          rw [integral_const_mul, integral_const_mul, (hint_ms E).2]
      _ ≤ (n : ℝ) ^ (-(D : ℝ) / 2) * ((D : ℝ)⁻¹ * ((D : ℝ) * wignerMomentBound μ μ₀ D)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hD_pos.le))
            (Real.rpow_nonneg hn_pos.le _)
          have hsum_le : ∀ F : Multiset (Sym2 (Fin n)),
              (F.map (fun e ↦ ∫ ω, |Real.sqrt (n : ℝ) * sym2Entry (A ω) e| ^ D ∂P)).sum ≤
                (F.card : ℝ) * wignerMomentBound μ μ₀ D := fun F ↦ by
            induction F using Multiset.induction_on with
            | empty => simp
            | cons a s ih' =>
              simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
                Nat.cast_one]
              linarith [(wigner_integral_abs_pow_le hA a D).2, ih']
          exact hsum_le E
      _ = wignerMomentBound μ μ₀ D * (n : ℝ) ^ (-(D : ℝ) / 2) := by
          rw [← mul_assoc ((D : ℝ)⁻¹) (D : ℝ) _, inv_mul_cancel₀ hD_pos.ne', one_mul, mul_comm]

end Papers.arxiv_2404_07881
