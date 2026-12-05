module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cashous Bortner, John Gilliana, Dev Patel,
   Zaia Tamras, "Graph-Based Proofs of Indistinguishability of Linear Compartmental Models",
   arXiv:2412.01135, https://arxiv.org/abs/2412.01135. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01135.Basic

import Mathlib.Data.Fintype.Sum

/-!
# Arc-Parameter Equivalences and Parameter Indexing for Skeletal Path Models

Canonical bijections between associated-graph arcs and model parameters, together with explicit
parameter constructors and cardinality equivalences for the single-leak skeletal path model
$\mathcal{M}_i$ and return-cycle model $\mathcal{M}_n$ of Cashous Bortner, John Gilliana, Dev
Patel, and Zaia Tamras, *Graph-Based Proofs of Indistinguishability of Linear Compartmental Models*
(`arXiv:2412.01135`, submitted 2024-12-02).

## Main declarations

- `Papers.arxiv_2412_01135.LinearCompartmentalModel.associatedArcEquivParam`,
  `LinearCompartmentalModel.associatedEdgeWeight_arc_eq_X`,
  `LinearCompartmentalModel.card_arcFinset_associatedGraph`
- `Papers.arxiv_2412_01135.LinearCompartmentalModel.pathLeakEdgeParam`,
  `LinearCompartmentalModel.pathLeakRateParam`, `LinearCompartmentalModel.pathNextEdgeParam`,
  `LinearCompartmentalModel.pathLeakParamEquivSum`,
  `LinearCompartmentalModel.card_param_pathLeakModel`
- `Papers.arxiv_2412_01135.LinearCompartmentalModel.pathCycleEdgeParam`,
  `LinearCompartmentalModel.pathLastForwardParam`,
  `LinearCompartmentalModel.pathReturnEdgeParam`,
  `LinearCompartmentalModel.pathCycleParamEquivSum`,
  `LinearCompartmentalModel.card_param_pathCycleModel`

## Source correspondence

- `indist-ug.tex` (`\label{sec:intro}` / Section 3):
  - Parameter sets $\mathcal{P}(\mathcal{M}_i)$ and $\mathcal{P}(\mathcal{M}_n)$ in Propositions
    3.1 and 3.3 and Theorems 3.4--3.5.

## Formalization Notes

- None.
-/

public section

open scoped BigOperators Graph

namespace Papers.arxiv_2412_01135

namespace LinearCompartmentalModel

/-! ### Arc-Parameter Equivalence for Associated Graphs -/

section ArcParamEquiv

variable {V : Type*} [Fintype V]

/-- Canonical bijection between directed arcs of `M.associatedGraph` and active parameters
`M.Param`. -/
noncomputable def associatedArcEquivParam (M : LinearCompartmentalModel V) :
    arcFinset M.associatedGraph ≃ M.Param where
  toFun e := match h₁ : e.1.1, h₂ : e.1.2 with
    | some u, some v =>
      ⟨.edge u v, M.edge_mem_paramFinset.mpr
        (by simpa [h₁, h₂] using mem_arcFinset.mp e.2)⟩
    | some j, none =>
      ⟨.leak j, M.leak_mem_paramFinset.mpr
        (by simpa [h₁, h₂] using mem_arcFinset.mp e.2)⟩
    | none, _ =>
      False.elim (by
        have h := mem_arcFinset.mp e.2
        rw [h₁, associatedGraph_adj_none] at h
        exact h)
  invFun
    | ⟨.edge u v, hp⟩ =>
      ⟨(some u, some v), mem_arcFinset.mpr
        ((M.associatedGraph_adj_some_some u v).mpr (M.edge_mem_paramFinset.mp hp))⟩
    | ⟨.leak j, hp⟩ =>
      ⟨(some j, none), mem_arcFinset.mpr
        ((M.associatedGraph_adj_some_none j).mpr (M.leak_mem_paramFinset.mp hp))⟩
  left_inv := by
    rintro ⟨⟨_ | u, _ | v⟩, he⟩ <;>
      first | rfl | exact ((M.associatedGraph_adj_none _).mp (mem_arcFinset.mp he)).elim
  right_inv := by rintro ⟨p, hp⟩; cases p <;> rfl

/-- Evaluation of `(M.associatedArcEquivParam.symm ⟨.edge u v, hp⟩).1`. -/
@[simp]
theorem associatedArcEquivParam_symm_edge_apply (M : LinearCompartmentalModel V) {u v : V}
    (hp : RateParam.edge u v ∈ M.paramFinset) :
    (M.associatedArcEquivParam.symm ⟨.edge u v, hp⟩).1 = (some u, some v) := by
  unfold associatedArcEquivParam; rfl

/-- Evaluation of `(M.associatedArcEquivParam.symm ⟨.leak j, hp⟩).1`. -/
@[simp]
theorem associatedArcEquivParam_symm_leak_apply (M : LinearCompartmentalModel V) {j : V}
    (hp : RateParam.leak j ∈ M.paramFinset) :
    (M.associatedArcEquivParam.symm ⟨.leak j, hp⟩).1 = (some j, none) := by
  unfold associatedArcEquivParam; rfl

/-- Evaluating `M.associatedEdgeWeight R` on `e : arcFinset M.associatedGraph` gives
`MvPolynomial.X (M.associatedArcEquivParam e)`. -/
@[simp]
theorem associatedEdgeWeight_arc_eq_X (M : LinearCompartmentalModel V) (R : Type*)
    [CommRing R] (e : arcFinset M.associatedGraph) :
    M.associatedEdgeWeight R e.1 = MvPolynomial.X (M.associatedArcEquivParam e) := by
  rcases e with ⟨⟨_ | u, _ | v⟩, he⟩
  · exact ((M.associatedGraph_adj_none _).mp (mem_arcFinset.mp he)).elim
  · exact ((M.associatedGraph_adj_none _).mp (mem_arcFinset.mp he)).elim
  · have hj : u ∈ M.leaks := (M.associatedGraph_adj_some_none u).mp (mem_arcFinset.mp he)
    simp [associatedArcEquivParam, hj]
  · have huv : M.graph.Adj u v := (M.associatedGraph_adj_some_some u v).mp (mem_arcFinset.mp he)
    simp [associatedArcEquivParam, huv]

/-- The number of arcs in `arcFinset M.associatedGraph` equals `Fintype.card M.Param`. -/
theorem card_arcFinset_associatedGraph (M : LinearCompartmentalModel V) :
    (arcFinset M.associatedGraph).card = Fintype.card M.Param :=
  (Fintype.card_coe _).symm.trans (Fintype.card_congr M.associatedArcEquivParam)

end ArcParamEquiv

/-! ### Parameter Constructors and Bijections for Skeletal Path Models -/

section PathLeakParams

variable (n : ℕ) (hn : 0 < n) (i : Fin n)

/-- Forward transfer parameter $a_{(m+2)(m+1)}$ along `m → m + 1` in `pathLeakModel n hn i`. -/
def pathLeakEdgeParam (m : Fin (n - 1)) : (pathLeakModel n hn i).Param :=
  ⟨.edge ⟨m.val, by omega⟩ ⟨m.val + 1, by omega⟩, by simp [Digraph.orientedPath_adj]⟩

lemma pathLeakEdgeParam_def (m : Fin (n - 1)) : pathLeakEdgeParam n hn i m =
    ⟨.edge ⟨m.val, by omega⟩ ⟨m.val + 1, by omega⟩, by simp [Digraph.orientedPath_adj]⟩ := by
  unfold pathLeakEdgeParam; rfl

@[simp]
theorem pathLeakEdgeParam_coe (m : Fin (n - 1)) :
    (pathLeakEdgeParam n hn i m).1 = .edge ⟨m.val, by omega⟩ ⟨m.val + 1, by omega⟩ := by
  rw [pathLeakEdgeParam_def]

/-- Leak rate parameter $a_{0i}$ at compartment `i` in `pathLeakModel n hn i`. -/
def pathLeakRateParam : (pathLeakModel n hn i).Param := ⟨.leak i, by simp⟩

lemma pathLeakRateParam_def : pathLeakRateParam n hn i = ⟨.leak i, by simp⟩ := by
  unfold pathLeakRateParam; rfl

@[simp]
theorem pathLeakRateParam_coe : (pathLeakRateParam n hn i).1 = .leak i := by
  rw [pathLeakRateParam_def]

/-- Outgoing forward path parameter $a_{(i+1)i}$ leaving leak vertex `i` (`i.val + 1 < n`). -/
def pathNextEdgeParam (hi : i.val + 1 < n) : (pathLeakModel n hn i).Param :=
  ⟨.edge i ⟨i.val + 1, hi⟩, by simp [Digraph.orientedPath_adj]⟩

lemma pathNextEdgeParam_def (hi : i.val + 1 < n) :
    pathNextEdgeParam n hn i hi =
      ⟨.edge i ⟨i.val + 1, hi⟩, by simp [Digraph.orientedPath_adj]⟩ := by
  unfold pathNextEdgeParam; rfl

@[simp]
theorem pathNextEdgeParam_coe (hi : i.val + 1 < n) :
    (pathNextEdgeParam n hn i hi).1 = .edge i ⟨i.val + 1, hi⟩ := by
  rw [pathNextEdgeParam_def]

/-- `pathNextEdgeParam` agrees with `pathLeakEdgeParam` at index `⟨i.val, _⟩`. -/
theorem pathNextEdgeParam_eq_pathLeakEdgeParam (hi : i.val + 1 < n) :
    pathNextEdgeParam n hn i hi = pathLeakEdgeParam n hn i ⟨i.val, by omega⟩ := by
  ext; simp

/-- Equivalence `(pathLeakModel n hn i).Param ≃ Fin (n - 1) ⊕ Unit`. -/
def pathLeakParamEquivSum : (pathLeakModel n hn i).Param ≃ Fin (n - 1) ⊕ Unit where
  toFun
    | ⟨.edge u v, hp⟩ => .inl ⟨u.val, by
        have huv : u.val + 1 = v.val := by
          simpa [Digraph.orientedPath_adj] using (pathLeakModel n hn i).edge_mem_paramFinset.mp hp
        omega⟩
    | ⟨.leak _, _⟩ => .inr ()
  invFun | .inl m => pathLeakEdgeParam n hn i m | .inr () => pathLeakRateParam n hn i
  left_inv := by
    rintro ⟨p, hp⟩; cases p with
    | edge u v =>
      have huv : u.val + 1 = v.val := by
        simpa [Digraph.orientedPath_adj] using (pathLeakModel n hn i).edge_mem_paramFinset.mp hp
      apply Subtype.ext
      simp only [pathLeakEdgeParam_coe, Fin.eta, RateParam.edge.injEq, true_and]; exact Fin.ext huv
    | leak j =>
      have hj : j = i := by simpa using (pathLeakModel n hn i).leak_mem_paramFinset.mp hp
      subst hj; apply Subtype.ext; simp
  right_inv := by rintro (m | ⟨⟩) <;> simp [pathLeakEdgeParam_def, pathLeakRateParam_def]

@[simp]
theorem pathLeakParamEquivSum_edge (m : Fin (n - 1)) :
    pathLeakParamEquivSum n hn i (pathLeakEdgeParam n hn i m) = .inl m := by
  unfold pathLeakParamEquivSum; simp [pathLeakEdgeParam_def]

@[simp]
theorem pathLeakParamEquivSum_leak :
    pathLeakParamEquivSum n hn i (pathLeakRateParam n hn i) = .inr () := by
  unfold pathLeakParamEquivSum; simp [pathLeakRateParam_def]

@[simp]
theorem pathLeakParamEquivSum_symm_inl (m : Fin (n - 1)) :
    (pathLeakParamEquivSum n hn i).symm (.inl m) = pathLeakEdgeParam n hn i m := by
  unfold pathLeakParamEquivSum; rfl

@[simp]
theorem pathLeakParamEquivSum_symm_inr :
    (pathLeakParamEquivSum n hn i).symm (.inr ()) = pathLeakRateParam n hn i := by
  unfold pathLeakParamEquivSum; rfl

/-- `pathLeakModel n hn i` has `n` active parameters. -/
theorem card_param_pathLeakModel : Fintype.card (pathLeakModel n hn i).Param = n := by
  rw [Fintype.card_congr (pathLeakParamEquivSum n hn i), Fintype.card_sum, Fintype.card_fin,
    Fintype.card_unit]; omega

end PathLeakParams

section PathCycleParams

variable (n : ℕ) (hn : 2 ≤ n)

/-- Forward transfer parameter $a_{(m+2)(m+1)}$ along `m → m + 1` in `pathCycleModel n hn`. -/
def pathCycleEdgeParam (m : Fin (n - 1)) : (pathCycleModel n hn).Param :=
  ⟨.edge ⟨m.val, by omega⟩ ⟨m.val + 1, by omega⟩, by simp [Digraph.orientedPath_adj]⟩

lemma pathCycleEdgeParam_def (m : Fin (n - 1)) : pathCycleEdgeParam n hn m =
    ⟨.edge ⟨m.val, by omega⟩ ⟨m.val + 1, by omega⟩, by simp [Digraph.orientedPath_adj]⟩ := by
  unfold pathCycleEdgeParam; rfl

@[simp]
theorem pathCycleEdgeParam_coe (m : Fin (n - 1)) :
    (pathCycleEdgeParam n hn m).1 = .edge ⟨m.val, by omega⟩ ⟨m.val + 1, by omega⟩ := by
  rw [pathCycleEdgeParam_def]

/-- Final forward path parameter $a_{n(n-1)}$ along `n - 2 → n - 1` in `pathCycleModel n hn`. -/
def pathLastForwardParam : (pathCycleModel n hn).Param :=
  ⟨.edge ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩, by simp [Digraph.orientedPath_adj]; omega⟩

lemma pathLastForwardParam_def : pathLastForwardParam n hn =
    ⟨.edge ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩, by simp [Digraph.orientedPath_adj]; omega⟩ := by
  unfold pathLastForwardParam; rfl

@[simp]
theorem pathLastForwardParam_coe :
    (pathLastForwardParam n hn).1 = .edge ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ := by
  rw [pathLastForwardParam_def]

/-- `pathLastForwardParam` agrees with `pathCycleEdgeParam` at `⟨n - 2, _⟩`. -/
theorem pathLastForwardParam_eq_pathCycleEdgeParam :
    pathLastForwardParam n hn = pathCycleEdgeParam n hn ⟨n - 2, by omega⟩ := by
  ext; simp; omega

/-- Return edge parameter $a_{(n-1)n}$ along `n - 1 → n - 2` in `pathCycleModel n hn`. -/
def pathReturnEdgeParam : (pathCycleModel n hn).Param :=
  ⟨.edge ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩, by simp⟩

lemma pathReturnEdgeParam_def :
    pathReturnEdgeParam n hn = ⟨.edge ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩, by simp⟩ := by
  unfold pathReturnEdgeParam; rfl

@[simp]
theorem pathReturnEdgeParam_coe :
    (pathReturnEdgeParam n hn).1 = .edge ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ := by
  rw [pathReturnEdgeParam_def]

/-- Equivalence `(pathCycleModel n hn).Param ≃ Fin (n - 1) ⊕ Unit`. -/
def pathCycleParamEquivSum : (pathCycleModel n hn).Param ≃ Fin (n - 1) ⊕ Unit where
  toFun
    | ⟨.edge u v, hp⟩ =>
      if hret : u = ⟨n - 1, by omega⟩ ∧ v = ⟨n - 2, by omega⟩ then .inr ()
      else .inl ⟨u.val, by
        have hadj : (pathReturnGraph n hn).Adj u v := by
          simpa using (pathCycleModel n hn).edge_mem_paramFinset.mp hp
        rcases (pathReturnGraph_adj n hn u v).mp hadj with hpath | hret'
        · have huv : u.val + 1 = v.val := by simpa [Digraph.orientedPath_adj] using hpath
          omega
        · exact (hret hret').elim⟩
    | ⟨.leak j, hp⟩ => False.elim (by simpa using (pathCycleModel n hn).leak_mem_paramFinset.mp hp)
  invFun | .inl m => pathCycleEdgeParam n hn m | .inr () => pathReturnEdgeParam n hn
  left_inv := by
    rintro ⟨p, hp⟩; cases p with
    | edge u v =>
      by_cases hret : u = ⟨n - 1, by omega⟩ ∧ v = ⟨n - 2, by omega⟩
      · rcases hret with ⟨rfl, rfl⟩; apply Subtype.ext; simp [pathReturnEdgeParam_def]
      · have hadj : (pathReturnGraph n hn).Adj u v := by
          simpa using (pathCycleModel n hn).edge_mem_paramFinset.mp hp
        have hpath := ((pathReturnGraph_adj n hn u v).mp hadj).resolve_right hret
        have huv : u.val + 1 = v.val := by simpa [Digraph.orientedPath_adj] using hpath
        simp only [hret, ↓reduceDIte]; apply Subtype.ext
        simp only [pathCycleEdgeParam_coe, Fin.eta, RateParam.edge.injEq, true_and]
        exact Fin.ext huv
    | leak j => exact False.elim (by simpa using (pathCycleModel n hn).leak_mem_paramFinset.mp hp)
  right_inv := by
    rintro (m | ⟨⟩)
    · have hnot : ¬ ((⟨m.val, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ ∧
          (⟨m.val + 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩) := by
        rintro ⟨h1, _⟩; have : m.val = n - 1 := by simpa using congrArg Fin.val h1
        omega
      simp only [pathCycleEdgeParam_def, hnot, ↓reduceDIte]
    · simp [pathReturnEdgeParam_def]

@[simp]
theorem pathCycleParamEquivSum_edge (m : Fin (n - 1)) :
    pathCycleParamEquivSum n hn (pathCycleEdgeParam n hn m) = .inl m := by
  have hne : m.val ≠ n - 1 := by omega
  unfold pathCycleParamEquivSum; simp [pathCycleEdgeParam_def, hne]

@[simp]
theorem pathCycleParamEquivSum_return :
    pathCycleParamEquivSum n hn (pathReturnEdgeParam n hn) = .inr () := by
  unfold pathCycleParamEquivSum; simp [pathReturnEdgeParam_def]

@[simp]
theorem pathCycleParamEquivSum_symm_inl (m : Fin (n - 1)) :
    (pathCycleParamEquivSum n hn).symm (.inl m) = pathCycleEdgeParam n hn m := by
  unfold pathCycleParamEquivSum; rfl

@[simp]
theorem pathCycleParamEquivSum_symm_inr :
    (pathCycleParamEquivSum n hn).symm (.inr ()) = pathReturnEdgeParam n hn := by
  unfold pathCycleParamEquivSum; rfl

/-- `pathCycleModel n hn` has `n` active parameters. -/
theorem card_param_pathCycleModel : Fintype.card (pathCycleModel n hn).Param = n := by
  rw [Fintype.card_congr (pathCycleParamEquivSum n hn), Fintype.card_sum, Fintype.card_fin,
    Fintype.card_unit]; omega

end PathCycleParams

end LinearCompartmentalModel

end Papers.arxiv_2412_01135
