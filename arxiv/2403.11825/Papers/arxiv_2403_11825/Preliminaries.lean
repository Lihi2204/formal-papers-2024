/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contreras-Aso, Regino Criado,
   Miguel Romance, "Beyond directed hypergraphs: heterogeneous hypergraphs and spectral
   centralities", arXiv:2403.11825, https://arxiv.org/abs/2403.11825, DOI:
   https://doi.org/10.1093/comnet/cnae037. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.OrderedHypergraph.Basic

/-!
# Preliminaries on Ordered Hypergraphs, Adjacency Tensors, and H-Eigenvector Centrality

This module formalizes Section 2 (`Sections/preliminaries.tex`) of
Contreras-Aso, Criado, and Romance (*Beyond directed hypergraphs: heterogeneous hypergraphs and
spectral centralities*, `arXiv:2403.11825`), reusing the general theory of ordered hypergraphs,
adjacency tensors, strong connectivity, and H-eigenvector centrality from
`PaperLib.Analysis.InnerProductSpace.OrderedHypergraph.Basic`.

## Main declarations

- Promoted general carriers and theorems from
  `PaperLib.Analysis.InnerProductSpace.OrderedHypergraph.Basic`:
  `OrderedHypergraph`, `OrderedHypergraph.IsUniform`, `OrderedUniformHypergraph`,
  `OrderedUniformHypergraph.toOrderedHypergraph`, `OrderedUniformHypergraph.equivUniform`,
  `OrderedUniformHypergraph.adjTensor`, `OrderedUniformHypergraph.IsStronglyConnected`,
  `OrderedUniformHypergraph.IsHEigenvectorCentrality`,
  `OrderedUniformHypergraph.existsUnique_isHEigenvectorCentrality`,
  `Hypermatrix.IsHEigenvectorCentrality`, `Hypermatrix.unitHec`.
- Paper-local recalls inside `namespace Papers.arxiv_2403_11825`:
  `Papers.arxiv_2403_11825.IsHEigenvectorCentrality`,
  `Papers.arxiv_2403_11825.isHEigenvectorCentrality_iff`,
  `Papers.arxiv_2403_11825.isHEigenvectorCentrality_smul`,
  `Papers.arxiv_2403_11825.existsUnique_isHEigenvectorCentrality_unitSphereNonneg`,
  `Papers.arxiv_2403_11825.exists_pos_smul_eq_of_isHEigenvectorCentrality`,
  `Papers.arxiv_2403_11825.spectralRadius_transposeTensor_pos_of_isStronglyConnected`,
  `Papers.arxiv_2403_11825.unitHec`,
  `Papers.arxiv_2403_11825.isStronglyConnected_iff_bensonMatrix`,
  `Papers.arxiv_2403_11825.existsUnique_orderedUniformHypergraph_isHEigenvectorCentrality`.
- `Papers.arxiv_2403_11825.eq_II_4_literal_not_rescalable`:
  formal disproof of the exponent typo in eq. (II.4) of `preliminaries.tex`.
- `Papers.arxiv_2403_11825.finThreeCycleHypergraph`,
  `Papers.arxiv_2403_11825.finThreeCycleHypergraph_properties`:
  concrete non-degenerate order-3 witness on `Fin 3` verifying joint satisfiability of strong
  connectivity, transpose strong connectivity, HEC, spectral radius `1`, and the unique
  unit-sphere HEC vector.

## Source correspondence

- `Sections/preliminaries.tex`:
  - Definition 2.1 (lines 3–5): `OrderedHypergraph`.
  - Definition 2.2 (lines 16–18): `OrderedHypergraph.IsUniform`, `OrderedUniformHypergraph`,
    `OrderedUniformHypergraph.equivUniform`.
  - Definition 2.3 (`\label{def:adjacency-tensor}`, lines 27–36):
    `OrderedUniformHypergraph.adjTensor` and its entrywise API.
  - Definition 2.4 (`\label{def:strong-conn}`, lines 45–47):
    `OrderedUniformHypergraph.IsStronglyConnected`, `isStronglyConnected_iff_bensonMatrix`,
    `OrderedUniformHypergraph.IsStronglyConnected.isWeaklyIrreducible`.
  - Eq. (II.2)–(II.4) and Definition 2.5 (`\label{def:tensor-apply}`, `\label{def:HEC-centrality}`,
    lines 53–81): `IsHEigenvectorCentrality`, `OrderedUniformHypergraph.IsHEigenvectorCentrality`,
    `isHEigenvectorCentrality_smul`,
    `existsUnique_isHEigenvectorCentrality_unitSphereNonneg`,
    `exists_pos_smul_eq_of_isHEigenvectorCentrality`,
    `spectralRadius_transposeTensor_pos_of_isStronglyConnected`,
    `existsUnique_orderedUniformHypergraph_isHEigenvectorCentrality`, `unitHec`.
-/

public section

namespace Papers.arxiv_2403_11825

/-! ### Section 1–4: Recalls of Section 2 definitions and Perron–Frobenius HEC theory -/

section Section2Recalls

/-- Paper-local alias for `Hypermatrix.IsHEigenvectorCentrality`. -/
abbrev IsHEigenvectorCentrality {m : ℕ} {V : Type*} [Fintype V] (T : Hypermatrix m V ℝ)
    (σ : Equiv.Perm (Fin m)) (c : V → ℝ) : Prop :=
  Hypermatrix.IsHEigenvectorCentrality T σ c

theorem isHEigenvectorCentrality_iff {m : ℕ} {V : Type*} [Fintype V]
    (T : Hypermatrix m V ℝ) (σ : Equiv.Perm (Fin m)) (c : V → ℝ) :
    IsHEigenvectorCentrality T σ c ↔
      c ∈ Hypermatrix.posOrthant V ∧
        (T.transposeTensor σ).IsEigenvector (T.transposeTensor σ).spectralRadius c :=
  Hypermatrix.isHEigenvectorCentrality_iff T σ c

/-- Positive rescalability of H-eigenvector centrality (Section 2, `preliminaries.tex`). -/
theorem isHEigenvectorCentrality_smul {m : ℕ} {V : Type*} [Fintype V] (hm : 1 ≤ m)
    {T : Hypermatrix m V ℝ} {σ : Equiv.Perm (Fin m)} {α : ℝ} (hα : 0 < α) {c : V → ℝ} :
    IsHEigenvectorCentrality T σ (α • c) ↔ IsHEigenvectorCentrality T σ c :=
  Hypermatrix.isHEigenvectorCentrality_smul hm hα

/-- Existence and uniqueness of unit-sphere HEC (Section 2, `preliminaries.tex`). -/
theorem existsUnique_isHEigenvectorCentrality_unitSphereNonneg {m : ℕ} {V : Type*} [Fintype V]
    [Nonempty V] (hm : 2 ≤ m) {T : Hypermatrix m V ℝ} (hNonneg : T.IsNonneg)
    {σ : Equiv.Perm (Fin m)} (hConn : (T.transposeTensor σ).bensonDigraph.IsStronglyConnected) :
    ∃! c : V → ℝ, c ∈ Hypermatrix.unitSphereNonneg m V ∧ IsHEigenvectorCentrality T σ c :=
  Hypermatrix.existsUnique_isHEigenvectorCentrality_unitSphereNonneg hm hNonneg hConn

/-- Projective uniqueness of HEC (Section 2, `preliminaries.tex`). -/
theorem exists_pos_smul_eq_of_isHEigenvectorCentrality {m : ℕ} {V : Type*} [Fintype V] (hm : 2 ≤ m)
    {T : Hypermatrix m V ℝ} (hNonneg : T.IsNonneg) {σ : Equiv.Perm (Fin m)}
    (hConn : (T.transposeTensor σ).bensonDigraph.IsStronglyConnected) {c₁ c₂ : V → ℝ}
    (hc₁ : IsHEigenvectorCentrality T σ c₁) (hc₂ : IsHEigenvectorCentrality T σ c₂) :
    ∃ α : ℝ, 0 < α ∧ c₂ = α • c₁ :=
  Hypermatrix.exists_pos_smul_eq_of_isHEigenvectorCentrality hm hNonneg hConn hc₁ hc₂

/-- Positivity of the transposed spectral radius under strong connectivity (Section 2). -/
theorem spectralRadius_transposeTensor_pos_of_isStronglyConnected {m : ℕ} {V : Type*} [Fintype V]
    [Nontrivial V] (hm : 2 ≤ m) {T : Hypermatrix m V ℝ} (hNonneg : T.IsNonneg)
    {σ : Equiv.Perm (Fin m)} (hConn : (T.transposeTensor σ).bensonDigraph.IsStronglyConnected) :
    0 < (T.transposeTensor σ).spectralRadius :=
  Hypermatrix.spectralRadius_transposeTensor_pos_of_isStronglyConnected hm hNonneg hConn

/-- Paper-local alias for `Hypermatrix.unitHec`. -/
noncomputable abbrev unitHec {m : ℕ} {V : Type*} [Fintype V] [Nonempty V] (hm : 2 ≤ m)
    {T : Hypermatrix m V ℝ} (hNonneg : T.IsNonneg) {σ : Equiv.Perm (Fin m)}
    (hConn : (T.transposeTensor σ).bensonDigraph.IsStronglyConnected) : V → ℝ :=
  Hypermatrix.unitHec hm hNonneg hConn

theorem unitHec_mem_unitSphereNonneg {m : ℕ} {V : Type*} [Fintype V] [Nonempty V] (hm : 2 ≤ m)
    {T : Hypermatrix m V ℝ} (hNonneg : T.IsNonneg) {σ : Equiv.Perm (Fin m)}
    (hConn : (T.transposeTensor σ).bensonDigraph.IsStronglyConnected) :
    unitHec hm hNonneg hConn ∈ Hypermatrix.unitSphereNonneg m V :=
  Hypermatrix.unitHec_mem_unitSphereNonneg hm hNonneg hConn

theorem unitHec_isHEigenvectorCentrality {m : ℕ} {V : Type*} [Fintype V] [Nonempty V] (hm : 2 ≤ m)
    {T : Hypermatrix m V ℝ} (hNonneg : T.IsNonneg) {σ : Equiv.Perm (Fin m)}
    (hConn : (T.transposeTensor σ).bensonDigraph.IsStronglyConnected) :
    IsHEigenvectorCentrality T σ (unitHec hm hNonneg hConn) :=
  Hypermatrix.unitHec_isHEigenvectorCentrality hm hNonneg hConn

theorem eq_unitHec {m : ℕ} {V : Type*} [Fintype V] [Nonempty V] (hm : 2 ≤ m)
    {T : Hypermatrix m V ℝ} (hNonneg : T.IsNonneg) {σ : Equiv.Perm (Fin m)}
    (hConn : (T.transposeTensor σ).bensonDigraph.IsStronglyConnected) {c : V → ℝ}
    (hc_sph : c ∈ Hypermatrix.unitSphereNonneg m V) (hc_hec : IsHEigenvectorCentrality T σ c) :
    c = unitHec hm hNonneg hConn :=
  Hypermatrix.eq_unitHec hm hNonneg hConn hc_sph hc_hec

/-- Strong connectivity of an ordered `m`-uniform hypergraph via Benson's projected matrix
(Definition 2.4, `preliminaries.tex`). -/
theorem isStronglyConnected_iff_bensonMatrix {m : ℕ} {V : Type*} [Fintype V] (hm : 2 ≤ m)
    (H : OrderedUniformHypergraph m V) :
    H.IsStronglyConnected ↔
      (Digraph.ofArcSet
        { p : V × V | 0 < H.adjTensor.bensonMatrix p.1 p.2 }).IsStronglyConnected :=
  OrderedUniformHypergraph.isStronglyConnected_iff_bensonMatrix hm H

/-- Existence and uniqueness of unit-sphere HEC for ordered `m`-uniform hypergraphs
(Definition 2.5, `preliminaries.tex`). -/
theorem existsUnique_orderedUniformHypergraph_isHEigenvectorCentrality {m : ℕ} {V : Type*}
    [Fintype V] [Nonempty V] (hm : 2 ≤ m) (H : OrderedUniformHypergraph m V)
    {σ : Equiv.Perm (Fin m)}
    (hConn : (H.adjTensor.transposeTensor σ).bensonDigraph.IsStronglyConnected) :
    ∃! c : V → ℝ, c ∈ Hypermatrix.unitSphereNonneg m V ∧ H.IsHEigenvectorCentrality σ c :=
  OrderedUniformHypergraph.existsUnique_isHEigenvectorCentrality hm H hConn

end Section2Recalls

/-! ### Section 5: Disproof of the literal exponent typo in eq. (II.4) -/

section ErratumDisproof

/-- **Erratum counterexample for eq. (II.4) (`preliminaries.tex:78`)**: for `m = 3`,
`T = Hypermatrix.allOnesTensor 3 (Fin 2)` over `ℝ`, eigenvalue `lam = 4`, and `c = ![1, 1]`, both
the intended H-eigenproblem `lam * c i ^ 2 = contract T c i` and the literal typo equation
`lam * c i ^ 3 = contract T c i` hold at `c`, while the rescaled vector `2 • c` satisfies the
intended H-eigenproblem (`16 = 16`) yet violates the literal typo equation (`32 ≠ 16`). -/
theorem eq_II_4_literal_not_rescalable :
    let T : Hypermatrix 3 (Fin 2) ℝ := Hypermatrix.allOnesTensor 3 (Fin 2)
    let c : Fin 2 → ℝ := ![1, 1]
    (∀ i : Fin 2, (4 : ℝ) * c i ^ 2 = Hypermatrix.contract T c i) ∧
      (∀ i : Fin 2, (4 : ℝ) * c i ^ 3 = Hypermatrix.contract T c i) ∧
      (∀ i : Fin 2, (4 : ℝ) * ((2 : ℝ) • c) i ^ 2 = Hypermatrix.contract T ((2 : ℝ) • c) i) ∧
      ¬ (∀ i : Fin 2, (4 : ℝ) * ((2 : ℝ) • c) i ^ 3 = Hypermatrix.contract T ((2 : ℝ) • c) i) := by
  intro T c
  let e : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun t ↦ (t 0, t 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun t ↦ funext fun k ↦ by fin_cases k <;> rfl }
  have hcontract_c : ∀ i : Fin 2, Hypermatrix.contract T c i = 4 := fun i ↦ by
    rw [Hypermatrix.contract_apply_succ, ← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp [T, c, e, Fin.sum_univ_two, Fin.prod_univ_two]
    norm_num
  have hcontract_2c : ∀ i : Fin 2, Hypermatrix.contract T ((2 : ℝ) • c) i = 16 := fun i ↦ by
    rw [Hypermatrix.contract_apply_succ, ← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp [T, c, e, Fin.sum_univ_two, Fin.prod_univ_two]
    norm_num
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun hbad ↦ ?_⟩
  · rw [hcontract_c i]; fin_cases i <;> simp [c]
  · rw [hcontract_c i]; fin_cases i <;> simp [c]
  · rw [hcontract_2c i]; fin_cases i <;> norm_num [c]
  · have h0 := hbad 0
    rw [hcontract_2c 0] at h0
    simp [c] at h0
    norm_num at h0

end ErratumDisproof

/-! ### Section 6: Concrete non-degenerate intended-domain witness on `Fin 3` -/

section Witness

/-- The directed 3-uniform cyclic hypergraph on `Fin 3` with hyperedges
`![0, 1, 2]`, `![1, 2, 0]`, and `![2, 0, 1]`. -/
abbrev finThreeCycleHypergraph : OrderedUniformHypergraph 3 (Fin 3) :=
  OrderedUniformHypergraph.finThreeCycle

theorem finThreeCycleHypergraph_def :
    finThreeCycleHypergraph = ⟨{ ![0, 1, 2], ![1, 2, 0], ![2, 0, 1] }⟩ :=
  OrderedUniformHypergraph.finThreeCycle_def

theorem mem_finThreeCycleHypergraph_edges (t : Fin 3 → Fin 3) :
    t ∈ finThreeCycleHypergraph.edges ↔
      t = ![0, 1, 2] ∨ t = ![1, 2, 0] ∨ t = ![2, 0, 1] :=
  OrderedUniformHypergraph.mem_finThreeCycle_edges t

/-- Verification that `finThreeCycleHypergraph` is strongly connected, its mode-reversed adjacency
tensor (`Fin.revPerm`) is strongly connected, `![1, 1, 1]` is an HEC vector with spectral radius
`1`, and `fun _ ↦ (3 : ℝ) ^ (-(1 : ℝ) / 3)` is its unique unit-sphere HEC vector. -/
theorem finThreeCycleHypergraph_properties :
    finThreeCycleHypergraph.IsStronglyConnected ∧
      Digraph.IsStronglyConnected
        (finThreeCycleHypergraph.adjTensor.transposeTensor Fin.revPerm).bensonDigraph ∧
      (finThreeCycleHypergraph.adjTensor.transposeTensor Fin.revPerm).spectralRadius = 1 ∧
      finThreeCycleHypergraph.IsHEigenvectorCentrality Fin.revPerm ![1, 1, 1] ∧
      ∀ hConn :
          Digraph.IsStronglyConnected
            (finThreeCycleHypergraph.adjTensor.transposeTensor Fin.revPerm).bensonDigraph,
        unitHec (by omega) finThreeCycleHypergraph.adjTensor_isNonneg hConn =
          fun _ ↦ (3 : ℝ) ^ (-(1 : ℝ) / 3) :=
  OrderedUniformHypergraph.finThreeCycle_properties

end Witness

end Papers.arxiv_2403_11825
