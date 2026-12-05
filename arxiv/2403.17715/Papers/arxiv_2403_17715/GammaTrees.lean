module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarula Chang, Jianxi Li, Yirong Zheng, "A
   characterization on trees $T$ with $m(T, \lambda)=p(T)-2$", arXiv:2403.17715,
   https://arxiv.org/abs/2403.17715. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_17715.Defs
public import Papers.arxiv_2403_17715.IntroBounds
public import Papers.arxiv_2403_17715.Preliminaries
public import Papers.arxiv_2403_17715.Section3Claims

/-!
# Lemmas 2.1 and 2.3 and Theorem 1.3 for $\Gamma_k(\lambda)$ (`arXiv:2403.17715v1`)

This module formalizes Lemma 2.1 (`\label{2.1}`, `p-2-0325.tex:357-364`), Lemma 2.3
(`\label{2.3}`, `p-2-0325.tex:374-383`), and the sufficiency direction of Theorem 1.3
(`\label{1.3}`, `p-2-0325.tex:161-167`) from Sarula Chang, Jianxi Li, and Yirong Zheng,
*"A characterization on trees $T$ with $m(T, \lambda)=p(T)-2$"* (`arXiv:2403.17715v1`).
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2403_17715

open SimpleGraph
open scoped Matrix Papers.arxiv_2403_17715

universe u

/-! ### 1. Lemma 2.1 (Parter–Wiener Theorem, `\label{2.1}`, `p-2-0325.tex:357-364`) -/

section Lemma2_1

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- If `lam` is a common eigenvalue of `T` and `deleteVertex T v`, then there exists a nonzero
eigenvector `x ∈ T.eigenspace lam` vanishing at `v`. -/
private lemma exists_mem_eigenspace_eval_eq_zero_of_common_eigenvalue
    {T : SimpleGraph V} [DecidableRel T.Adj] {lam : ℝ} {v : V}
    (hT_eig : IsEigenvalue T lam) (hv_eig : IsEigenvalue (deleteVertex T v) lam) :
    ∃ x ∈ T.eigenspace lam, x v = 0 ∧ ∃ u₀ : V, x u₀ ≠ 0 := by
  rw [isEigenvalue_iff_pos_eigenvalueMultiplicity] at hT_eig hv_eig
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker (evalAtVertex T lam v)) := by
    have hrank := LinearMap.finrank_range_add_finrank_ker (evalAtVertex T lam v)
    rw [T.finrank_eigenspace_eq_eigenvalueMultiplicity lam] at hrank
    have hrange_le : Module.finrank ℝ (LinearMap.range (evalAtVertex T lam v)) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range (evalAtVertex T lam v))
    rcases deleteVertex_multiplicity_cases T lam v with
      ⟨_, _, h1⟩ | ⟨_, hzero, _⟩ | ⟨hzero, _, _⟩
    · omega
    · have hbot : LinearMap.range (evalAtVertex T lam v) = ⊥ := by
        rw [Submodule.eq_bot_iff]
        rintro _ ⟨x, rfl⟩
        rw [evalAtVertex_apply]
        exact hzero x.1 x.2
      rw [hbot, finrank_bot] at hrank
      omega
    · have hbot : LinearMap.range (evalAtVertex T lam v) = ⊥ := by
        rw [Submodule.eq_bot_iff]
        rintro _ ⟨x, rfl⟩
        rw [evalAtVertex_apply]
        exact hzero x.1 x.2
      rw [hbot, finrank_bot] at hrank
      omega
  obtain ⟨⟨x, hx_ker⟩, hx_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
  rw [LinearMap.mem_ker, evalAtVertex_apply] at hx_ker
  have hx_ne' : x.1 ≠ 0 := fun h ↦ hx_ne (Subtype.ext (Subtype.ext h))
  obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hx_ne'
  exact ⟨x.1, x.2, hx_ker, u₀, hu₀⟩

/-- If `x ∈ T.eigenspace lam` vanishes at `w`, then for every connected component `C` of
`deleteVertex T w`, the restriction of `x` to `C` belongs to `C.toSimpleGraph.eigenspace lam`. -/
private lemma restrict_component_mem_eigenspace_of_eval_eq_zero
    {T : SimpleGraph V} [DecidableRel T.Adj] {lam : ℝ} {w : V}
    {x : V → ℝ} (hx : x ∈ T.eigenspace lam) (hxw : x w = 0)
    (C : (deleteVertex T w).ConnectedComponent) :
    (fun a : C ↦ x a.1.1) ∈ C.toSimpleGraph.eigenspace lam := by
  have hmap : ∀ a : C,
      (C.toSimpleGraph.neighborFinset a).map
          ⟨fun y : C ↦ y.1.1, fun _ _ h ↦ Subtype.ext (Subtype.ext h)⟩ =
        (T.neighborFinset a.1.1).erase w := by
    intro a
    ext v
    simp only [Finset.mem_map, mem_neighborFinset, Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨y, hadj, rfl⟩
      exact ⟨y.1.2, (deleteVertex_adj T w a.1 y.1).mp hadj⟩
    · rintro ⟨hvw, hadj⟩
      have hadj' : (deleteVertex T w).Adj a.1 ⟨v, hvw⟩ :=
        (deleteVertex_adj T w a.1 ⟨v, hvw⟩).mpr hadj
      exact ⟨⟨⟨v, hvw⟩, C.mem_supp_of_adj_mem_supp a.2 hadj'⟩, hadj', rfl⟩
  rw [SimpleGraph.mem_eigenspace_iff_sum_neighborFinset] at hx ⊢
  intro a
  have hsum :
      ∑ b ∈ C.toSimpleGraph.neighborFinset a, x b.1.1 =
        ∑ z ∈ (T.neighborFinset a.1.1).erase w, x z := by
    rw [← hmap a, Finset.sum_map]
    rfl
  rw [hsum, ← hx a.1.1]
  by_cases hw_mem : w ∈ T.neighborFinset a.1.1
  · have hadd := Finset.add_sum_erase (T.neighborFinset a.1.1) x hw_mem
    linarith
  · rw [Finset.erase_eq_of_notMem hw_mem]

/-- If `x ∈ T.eigenspace lam` vanishes at `w` and is nonzero at a neighbor `u` of `w`, then the
connected component `C` of `u` in `deleteVertex T w` satisfies
`(deleteVertex C.toSimpleGraph uC).eigenvalueMultiplicity lam + 1 =
  C.toSimpleGraph.eigenvalueMultiplicity lam` and `1 ≤ C.toSimpleGraph.eigenvalueMultiplicity lam`.
-/
private lemma component_deleteVertex_add_one_of_eval_eq_zero_of_adj
    {T : SimpleGraph V} [DecidableRel T.Adj] {lam : ℝ} {w u : V}
    {x : V → ℝ} (hx : x ∈ T.eigenspace lam) (hxw : x w = 0)
    (hadj : T.Adj w u) (hxu : x u ≠ 0) :
    let huw : u ≠ w := (T.ne_of_adj hadj).symm
    let C := (deleteVertex T w).connectedComponentMk ⟨u, huw⟩
    let uC : C := ⟨⟨u, huw⟩, ConnectedComponent.connectedComponentMk_mem⟩
    (deleteVertex C.toSimpleGraph uC).eigenvalueMultiplicity lam + 1 =
      C.toSimpleGraph.eigenvalueMultiplicity lam ∧
    1 ≤ C.toSimpleGraph.eigenvalueMultiplicity lam := by
  intro huw C uC
  have hbranch :
      (deleteVertex C.toSimpleGraph uC).eigenvalueMultiplicity lam + 1 =
        C.toSimpleGraph.eigenvalueMultiplicity lam := by
    rw [eigenvalueMultiplicity_deleteVertex_add_one_eq_iff]
    exact ⟨fun a : C ↦ x a.1.1, restrict_component_mem_eigenspace_of_eval_eq_zero hx hxw C, hxu⟩
  exact ⟨hbranch, by omega⟩

/-- Core Parter–Wiener witness for Lemma 2.1 (`\label{2.1}`, `p-2-0325.tex:357-364`):
if `lam` is a common eigenvalue of a finite tree `T` and `deleteVertex T v`, then there exists a
vertex `w` of `T` with `2 ≤ T.degree w` such that
`(deleteVertex T w).eigenvalueMultiplicity lam = T.eigenvalueMultiplicity lam + 1` and at least two
distinct connected components `C₁, C₂` of `deleteVertex T w` have `lam` as an eigenvalue. -/
theorem lemma2_1_exists_parter_vertex_two_components
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {lam : ℝ} {v : V}
    (hT_eig : IsEigenvalue T lam) (hv_eig : IsEigenvalue (deleteVertex T v) lam) :
    ∃ w : V,
      2 ≤ T.degree w ∧
      (deleteVertex T w).eigenvalueMultiplicity lam = T.eigenvalueMultiplicity lam + 1 ∧
      ∃ C₁ C₂ : (deleteVertex T w).ConnectedComponent,
        C₁ ≠ C₂ ∧
        1 ≤ C₁.toSimpleGraph.eigenvalueMultiplicity lam ∧
        1 ≤ C₂.toSimpleGraph.eigenvalueMultiplicity lam := by
  classical
  obtain ⟨x, hx, hxv, u₀, hu₀⟩ :=
    exists_mem_eigenspace_eval_eq_zero_of_common_eigenvalue hT_eig hv_eig
  let S : Finset V := Finset.univ.filter fun z : V ↦ x z ≠ 0
  have hS_nonempty : S.Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hu₀⟩⟩
  obtain ⟨u, hu_mem, hu_min⟩ := S.exists_min_image (T.vertexLength v) hS_nonempty
  have hxu : x u ≠ 0 := (Finset.mem_filter.mp hu_mem).2
  have huv : u ≠ v := fun h ↦ hxu (h ▸ hxv)
  let w : V := hT.treeParent v u
  have hadj₁ : T.Adj w u := hT.adj_treeParent huv
  have hlen : T.vertexLength v w + 1 = T.vertexLength v u :=
    hT.vertexLength_treeParent_add_one huv
  have hxw : x w = 0 := by
    by_contra hne
    have hw_mem : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hne⟩
    have hle := hu_min w hw_mem
    omega
  have hsum_w : ∑ z ∈ T.neighborFinset w, x z = 0 := by
    have heq := (SimpleGraph.mem_eigenspace_iff_sum_neighborFinset T lam x).mp hx w
    rw [heq, hxw, mul_zero]
  have hu_nbr : u ∈ T.neighborFinset w := (T.mem_neighborFinset w u).mpr hadj₁
  have herase_sum : ∑ z ∈ (T.neighborFinset w).erase u, x z ≠ 0 := by
    have hadd := Finset.add_sum_erase (T.neighborFinset w) x hu_nbr
    intro h0
    apply hxu
    linarith
  obtain ⟨u₂, hu₂_erase, hxu₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero herase_sum
  have hu₂_ne : u₂ ≠ u := (Finset.mem_erase.mp hu₂_erase).1
  have hadj₂ : T.Adj w u₂ := (T.mem_neighborFinset w u₂).mp (Finset.mem_erase.mp hu₂_erase).2
  have hC₁ := component_deleteVertex_add_one_of_eval_eq_zero_of_adj hx hxw hadj₁ hxu
  have hC₂ := component_deleteVertex_add_one_of_eval_eq_zero_of_adj hx hxw hadj₂ hxu₂
  let huw : u ≠ w := (T.ne_of_adj hadj₁).symm
  let hu₂w : u₂ ≠ w := (T.ne_of_adj hadj₂).symm
  let C₁ : (deleteVertex T w).ConnectedComponent :=
    (deleteVertex T w).connectedComponentMk ⟨u, huw⟩
  let C₂ : (deleteVertex T w).ConnectedComponent :=
    (deleteVertex T w).connectedComponentMk ⟨u₂, hu₂w⟩
  have hC₁_ne_C₂ : C₁ ≠ C₂ := by
    have h1 : C₁ = neighborFinsetEquivConnectedComponent hT w ⟨u, hu_nbr⟩ :=
      (neighborFinsetEquivConnectedComponent_apply hT w ⟨u, hu_nbr⟩).symm
    have h2 : C₂ = neighborFinsetEquivConnectedComponent hT w
        ⟨u₂, (T.mem_neighborFinset w u₂).mpr hadj₂⟩ :=
      (neighborFinsetEquivConnectedComponent_apply hT w
        ⟨u₂, (T.mem_neighborFinset w u₂).mpr hadj₂⟩).symm
    rw [h1, h2]
    intro hEq
    have hinj := (neighborFinsetEquivConnectedComponent hT w).injective hEq
    exact hu₂_ne (congrArg Subtype.val hinj).symm
  have hmult : (deleteVertex T w).eigenvalueMultiplicity lam = T.eigenvalueMultiplicity lam + 1 :=
    (lemma2_2_eigenvalueMultiplicity_deleteVertex_eq_add_one_iff hT w lam).mpr
      ⟨C₁, ⟨⟨u, huw⟩, ConnectedComponent.connectedComponentMk_mem⟩, hadj₁, hC₁.1⟩
  have hdeg : 2 ≤ T.degree w := by
    rw [← card_connectedComponent_deleteVertex_eq_degree hT w]
    have : Nontrivial (deleteVertex T w).ConnectedComponent := ⟨⟨C₁, C₂, hC₁_ne_C₂⟩⟩
    exact Fintype.one_lt_card
  exact ⟨w, hdeg, hmult, C₁, C₂, hC₁_ne_C₂, hC₁.2, hC₂.2⟩

/-- **Lemma 2.1(i)** (Parter–Wiener Theorem, `\label{2.1}`, `p-2-0325.tex:357-360`):
if `T` is a finite tree and `lam` is a common eigenvalue of `T` and `deleteVertex T v`, then there
is a vertex `w` of `T` such that
`(deleteVertex T w).eigenvalueMultiplicity lam = T.eigenvalueMultiplicity lam + 1`. -/
theorem lemma2_1_part1
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {lam : ℝ} {v : V}
    (hT_eig : IsEigenvalue T lam) (hv_eig : IsEigenvalue (deleteVertex T v) lam) :
    ∃ w : V, (deleteVertex T w).eigenvalueMultiplicity lam = T.eigenvalueMultiplicity lam + 1 := by
  obtain ⟨w, _, hmult, _⟩ := lemma2_1_exists_parter_vertex_two_components hT hT_eig hv_eig
  exact ⟨w, hmult⟩

/-- **Lemma 2.1(iii)** (Parter–Wiener Theorem for multiplicity `1`, `\label{2.1}`,
`p-2-0325.tex:363`): if `T` is a finite tree with `T.eigenvalueMultiplicity lam = 1` and `lam` is
an eigenvalue of `deleteVertex T v`, then there exists a vertex `w` of `T` with `2 ≤ T.degree w`,
`(deleteVertex T w).eigenvalueMultiplicity lam = T.eigenvalueMultiplicity lam + 1`, and two distinct
components `C₁, C₂` of `deleteVertex T w` such that
`C₁.toSimpleGraph.eigenvalueMultiplicity lam = 1` and
`C₂.toSimpleGraph.eigenvalueMultiplicity lam = 1`. -/
theorem lemma2_1_part3
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {lam : ℝ} {v : V}
    (hm : T.eigenvalueMultiplicity lam = 1) (hv_eig : IsEigenvalue (deleteVertex T v) lam) :
    ∃ w : V,
      2 ≤ T.degree w ∧
      (deleteVertex T w).eigenvalueMultiplicity lam = T.eigenvalueMultiplicity lam + 1 ∧
      ∃ C₁ C₂ : (deleteVertex T w).ConnectedComponent,
        C₁ ≠ C₂ ∧
        C₁.toSimpleGraph.eigenvalueMultiplicity lam = 1 ∧
        C₂.toSimpleGraph.eigenvalueMultiplicity lam = 1 := by
  classical
  have hT_eig : IsEigenvalue T lam := by
    rw [isEigenvalue_iff_pos_eigenvalueMultiplicity]
    omega
  obtain ⟨w, hdeg, hmult, C₁, C₂, hne, h1, h2⟩ :=
    lemma2_1_exists_parter_vertex_two_components hT hT_eig hv_eig
  have hsum := eigenvalueMultiplicity_eq_sum_connectedComponent (deleteVertex T w) lam
  let f : (deleteVertex T w).ConnectedComponent → ℕ := fun C ↦
    C.toSimpleGraph.eigenvalueMultiplicity lam
  have hpair : f C₁ + f C₂ ≤ ∑ C : (deleteVertex T w).ConnectedComponent, f C := by
    rw [← Finset.sum_pair hne]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  dsimp [f] at hpair
  exact ⟨w, hdeg, hmult, C₁, C₂, hne, by omega, by omega⟩

omit [Fintype V] [DecidableEq V] in
private lemma connectedComponentMk_eq_root_of_vertexLength_lt
    {T : SimpleGraph V} (hT : T.IsTree) {r w : V} (hrw : r ≠ w) :
    ∀ k : ℕ, ∀ z : V, T.vertexLength r z = k → k < T.vertexLength r w →
      ∀ hzw : z ≠ w,
        (deleteVertex T w).connectedComponentMk ⟨z, hzw⟩ =
          (deleteVertex T w).connectedComponentMk ⟨r, hrw⟩
  | 0, z, hz, _, _ => by
    by_cases hzr : z = r
    · subst hzr
      rfl
    · have hlen := hT.vertexLength_treeParent_add_one hzr
      omega
  | k + 1, z, hz, hlt, hzw => by
    by_cases hzr : z = r
    · subst hzr
      rfl
    · let z' : V := hT.treeParent r z
      have hlen : T.vertexLength r z' + 1 = T.vertexLength r z :=
        hT.vertexLength_treeParent_add_one hzr
      have hz'w : z' ≠ w := fun h ↦ by
        rw [h] at hlen
        omega
      have hadj : (deleteVertex T w).Adj ⟨z, hzw⟩ ⟨z', hz'w⟩ :=
        (deleteVertex_adj T w ⟨z, hzw⟩ ⟨z', hz'w⟩).mpr (hT.adj_treeParent hzr).symm
      rw [ConnectedComponent.eq.mpr hadj.reachable]
      exact connectedComponentMk_eq_root_of_vertexLength_lt hT hrw k z' (by omega) (by omega) hz'w

/-- **Lemma 2.1(ii)** (Parter–Wiener Theorem for multiplicity `≥ 2`, `\label{2.1}`,
`p-2-0325.tex:361-362`): if `T` is a finite tree with `2 ≤ T.eigenvalueMultiplicity lam` and `lam`
is an eigenvalue of `deleteVertex T v`, then there exists a vertex `w` of `T` with `3 ≤ T.degree w`,
`(deleteVertex T w).eigenvalueMultiplicity lam = T.eigenvalueMultiplicity lam + 1`, and at least
three distinct components `C₁, C₂, C₃` of `deleteVertex T w` such that
`1 ≤ Cᵢ.toSimpleGraph.eigenvalueMultiplicity lam` for `i = 1, 2, 3`. -/
theorem lemma2_1_part2
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {lam : ℝ} {v : V}
    (hm : 2 ≤ T.eigenvalueMultiplicity lam) (hv_eig : IsEigenvalue (deleteVertex T v) lam) :
    ∃ w : V,
      3 ≤ T.degree w ∧
      (deleteVertex T w).eigenvalueMultiplicity lam = T.eigenvalueMultiplicity lam + 1 ∧
      ∃ C₁ C₂ C₃ : (deleteVertex T w).ConnectedComponent,
        C₁ ≠ C₂ ∧ C₃ ≠ C₁ ∧ C₃ ≠ C₂ ∧
        1 ≤ C₁.toSimpleGraph.eigenvalueMultiplicity lam ∧
        1 ≤ C₂.toSimpleGraph.eigenvalueMultiplicity lam ∧
        1 ≤ C₃.toSimpleGraph.eigenvalueMultiplicity lam := by
  classical
  have hT_eig : IsEigenvalue T lam :=
    (isEigenvalue_iff_pos_eigenvalueMultiplicity T lam).mpr (by omega)
  obtain ⟨y, hy, _, r, hyr⟩ :=
    exists_mem_eigenspace_eval_eq_zero_of_common_eigenvalue hT_eig hv_eig
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker (evalAtVertex T lam r)) := by
    have hrank := LinearMap.finrank_range_add_finrank_ker (evalAtVertex T lam r)
    rw [T.finrank_eigenspace_eq_eigenvalueMultiplicity lam] at hrank
    have hrange_le : Module.finrank ℝ (LinearMap.range (evalAtVertex T lam r)) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range (evalAtVertex T lam r))
    omega
  obtain ⟨⟨x, hx_ker⟩, hx_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
  rw [LinearMap.mem_ker, evalAtVertex_apply] at hx_ker
  have hx_ne' : x.1 ≠ 0 := fun h ↦ hx_ne (Subtype.ext (Subtype.ext h))
  obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hx_ne'
  let S : Finset V := Finset.univ.filter fun z : V ↦ x.1 z ≠ 0
  have hS_nonempty : S.Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hu₀⟩⟩
  obtain ⟨u, hu_mem, hu_min⟩ := S.exists_min_image (T.vertexLength r) hS_nonempty
  have hxu : x.1 u ≠ 0 := (Finset.mem_filter.mp hu_mem).2
  have hur : u ≠ r := fun h ↦ hxu (h ▸ hx_ker)
  let w : V := hT.treeParent r u
  have hadj₁ : T.Adj w u := hT.adj_treeParent hur
  have hlen : T.vertexLength r w + 1 = T.vertexLength r u :=
    hT.vertexLength_treeParent_add_one hur
  have hxw : x.1 w = 0 := by
    by_contra hne
    have hw_mem : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hne⟩
    have hle := hu_min w hw_mem
    omega
  have hsum_w : ∑ z ∈ T.neighborFinset w, x.1 z = 0 := by
    have heq := (SimpleGraph.mem_eigenspace_iff_sum_neighborFinset T lam x.1).mp x.2 w
    rw [heq, hxw, mul_zero]
  have hu_nbr : u ∈ T.neighborFinset w := (T.mem_neighborFinset w u).mpr hadj₁
  have herase_sum : ∑ z ∈ (T.neighborFinset w).erase u, x.1 z ≠ 0 := by
    have hadd := Finset.add_sum_erase (T.neighborFinset w) x.1 hu_nbr
    intro h0
    apply hxu
    linarith
  obtain ⟨u₂, hu₂_erase, hxu₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero herase_sum
  have hu₂_ne : u₂ ≠ u := (Finset.mem_erase.mp hu₂_erase).1
  have hadj₂ : T.Adj w u₂ := (T.mem_neighborFinset w u₂).mp (Finset.mem_erase.mp hu₂_erase).2
  have hC₁ := component_deleteVertex_add_one_of_eval_eq_zero_of_adj x.2 hxw hadj₁ hxu
  have hC₂ := component_deleteVertex_add_one_of_eval_eq_zero_of_adj x.2 hxw hadj₂ hxu₂
  let huw : u ≠ w := (T.ne_of_adj hadj₁).symm
  let hu₂w : u₂ ≠ w := (T.ne_of_adj hadj₂).symm
  let C₁ : (deleteVertex T w).ConnectedComponent :=
    (deleteVertex T w).connectedComponentMk ⟨u, huw⟩
  let C₂ : (deleteVertex T w).ConnectedComponent :=
    (deleteVertex T w).connectedComponentMk ⟨u₂, hu₂w⟩
  have h1 : C₁ = neighborFinsetEquivConnectedComponent hT w ⟨u, hu_nbr⟩ :=
    (neighborFinsetEquivConnectedComponent_apply hT w ⟨u, hu_nbr⟩).symm
  have h2 : C₂ = neighborFinsetEquivConnectedComponent hT w
      ⟨u₂, (T.mem_neighborFinset w u₂).mpr hadj₂⟩ :=
    (neighborFinsetEquivConnectedComponent_apply hT w
      ⟨u₂, (T.mem_neighborFinset w u₂).mpr hadj₂⟩).symm
  have hC₁_ne_C₂ : C₁ ≠ C₂ := by
    rw [h1, h2]
    intro hEq
    have hinj := (neighborFinsetEquivConnectedComponent hT w).injective hEq
    exact hu₂_ne (congrArg Subtype.val hinj).symm
  have hmult : (deleteVertex T w).eigenvalueMultiplicity lam = T.eigenvalueMultiplicity lam + 1 :=
    (lemma2_2_eigenvalueMultiplicity_deleteVertex_eq_add_one_iff hT w lam).mpr
      ⟨C₁, ⟨⟨u, huw⟩, ConnectedComponent.connectedComponentMk_mem⟩, hadj₁, hC₁.1⟩
  have hyw : y w = 0 := by
    by_contra hyw_ne
    have hsub :
        (deleteVertex T w).eigenvalueMultiplicity lam + 1 =
          T.eigenvalueMultiplicity lam :=
      (eigenvalueMultiplicity_deleteVertex_add_one_eq_iff T lam w).mpr ⟨y, hy, hyw_ne⟩
    omega
  have hwr : w ≠ r := fun h ↦ hyr (h ▸ hyw)
  have hrw : r ≠ w := hwr.symm
  let p : V := hT.treeParent r w
  have hadj₃ : T.Adj w p := (hT.adj_treeParent hwr).symm
  have hpw : p ≠ w := (T.ne_of_adj hadj₃).symm
  have hlen_p : T.vertexLength r p + 1 = T.vertexLength r w :=
    hT.vertexLength_treeParent_add_one hwr
  have hxp : x.1 p = 0 := by
    by_contra hp_ne
    have hp_mem : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp_ne⟩
    have hle := hu_min p hp_mem
    omega
  have hp_ne_u : p ≠ u := fun h ↦ hxu (h ▸ hxp)
  have hp_ne_u₂ : p ≠ u₂ := fun h ↦ hxu₂ (h ▸ hxp)
  let C₃ : (deleteVertex T w).ConnectedComponent :=
    (deleteVertex T w).connectedComponentMk ⟨p, hpw⟩
  have hp_nbr : p ∈ T.neighborFinset w := (T.mem_neighborFinset w p).mpr hadj₃
  have h3 : C₃ = neighborFinsetEquivConnectedComponent hT w ⟨p, hp_nbr⟩ :=
    (neighborFinsetEquivConnectedComponent_apply hT w ⟨p, hp_nbr⟩).symm
  have hC₃_ne₁ : C₃ ≠ C₁ := by
    rw [h3, h1]
    intro hEq
    have hinj := (neighborFinsetEquivConnectedComponent hT w).injective hEq
    exact hp_ne_u (congrArg Subtype.val hinj)
  have hC₃_ne₂ : C₃ ≠ C₂ := by
    rw [h3, h2]
    intro hEq
    have hinj := (neighborFinsetEquivConnectedComponent hT w).injective hEq
    exact hp_ne_u₂ (congrArg Subtype.val hinj)
  have hdeg : 3 ≤ T.degree w := by
    rw [← card_connectedComponent_deleteVertex_eq_degree hT w, ← Finset.card_univ]
    have hsub : ({C₃, C₂, C₁} : Finset (deleteVertex T w).ConnectedComponent) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hcard3 : ({C₃, C₂, C₁} : Finset (deleteVertex T w).ConnectedComponent).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hC₁_ne_C₂.symm]
      simp [hC₃_ne₂, hC₃_ne₁]
    exact hcard3 ▸ Finset.card_le_card hsub
  have hC₃_eq_r : C₃ = (deleteVertex T w).connectedComponentMk ⟨r, hrw⟩ :=
    connectedComponentMk_eq_root_of_vertexLength_lt hT hrw
      (T.vertexLength r p) p rfl (by omega) hpw
  let rC₃ : C₃ := ⟨⟨r, hrw⟩, hC₃_eq_r ▸ ConnectedComponent.connectedComponentMk_mem⟩
  have hyC₃ : (fun a : C₃ ↦ y a.1.1) ∈ C₃.toSimpleGraph.eigenspace lam :=
    restrict_component_mem_eigenspace_of_eval_eq_zero hy hyw C₃
  have hyC₃_ne : (fun a : C₃ ↦ y a.1.1) ≠ 0 :=
    fun h ↦ hyr (congrFun h rC₃)
  have hC₃_eig : IsEigenvalue C₃.toSimpleGraph lam :=
    (isEigenvalue_iff_exists_eigenvector C₃.toSimpleGraph lam).mpr
      ⟨fun a : C₃ ↦ y a.1.1, hyC₃_ne, hyC₃⟩
  have hm₃ : 1 ≤ C₃.toSimpleGraph.eigenvalueMultiplicity lam :=
    (isEigenvalue_iff_pos_eigenvalueMultiplicity C₃.toSimpleGraph lam).mp hC₃_eig
  exact ⟨w, hdeg, hmult, C₁, C₂, C₃, hC₁_ne_C₂, hC₃_ne₁, hC₃_ne₂, hC₁.2, hC₂.2, hm₃⟩

end Lemma2_1

/-! ### 2. General Lemma 2.3 for Trees with $m(T, \lambda) = p(T) - 1$ -/

section Lemma2_3_General

variable {V : Type u} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma neighborFinset_root_eq_childrenFinset' {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (r : V) :
    T.neighborFinset r = hT.childrenFinset r r := by
  ext v
  simp only [mem_neighborFinset, hT.mem_childrenFinset_iff, hT.adj_iff_isChild_or_isChild (o := r)]
  exact ⟨fun h ↦ h.resolve_right fun hc ↦ hc.ne_root rfl, Or.inl⟩

private lemma neighborFinset_eq_insert_treeParent_childrenFinset' {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {r u : V} (hu : u ≠ r) :
    T.neighborFinset u = insert (hT.treeParent r u) (hT.childrenFinset r u) := by
  ext v
  simp only [mem_neighborFinset, Finset.mem_insert, hT.mem_childrenFinset_iff,
    hT.adj_iff_isChild_or_isChild (o := r), ← hT.treeParent_eq_iff hu, eq_comm, or_comm]

omit [DecidableEq V] in
private lemma treeParent_notMem_childrenFinset' {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {r u : V} (hu : u ≠ r) :
    hT.treeParent r u ∉ hT.childrenFinset r u := by
  rw [hT.mem_childrenFinset_iff]
  intro hc
  have h1 := hc.vertexLength_eq
  have h2 := hT.vertexLength_treeParent_add_one hu
  omega

omit [DecidableEq V] in
private lemma tree_zero_of_nonroot_leaves_zero' {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) (r : V) (lam : ℝ) (x : V → ℝ)
    (heq : ∀ u : V, u ≠ r → ∑ v ∈ T.neighborFinset u, x v = lam * x u)
    (hleaf : ∀ u : V, u ≠ r → T.degree u = 1 → x u = 0) :
    ∀ v : V, x v = 0 := by
  classical
  let N : ℕ := Finset.univ.sup (T.vertexLength r)
  have hle_N : ∀ w : V, T.vertexLength r w ≤ N := fun w ↦ Finset.le_sup (Finset.mem_univ w)
  have hmain : ∀ k : ℕ, ∀ u : V, N - T.vertexLength r u = k → x u = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro u hk
      have hdeeper : ∀ w : V, T.vertexLength r u < T.vertexLength r w → x w = 0 := by
        intro w hlt
        have hwN := hle_N w
        exact ih (N - T.vertexLength r w) (by omega) w rfl
      by_cases hchild : (hT.childrenFinset r u).Nonempty
      · obtain ⟨c, hc_mem⟩ := hchild
        have hc : hT.IsChild r u c := (hT.mem_childrenFinset_iff).mp hc_mem
        have hcr : c ≠ r := hc.ne_root
        have hparent : hT.treeParent r c = u := hT.isAncestor_treeParent_of_isChild hc
        have hlen_c : T.vertexLength r c = T.vertexLength r u + 1 := hc.vertexLength_eq
        have hxc : x c = 0 := hdeeper c (by omega)
        have hsum_children : ∑ w ∈ hT.childrenFinset r c, x w = 0 := by
          refine Finset.sum_eq_zero fun w hw_mem ↦ ?_
          have hw : hT.IsChild r c w := (hT.mem_childrenFinset_iff).mp hw_mem
          have hlen_w : T.vertexLength r w = T.vertexLength r c + 1 := hw.vertexLength_eq
          exact hdeeper w (by omega)
        have heq_c := heq c hcr
        rw [neighborFinset_eq_insert_treeParent_childrenFinset' hT hcr,
          Finset.sum_insert (treeParent_notMem_childrenFinset' hT hcr),
          hparent, hsum_children, add_zero, hxc, mul_zero] at heq_c
        exact heq_c
      · rw [Finset.not_nonempty_iff_eq_empty] at hchild
        by_cases hur : u = r
        · subst hur
          obtain ⟨l, hlr, _⟩ := exists_ne_degree_eq_one_of_isTree hT hcard u
          obtain ⟨p⟩ := hT.connected.preconnected u l
          cases p with
          | nil => exact False.elim (hlr rfl)
          | cons hadj _ =>
            have hmem : _ ∈ T.neighborFinset u := (T.mem_neighborFinset _ _).mpr hadj
            rw [neighborFinset_root_eq_childrenFinset' hT u, hchild] at hmem
            exact False.elim (Finset.notMem_empty _ hmem)
        · have hdeg : T.degree u = 1 := by
            rw [← card_neighborFinset_eq_degree,
              neighborFinset_eq_insert_treeParent_childrenFinset' hT hur, hchild]
            exact Finset.card_singleton _
          exact hleaf u hur hdeg
  exact fun v ↦ hmain (N - T.vertexLength r v) v rfl

/-- For any finite tree `T` achieving `T.eigenvalueMultiplicity lam = pendantCount T - 1` and any
pendant vertex `v` of `T`, deleting `v` decreases the multiplicity of `lam` by `1`:
`(deleteVertex T v).eigenvalueMultiplicity lam + 1 = T.eigenvalueMultiplicity lam`
(`\label{2.3}`, `p-2-0325.tex:379-382`). -/
theorem eigenvalueMultiplicity_deleteVertex_pendant_of_eq_pendantCount_sub_one
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {lam : ℝ}
    (hm : T.eigenvalueMultiplicity lam = pendantCount T - 1)
    {v : V} (hv : IsPendantVertex T v) :
    (deleteVertex T v).eigenvalueMultiplicity lam + 1 = T.eigenvalueMultiplicity lam := by
  obtain ⟨v₀⟩ := hT.connected.nonempty
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  rcases eq_or_lt_of_le hpos with h1 | h2
  · have hp : pendantCount T = 2 := pendantCount_of_card_eq_one T h1.symm
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h1.symm.le
    have hcard_sub : Fintype.card {u : V // u ≠ v} = 0 := by
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun u ↦ u.2 (Subsingleton.elim u.1 v)⟩
    have hle : (deleteVertex T v).eigenvalueMultiplicity lam ≤ Fintype.card {u : V // u ≠ v} := by
      rw [← (deleteVertex T v).card_spectrumMultiset, (deleteVertex T v).eigenvalueMultiplicity_def]
      exact Multiset.count_le_card lam _
    omega
  · have hv_deg : T.degree v = 1 :=
      (isPendantVertex_iff_degree_eq_one_of_two_le_card T h2 v).mp hv
    obtain ⟨r, hrv, hr_deg⟩ := exists_ne_degree_eq_one_of_isTree hT h2 v
    let S : Finset V := (Finset.univ.filter fun u : V ↦ T.degree u = 1).erase r
    have hr_mem : r ∈ Finset.univ.filter fun u : V ↦ T.degree u = 1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_deg⟩
    have hcard_S : S.card = pendantCount T - 1 := by
      rw [Finset.card_erase_of_mem hr_mem, pendantCount_of_two_le_card T h2]
    have hv_mem : v ∈ S :=
      Finset.mem_erase.mpr ⟨hrv.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_deg⟩⟩
    let res : T.eigenspace lam →ₗ[ℝ] (S → ℝ) :=
      { toFun := fun x s ↦ x.1 s.1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective res := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker] at hx
      have heq := (T.mem_eigenspace_iff_sum_neighborFinset lam x.1).mp x.2
      have hleaf : ∀ u : V, u ≠ r → T.degree u = 1 → x.1 u = 0 := by
        intro u hur hdeg
        have huS : u ∈ S :=
          Finset.mem_erase.mpr ⟨hur, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hdeg⟩⟩
        exact congrFun hx ⟨u, huS⟩
      ext u
      exact tree_zero_of_nonroot_leaves_zero' hT h2 r lam x.1 (fun u _ ↦ heq u) hleaf u
    have hfinrank : Module.finrank ℝ (T.eigenspace lam) = Module.finrank ℝ (S → ℝ) := by
      rw [T.finrank_eigenspace_eq_eigenvalueMultiplicity lam, hm, ← hcard_S,
        Module.finrank_fintype_fun_eq_card ℝ, Fintype.card_coe]
    have hsurj : Function.Surjective res :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hinj
    obtain ⟨x, hx⟩ := hsurj (fun s : S ↦ if s.1 = v then 1 else 0)
    have hxv : x.1 v = 1 := by
      have h1 := congrFun hx ⟨v, hv_mem⟩
      simpa [res] using h1
    rw [eigenvalueMultiplicity_deleteVertex_add_one_eq_iff T lam v]
    exact ⟨x.1, x.2, by linarith⟩

/-- Subtraction form of Lemma 2.3 for any tree achieving
`T.eigenvalueMultiplicity lam = pendantCount T - 1`. -/
theorem eigenvalueMultiplicity_deleteVertex_eq_pendantCount_sub_two_of_eq_pendantCount_sub_one
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {lam : ℝ}
    (hm : T.eigenvalueMultiplicity lam = pendantCount T - 1)
    {v : V} (hv : IsPendantVertex T v) :
    (deleteVertex T v).eigenvalueMultiplicity lam = pendantCount T - 2 := by
  have h := eigenvalueMultiplicity_deleteVertex_pendant_of_eq_pendantCount_sub_one hT hm hv
  omega

end Lemma2_3_General

/-! ### 3. Theorem 1.3 (`\label{1.3}`, `p-2-0325.tex:161-167`) and Lemma 2.3 (`\label{2.3}`,
`p-2-0325.tex:374-383`) -/

section Theorem1_3_and_Lemma2_3

variable {V : Type u}

/-- Every graph in $\Gamma_k(\lambda)$ is a tree. -/
theorem InGamma.isTree {k : ℕ} {lam : ℝ} {T : SimpleGraph V} (h : InGamma k lam T) :
    T.IsTree := by
  cases k with
  | zero => exact InGammaZero.isTree ((inGamma_zero_iff lam T).mp h)
  | succ k => exact ((inGamma_succ_iff k lam T).mp h).1

/-- Every graph `T` in $\Gamma_k(\lambda)$ has `majorCount T = k`. -/
theorem InGamma.majorCount_eq {k : ℕ} {lam : ℝ} {T : SimpleGraph V} (h : InGamma k lam T) :
    majorCount T = k := by
  cases k with
  | zero => exact InGammaZero.majorCount_eq_zero ((inGamma_zero_iff lam T).mp h)
  | succ k => exact ((inGamma_succ_iff k lam T).mp h).2.1

/-- For any graph `T` in $\Gamma_k(\lambda)$, `lam` admits a coprime cosine parameterization
`IsCosineParam i m lam` (`\label{1.3}`, condition (1), `p-2-0325.tex:164`). -/
theorem InGamma.exists_isCosineParam {k : ℕ} {lam : ℝ} {V : Type u}
    {T : SimpleGraph V} (h : InGamma k lam T) :
    ∃ i m : ℕ, IsCosineParam i m lam := by
  induction k generalizing V with
  | zero =>
    rw [inGamma_zero_iff, inGammaZero_def] at h
    rcases h with ⟨i, m, _, hcos, _, _, _⟩
    exact ⟨i, m, hcos⟩
  | succ k ih =>
    rw [inGamma_succ_iff] at h
    rcases h with ⟨_, _, w, _, _, C₁, hC₁, _⟩
    exact ih hC₁

/-- **Theorem 1.3 ("If" direction)** (`\label{1.3}`, `p-2-0325.tex:161-167`):
every finite graph `T` in $\Gamma_k(\lambda)$ satisfies
`T.eigenvalueMultiplicity lam = pendantCount T - 1`. -/
theorem theorem1_3_if_inGamma {k : ℕ} {lam : ℝ} {V : Type u} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (h : InGamma k lam T) :
    T.eigenvalueMultiplicity lam = pendantCount T - 1 := by
  induction k generalizing V with
  | zero =>
    exact eigenvalueMultiplicity_eq_pendantCount_sub_one_of_inGammaZero
      ((inGamma_zero_iff lam T).mp h)
  | succ k ih =>
    rw [inGamma_succ_iff] at h
    rcases h with ⟨hT, _, w, hw, hpend, C₁, hC₁, hrest⟩
    have hw_deg : 2 ≤ T.degree w := by
      rw [isMajorVertex_iff] at hw
      omega
    have hm_C₁ :
        C₁.toSimpleGraph.eigenvalueMultiplicity lam = pendantCount C₁.toSimpleGraph - 1 :=
      ih hC₁
    have hm_all :
        ∀ C : (deleteVertex T w).ConnectedComponent,
          C.toSimpleGraph.eigenvalueMultiplicity lam = pendantCount C.toSimpleGraph - 1 := by
      intro C
      by_cases hC : C = C₁
      · subst hC
        exact hm_C₁
      · exact eigenvalueMultiplicity_eq_pendantCount_sub_one_of_inGammaZero (hrest C hC)
    obtain ⟨u₁, hu₁_adj, _⟩ := existsUnique_neighbor_in_component_of_isTree hT w C₁
    have hu₁_pend : IsPendantVertex C₁.toSimpleGraph u₁ :=
      (attachesAtPendant_def T w C₁).mp (hpend C₁) u₁ hu₁_adj
    have hC₁_tree : C₁.toSimpleGraph.IsTree := isTree_connectedComponent_deleteVertex hT w C₁
    have hbranch :
        (deleteVertex C₁.toSimpleGraph u₁).eigenvalueMultiplicity lam + 1 =
          C₁.toSimpleGraph.eigenvalueMultiplicity lam :=
      eigenvalueMultiplicity_deleteVertex_pendant_of_eq_pendantCount_sub_one
        hC₁_tree hm_C₁ hu₁_pend
    have hmult :=
      (eigenvalueMultiplicity_eq_sum_connectedComponent_sub_one_of_branch
        hT w lam C₁ u₁ hu₁_adj hbranch).2
    have hsum :
        (∑ C : (deleteVertex T w).ConnectedComponent,
          C.toSimpleGraph.eigenvalueMultiplicity lam) =
        ∑ C : (deleteVertex T w).ConnectedComponent,
          (pendantCount C.toSimpleGraph - 1) :=
      Finset.sum_congr rfl fun C _ ↦ hm_all C
    rw [hmult, hsum, ← pendantCount_eq_sum_of_forall_attachesAtPendant hT hw_deg hpend]

/-- **Lemma 2.3(i)** (`\label{2.3}`, `p-2-0325.tex:379`): for every finite graph `T` in
$\Gamma_k(\lambda)$, `lam` is an eigenvalue of `T`. -/
theorem InGamma.isEigenvalue {k : ℕ} {lam : ℝ} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (h : InGamma k lam T) :
    IsEigenvalue T lam := by
  rw [isEigenvalue_iff_pos_eigenvalueMultiplicity, theorem1_3_if_inGamma h]
  have hp : 2 ≤ pendantCount T := two_le_pendantCount_of_isTree h.isTree
  omega

/-- Every finite graph `T` in $\Gamma_k(\lambda)$ satisfies the Problem 1.2 extremal multiplicity
predicate `IsExtremalMultiplicity T lam` ($m(T, \lambda) = 2c(T) + p(T) - 1$). -/
theorem InGamma.isExtremalMultiplicity {k : ℕ} {lam : ℝ} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (h : InGamma k lam T) :
    IsExtremalMultiplicity T lam := by
  rw [isExtremalMultiplicity_def]
  refine ⟨h.isTree.connected, h.isEigenvalue, ?_⟩
  rw [h.isTree.cyclomaticNumber_eq_zero, mul_zero, zero_add]
  exact theorem1_3_if_inGamma h

/-- **Lemma 2.3(ii)** (`\label{2.3}`, `p-2-0325.tex:381`): for every finite graph `T` in
$\Gamma_k(\lambda)$ and every pendant vertex `v` of `T`,
`(deleteVertex T v).eigenvalueMultiplicity lam = pendantCount T - 2`. -/
theorem lemma2_3_deleteVertex_pendant {k : ℕ} {lam : ℝ} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (h : InGamma k lam T)
    {v : V} (hv : IsPendantVertex T v) :
    (deleteVertex T v).eigenvalueMultiplicity lam = pendantCount T - 2 :=
  eigenvalueMultiplicity_deleteVertex_eq_pendantCount_sub_two_of_eq_pendantCount_sub_one
    h.isTree (theorem1_3_if_inGamma h) hv

/-- **Lemma 2.3** (`\label{2.3}`, `p-2-0325.tex:374-383`): if $T \in \Gamma_k(\lambda)$, then
(i) $\lambda$ is an eigenvalue of $T$, and (ii) for any pendant vertex $v$ of $T$,
$m(T - v, \lambda) = m(T, \lambda) - 1 = p(T) - 2$. -/
theorem lemma2_3 {k : ℕ} {lam : ℝ} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (h : InGamma k lam T) :
    IsEigenvalue T lam ∧
      ∀ v : V, IsPendantVertex T v →
        (deleteVertex T v).eigenvalueMultiplicity lam + 1 = T.eigenvalueMultiplicity lam ∧
        (deleteVertex T v).eigenvalueMultiplicity lam = pendantCount T - 2 :=
  ⟨h.isEigenvalue, fun _ hv ↦
    ⟨eigenvalueMultiplicity_deleteVertex_pendant_of_eq_pendantCount_sub_one
      h.isTree (theorem1_3_if_inGamma h) hv,
     lemma2_3_deleteVertex_pendant h hv⟩⟩

/-- **Lemma 2.1(ii) for $\Gamma_{k+1}(\lambda)$** (`\label{2.1}`, `p-2-0325.tex:361-362`):
for any finite tree $T \in \Gamma_{k+1}(\lambda)$, we have $m(T, \lambda) \ge 2$ and there exists a
major vertex $w$ ($d_T(w) \ge 3$) such that $m(T - w, \lambda) = m(T, \lambda) + 1$ and at least
three distinct components $C_1, C_2, C_3$ of $T - w$ satisfy $m(C_i, \lambda) \ge 1$. -/
theorem lemma2_1_part2_of_inGamma {k : ℕ} {lam : ℝ} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (h : InGamma (k + 1) lam T) :
    2 ≤ T.eigenvalueMultiplicity lam ∧
      ∃ w : V,
        3 ≤ T.degree w ∧
        (deleteVertex T w).eigenvalueMultiplicity lam = T.eigenvalueMultiplicity lam + 1 ∧
        ∃ C₁ C₂ C₃ : (deleteVertex T w).ConnectedComponent,
          C₁ ≠ C₂ ∧ C₃ ≠ C₁ ∧ C₃ ≠ C₂ ∧
          1 ≤ C₁.toSimpleGraph.eigenvalueMultiplicity lam ∧
          1 ≤ C₂.toSimpleGraph.eigenvalueMultiplicity lam ∧
          1 ≤ C₃.toSimpleGraph.eigenvalueMultiplicity lam := by
  have hmT := theorem1_3_if_inGamma h
  rw [inGamma_succ_iff] at h
  rcases h with ⟨hT, hmaj, w, hw, hpend, C₁, hC₁, hrest⟩
  have hp2 : 2 ≤ pendantCount T := two_le_pendantCount_of_isTree hT
  have hp_ne2 : pendantCount T ≠ 2 := by
    rw [ne_eq, pendantCount_eq_two_iff_majorCount_eq_zero_of_isTree hT]
    omega
  have hw_deg : 3 ≤ T.degree w := (isMajorVertex_iff T w).mp hw
  obtain ⟨u₁, hu₁_adj, _⟩ := existsUnique_neighbor_in_component_of_isTree hT w C₁
  have hu₁_pend : IsPendantVertex C₁.toSimpleGraph u₁ :=
    (attachesAtPendant_def T w C₁).mp (hpend C₁) u₁ hu₁_adj
  have hbranch :
      (deleteVertex C₁.toSimpleGraph u₁).eigenvalueMultiplicity lam + 1 =
        C₁.toSimpleGraph.eigenvalueMultiplicity lam :=
    eigenvalueMultiplicity_deleteVertex_pendant_of_eq_pendantCount_sub_one
      hC₁.isTree (theorem1_3_if_inGamma hC₁) hu₁_pend
  have hmult :=
    (eigenvalueMultiplicity_eq_sum_connectedComponent_sub_one_of_branch
      hT w lam C₁ u₁ hu₁_adj hbranch).1
  obtain ⟨C₂, hC₂_ne⟩ := exists_ne_connectedComponent_of_two_le_degree hT (by omega) C₁
  obtain ⟨C₃, hC₃_ne₁, hC₃_ne₂⟩ :=
    exists_ne_ne_connectedComponent_of_isMajorVertex hT hw C₁ C₂
  have hm₁ : 1 ≤ C₁.toSimpleGraph.eigenvalueMultiplicity lam :=
    (isEigenvalue_iff_pos_eigenvalueMultiplicity _ _).mp hC₁.isEigenvalue
  have hm₂ : 1 ≤ C₂.toSimpleGraph.eigenvalueMultiplicity lam := by
    rw [eigenvalueMultiplicity_eq_one_of_inGammaZero (hrest C₂ hC₂_ne)]
  have hm₃ : 1 ≤ C₃.toSimpleGraph.eigenvalueMultiplicity lam := by
    rw [eigenvalueMultiplicity_eq_one_of_inGammaZero (hrest C₃ hC₃_ne₁)]
  exact ⟨by omega, w, hw_deg, hmult, C₁, C₂, C₃, hC₂_ne.symm, hC₃_ne₁, hC₃_ne₂, hm₁, hm₂, hm₃⟩

end Theorem1_3_and_Lemma2_3

end Papers.arxiv_2403_17715
