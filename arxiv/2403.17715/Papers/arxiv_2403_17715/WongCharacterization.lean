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
import Papers.arxiv_2403_17715.IntroBounds
import Papers.arxiv_2403_17715.Preliminaries
import Papers.arxiv_2403_17715.Section3Claims
import Papers.arxiv_2403_17715.GammaTrees

/-!
# Necessity Direction and Full Characterization of Theorem 1.3 (`arXiv:2403.17715v1`)

This module formalizes the necessity ("Only if") direction and full bidirectional characterization
of Theorem 1.3 (`\label{1.3}`, `p-2-0325.tex:161-167`) from Sarula Chang, Jianxi Li, and Yirong
Zheng, *"A characterization on trees $T$ with $m(T, \lambda)=p(T)-2$"* (`arXiv:2403.17715v1`),
completing the proof of Theorem 1.3 (`theorem1_3`) under standard Lean axioms.

The argument proceeds by induction on `k := majorCount T`:
- For `k = 0`, `T` is a path graph (`isPathGraph_of_isTree_of_majorCount_eq_zero`), hence lies in
  $\Gamma_0(\lambda)$ by `inGammaZero_iff_isPathGraph_and_isEigenvalue`.
- For `k = j + 1`, `exists_peripheral_isMajorVertex` yields a peripheral major vertex `w` and a
  component `C₁` of `deleteVertex T w` such that every `C ≠ C₁` is a major-vertex-free path
  component attaching to `w` at a pendant vertex. Branch-multiplicity and leaf-sum comparisons
  force `C₁` to attach at a pendant vertex, every `C ≠ C₁` to lie in $\Gamma_0(\lambda)$, and
  `C₁` to satisfy `m(C₁, lam) = p(C₁) - 1` with `majorCount C₁ = j`, completing the induction via
  `inGamma_succ_iff`.
-/

public section

namespace Papers.arxiv_2403_17715

open SimpleGraph
open scoped Papers.arxiv_2403_17715

universe u

section Helpers

variable {V : Type u} [Fintype V] [DecidableEq V]

private lemma map_neighborFinset_toSimpleGraph_eq_erase {T : SimpleGraph V} [DecidableRel T.Adj]
    (w : V) (C : (deleteVertex T w).ConnectedComponent) (x : C) :
    (C.toSimpleGraph.neighborFinset x).map
        ⟨fun y : C ↦ y.1.1, fun _ _ h ↦ Subtype.ext (Subtype.ext h)⟩ =
      (T.neighborFinset x.1.1).erase w := by
  ext v
  simp only [Finset.mem_map, mem_neighborFinset, Finset.mem_erase, ne_eq]
  constructor
  · rintro ⟨y, hadj, rfl⟩
    exact ⟨y.1.2, (deleteVertex_adj T w x.1 y.1).mp hadj⟩
  · rintro ⟨hvw, hadj⟩
    have hadj' : (deleteVertex T w).Adj x.1 ⟨v, hvw⟩ :=
      (deleteVertex_adj T w x.1 ⟨v, hvw⟩).mpr hadj
    exact ⟨⟨⟨v, hvw⟩, C.mem_supp_of_adj_mem_supp x.2 hadj'⟩, hadj', rfl⟩

private lemma degree_eq_degree_toSimpleGraph_of_not_adj {T : SimpleGraph V} [DecidableRel T.Adj]
    (w : V) (C : (deleteVertex T w).ConnectedComponent) (x : C) (hnot : ¬ T.Adj w x.1.1) :
    T.degree x.1.1 = C.toSimpleGraph.degree x := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← Finset.card_map ⟨fun y : C ↦ y.1.1, fun _ _ h ↦ Subtype.ext (Subtype.ext h)⟩,
    map_neighborFinset_toSimpleGraph_eq_erase]
  have hnotMem : w ∉ T.neighborFinset x.1.1 := by
    rw [mem_neighborFinset, T.adj_comm]
    exact hnot
  rw [Finset.erase_eq_of_notMem hnotMem]

private lemma degree_eq_degree_toSimpleGraph_add_one_of_adj {T : SimpleGraph V}
    [DecidableRel T.Adj] (w : V) (C : (deleteVertex T w).ConnectedComponent) (x : C)
    (hadj : T.Adj w x.1.1) :
    T.degree x.1.1 = C.toSimpleGraph.degree x + 1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← Finset.card_map ⟨fun y : C ↦ y.1.1, fun _ _ h ↦ Subtype.ext (Subtype.ext h)⟩,
    map_neighborFinset_toSimpleGraph_eq_erase]
  have hMem : w ∈ T.neighborFinset x.1.1 := by
    rw [mem_neighborFinset, T.adj_comm]
    exact hadj
  exact (Finset.card_erase_add_one hMem).symm

private lemma three_le_degree_iff_of_attachesAtPendant {T : SimpleGraph V} [DecidableRel T.Adj]
    (w : V) (C : (deleteVertex T w).ConnectedComponent) (hpend : AttachesAtPendant T w C)
    (x : C) :
    3 ≤ T.degree x.1.1 ↔ 3 ≤ C.toSimpleGraph.degree x := by
  by_cases hadj : T.Adj w x.1.1
  · have hx_pend : IsPendantVertex C.toSimpleGraph x :=
      (attachesAtPendant_def T w C).mp hpend x hadj
    rw [isPendantVertex_iff_degree] at hx_pend
    have hC_deg_le : C.toSimpleGraph.degree x ≤ 1 := by
      rcases hx_pend with hdeg1 | hcard1
      · omega
      · have hlt := C.toSimpleGraph.degree_lt_card_verts x
        omega
    have hT_deg := degree_eq_degree_toSimpleGraph_add_one_of_adj w C x hadj
    omega
  · rw [degree_eq_degree_toSimpleGraph_of_not_adj w C x hadj]

private def majorVertexEquivUnitSumSigmaComponent {T : SimpleGraph V} [DecidableRel T.Adj]
    {w : V} (hw : IsMajorVertex T w) :
    {v : V // 3 ≤ T.degree v} ≃
      Unit ⊕ Σ C : (deleteVertex T w).ConnectedComponent, {x : C // 3 ≤ T.degree x.1.1} where
  toFun v :=
    if hvw : v.1 = w then Sum.inl ()
    else
      let u : {z : V // z ≠ w} := ⟨v.1, hvw⟩
      Sum.inr ⟨(deleteVertex T w).connectedComponentMk u,
        ⟨⟨u, ConnectedComponent.connectedComponentMk_mem⟩, v.2⟩⟩
  invFun
    | Sum.inl () => ⟨w, (isMajorVertex_iff T w).mp hw⟩
    | Sum.inr p => ⟨p.2.1.1.1, p.2.2⟩
  left_inv v := by
    by_cases hvw : v.1 = w
    · simp only [hvw, ↓reduceDIte]
      exact Subtype.ext hvw.symm
    · simp only [hvw, ↓reduceDIte]
  right_inv s := by
    rcases s with ⟨⟩ | ⟨C, ⟨⟨u, huC⟩, hx⟩⟩
    · simp
    · have hC : (deleteVertex T w).connectedComponentMk u = C := (C.mem_supp_iff u).mp huC
      have hne : u.1 ≠ w := u.2
      simp only [hne, ↓reduceDIte]
      subst hC
      rfl

omit [Fintype V] [DecidableEq V] in
private lemma majorCount_eq_one_add_majorCount [Finite V] {T : SimpleGraph V}
    {w : V} (hw : IsMajorVertex T w)
    (C₁ : (deleteVertex T w).ConnectedComponent)
    (hpend₁ : AttachesAtPendant T w C₁)
    (hno : ∀ C : (deleteVertex T w).ConnectedComponent,
      C ≠ C₁ → ∀ x : C, ¬ IsMajorVertex T x.1.1) :
    majorCount T = 1 + majorCount C₁.toSimpleGraph := by
  classical
  cases nonempty_fintype V
  rw [majorCount_eq_card_filter, ← Fintype.card_subtype,
    Fintype.card_congr (majorVertexEquivUnitSumSigmaComponent hw),
    Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma]
  have hsum :
      (∑ C : (deleteVertex T w).ConnectedComponent,
          Fintype.card {x : C // 3 ≤ T.degree x.1.1}) =
        majorCount C₁.toSimpleGraph := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ C₁)]
    have hrest_zero :
        ∑ C ∈ Finset.univ.erase C₁, Fintype.card {x : C // 3 ≤ T.degree x.1.1} = 0 := by
      refine Finset.sum_eq_zero fun C hC ↦ ?_
      have hC_ne : C ≠ C₁ := (Finset.mem_erase.mp hC).1
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨x, hx⟩ ↦ (hno C hC_ne x) ((isMajorVertex_iff T x.1.1).mpr hx)⟩
    rw [hrest_zero, add_zero, majorCount_eq_card_filter, ← Fintype.card_subtype]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
    exact three_le_degree_iff_of_attachesAtPendant w C₁ hpend₁ x
  rw [hsum]

private lemma pendantCount_add_one_le_sum_component_pendantCount_sub_one
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {w : V} (hw : 3 ≤ T.degree w)
    (C₁ : (deleteVertex T w).ConnectedComponent) :
    pendantCount C₁.toSimpleGraph + 1 ≤
      ∑ C : (deleteVertex T w).ConnectedComponent, (pendantCount C.toSimpleGraph - 1) := by
  classical
  have hcard : 3 ≤ Fintype.card (deleteVertex T w).ConnectedComponent := by
    rw [card_connectedComponent_deleteVertex_eq_degree hT w]
    exact hw
  have hcard_erase : 2 ≤ (Finset.univ.erase C₁).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ C₁), Finset.card_univ]
    omega
  have hsum_erase :
      2 ≤ ∑ C ∈ Finset.univ.erase C₁, (pendantCount C.toSimpleGraph - 1) := by
    calc
      2 ≤ (Finset.univ.erase C₁).card := hcard_erase
      _ = ∑ _C ∈ Finset.univ.erase C₁, 1 := by simp
      _ ≤ ∑ C ∈ Finset.univ.erase C₁, (pendantCount C.toSimpleGraph - 1) := by
        refine Finset.sum_le_sum fun C _ ↦ ?_
        have hpC := two_le_pendantCount_of_isTree (isTree_connectedComponent_deleteVertex hT w C)
        omega
  have hpC₁ := two_le_pendantCount_of_isTree (isTree_connectedComponent_deleteVertex hT w C₁)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ C₁)]
  omega

private lemma deleteVertex_eigenvalueMultiplicity_eq_component_of_forall_ne_not_isEigenvalue
    {T : SimpleGraph V} [DecidableRel T.Adj] (w : V) (lam : ℝ)
    (C₁ : (deleteVertex T w).ConnectedComponent)
    (hnone : ∀ C : (deleteVertex T w).ConnectedComponent,
      C ≠ C₁ → ¬ IsEigenvalue C.toSimpleGraph lam) :
    (deleteVertex T w).eigenvalueMultiplicity lam =
      C₁.toSimpleGraph.eigenvalueMultiplicity lam := by
  classical
  rw [eigenvalueMultiplicity_eq_sum_connectedComponent (deleteVertex T w) lam,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ C₁)]
  have hzero :
      ∑ C ∈ Finset.univ.erase C₁, C.toSimpleGraph.eigenvalueMultiplicity lam = 0 := by
    refine Finset.sum_eq_zero fun C hC ↦ ?_
    have hnot := hnone C (Finset.mem_erase.mp hC).1
    rw [isEigenvalue_iff_pos_eigenvalueMultiplicity] at hnot
    omega
  rw [hzero, add_zero]

private lemma eigenvalueMultiplicity_eq_sum_sub_one_of_isPathGraph_component
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {w : V} {lam : ℝ}
    (C₂ : (deleteVertex T w).ConnectedComponent)
    (hC₂_path : IsPathGraph C₂.toSimpleGraph)
    (hC₂_pend : AttachesAtPendant T w C₂)
    (hC₂_eig : IsEigenvalue C₂.toSimpleGraph lam) :
    T.eigenvalueMultiplicity lam =
      (∑ C : (deleteVertex T w).ConnectedComponent,
        C.toSimpleGraph.eigenvalueMultiplicity lam) - 1 := by
  have hΓ0 : InGammaZero lam C₂.toSimpleGraph :=
    (inGammaZero_iff_isPathGraph_and_isEigenvalue C₂.toSimpleGraph lam).mpr ⟨hC₂_path, hC₂_eig⟩
  have hm_C₂ : C₂.toSimpleGraph.eigenvalueMultiplicity lam = pendantCount C₂.toSimpleGraph - 1 :=
    eigenvalueMultiplicity_eq_pendantCount_sub_one_of_inGammaZero hΓ0
  obtain ⟨u₂, hu₂_adj, _⟩ := existsUnique_neighbor_in_component_of_isTree hT w C₂
  have hu₂_pend : IsPendantVertex C₂.toSimpleGraph u₂ :=
    (attachesAtPendant_def T w C₂).mp hC₂_pend u₂ hu₂_adj
  have hbranch :
      (deleteVertex C₂.toSimpleGraph u₂).eigenvalueMultiplicity lam + 1 =
        C₂.toSimpleGraph.eigenvalueMultiplicity lam :=
    eigenvalueMultiplicity_deleteVertex_pendant_of_eq_pendantCount_sub_one
      (isTree_connectedComponent_deleteVertex hT w C₂) hm_C₂ hu₂_pend
  exact (eigenvalueMultiplicity_eq_sum_connectedComponent_sub_one_of_branch
    hT w lam C₂ u₂ hu₂_adj hbranch).2

private lemma sum_component_le_eq_imp_forall_eq
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (w : V) (lam : ℝ)
    (hsum :
      (∑ C : (deleteVertex T w).ConnectedComponent,
        C.toSimpleGraph.eigenvalueMultiplicity lam) =
      ∑ C : (deleteVertex T w).ConnectedComponent, (pendantCount C.toSimpleGraph - 1)) :
    ∀ C : (deleteVertex T w).ConnectedComponent,
      C.toSimpleGraph.eigenvalueMultiplicity lam = pendantCount C.toSimpleGraph - 1 := by
  classical
  intro C
  have hC_le : C.toSimpleGraph.eigenvalueMultiplicity lam ≤ pendantCount C.toSimpleGraph - 1 :=
    tree_eigenvalueMultiplicity_le_pendantCount_sub_one
      (isTree_connectedComponent_deleteVertex hT w C) lam
  have herase_le :
      (∑ D ∈ Finset.univ.erase C, D.toSimpleGraph.eigenvalueMultiplicity lam) ≤
        ∑ D ∈ Finset.univ.erase C, (pendantCount D.toSimpleGraph - 1) :=
    Finset.sum_le_sum fun D _ ↦
      tree_eigenvalueMultiplicity_le_pendantCount_sub_one
        (isTree_connectedComponent_deleteVertex hT w D) lam
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ C),
    ← Finset.add_sum_erase Finset.univ (fun D : (deleteVertex T w).ConnectedComponent ↦
      pendantCount D.toSimpleGraph - 1) (Finset.mem_univ C)] at hsum
  omega

end Helpers

section Theorem1_3_OnlyIf

private lemma inGamma_of_eigenvalueMultiplicity_eq_pendantCount_sub_one :
    ∀ (k : ℕ) {V : Type u} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj],
      T.IsTree → majorCount T = k → ∀ {lam : ℝ}, IsEigenvalue T lam →
        T.eigenvalueMultiplicity lam = pendantCount T - 1 → InGamma k lam T
  | 0, _, _, _, T, _, hT, hmaj, lam, heig, _ => by
      have hpath : IsPathGraph T := isPathGraph_of_isTree_of_majorCount_eq_zero hT hmaj
      exact (inGamma_zero_iff lam T).mpr
        ((inGammaZero_iff_isPathGraph_and_isEigenvalue T lam).mpr ⟨hpath, heig⟩)
  | j + 1, _, _, _, T, _, hT, hmaj, lam, _, hm => by
      obtain ⟨w, C₁, hw, hrest⟩ := exists_peripheral_isMajorVertex hT (by omega : 1 ≤ majorCount T)
      have hw_deg : 3 ≤ T.degree w := (isMajorVertex_iff T w).mp hw
      have hp_lower := pendantCount_add_one_le_sum_component_pendantCount_sub_one hT hw_deg C₁
      have hpT_ge : 2 ≤ pendantCount T := two_le_pendantCount_of_isTree hT
      have hC₁_tree := isTree_connectedComponent_deleteVertex hT w C₁
      have hpC₁_ge : 2 ≤ pendantCount C₁.toSimpleGraph := two_le_pendantCount_of_isTree hC₁_tree
      have hpend₁ : AttachesAtPendant T w C₁ := by
        by_contra hnot_pend
        have hnon : AttachesAtNonPendant T w C₁ := by
          simpa [attachesAtPendant_def, attachesAtNonPendant_def] using hnot_pend
        have hp_sum := pendantCount_eq_sum_add_one_of_attachesAtNonPendant hT (by omega) hnon
          fun C hC ↦ (hrest C hC).2.2
        by_cases hex : ∃ C₂ : (deleteVertex T w).ConnectedComponent,
            C₂ ≠ C₁ ∧ IsEigenvalue C₂.toSimpleGraph lam
        · obtain ⟨C₂, hC₂_ne, hC₂_eig⟩ := hex
          have hmult := eigenvalueMultiplicity_eq_sum_sub_one_of_isPathGraph_component hT C₂
            (hrest C₂ hC₂_ne).2.1 (hrest C₂ hC₂_ne).2.2 hC₂_eig
          have hsum_le :
              (∑ C : (deleteVertex T w).ConnectedComponent,
                C.toSimpleGraph.eigenvalueMultiplicity lam) ≤
              ∑ C : (deleteVertex T w).ConnectedComponent, (pendantCount C.toSimpleGraph - 1) :=
            Finset.sum_le_sum fun C _ ↦
              tree_eigenvalueMultiplicity_le_pendantCount_sub_one
                (isTree_connectedComponent_deleteVertex hT w C) lam
          omega
        · push Not at hex
          have hm_del :=
            deleteVertex_eigenvalueMultiplicity_eq_component_of_forall_ne_not_isEigenvalue
              w lam C₁ hex
          have hinter := eigenvalueMultiplicity_le_deleteVertex_add_one T lam w
          have hm_C₁_le :
              C₁.toSimpleGraph.eigenvalueMultiplicity lam ≤ pendantCount C₁.toSimpleGraph - 1 :=
            tree_eigenvalueMultiplicity_le_pendantCount_sub_one hC₁_tree lam
          omega
      have hpend : ∀ C : (deleteVertex T w).ConnectedComponent, AttachesAtPendant T w C := by
        intro C
        by_cases hC : C = C₁
        · subst hC
          exact hpend₁
        · exact (hrest C hC).2.2
      have hp_sum := pendantCount_eq_sum_of_forall_attachesAtPendant hT (by omega) hpend
      have hex_eig : ∃ C₂ : (deleteVertex T w).ConnectedComponent,
          C₂ ≠ C₁ ∧ IsEigenvalue C₂.toSimpleGraph lam := by
        by_contra hnone
        push Not at hnone
        have hm_del :=
          deleteVertex_eigenvalueMultiplicity_eq_component_of_forall_ne_not_isEigenvalue
            w lam C₁ hnone
        have hm_C₁_le :
            C₁.toSimpleGraph.eigenvalueMultiplicity lam ≤ pendantCount C₁.toSimpleGraph - 1 :=
          tree_eigenvalueMultiplicity_le_pendantCount_sub_one hC₁_tree lam
        rcases eq_or_lt_of_le hm_C₁_le with hm_eq | hm_lt
        · obtain ⟨u₁, hu₁_adj, _⟩ := existsUnique_neighbor_in_component_of_isTree hT w C₁
          have hu₁_pend : IsPendantVertex C₁.toSimpleGraph u₁ :=
            (attachesAtPendant_def T w C₁).mp hpend₁ u₁ hu₁_adj
          have hbranch :
              (deleteVertex C₁.toSimpleGraph u₁).eigenvalueMultiplicity lam + 1 =
                C₁.toSimpleGraph.eigenvalueMultiplicity lam :=
            eigenvalueMultiplicity_deleteVertex_pendant_of_eq_pendantCount_sub_one
              hC₁_tree hm_eq hu₁_pend
          have hmult := (eigenvalueMultiplicity_eq_sum_connectedComponent_sub_one_of_branch
            hT w lam C₁ u₁ hu₁_adj hbranch).2
          have hsum_comp := eigenvalueMultiplicity_eq_sum_connectedComponent (deleteVertex T w) lam
          omega
        · have hinter := eigenvalueMultiplicity_le_deleteVertex_add_one T lam w
          omega
      obtain ⟨C₂, hC₂_ne, hC₂_eig⟩ := hex_eig
      have hmult := eigenvalueMultiplicity_eq_sum_sub_one_of_isPathGraph_component hT C₂
        (hrest C₂ hC₂_ne).2.1 (hrest C₂ hC₂_ne).2.2 hC₂_eig
      have hsum_eq :
          (∑ C : (deleteVertex T w).ConnectedComponent,
            C.toSimpleGraph.eigenvalueMultiplicity lam) =
          ∑ C : (deleteVertex T w).ConnectedComponent, (pendantCount C.toSimpleGraph - 1) := by
        omega
      have hm_all := sum_component_le_eq_imp_forall_eq hT w lam hsum_eq
      have hrest_Gamma0 :
          ∀ C : (deleteVertex T w).ConnectedComponent,
            C ≠ C₁ → InGammaZero lam C.toSimpleGraph := by
        intro C hC
        have hpath := (hrest C hC).2.1
        have hm_C := hm_all C
        have hp_C := hpath.pendantCount_eq_two
        have heig_C : IsEigenvalue C.toSimpleGraph lam :=
          (isEigenvalue_iff_pos_eigenvalueMultiplicity C.toSimpleGraph lam).mpr (by omega)
        exact (inGammaZero_iff_isPathGraph_and_isEigenvalue C.toSimpleGraph lam).mpr
          ⟨hpath, heig_C⟩
      have hm_C₁ := hm_all C₁
      have heig_C₁ : IsEigenvalue C₁.toSimpleGraph lam :=
        (isEigenvalue_iff_pos_eigenvalueMultiplicity C₁.toSimpleGraph lam).mpr (by omega)
      have hmaj_eq := majorCount_eq_one_add_majorCount hw C₁ hpend₁ fun C hC ↦ (hrest C hC).1
      have hmaj_C₁ : majorCount C₁.toSimpleGraph = j := by omega
      have hC₁_Gamma : InGamma j lam C₁.toSimpleGraph :=
        inGamma_of_eigenvalueMultiplicity_eq_pendantCount_sub_one
          j hC₁_tree hmaj_C₁ heig_C₁ hm_C₁
      exact (inGamma_succ_iff j lam T).mpr
        ⟨hT, hmaj, w, hw, hpend, C₁, hC₁_Gamma, hrest_Gamma0⟩

/-- **Theorem 1.3 ("Only if" direction)** (`\label{1.3}`, `p-2-0325.tex:161-167`):
if a finite tree `T` with eigenvalue `lam` satisfies
`T.eigenvalueMultiplicity lam = pendantCount T - 1`, then `lam` admits a coprime cosine
parameterization `IsCosineParam i m lam` and `T ∈ \Gamma_{\gamma(T)}(\lambda)`. -/
theorem theorem1_3_only_if {V : Type u} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {lam : ℝ}
    (heig : IsEigenvalue T lam) (hm : T.eigenvalueMultiplicity lam = pendantCount T - 1) :
    (∃ i m : ℕ, IsCosineParam i m lam) ∧ InGamma (majorCount T) lam T := by
  have hΓ := inGamma_of_eigenvalueMultiplicity_eq_pendantCount_sub_one
    (majorCount T) hT rfl heig hm
  exact ⟨hΓ.exists_isCosineParam, hΓ⟩

/-- **Theorem 1.3** (`\label{1.3}`, `p-2-0325.tex:161-167`):
for any finite tree `T` and any eigenvalue `lam` of `T`,
`T.eigenvalueMultiplicity lam = pendantCount T - 1` if and only if
`lam = 2 * cos (i * pi / (m + 1))` for coprime `1 ≤ i ≤ m` and `T ∈ \Gamma_{\gamma(T)}(\lambda)`.
-/
theorem theorem1_3 {V : Type u} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {lam : ℝ}
    (heig : IsEigenvalue T lam) :
    T.eigenvalueMultiplicity lam = pendantCount T - 1 ↔
      (∃ i m : ℕ, IsCosineParam i m lam) ∧ InGamma (majorCount T) lam T :=
  ⟨theorem1_3_only_if hT heig, fun ⟨_, hΓ⟩ ↦ theorem1_3_if_inGamma hΓ⟩

end Theorem1_3_OnlyIf

end Papers.arxiv_2403_17715
