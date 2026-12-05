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
public import Papers.arxiv_2403_17715.GammaTrees

/-!
# Sufficiency ("If") Proofs of Theorems 1.4 and 1.5 for $\Gamma^2_k(\lambda)$ (`arXiv:2403.17715v1`)

This module formalizes the structural invariants of $\Gamma^2_k(\lambda)$ and `InGammaTwoRepaired`
(`InGammaTwo.isTree`, `InGammaTwo.majorCount_eq`, `InGammaTwoRepaired.isTree`,
`InGammaTwoRepaired.majorCount_eq`), the sufficiency ("If") directions of Theorem 1.4
(`\label{1.40}`, `p-2-0325.tex:202-207, 403-425`) and Theorem 1.5
(`\label{1.4}`, `p-2-0325.tex:209-215, 456-539`) via `InGammaTwoRepaired` (`theorem1_5_if`), the
unconditional validity of the literal Theorem 1.5 "If" direction at $\lambda = 0$
(`InGammaTwo.isEigenvalue_zero`, `InGammaTwo.inGammaTwoRepaired_of_zero`, `theorem1_5_if_at_zero`),
and concrete non-degenerate intended-domain witnesses (`inGamma_one_zero_k13`, `gammaTwoOneWitness`,
`inGammaTwoRepaired_one_zero_witness`, `gammaTwoTwoWitness`,
`inGammaTwoRepaired_two_zero_witness`) from Sarula Chang, Jianxi Li, and Yirong Zheng,
*"A characterization on trees $T$ with $m(T, \lambda)=p(T)-2$"* (`arXiv:2403.17715v1`).
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2403_17715

open SimpleGraph
open scoped Matrix Papers.arxiv_2403_17715

universe u

/-! ### 1. "If" Directions of Theorem 1.4 (`\label{1.40}`) and Theorem 1.5 (`\label{1.4}`) -/

section Theorem1_4_and_1_5_If

variable {V : Type u}

/-- Every graph in $\Gamma^2_k(\lambda)$ is a tree. -/
theorem InGammaTwo.isTree {k : ℕ} {lam : ℝ} {T : SimpleGraph V} (h : InGammaTwo k lam T) :
    T.IsTree := by
  match k with
  | 0 => exact InGammaTwoZero.isTree ((inGammaTwo_zero_iff lam T).mp h)
  | 1 => exact ((inGammaTwo_one_iff lam T).mp h).1
  | 2 => exact ((inGammaTwo_two_iff lam T).mp h).1
  | j + 3 => exact ((inGammaTwo_add_three_iff j lam T).mp h).1

/-- Every graph `T` in $\Gamma^2_k(\lambda)$ has `majorCount T = k`. -/
theorem InGammaTwo.majorCount_eq {k : ℕ} {lam : ℝ} {T : SimpleGraph V}
    (h : InGammaTwo k lam T) :
    majorCount T = k := by
  match k with
  | 0 => exact InGammaTwoZero.majorCount_eq_zero ((inGammaTwo_zero_iff lam T).mp h)
  | 1 => exact ((inGammaTwo_one_iff lam T).mp h).2.1
  | 2 => exact ((inGammaTwo_two_iff lam T).mp h).2.1
  | j + 3 => exact ((inGammaTwo_add_three_iff j lam T).mp h).2.1

/-- Every graph in `InGammaTwoRepaired k lam` is a tree. -/
theorem InGammaTwoRepaired.isTree {k : ℕ} {lam : ℝ} {T : SimpleGraph V}
    (h : InGammaTwoRepaired k lam T) :
    T.IsTree := by
  match k with
  | 0 => exact InGammaTwoZero.isTree ((inGammaTwoRepaired_zero_iff lam T).mp h)
  | 1 => exact ((inGammaTwoRepaired_one_iff lam T).mp h).1.isTree
  | j + 2 => exact ((inGammaTwoRepaired_add_two_iff j lam T).mp h).1

/-- Every graph `T` in `InGammaTwoRepaired k lam` has `majorCount T = k`. -/
theorem InGammaTwoRepaired.majorCount_eq {k : ℕ} {lam : ℝ} {T : SimpleGraph V}
    (h : InGammaTwoRepaired k lam T) :
    majorCount T = k := by
  match k with
  | 0 => exact InGammaTwoZero.majorCount_eq_zero ((inGammaTwoRepaired_zero_iff lam T).mp h)
  | 1 => exact ((inGammaTwoRepaired_one_iff lam T).mp h).1.majorCount_eq
  | j + 2 => exact ((inGammaTwoRepaired_add_two_iff j lam T).mp h).2.1

variable [Fintype V] [DecidableEq V]

/-- **Theorem 1.5 ("If" direction, Case (i) branch decomposition)**
(`\label{1.4}`, `p-2-0325.tex:415-423, 465-475, 487-501`): if one component `C₁` of
`deleteVertex T w` satisfies
`C₁.toSimpleGraph.eigenvalueMultiplicity lam = pendantCount C₁.toSimpleGraph - 2`,
all other components `C ≠ C₁` belong to $\Gamma_0(\lambda)$, and every component attaches to `w`
at a pendant vertex, then `T.eigenvalueMultiplicity lam = pendantCount T - 2`. -/
theorem theorem1_5_if_case1 {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {w : V} (hw : IsMajorVertex T w) {lam : ℝ}
    (hpend : ∀ C : (deleteVertex T w).ConnectedComponent, AttachesAtPendant T w C)
    (C₁ : (deleteVertex T w).ConnectedComponent)
    (hm₁ : C₁.toSimpleGraph.eigenvalueMultiplicity lam = pendantCount C₁.toSimpleGraph - 2)
    (hrest : ∀ C : (deleteVertex T w).ConnectedComponent,
      C ≠ C₁ → InGammaZero lam C.toSimpleGraph) :
    T.eigenvalueMultiplicity lam = pendantCount T - 2 := by
  classical
  have hw_deg : 2 ≤ T.degree w := by
    rw [isMajorVertex_iff] at hw
    omega
  obtain ⟨C₂, hC₂_ne⟩ := exists_ne_connectedComponent_of_two_le_degree hT hw_deg C₁
  have hC₂_Γ0 : InGammaZero lam C₂.toSimpleGraph := hrest C₂ hC₂_ne
  obtain ⟨u₂, hu₂_adj, _⟩ := existsUnique_neighbor_in_component_of_isTree hT w C₂
  have hu₂_pend : IsPendantVertex C₂.toSimpleGraph u₂ :=
    (attachesAtPendant_def T w C₂).mp (hpend C₂) u₂ hu₂_adj
  have hbranch₂ :
      (deleteVertex C₂.toSimpleGraph u₂).eigenvalueMultiplicity lam + 1 =
        C₂.toSimpleGraph.eigenvalueMultiplicity lam :=
    eigenvalueMultiplicity_deleteVertex_pendant_of_eq_pendantCount_sub_one
      hC₂_Γ0.isTree (eigenvalueMultiplicity_eq_pendantCount_sub_one_of_inGammaZero hC₂_Γ0) hu₂_pend
  have hmult :=
    (eigenvalueMultiplicity_eq_sum_connectedComponent_sub_one_of_branch
      hT w lam C₂ u₂ hu₂_adj hbranch₂).2
  have hsum_mult :
      ∑ C : (deleteVertex T w).ConnectedComponent,
          C.toSimpleGraph.eigenvalueMultiplicity lam =
        (pendantCount C₁.toSimpleGraph - 2) +
          ∑ C ∈ Finset.univ.erase C₁, (pendantCount C.toSimpleGraph - 1) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ C₁), hm₁]
    congr 1
    refine Finset.sum_congr rfl fun C hC ↦ ?_
    exact eigenvalueMultiplicity_eq_pendantCount_sub_one_of_inGammaZero
      (hrest C (Finset.mem_erase.mp hC).1)
  have hpend_T := pendantCount_eq_sum_of_forall_attachesAtPendant hT hw_deg hpend
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ C₁)] at hpend_T
  have hpC₁ : 2 ≤ pendantCount C₁.toSimpleGraph :=
    two_le_pendantCount_of_isTree (isTree_connectedComponent_deleteVertex hT w C₁)
  omega

/-- **Theorem 1.4 ("If" direction)** (`\label{1.40}`, `p-2-0325.tex:202-207, 403-425`):
if $T \in \Gamma^2_1(\lambda)$ and $\lambda$ is an eigenvalue of $T$, then
$m(T, \lambda) = p(T) - 2$. -/
theorem theorem1_4_if {T : SimpleGraph V} [DecidableRel T.Adj] {lam : ℝ}
    (h : InGammaTwo 1 lam T) (heig : IsEigenvalue T lam) :
    T.eigenvalueMultiplicity lam = pendantCount T - 2 := by
  rw [inGammaTwo_one_iff] at h
  rcases h with ⟨hT, _, w, hw, hpend, hcases⟩
  have hw_deg : 2 ≤ T.degree w := by
    rw [isMajorVertex_iff] at hw
    omega
  rcases hcases with ⟨hnum, hall⟩ | ⟨C₁, hC₁, hrest⟩
  · have hcard_comp : Fintype.card (deleteVertex T w).ConnectedComponent = 3 := by
      rwa [← numComponents_eq_card]
    have hpT : pendantCount T = 3 := by
      rw [pendantCount_eq_sum_of_forall_attachesAtPendant hT hw_deg hpend]
      have hsum :
          (∑ C : (deleteVertex T w).ConnectedComponent,
            (pendantCount C.toSimpleGraph - 1)) =
          ∑ _ : (deleteVertex T w).ConnectedComponent, 1 := by
        refine Finset.sum_congr rfl fun C _ ↦ ?_
        rw [(hall C).pendantCount_eq_two]
      rw [hsum, Finset.sum_const, Finset.card_univ, hcard_comp, smul_eq_mul, mul_one]
    have hm_del : (deleteVertex T w).eigenvalueMultiplicity lam = 0 := by
      rw [eigenvalueMultiplicity_eq_sum_connectedComponent]
      exact Finset.sum_eq_zero fun C _ ↦ eigenvalueMultiplicity_eq_zero_of_inGammaTwoZero (hall C)
    have hle := eigenvalueMultiplicity_le_deleteVertex_add_one T lam w
    have hpos := (isEigenvalue_iff_pos_eigenvalueMultiplicity T lam).mp heig
    omega
  · exact theorem1_5_if_case1 hT hw hpend C₁
      (eigenvalueMultiplicity_eq_pendantCount_sub_two_of_inGammaTwoZero hC₁) hrest

/-- **Theorem 1.5 ("If" direction, base case $k = 1$ with $p(T) \ge 4$)**
(`\label{1.4}`, `p-2-0325.tex:458-475`): if $T \in \Gamma^2_1(\lambda)$ and $p(T) \ge 4$, then
$m(T, \lambda) = p(T) - 2$ unconditionally. -/
theorem theorem1_4_if_of_four_le_pendantCount {T : SimpleGraph V} [DecidableRel T.Adj] {lam : ℝ}
    (h : InGammaTwo 1 lam T) (hp : 4 ≤ pendantCount T) :
    T.eigenvalueMultiplicity lam = pendantCount T - 2 := by
  rw [inGammaTwo_one_iff] at h
  rcases h with ⟨hT, _, w, hw, hpend, hcases⟩
  have hw_deg : 2 ≤ T.degree w := by
    rw [isMajorVertex_iff] at hw
    omega
  rcases hcases with ⟨hnum, hall⟩ | ⟨C₁, hC₁, hrest⟩
  · have hcard_comp : Fintype.card (deleteVertex T w).ConnectedComponent = 3 := by
      rwa [← numComponents_eq_card]
    have hpT : pendantCount T = 3 := by
      rw [pendantCount_eq_sum_of_forall_attachesAtPendant hT hw_deg hpend]
      have hsum :
          (∑ C : (deleteVertex T w).ConnectedComponent,
            (pendantCount C.toSimpleGraph - 1)) =
          ∑ _ : (deleteVertex T w).ConnectedComponent, 1 := by
        refine Finset.sum_congr rfl fun C _ ↦ ?_
        rw [(hall C).pendantCount_eq_two]
      rw [hsum, Finset.sum_const, Finset.card_univ, hcard_comp, smul_eq_mul, mul_one]
    omega
  · exact theorem1_5_if_case1 hT hw hpend C₁
      (eigenvalueMultiplicity_eq_pendantCount_sub_two_of_inGammaTwoZero hC₁) hrest

omit [Fintype V] [DecidableEq V] in
/-- Any tree `T` in $\Gamma^2_1(\lambda)$ with $p(T) \ge 4$ belongs to
`InGammaTwoRepaired 1 lam`. -/
theorem inGammaTwoRepaired_one_of_four_le_pendantCount
    {T : SimpleGraph V} {lam : ℝ} (h : InGammaTwo 1 lam T) (hp : 4 ≤ pendantCount T) :
    InGammaTwoRepaired 1 lam T := by
  rw [inGammaTwoRepaired_one_iff]
  refine ⟨h, fun [Fintype V] [DecidableEq V] [DecidableRel T.Adj] ↦ ?_⟩
  rw [isEigenvalue_iff_pos_eigenvalueMultiplicity, theorem1_4_if_of_four_le_pendantCount h hp]
  omega

/-- **Theorem 1.5 ("If" direction, Case (ii) of $\Gamma^2_{j+2}(\lambda)$)**
(`\label{1.4}`, `p-2-0325.tex:503-518`): if `T` is a tree with major vertex `w` such that one
component `C₁` of `T - w` belongs to $\Gamma_{j+1}(\lambda)$ and attaches to `w` at a non-pendant
vertex while all other components `C ≠ C₁` belong to $\Gamma_0(\lambda)$ and attach at pendant
vertices, then `T.eigenvalueMultiplicity lam = pendantCount T - 2`. -/
theorem theorem1_5_if_case2 {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {w : V} (hw : IsMajorVertex T w) {j : ℕ} {lam : ℝ}
    (C₁ : (deleteVertex T w).ConnectedComponent)
    (hC₁ : InGamma (j + 1) lam C₁.toSimpleGraph)
    (hnon : AttachesAtNonPendant T w C₁)
    (hrest : ∀ C : (deleteVertex T w).ConnectedComponent,
      C ≠ C₁ → InGammaZero lam C.toSimpleGraph ∧ AttachesAtPendant T w C) :
    T.eigenvalueMultiplicity lam = pendantCount T - 2 := by
  have hw_deg : 2 ≤ T.degree w := by
    rw [isMajorVertex_iff] at hw
    omega
  obtain ⟨C₂, hC₂_ne⟩ := exists_ne_connectedComponent_of_two_le_degree hT hw_deg C₁
  have hC₂_Γ0 : InGammaZero lam C₂.toSimpleGraph := (hrest C₂ hC₂_ne).1
  have hC₂_pend : AttachesAtPendant T w C₂ := (hrest C₂ hC₂_ne).2
  obtain ⟨u₂, hu₂_adj, _⟩ := existsUnique_neighbor_in_component_of_isTree hT w C₂
  have hu₂_pend : IsPendantVertex C₂.toSimpleGraph u₂ :=
    (attachesAtPendant_def T w C₂).mp hC₂_pend u₂ hu₂_adj
  have hbranch₂ :
      (deleteVertex C₂.toSimpleGraph u₂).eigenvalueMultiplicity lam + 1 =
        C₂.toSimpleGraph.eigenvalueMultiplicity lam :=
    eigenvalueMultiplicity_deleteVertex_pendant_of_eq_pendantCount_sub_one
      hC₂_Γ0.isTree (eigenvalueMultiplicity_eq_pendantCount_sub_one_of_inGammaZero hC₂_Γ0) hu₂_pend
  have hmult :=
    (eigenvalueMultiplicity_eq_sum_connectedComponent_sub_one_of_branch
      hT w lam C₂ u₂ hu₂_adj hbranch₂).2
  have hm_all :
      ∀ C : (deleteVertex T w).ConnectedComponent,
        C.toSimpleGraph.eigenvalueMultiplicity lam = pendantCount C.toSimpleGraph - 1 := by
    intro C
    by_cases hC : C = C₁
    · subst hC
      exact theorem1_3_if_inGamma hC₁
    · exact eigenvalueMultiplicity_eq_pendantCount_sub_one_of_inGammaZero (hrest C hC).1
  have hsum :
      (∑ C : (deleteVertex T w).ConnectedComponent,
        C.toSimpleGraph.eigenvalueMultiplicity lam) =
      ∑ C : (deleteVertex T w).ConnectedComponent,
        (pendantCount C.toSimpleGraph - 1) :=
    Finset.sum_congr rfl fun C _ ↦ hm_all C
  have hpend_T :=
    pendantCount_eq_sum_add_one_of_attachesAtNonPendant hT hw_deg hnon
      (fun C hC ↦ (hrest C hC).2)
  omega

/-- **Theorem 1.5 ("If" direction, Case (iii) of $\Gamma^2_{j+2}(\lambda)$)**
(`\label{1.4}`, `p-2-0325.tex:520-534`): if `T` is a tree with major vertex `w` such that every
component of `T - w` attaches at a pendant vertex, one component `C₁` belongs to
$\Gamma_{j+1}(\lambda)$, a distinct component `C₂` belongs to $\Gamma^2_0(\lambda)$, and all other
components belong to $\Gamma_0(\lambda)$, then
`T.eigenvalueMultiplicity lam = pendantCount T - 2`. -/
theorem theorem1_5_if_case3 {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {w : V} (hw : IsMajorVertex T w) {j : ℕ} {lam : ℝ}
    (hpend : ∀ C : (deleteVertex T w).ConnectedComponent, AttachesAtPendant T w C)
    (C₁ C₂ : (deleteVertex T w).ConnectedComponent) (hne : C₁ ≠ C₂)
    (hC₁ : InGamma (j + 1) lam C₁.toSimpleGraph)
    (hC₂ : InGammaTwoZero lam C₂.toSimpleGraph)
    (hrest : ∀ C : (deleteVertex T w).ConnectedComponent,
      C ≠ C₁ → C ≠ C₂ → InGammaZero lam C.toSimpleGraph) :
    T.eigenvalueMultiplicity lam = pendantCount T - 2 := by
  classical
  have hw_deg : 2 ≤ T.degree w := by
    rw [isMajorVertex_iff] at hw
    omega
  obtain ⟨u₁, hu₁_adj, _⟩ := existsUnique_neighbor_in_component_of_isTree hT w C₁
  have hu₁_pend : IsPendantVertex C₁.toSimpleGraph u₁ :=
    (attachesAtPendant_def T w C₁).mp (hpend C₁) u₁ hu₁_adj
  have hbranch₁ :
      (deleteVertex C₁.toSimpleGraph u₁).eigenvalueMultiplicity lam + 1 =
        C₁.toSimpleGraph.eigenvalueMultiplicity lam :=
    eigenvalueMultiplicity_deleteVertex_pendant_of_eq_pendantCount_sub_one
      hC₁.isTree (theorem1_3_if_inGamma hC₁) hu₁_pend
  have hmult :=
    (eigenvalueMultiplicity_eq_sum_connectedComponent_sub_one_of_branch
      hT w lam C₁ u₁ hu₁_adj hbranch₁).2
  have hsum_mult :
      ∑ C : (deleteVertex T w).ConnectedComponent,
          C.toSimpleGraph.eigenvalueMultiplicity lam =
        (pendantCount C₂.toSimpleGraph - 2) +
          ∑ C ∈ Finset.univ.erase C₂, (pendantCount C.toSimpleGraph - 1) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ C₂),
      eigenvalueMultiplicity_eq_pendantCount_sub_two_of_inGammaTwoZero hC₂]
    congr 1
    refine Finset.sum_congr rfl fun C hC ↦ ?_
    have hCC₂ : C ≠ C₂ := (Finset.mem_erase.mp hC).1
    by_cases hCC₁ : C = C₁
    · subst hCC₁
      exact theorem1_3_if_inGamma hC₁
    · exact eigenvalueMultiplicity_eq_pendantCount_sub_one_of_inGammaZero (hrest C hCC₁ hCC₂)
  have hpend_T := pendantCount_eq_sum_of_forall_attachesAtPendant hT hw_deg hpend
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ C₂)] at hpend_T
  have hpC₂ : 2 ≤ pendantCount C₂.toSimpleGraph :=
    two_le_pendantCount_of_isTree (isTree_connectedComponent_deleteVertex hT w C₂)
  omega

private lemma theorem1_5_if_add_two_aux {T : SimpleGraph V} [DecidableRel T.Adj] {j : ℕ} {lam : ℝ}
    (h : InGammaTwoRepaired (j + 2) lam T)
    (hIH : ∀ (w : V) (C₁ : (deleteVertex T w).ConnectedComponent),
      InGammaTwoRepaired (j + 1) lam C₁.toSimpleGraph →
        C₁.toSimpleGraph.eigenvalueMultiplicity lam = pendantCount C₁.toSimpleGraph - 2) :
    T.eigenvalueMultiplicity lam = pendantCount T - 2 := by
  rw [inGammaTwoRepaired_add_two_iff] at h
  rcases h with ⟨hT, _, w, hw, hcases⟩
  rcases hcases with ⟨hpend, C₁, hC₁, hrest⟩ | ⟨C₁, hC₁, hnon, hrest⟩ |
    ⟨hpend, C₁, C₂, hne, hC₁, hC₂, hrest⟩
  · exact theorem1_5_if_case1 hT hw hpend C₁ (hIH w C₁ hC₁) hrest
  · exact theorem1_5_if_case2 hT hw C₁ hC₁ hnon hrest
  · exact theorem1_5_if_case3 hT hw hpend C₁ C₂ hne hC₁ hC₂ hrest

/-- **Theorem 1.5 ("If" direction across all $k \ge 0$)**
(`\label{1.4}`, `p-2-0325.tex:209-215, 456-539`): by induction on $k$, any finite tree
$T$ in `InGammaTwoRepaired k lam` satisfies $m(T, \lambda) = p(T) - 2$. -/
theorem theorem1_5_if {k : ℕ} {lam : ℝ}
    {T : SimpleGraph V} [DecidableRel T.Adj] (h : InGammaTwoRepaired k lam T) :
    T.eigenvalueMultiplicity lam = pendantCount T - 2 := by
  induction k using Nat.strong_induction_on generalizing V with
  | ind k ih =>
    match k with
    | 0 =>
      exact eigenvalueMultiplicity_eq_pendantCount_sub_two_of_inGammaTwoZero
        ((inGammaTwoRepaired_zero_iff lam T).mp h)
    | 1 =>
      rcases (inGammaTwoRepaired_one_iff lam T).mp h with ⟨h₁, heig⟩
      exact theorem1_4_if h₁ heig
    | j + 2 =>
      exact theorem1_5_if_add_two_aux h (fun _ _ hC₁ ↦ ih (j + 1) (by omega) hC₁)

/-- **Theorem 1.5 ("If" direction for $k = j + 2 \ge 2$)**
(`\label{1.4}`, `p-2-0325.tex:476-539`): any finite tree $T$ in
`InGammaTwoRepaired (j + 2) lam` satisfies $m(T, \lambda) = p(T) - 2$. -/
theorem theorem1_5_if_add_two {T : SimpleGraph V} [DecidableRel T.Adj] {j : ℕ} {lam : ℝ}
    (h : InGammaTwoRepaired (j + 2) lam T) :
    T.eigenvalueMultiplicity lam = pendantCount T - 2 :=
  theorem1_5_if h

private lemma isCosineParam_one_one_zero_aux : IsCosineParam 1 1 0 := by
  rw [isCosineParam_def]
  refine ⟨le_rfl, le_rfl, by decide, ?_⟩
  norm_num [Real.cos_pi_div_two]

private lemma even_card_of_inGammaTwoZero_zero {W : Type u} [Fintype W]
    {G : SimpleGraph W} (h : InGammaTwoZero 0 G) :
    Even (Fintype.card W) := by
  rw [inGammaTwoZero_def] at h
  rcases h with ⟨hT, n, v, hΓ0, _, ⟨e⟩⟩
  rw [inGammaZero_def] at hΓ0
  rcases hΓ0 with ⟨i, m, n', hcos, _, hmod, ⟨e'⟩⟩
  have hn_eq : n = n' := by simpa using Fintype.card_congr e'.toEquiv
  subst hn_eq
  obtain ⟨_, rfl⟩ := isCosineParam_unique hcos isCosineParam_one_one_zero_aux
  have hcard : Fintype.card W = n - 1 := by
    have h1 := Fintype.card_congr e.toEquiv
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq] at h1
    exact h1
  obtain ⟨u₀⟩ := hT.connected.nonempty
  let w : {x : Fin n // x ≠ v} := e u₀
  have hne : w.1.val ≠ v.val := fun hval ↦ w.2 (Fin.ext hval)
  have hn2 : 2 ≤ n := by
    have := w.1.isLt
    have := v.isLt
    omega
  have hmod2 : n % 2 = 1 := by simpa using hmod
  rw [hcard]
  refine ⟨(n - 1) / 2, ?_⟩
  omega

omit [DecidableEq V] in
private lemma card_eq_one_add_sum_connectedComponent (G : SimpleGraph V) (w : V)
    [Fintype (deleteVertex G w).ConnectedComponent]
    [∀ C : (deleteVertex G w).ConnectedComponent, Fintype C] :
    Fintype.card V =
      1 + ∑ C : (deleteVertex G w).ConnectedComponent, Fintype.card C := by
  classical
  let e : {x : V // x ≠ w} ≃ Σ C : (deleteVertex G w).ConnectedComponent, C :=
    { toFun := fun x ↦
        ⟨(deleteVertex G w).connectedComponentMk x,
          ⟨x, ConnectedComponent.connectedComponentMk_mem⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨C, ⟨x, hx⟩⟩ ↦ by
        have hC : (deleteVertex G w).connectedComponentMk x = C := (C.mem_supp_iff x).mp hx
        subst hC
        rfl }
  have hsub : Fintype.card {x : V // x ≠ w} =
      ∑ C : (deleteVertex G w).ConnectedComponent, Fintype.card C := by
    rw [Fintype.card_congr e, Fintype.card_sigma]
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq] at hsub
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨w⟩
  omega

private lemma isEigenvalue_zero_of_colorable_two_of_odd_card
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcol : G.Colorable 2)
    (hodd : Fintype.card V % 2 = 1) :
    IsEigenvalue G 0 := by
  classical
  have hsplit : ∀ s : Multiset ℝ,
      s.card = Multiset.countP (fun x : ℝ ↦ x = 0) s +
        (Multiset.countP (fun x : ℝ ↦ 0 < x) s +
          Multiset.countP (fun x : ℝ ↦ x < 0) s) := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.card_cons, Multiset.countP_cons]
      rcases lt_trichotomy a 0 with hlt | heq | hgt
      · simp [hlt, hlt.ne, lt_asymm hlt]
        omega
      · simp [heq]
        omega
      · simp [hgt, hgt.ne', lt_asymm hgt]
        omega
  have hneg_eq_pos :
      Multiset.countP (fun x : ℝ ↦ x < 0) G.spectrumMultiset =
        Multiset.countP (fun x : ℝ ↦ 0 < x) G.spectrumMultiset := by
    conv_lhs => rw [← hcol.spectrumMultiset_map_neg]
    rw [Multiset.countP_map, Multiset.countP_eq_card_filter]
    congr 1
    ext x
    simp
  have hcount0 :
      Multiset.countP (fun x : ℝ ↦ x = 0) G.spectrumMultiset =
        G.spectrumMultiset.count 0 := by
    rw [Multiset.countP_eq_card_filter, Multiset.count_eq_card_filter_eq]
    have hfil :
        Multiset.filter (fun x : ℝ ↦ x = 0) G.spectrumMultiset =
          Multiset.filter (fun x : ℝ ↦ 0 = x) G.spectrumMultiset := by
      congr 1
      funext x
      exact propext eq_comm
    rw [hfil]
  have hcard := hsplit G.spectrumMultiset
  rw [hneg_eq_pos, hcount0, G.card_spectrumMultiset,
    G.count_spectrumMultiset_eq_eigenvalueMultiplicity] at hcard
  rw [isEigenvalue_iff_pos_eigenvalueMultiplicity]
  omega

/-- Every finite tree in $\Gamma^2_1(0)$ has `0` as an adjacency eigenvalue. -/
theorem InGammaTwo.isEigenvalue_zero {T : SimpleGraph V} [DecidableRel T.Adj]
    (h : InGammaTwo 1 0 T) :
    IsEigenvalue T 0 := by
  classical
  rcases (inGammaTwo_one_iff 0 T).mp h with ⟨hT, _, w, hw, hpend, hcases⟩
  rcases hcases with ⟨_, hall⟩ | ⟨C₁, hC₁, hrest⟩
  · have heven : ∀ C : (deleteVertex T w).ConnectedComponent, Even (Fintype.card C) :=
      fun C ↦ even_card_of_inGammaTwoZero_zero (hall C)
    have hsum_even : Even (∑ C : (deleteVertex T w).ConnectedComponent, Fintype.card C) :=
      Finset.even_sum _ fun C _ ↦ heven C
    have hodd : Fintype.card V % 2 = 1 := by
      rw [card_eq_one_add_sum_connectedComponent T w]
      rcases hsum_even with ⟨k, hk⟩
      omega
    exact isEigenvalue_zero_of_colorable_two_of_odd_card hT.isBipartite hodd
  · have hmult : T.eigenvalueMultiplicity 0 = pendantCount T - 2 :=
      theorem1_5_if_case1 hT hw hpend C₁
        (eigenvalueMultiplicity_eq_pendantCount_sub_two_of_inGammaTwoZero hC₁) hrest
    have hw_deg : 2 ≤ T.degree w := by
      rw [isMajorVertex_iff] at hw
      omega
    have hp_ge : 3 ≤ pendantCount T := by
      rw [pendantCount_eq_sum_of_forall_attachesAtPendant hT hw_deg hpend]
      have h1 : ∀ C : (deleteVertex T w).ConnectedComponent,
          1 ≤ pendantCount C.toSimpleGraph - 1 := fun C ↦ by
        have h2 := two_le_pendantCount_of_isTree (isTree_connectedComponent_deleteVertex hT w C)
        omega
      have hsum_ge :
          (∑ _ : (deleteVertex T w).ConnectedComponent, 1) ≤
            ∑ C : (deleteVertex T w).ConnectedComponent,
              (pendantCount C.toSimpleGraph - 1) :=
        Finset.sum_le_sum fun C _ ↦ h1 C
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
        card_connectedComponent_deleteVertex_eq_degree hT w] at hsum_ge
      rw [isMajorVertex_iff] at hw
      omega
    rw [isEigenvalue_iff_pos_eigenvalueMultiplicity, hmult]
    omega

omit [Fintype V] [DecidableEq V] in
/-- Every tree in $\Gamma^2_k(0)$ belongs to `InGammaTwoRepaired k 0`. -/
theorem InGammaTwo.inGammaTwoRepaired_of_zero {k : ℕ} {T : SimpleGraph V}
    (h : InGammaTwo k 0 T) :
    InGammaTwoRepaired k 0 T := by
  induction k using Nat.strong_induction_on generalizing V with
  | ind k ih =>
    match k with
    | 0 => exact (inGammaTwoRepaired_zero_iff 0 T).mpr ((inGammaTwo_zero_iff 0 T).mp h)
    | 1 =>
      exact (inGammaTwoRepaired_one_iff 0 T).mpr
        ⟨h, fun [Fintype V] [DecidableEq V] [DecidableRel T.Adj] ↦
          InGammaTwo.isEigenvalue_zero h⟩
    | 2 =>
      rw [inGammaTwo_two_iff] at h
      rw [inGammaTwoRepaired_add_two_iff]
      rcases h with ⟨hT, hmaj, w, hw, hcases⟩
      refine ⟨hT, hmaj, w, hw, ?_⟩
      rcases hcases with ⟨hpend, C₁, hC₁, hrest⟩ | hcase2
      · exact Or.inl ⟨hpend, C₁, ih 1 (by omega) hC₁, hrest⟩
      · exact Or.inr (Or.inl hcase2)
    | j + 3 =>
      rw [inGammaTwo_add_three_iff] at h
      rw [inGammaTwoRepaired_add_two_iff]
      rcases h with ⟨hT, hmaj, w, hw, hcases⟩
      refine ⟨hT, hmaj, w, hw, ?_⟩
      rcases hcases with ⟨hpend, C₁, hC₁, hrest⟩ | hcase2 | hcase3
      · exact Or.inl ⟨hpend, C₁, ih (j + 2) (by omega) hC₁, hrest⟩
      · exact Or.inr (Or.inl hcase2)
      · exact Or.inr (Or.inr hcase3)

/-- **Theorem 1.4 ("If" direction at $\lambda = 0$)** (`\label{1.40}`): every finite tree in
$\Gamma^2_1(0)$ automatically has `0` as an eigenvalue and satisfies $m(T, 0) = p(T) - 2$. -/
theorem theorem1_4_if_of_zero {T : SimpleGraph V} [DecidableRel T.Adj] (h : InGammaTwo 1 0 T) :
    T.eigenvalueMultiplicity 0 = pendantCount T - 2 :=
  theorem1_5_if h.inGammaTwoRepaired_of_zero

/-- **Theorem 1.5 ("If" direction at $\lambda = 0$)** (`\label{1.4}`, `p-2-0325.tex:209-215`):
at $\lambda = 0$, every finite tree in the literal family $\Gamma^2_k(0)$ automatically satisfies
$m(T, 0) = p(T) - 2$ without extra assumptions (contrasting with $\lambda = 1$, which is
refuted by `not_theorem1_5_if`). -/
theorem theorem1_5_if_at_zero {k : ℕ} {T : SimpleGraph V} [DecidableRel T.Adj]
    (h : InGammaTwo k 0 T) :
    T.eigenvalueMultiplicity 0 = pendantCount T - 2 :=
  theorem1_5_if h.inGammaTwoRepaired_of_zero

end Theorem1_4_and_1_5_If

/-! ### 2. Concrete Non-Degenerate Intended-Domain Witnesses -/

section ConcreteWitnesses

private lemma degree_bridgeJoin_eq {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (a : V) (b : W) (x : V ⊕ W) :
    (bridgeJoin G H a b).degree x =
      match x with
      | .inl u => if u = a then G.degree u + 1 else G.degree u
      | .inr w => if w = b then H.degree w + 1 else H.degree w := by
  rcases x with u | w
  · exact G.degree_bridgeJoin_inl H a b u
  · exact G.degree_bridgeJoin_inr H a b w

private lemma walk_imp {V : Type*} (H : SimpleGraph V) (P : V → Prop)
    (hclosed : ∀ x y : V, P x → H.Adj x y → P y)
    {a x : V} (w : H.Walk a x) (ha : P a) : P x := by
  induction w with
  | nil => exact ha
  | @cons u v _ huv _ ih => exact ih (hclosed u v ha huv)

private lemma mem_connectedComponentMk_imp {V : Type*} (H : SimpleGraph V) (a : V)
    (P : V → Prop) (ha : P a) (hclosed : ∀ x y : V, P x → H.Adj x y → P y)
    {x : V} (hx : x ∈ (H.connectedComponentMk a : Set V)) : P x := by
  obtain ⟨w⟩ : H.Reachable a x := ConnectedComponent.exact hx.symm
  exact walk_imp H P hclosed w ha

private lemma card_connectedComponentMk_eq_one_of_isolated {V : Type*}
    (H : SimpleGraph V) {x : V} (hiso : ∀ y : V, ¬ H.Adj x y)
    [Fintype (H.connectedComponentMk x)] :
    Fintype.card (H.connectedComponentMk x) = 1 := by
  refine Fintype.card_eq_one_iff.mpr ⟨⟨x, ConnectedComponent.connectedComponentMk_mem⟩, ?_⟩
  rintro ⟨y, hy⟩
  ext
  obtain ⟨w⟩ : H.Reachable x y := ConnectedComponent.exact hy.symm
  cases w with
  | nil => rfl
  | @cons _ _ _ hadj _ => exact False.elim (hiso _ hadj)

private lemma isCosineParam_one_one_zero : IsCosineParam 1 1 0 := by
  rw [isCosineParam_def]
  refine ⟨le_rfl, le_rfl, by decide, ?_⟩
  norm_num [Real.cos_pi_div_two]

private lemma inGammaZero_zero_of_card_eq_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V = 1) :
    InGammaZero 0 G := by
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  let e : V ≃ Fin 1 := Fintype.equivFinOfCardEq hcard
  let eG : G ≃g pathGraph 1 :=
    { toEquiv := e
      map_rel_iff' := @fun u v ↦ by rw [Subsingleton.elim u v]; simp }
  rw [inGammaZero_def]
  exact ⟨1, 1, 1, isCosineParam_one_one_zero, le_rfl, by decide, ⟨eG⟩⟩

private lemma inGammaZero_zero_pathGraph_three : InGammaZero 0 (pathGraph 3) := by
  rw [inGammaZero_def]
  exact ⟨1, 1, 3, isCosineParam_one_one_zero, by omega, by decide, ⟨Iso.refl⟩⟩

private lemma inGammaTwoZero_zero_of_iso_pathGraph_two {V : Type*} {G : SimpleGraph V}
    (e : G ≃g pathGraph 2) :
    InGammaTwoZero 0 G := by
  have hp : IsPendantVertex (pathGraph 3) (0 : Fin 3) :=
    (isPendantVertex_pathGraph_iff (by omega) (0 : Fin 3)).mpr (Or.inl rfl)
  obtain ⟨e'⟩ := deleteVertex_pathGraph_pendant_iso (n := 3) (by omega) hp
  rw [inGammaTwoZero_def]
  exact ⟨e.isTree_iff.mpr (isTree_pathGraph_add_one 1), 3, 0,
    inGammaZero_zero_pathGraph_three, hp, ⟨e.trans e'.symm⟩⟩

private lemma connectedComponent_map_symm_self {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (C : G.ConnectedComponent) :
    (C.map e.toHom).map e.symm.toHom = C := by
  rw [ConnectedComponent.map_comp,
    show e.symm.toHom.comp e.toHom = SimpleGraph.Hom.id from
      RelHom.ext fun a ↦ e.symm_apply_apply a,
    ConnectedComponent.map_id]

private def isoConnectedComponent {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (C : G.ConnectedComponent) :
    C.toSimpleGraph ≃g (C.map e.toHom).toSimpleGraph where
  toFun x := ⟨e x.1, ((C.map e.toHom).mem_supp_iff _).mpr (by
    change H.connectedComponentMk (e.toHom x.1) = C.map e.toHom
    rw [← ConnectedComponent.map_mk, (C.mem_supp_iff x.1).mp x.2])⟩
  invFun y := ⟨e.symm y.1, (C.mem_supp_iff _).mpr (by
    have hmk : H.connectedComponentMk y.1 = C.map e.toHom :=
      ((C.map e.toHom).mem_supp_iff y.1).mp y.2
    have hcomp := congrArg (ConnectedComponent.map e.symm.toHom) hmk
    rwa [ConnectedComponent.map_mk, connectedComponent_map_symm_self] at hcomp)⟩
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  map_rel_iff' := e.map_rel_iff

private lemma iso_inGammaZero {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {lam : ℝ} (h : InGammaZero lam H) :
    InGammaZero lam G := by
  rw [inGammaZero_def] at h ⊢
  rcases h with ⟨i, m, n, hcos, hn, hmod, ⟨e'⟩⟩
  exact ⟨i, m, n, hcos, hn, hmod, ⟨e.trans e'⟩⟩

private lemma iso_inGamma {k : ℕ} {lam : ℝ} {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (h : InGamma k lam H) :
    InGamma k lam G := by
  induction k generalizing V W with
  | zero =>
    rw [inGamma_zero_iff] at h ⊢
    exact iso_inGammaZero e h
  | succ k ih =>
    rw [inGamma_succ_iff] at h ⊢
    rcases h with ⟨hT, hmaj, w, hw, hpend, C₁, hC₁, hrest⟩
    obtain ⟨v, rfl⟩ := e.surjective w
    let f : deleteVertex G v ≃g deleteVertex H (e v) := e.deleteVertex v
    refine ⟨e.isTree_iff.mpr hT, (Iso.majorCount_eq e).trans hmaj, v,
      (Iso.isMajorVertex_iff e v).mpr hw, fun C ↦ ?_, C₁.map f.symm.toHom, ?_, fun C hne ↦ ?_⟩
    · let g := isoConnectedComponent f C
      rw [attachesAtPendant_def]
      intro u hadj
      have hadj' : H.Adj (e v) (g u).1.1 := e.map_rel_iff.mpr hadj
      have hp' := (attachesAtPendant_def H (e v) (C.map f.toHom)).mp (hpend _) (g u) hadj'
      exact (Iso.isPendantVertex_iff g u).mpr hp'
    · exact ih (isoConnectedComponent f.symm C₁).symm hC₁
    · have hne' : C.map f.toHom ≠ C₁ := fun heq ↦ hne (by
        have hcomp := congrArg (ConnectedComponent.map f.symm.toHom) heq
        rwa [connectedComponent_map_symm_self] at hcomp)
      exact iso_inGammaZero (isoConnectedComponent f C) (hrest _ hne')

/-- The star $K_{1,3}$ (`balancedTree 1 ![3]`) belongs to $\Gamma_1(0)$, witnessing that
$\Gamma_k(\lambda)$ (`InGamma`), `IsExtremalMultiplicity`, and `IsCosineParam 1 1 0` are
non-vacuously inhabited on a non-degenerate tree. -/
theorem inGamma_one_zero_k13 : InGamma 1 0 (balancedTree 1 ![3]) := by
  rw [inGamma_succ_iff]
  have hT : (balancedTree 1 ![3]).IsTree := balancedTree_isTree 1 ![3]
  have hmaj : majorCount (balancedTree 1 ![3]) = 1 := by
    rw [majorCount_eq_card_filter]; decide
  let w : BalancedTreeVertex 1 ![3] := balancedTreeRoot 1 ![3]
  have hw : IsMajorVertex (balancedTree 1 ![3]) w := by
    rw [isMajorVertex_iff]; decide
  have hno : ∀ x y : {v : BalancedTreeVertex 1 ![3] // v ≠ w},
      ¬ (deleteVertex (balancedTree 1 ![3]) w).Adj x y := by
    simp only [deleteVertex_adj]; decide
  have hcard : ∀ C : (deleteVertex (balancedTree 1 ![3]) w).ConnectedComponent,
      Fintype.card C = 1 := fun C ↦ by
    rcases C.exists_rep with ⟨x, rfl⟩
    exact card_connectedComponentMk_eq_one_of_isolated _ (fun y ↦ hno x y)
  let C₁ : (deleteVertex (balancedTree 1 ![3]) w).ConnectedComponent :=
    (deleteVertex (balancedTree 1 ![3]) w).connectedComponentMk ⟨⟨1, ⟨0, by decide⟩⟩, by decide⟩
  refine ⟨hT, hmaj, w, hw, ?_, C₁, ?_, ?_⟩
  · intro C
    rw [attachesAtPendant_def]
    intro u _
    exact isPendantVertex_of_card_eq_one C.toSimpleGraph (hcard C) u
  · rw [inGamma_zero_iff]
    exact inGammaZero_zero_of_card_eq_one C₁.toSimpleGraph (hcard C₁)
  · intro C _
    exact inGammaZero_zero_of_card_eq_one C.toSimpleGraph (hcard C)

private lemma isExtremalMultiplicity_balancedTree_one_three_zero :
    IsExtremalMultiplicity (balancedTree 1 ![3]) 0 :=
  inGamma_one_zero_k13.isExtremalMultiplicity

/-- Non-degenerate $6$-vertex tree witness ($p = 4 \ge 4$, $\gamma = 1$) obtained by joining the
root of $K_{1,3}$ (`balancedTree 1 ![3]`) to vertex `0` of `pathGraph 2`, witnessing non-vacuity
of $\Gamma^2_1(0)$, `InGammaTwoRepaired 1 0`, `theorem1_4_if`,
`theorem1_4_if_of_four_le_pendantCount`, and `theorem1_5_if` at $k = 1$. -/
abbrev gammaTwoOneWitness : SimpleGraph (BalancedTreeVertex 1 ![3] ⊕ Fin 2) :=
  bridgeJoin (balancedTree 1 ![3]) (pathGraph 2) (balancedTreeRoot 1 ![3]) 0

private lemma k13_adj_false_of_ne_root (u v : BalancedTreeVertex 1 ![3])
    (hu : u ≠ balancedTreeRoot 1 ![3]) (hv : v ≠ balancedTreeRoot 1 ![3]) :
    ¬ (balancedTree 1 ![3]).Adj u v := by
  revert u v hu hv; decide

private lemma inGammaTwo_one_zero_gammaTwoOneWitness :
    InGammaTwo 1 0 gammaTwoOneWitness := by
  let w₁ : BalancedTreeVertex 1 ![3] ⊕ Fin 2 := .inl (balancedTreeRoot 1 ![3])
  let G₁ := deleteVertex gammaTwoOneWitness w₁
  have hT : gammaTwoOneWitness.IsTree :=
    bridgeJoin_isTree (balancedTree_isTree 1 ![3]) (isTree_pathGraph_add_one 1)
      (balancedTreeRoot 1 ![3]) 0
  have hmaj : majorCount gammaTwoOneWitness = 1 := by
    rw [majorCount_eq_card_filter]; simp only [degree_bridgeJoin_eq]; decide
  have hw₁ : IsMajorVertex gammaTwoOneWitness w₁ := by
    rw [isMajorVertex_iff, degree_bridgeJoin_eq]; decide
  have h01 : G₁.Adj ⟨.inr 0, by simp [w₁]⟩ ⟨.inr 1, by simp [w₁]⟩ := by
    simp [G₁, deleteVertex_adj, pathGraph_adj]
  have hclosed : ∀ x y : {v : BalancedTreeVertex 1 ![3] ⊕ Fin 2 // v ≠ w₁},
      (∃ j : Fin 2, x.1 = .inr j) → G₁.Adj x y → ∃ j : Fin 2, y.1 = .inr j := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨j, hj⟩ hadj
    rcases y with u | z
    · dsimp only at hj
      have hadj' : gammaTwoOneWitness.Adj (.inr j) (.inl u) := by
        simpa [G₁, deleteVertex_adj, hj] using hadj
      rw [bridgeJoin_adj_inr_inl] at hadj'
      exact False.elim (hy (congrArg Sum.inl hadj'.1))
    · exact ⟨z, rfl⟩
  let C₁ : G₁.ConnectedComponent := G₁.connectedComponentMk ⟨.inr 0, by simp [w₁]⟩
  have hmem_inr : ∀ j : Fin 2, (⟨.inr j, by simp [w₁]⟩ : {v // v ≠ w₁}) ∈ C₁ := fun j ↦ by
    fin_cases j
    · exact ConnectedComponent.connectedComponentMk_mem
    · exact ConnectedComponent.eq.mpr h01.symm.reachable
  let e₁ : C₁.toSimpleGraph ≃g pathGraph 2 :=
    { toFun := fun u ↦ match u.1.1 with | .inl _ => 0 | .inr j => j
      invFun := fun j ↦ ⟨⟨.inr j, by simp [w₁]⟩, hmem_inr j⟩
      left_inv := fun u ↦ by
        obtain ⟨j, hj⟩ := mem_connectedComponentMk_imp G₁ _ _ ⟨0, rfl⟩ hclosed u.2
        ext; simp [hj]
      right_inv := fun _ ↦ rfl
      map_rel_iff' := @fun u v ↦ by
        obtain ⟨ju, hju⟩ := mem_connectedComponentMk_imp G₁ _ _ ⟨0, rfl⟩ hclosed u.2
        obtain ⟨jv, hjv⟩ := mem_connectedComponentMk_imp G₁ _ _ ⟨0, rfl⟩ hclosed v.2
        simp only [Equiv.coe_fn_mk]
        rw [show C₁.toSimpleGraph.Adj u v ↔ gammaTwoOneWitness.Adj u.1.1 v.1.1 from
            deleteVertex_adj _ _ _ _,
          hju, hjv]
        simp }
  have hiso_inl : ∀ (u : BalancedTreeVertex 1 ![3])
      (hu : (.inl u : BalancedTreeVertex 1 ![3] ⊕ Fin 2) ≠ w₁),
      Fintype.card (G₁.connectedComponentMk ⟨.inl u, hu⟩) = 1 := fun u hu ↦ by
    have hu_ne : u ≠ balancedTreeRoot 1 ![3] := fun h ↦ hu (congrArg Sum.inl h)
    refine card_connectedComponentMk_eq_one_of_isolated G₁ ?_
    rintro ⟨v | z, hy⟩
    · have hv_ne : v ≠ balancedTreeRoot 1 ![3] := fun h ↦ hy (congrArg Sum.inl h)
      simpa [G₁, deleteVertex_adj] using k13_adj_false_of_ne_root u v hu_ne hv_ne
    · simp [G₁, deleteVertex_adj, hu_ne]
  rw [inGammaTwo_one_iff]
  refine ⟨hT, hmaj, w₁, hw₁, ?_, Or.inr ⟨C₁, inGammaTwoZero_zero_of_iso_pathGraph_two e₁, ?_⟩⟩
  · intro C
    induction C using ConnectedComponent.ind with
    | h x =>
      rcases x with ⟨u | j, hx⟩
      · rw [attachesAtPendant_def]
        intro y _
        exact isPendantVertex_of_card_eq_one _ (hiso_inl u hx) y
      · have hC : G₁.connectedComponentMk ⟨.inr j, hx⟩ = C₁ :=
          (C₁.mem_supp_iff _).mp (hmem_inr j)
        rw [hC, attachesAtPendant_def]
        intro y hadj
        obtain ⟨jy, hjy⟩ := mem_connectedComponentMk_imp G₁ _ _ ⟨0, rfl⟩ hclosed y.2
        have hadj' : gammaTwoOneWitness.Adj (.inl (balancedTreeRoot 1 ![3])) (.inr jy) := by
          simpa [w₁, hjy] using hadj
        rw [bridgeJoin_adj_inl_inr] at hadj'
        have hey : e₁ y = (0 : Fin 2) := by simp [e₁, hjy, hadj'.2]
        rw [Iso.isPendantVertex_iff e₁ y, hey, isPendantVertex_pathGraph_iff (by omega)]
        exact Or.inl rfl
  · intro C hne
    induction C using ConnectedComponent.ind with
    | h x =>
      rcases x with ⟨u | j, hx⟩
      · exact inGammaZero_zero_of_card_eq_one _ (hiso_inl u hx)
      · exact False.elim (hne ((C₁.mem_supp_iff _).mp (hmem_inr j)))

/-- Concrete non-vacuity witness for `InGammaTwo 1 0`, `InGammaTwoRepaired 1 0`,
`theorem1_4_if_of_four_le_pendantCount`, `theorem1_4_if`, and `theorem1_5_if` (base case $k = 1$):
`gammaTwoOneWitness` belongs to $\Gamma^2_1(0)$, has $p = 4$ pendant vertices, lies in
`InGammaTwoRepaired 1 0`, and satisfies `gammaTwoOneWitness.eigenvalueMultiplicity 0 = 2`. -/
theorem inGammaTwoRepaired_one_zero_witness :
    InGammaTwo 1 0 gammaTwoOneWitness ∧
      pendantCount gammaTwoOneWitness = 4 ∧
      InGammaTwoRepaired 1 0 gammaTwoOneWitness ∧
      gammaTwoOneWitness.eigenvalueMultiplicity 0 = 2 := by
  have hGamma : InGammaTwo 1 0 gammaTwoOneWitness := inGammaTwo_one_zero_gammaTwoOneWitness
  have hpend : pendantCount gammaTwoOneWitness = 4 := by
    rw [pendantCount_eq_ite_card_filter]; simp only [degree_bridgeJoin_eq]; decide
  have hrep : InGammaTwoRepaired 1 0 gammaTwoOneWitness :=
    inGammaTwoRepaired_one_of_four_le_pendantCount hGamma (by omega)
  exact ⟨hGamma, hpend, hrep, by rw [theorem1_5_if hrep, hpend]⟩

/-- Non-degenerate $7$-vertex tree witness ($p = 5 \ge 4$, $\gamma = 2$, Branch (2)) obtained by
joining the root of $K_{1,3}$ (`balancedTree 1 ![3]`) to the center vertex `1` of `pathGraph 3`,
witnessing non-vacuity of `InGammaTwoRepaired 2 0` and `theorem1_5_if` at $k = 2$. -/
abbrev gammaTwoTwoWitness : SimpleGraph (BalancedTreeVertex 1 ![3] ⊕ Fin 3) :=
  bridgeJoin (balancedTree 1 ![3]) (pathGraph 3) (balancedTreeRoot 1 ![3]) 1

private lemma inGammaTwoRepaired_two_zero_gammaTwoTwoWitness :
    InGammaTwoRepaired 2 0 gammaTwoTwoWitness := by
  let w₂ : BalancedTreeVertex 1 ![3] ⊕ Fin 3 := .inr 1
  let G₂ := deleteVertex gammaTwoTwoWitness w₂
  have hT : gammaTwoTwoWitness.IsTree :=
    bridgeJoin_isTree (balancedTree_isTree 1 ![3]) (isTree_pathGraph_add_one 2)
      (balancedTreeRoot 1 ![3]) 1
  have hmaj : majorCount gammaTwoTwoWitness = 2 := by
    rw [majorCount_eq_card_filter]; simp only [degree_bridgeJoin_eq]; decide
  have hw₂ : IsMajorVertex gammaTwoTwoWitness w₂ := by
    rw [isMajorVertex_iff, degree_bridgeJoin_eq]; decide
  let emb : balancedTree 1 ![3] →g G₂ :=
    { toFun := fun v ↦ ⟨.inl v, by simp [w₂]⟩
      map_rel' := by simp [G₂, deleteVertex_adj] }
  let C₁ : G₂.ConnectedComponent :=
    G₂.connectedComponentMk ⟨.inl (balancedTreeRoot 1 ![3]), by simp [w₂]⟩
  have hmem_inl : ∀ v : BalancedTreeVertex 1 ![3],
      (⟨.inl v, by simp [w₂]⟩ : {x // x ≠ w₂}) ∈ C₁ := fun v ↦
    ConnectedComponent.eq.mpr
      (((balancedTree_isTree 1 ![3]).connected.preconnected _ _).symm.map emb)
  have hclosed : ∀ x y : {v : BalancedTreeVertex 1 ![3] ⊕ Fin 3 // v ≠ w₂},
      (∃ v : BalancedTreeVertex 1 ![3], x.1 = .inl v) → G₂.Adj x y →
        ∃ v : BalancedTreeVertex 1 ![3], y.1 = .inl v := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨v, hv⟩ hadj
    rcases y with u | z
    · exact ⟨u, rfl⟩
    · dsimp only at hv
      have hadj' : gammaTwoTwoWitness.Adj (.inl v) (.inr z) := by
        simpa [G₂, deleteVertex_adj, hv] using hadj
      rw [bridgeJoin_adj_inl_inr] at hadj'
      exact False.elim (hy (congrArg Sum.inr hadj'.2))
  let e₁ : C₁.toSimpleGraph ≃g balancedTree 1 ![3] :=
    { toFun := fun u ↦ match u.1.1 with | .inl v => v | .inr _ => balancedTreeRoot 1 ![3]
      invFun := fun v ↦ ⟨⟨.inl v, by simp [w₂]⟩, hmem_inl v⟩
      left_inv := fun u ↦ by
        obtain ⟨v, hv⟩ := mem_connectedComponentMk_imp G₂ _ _ ⟨_, rfl⟩ hclosed u.2
        ext; simp [hv]
      right_inv := fun _ ↦ rfl
      map_rel_iff' := @fun u v ↦ by
        obtain ⟨u', hu'⟩ := mem_connectedComponentMk_imp G₂ _ _ ⟨_, rfl⟩ hclosed u.2
        obtain ⟨v', hv'⟩ := mem_connectedComponentMk_imp G₂ _ _ ⟨_, rfl⟩ hclosed v.2
        simp only [Equiv.coe_fn_mk]
        rw [show C₁.toSimpleGraph.Adj u v ↔ gammaTwoTwoWitness.Adj u.1.1 v.1.1 from
            deleteVertex_adj _ _ _ _,
          hu', hv']
        simp }
  let u₁ : C₁ := ⟨⟨.inl (balancedTreeRoot 1 ![3]), by simp [w₂]⟩,
    ConnectedComponent.connectedComponentMk_mem⟩
  have hnon : AttachesAtNonPendant gammaTwoTwoWitness w₂ C₁ := by
    rw [attachesAtNonPendant_def]
    refine ⟨u₁, by simp [w₂, u₁], ?_⟩
    rw [Iso.isPendantVertex_iff e₁ u₁]
    change ¬ IsPendantVertex (balancedTree 1 ![3]) (balancedTreeRoot 1 ![3])
    rw [isPendantVertex_iff_degree]
    decide
  rw [inGammaTwoRepaired_add_two_iff]
  refine ⟨hT, hmaj, w₂, hw₂, Or.inr (Or.inl ⟨C₁, iso_inGamma e₁ inGamma_one_zero_k13, hnon, ?_⟩)⟩
  intro C hne
  induction C using ConnectedComponent.ind with
  | h x =>
    rcases x with ⟨v | j, hx⟩
    · exact False.elim (hne ((C₁.mem_supp_iff _).mp (hmem_inl v)))
    · have hj_ne : j ≠ 1 := fun h ↦ hx (congrArg Sum.inr h)
      have hcard : Fintype.card (G₂.connectedComponentMk ⟨.inr j, hx⟩) = 1 := by
        refine card_connectedComponentMk_eq_one_of_isolated G₂ ?_
        rintro ⟨u | z, hy⟩
        · simp [G₂, deleteVertex_adj, hj_ne]
        · have hj1 : j.val ≠ 1 := fun h ↦ hj_ne (Fin.ext h)
          have hz1 : z.val ≠ 1 := fun h ↦ hy (congrArg Sum.inr (Fin.ext h))
          simp only [G₂, deleteVertex_adj, bridgeJoin_adj_inr_inr, pathGraph_adj]
          omega
      refine ⟨inGammaZero_zero_of_card_eq_one _ hcard, ?_⟩
      rw [attachesAtPendant_def]
      intro y _
      exact isPendantVertex_of_card_eq_one _ hcard y

/-- Concrete non-vacuity witness for `InGammaTwoRepaired 2 0` and `theorem1_5_if` at $k = 2$
(Branch (2) with a non-pendant attachment to $K_{1,3} \in \Gamma_1(0)$): `gammaTwoTwoWitness` is a
tree with $\gamma = 2$ and $p = 5$, belongs to `InGammaTwoRepaired 2 0`, and satisfies
`gammaTwoTwoWitness.eigenvalueMultiplicity 0 = 3`. -/
theorem inGammaTwoRepaired_two_zero_witness :
    gammaTwoTwoWitness.IsTree ∧
      majorCount gammaTwoTwoWitness = 2 ∧
      pendantCount gammaTwoTwoWitness = 5 ∧
      InGammaTwoRepaired 2 0 gammaTwoTwoWitness ∧
      gammaTwoTwoWitness.eigenvalueMultiplicity 0 = 3 := by
  have hrep : InGammaTwoRepaired 2 0 gammaTwoTwoWitness :=
    inGammaTwoRepaired_two_zero_gammaTwoTwoWitness
  have hpend : pendantCount gammaTwoTwoWitness = 5 := by
    rw [pendantCount_eq_ite_card_filter]; simp only [degree_bridgeJoin_eq]; decide
  exact ⟨hrep.isTree, hrep.majorCount_eq, hpend, hrep, by rw [theorem1_5_if hrep, hpend]⟩

end ConcreteWitnesses

end Papers.arxiv_2403_17715
