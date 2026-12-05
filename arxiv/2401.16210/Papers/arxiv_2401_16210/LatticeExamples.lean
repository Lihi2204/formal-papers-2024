module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antoine Amarilli, Mikaël Monet, Dan Suciu, "The Non-Cancelling Intersections Conjecture",
arXiv:2401.16210, https://arxiv.org/abs/2401.16210. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

import Papers.arxiv_2401_16210.BitPosetBridge
public import Papers.arxiv_2401_16210.DotAlgebra
public import Papers.arxiv_2401_16210.IntersectionLattice
public import Papers.arxiv_2401_16210.TightLattice

import Mathlib.Tactic.FinCases

/-!
# Introductory Example and Intersection Lattices $L_3$ and $L_4$

This module formalizes the introductory example and intersection lattices $L_3 \simeq L_4$ from
`introduction.tex`, `preliminaries.tex`, `conj.tex`, and `tight.tex` of `arXiv:2401.16210`:

- `Papers.arxiv_2401_16210.introExample_witness`: the 3-set family on 6 elements from
  `introduction.tex`, verifying its cancelling atom `{0}`, exact Möbius values, both witnessing
  trees from the introduction, and membership of `⋃₀ F` in `•(nci F)`.
- `Papers.arxiv_2401_16210.exampleL4_tight_and_witnesses`: the 4-set tight intersection lattice
  $L_4$ on 8 elements (`preliminaries.tex` `fig:L4`, `conj.tex` `expl:conj-expls`), verifying
  tightness, exact Möbius values, and both witnessing trees $T_1$ (`fig:T1`) and $T'_1$
  (`fig:Tp1`).
- `Papers.arxiv_2401_16210.exampleL3_orderIso_L4_and_treeT2`: the order isomorphism
  $L_3 \simeq L_4$ (`tight.tex` lines 111–127), the pullback witnessing tree $T_2$ (`fig:T2`) on
  $L_3$, and the disjointness obstruction explaining why `{b} ∪̇ {c}` does not push forward along
  the lattice isomorphism.

## Source correspondence

- `introduction.tex` (Example, lines 43–69):
  `Papers.arxiv_2401_16210.introExample_witness`.
- `preliminaries.tex`, `conj.tex`:
  `Papers.arxiv_2401_16210.exampleL4_tight_and_witnesses`.
- `tight.tex` (Example, lines 111–127):
  `Papers.arxiv_2401_16210.exampleL3_orderIso_L4_and_treeT2`.

## Formalization Notes

None (beyond the minor typographical reference to $L_4$ instead of $L_3$ for tree $T_2$ in
`tight.tex` line 121; `figures/tree2.tex` displays the tree on $L_3$).
-/

namespace Papers.arxiv_2401_16210

public section

/-! ### 1. Introductory example (`introduction.tex`) -/

private def mIntro : Fin 7 → ℕ
  | 0 => 63
  | 1 => 11
  | 2 => 23
  | 3 => 37
  | 4 => 3
  | 5 => 5
  | 6 => 1

private theorem mIntro_inj : Function.Injective mIntro := by
  intro a b h; fin_cases a <;> fin_cases b <;> revert h <;> decide

private theorem mIntro_bnd : ∀ i, mIntro i < 2 ^ 6 := by
  intro i; fin_cases i <;> decide

private theorem mIntro_closed : ∀ i j : Fin 7, ∃ r : Fin 7, mIntro r = mIntro i &&& mIntro j := by
  have h : (List.finRange 7).all (fun i ↦ (List.finRange 7).all fun j ↦
      (List.finRange 7).any fun r ↦ mIntro r == (mIntro i &&& mIntro j)) = true := by decide
  intro i j
  have hi := List.all_eq_true.1 h i (List.mem_finRange i)
  have hj := List.all_eq_true.1 hi j (List.mem_finRange j)
  obtain ⟨r, _, hr⟩ := List.any_eq_true.1 hj
  exact ⟨r, eq_of_beq hr⟩

/-- **Introductory example** (`introduction.tex` lines 43–69): for
$\mathcal{F} = \{\{0,1,3\}, \{0,1,2,4\}, \{0,2,5\}\}$ on `Fin 6`, $\{0\}$ cancels
($\mu(\{0\}, \hat{1}) = 0$) while all other proper intersections are non-cancelling, and both
witnessing trees $T_1 = ((S_1 \minusdot \{0,1\}) \cupdot S_2) \minusdot \{0,2\} \cupdot S_3$ and
$T_2 = (S_1 \minusdot \{0,1\}) \cupdot (S_2 \minusdot \{0,2\}) \cupdot S_3$ are valid over
$\mathrm{NCI}(\mathcal{F})$ and evaluate to $\bigcup \mathcal{F}$. -/
theorem introExample_witness :
    let S1 : Set (Fin 6) := {0, 1, 3}
    let S2 : Set (Fin 6) := {0, 1, 2, 4}
    let S3 : Set (Fin 6) := {0, 2, 5}
    let S12 : Set (Fin 6) := {0, 1}
    let S23 : Set (Fin 6) := {0, 2}
    let S0 : Set (Fin 6) := {0}
    let F : Finset (Set (Fin 6)) := {S1, S2, S3}
    let T1 : DotTree (Fin 6) :=
      .disjUnion [.sdiff (.disjUnion [.sdiff (.leaf S1) (.leaf S12), .leaf S2]) (.leaf S23),
        .leaf S3]
    let T2 : DotTree (Fin 6) :=
      .disjUnion [.sdiff (.leaf S1) (.leaf S12), .sdiff (.leaf S2) (.leaf S23), .leaf S3]
    IsNonTrivialFamily F ∧ S0 ∈ intersectionLatticeCarrier F ∧ S0 ∉ nci F ∧
      T1.IsValid (nci F : Set (Set (Fin 6))) ∧ T1.eval = ⋃₀ (F : Set (Set (Fin 6))) ∧
      T2.IsValid (nci F : Set (Set (Fin 6))) ∧ T2.eval = ⋃₀ (F : Set (Set (Fin 6))) ∧
      MemDotAlgebra (nci F : Set (Set (Fin 6))) (⋃₀ (F : Set (Set (Fin 6)))) := by
  intro S1 S2 S3 S12 S23 S0 F T1 T2
  have hm1 : maskToSet 6 (mIntro 1) = S1 := by
    ext x; simp only [mem_maskToSet, S1, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hm2 : maskToSet 6 (mIntro 2) = S2 := by
    ext x; simp only [mem_maskToSet, S2, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hm3 : maskToSet 6 (mIntro 3) = S3 := by
    ext x; simp only [mem_maskToSet, S3, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hm4 : maskToSet 6 (mIntro 4) = S12 := by
    ext x; simp only [mem_maskToSet, S12, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hm5 : maskToSet 6 (mIntro 5) = S23 := by
    ext x; simp only [mem_maskToSet, S23, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hm6 : maskToSet 6 (mIntro 6) = S0 := by
    ext x; simp only [mem_maskToSet, S0, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hUnion : ⋃₀ (F : Set (Set (Fin 6))) = maskToSet 6 (mIntro 0) := by
    simp only [F, Finset.coe_insert, Finset.coe_singleton, Set.sUnion_insert,
      Set.sUnion_singleton, ← hm1, ← hm2, ← hm3, ← maskToSet_or]
    congr 1
  have hFnt : IsNonTrivialFamily F := by
    refine isNonTrivialFamily_iff.2 ⟨⟨S1, by simp [F]⟩, fun X hX heq ↦ ?_⟩
    rw [hUnion] at heq
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl
    · have h2 : (2 : Fin 6) ∈ S1 := heq ▸ mem_maskToSet.2 (by decide : (mIntro 0).testBit 2 = true)
      simp [S1] at h2
    · have h3 : (3 : Fin 6) ∈ S2 := heq ▸ mem_maskToSet.2 (by decide : (mIntro 0).testBit 3 = true)
      simp [S2] at h3
    · have h1 : (1 : Fin 6) ∈ S3 := heq ▸ mem_maskToSet.2 (by decide : (mIntro 0).testBit 1 = true)
      simp [S3] at h1
  have hFsub : ∀ X ∈ F, ∃ i : Fin 7, maskToSet 6 (mIntro i) = X := by
    intro X hX
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl
    · exact ⟨1, hm1⟩
    · exact ⟨2, hm2⟩
    · exact ⟨3, hm3⟩
  have h1c : S1 ∈ intersectionLatticeCarrier F :=
    mem_intersectionLatticeCarrier_of_mem (by simp [F])
  have h2c : S2 ∈ intersectionLatticeCarrier F :=
    mem_intersectionLatticeCarrier_of_mem (by simp [F])
  have h3c : S3 ∈ intersectionLatticeCarrier F :=
    mem_intersectionLatticeCarrier_of_mem (by simp [F])
  have h4c : S12 ∈ intersectionLatticeCarrier F := by
    have heq : S1 ∩ S2 = S12 := by rw [← hm1, ← hm2, ← hm4, ← maskToSet_and]; rfl
    rw [← heq]; exact inter_mem_intersectionLatticeCarrier h1c h2c
  have h5c : S23 ∈ intersectionLatticeCarrier F := by
    have heq : S2 ∩ S3 = S23 := by rw [← hm2, ← hm3, ← hm5, ← maskToSet_and]; rfl
    rw [← heq]; exact inter_mem_intersectionLatticeCarrier h2c h3c
  have h6c : S0 ∈ intersectionLatticeCarrier F := by
    have heq : S1 ∩ S3 = S0 := by rw [← hm1, ← hm3, ← hm6, ← maskToSet_and]; rfl
    rw [← heq]; exact inter_mem_intersectionLatticeCarrier h1c h3c
  have hreach : ∀ i : Fin 7, maskToSet 6 (mIntro i) ∈ intersectionLatticeCarrier F := by
    intro i; fin_cases i
    · change maskToSet 6 (mIntro 0) ∈ _
      rw [← hUnion]; exact sUnion_mem_intersectionLatticeCarrier F
    · exact hm1.symm ▸ h1c
    · exact hm2.symm ▸ h2c
    · exact hm3.symm ▸ h3c
    · exact hm4.symm ▸ h4c
    · exact hm5.symm ▸ h5c
    · exact hm6.symm ▸ h6c
  let e := orderIsoBitPoset mIntro mIntro_inj mIntro_bnd F 0 hUnion hFsub mIntro_closed hreach
  have he_top : e ⊤ = ⟨0⟩ :=
    orderIsoBitPoset_top hUnion hFsub mIntro_closed hreach (fun i ↦ by fin_cases i <;> decide)
  have he_idx : ∀ (i : Fin 7) (hi : maskToSet 6 (mIntro i) ∈ intersectionLatticeCarrier F),
      e ⟨maskToSet 6 (mIntro i), hi⟩ = ⟨i⟩ :=
    orderIsoBitPoset_apply_idx hUnion hFsub mIntro_closed hreach
  let P := BitPoset mIntro mIntro_inj
  let topP : P := ⟨0⟩
  have hmu1 : posetMu (⟨1⟩ : P) topP = -1 := bitPoset_posetMu_eq_neg_one (by decide) (by decide)
  have hmu2 : posetMu (⟨2⟩ : P) topP = -1 := bitPoset_posetMu_eq_neg_one (by decide) (by decide)
  have hmu3 : posetMu (⟨3⟩ : P) topP = -1 := bitPoset_posetMu_eq_neg_one (by decide) (by decide)
  have hmu4 : posetMu (⟨4⟩ : P) topP = 1 := by
    have h := bitPoset_posetMu_eq_neg_sum (x := (⟨4⟩ : P)) (topP := topP)
      (s := {⟨1⟩, ⟨2⟩}) (by decide) (by decide) (by decide)
    rw [h, Finset.sum_pair (by decide), hmu1, hmu2]
    norm_num
  have hmu5 : posetMu (⟨5⟩ : P) topP = 1 := by
    have h := bitPoset_posetMu_eq_neg_sum (x := (⟨5⟩ : P)) (topP := topP)
      (s := {⟨2⟩, ⟨3⟩}) (by decide) (by decide) (by decide)
    rw [h, Finset.sum_pair (by decide), hmu2, hmu3]
    norm_num
  have hmu6 : posetMu (⟨6⟩ : P) topP = 0 := by
    have h := bitPoset_posetMu_eq_neg_sum (x := (⟨6⟩ : P)) (topP := topP)
      (s := {⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩}) (by decide) (by decide) (by decide)
    rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      hmu1, hmu2, hmu3, hmu4, hmu5]
    norm_num
  have hmu_eq : ∀ (i : Fin 7) (hi : maskToSet 6 (mIntro i) ∈ intersectionLatticeCarrier F),
      posetMu (⟨maskToSet 6 (mIntro i), hi⟩ : IntersectionLattice F) ⊤ =
        posetMu (⟨i⟩ : P) topP :=
    fun i hi ↦ by rw [← posetMu_orderIso_map e, he_idx i hi, he_top]
  have h6not : S0 ∉ nci F := by
    intro hmem
    obtain ⟨hcar, _, hne⟩ := mem_nci_iff.1 hmem
    rw [← hm6] at hcar
    exact hne (by simpa [hm6] using (hmu_eq 6 hcar).trans hmu6)
  have h_nci : ∀ (i : Fin 7) (hi : maskToSet 6 (mIntro i) ∈ intersectionLatticeCarrier F),
      i ≠ 0 → posetMu (⟨i⟩ : P) topP ≠ 0 → maskToSet 6 (mIntro i) ∈ nci F := by
    intro i hi hne0 hne
    refine mem_nci_iff.2 ⟨hi, fun heq ↦ hne0 ?_, by rwa [hmu_eq i hi]⟩
    have hL : (⟨maskToSet 6 (mIntro i), hi⟩ : IntersectionLattice F) = ⊤ := Subtype.ext heq
    have hR := congrArg e hL
    rw [he_idx i hi, he_top] at hR
    exact congrArg BitPoset.idx hR
  have h1n : maskToSet 6 (mIntro 1) ∈ (nci F : Set (Set (Fin 6))) :=
    h_nci 1 (hm1.symm ▸ h1c) (by decide) (by rw [hmu1]; norm_num)
  have h2n : maskToSet 6 (mIntro 2) ∈ (nci F : Set (Set (Fin 6))) :=
    h_nci 2 (hm2.symm ▸ h2c) (by decide) (by rw [hmu2]; norm_num)
  have h3n : maskToSet 6 (mIntro 3) ∈ (nci F : Set (Set (Fin 6))) :=
    h_nci 3 (hm3.symm ▸ h3c) (by decide) (by rw [hmu3]; norm_num)
  have h4n : maskToSet 6 (mIntro 4) ∈ (nci F : Set (Set (Fin 6))) :=
    h_nci 4 (hm4.symm ▸ h4c) (by decide) (by rw [hmu4]; norm_num)
  have h5n : maskToSet 6 (mIntro 5) ∈ (nci F : Set (Set (Fin 6))) :=
    h_nci 5 (hm5.symm ▸ h5c) (by decide) (by rw [hmu5]; norm_num)
  have hT1 : T1.IsValid (nci F : Set (Set (Fin 6))) ∧ T1.eval = ⋃₀ (F : Set (Set (Fin 6))) := by
    dsimp only [T1]
    rw [← hm1, ← hm4, ← hm2, ← hm5, ← hm3, hUnion]
    have s1 := isValid_sdiff_mask ((DotTree.isValid_leaf _ _).2 h1n)
      (DotTree.eval_leaf _) h4n (by decide)
    have s2 := isValid_pair_mask s1.1 s1.2 h2n (by decide)
    have s3 := isValid_sdiff_mask s2.1 s2.2 h5n (by decide)
    have s4 := isValid_pair_mask s3.1 s3.2 h3n (by decide)
    refine ⟨s4.1, s4.2.trans ?_⟩
    congr 1
  have hT2 : T2.IsValid (nci F : Set (Set (Fin 6))) ∧ T2.eval = ⋃₀ (F : Set (Set (Fin 6))) := by
    dsimp only [T2]
    rw [← hm1, ← hm4, ← hm2, ← hm5, ← hm3, hUnion]
    have s1 := isValid_sdiff_mask ((DotTree.isValid_leaf _ _).2 h1n)
      (DotTree.eval_leaf _) h4n (by decide)
    have s2 := isValid_sdiff_mask ((DotTree.isValid_leaf _ _).2 h2n)
      (DotTree.eval_leaf _) h5n (by decide)
    refine ⟨?_, ?_⟩
    · rw [DotTree.isValid_disjUnion]
      refine ⟨fun t ht ↦ ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        · exact s1.1
        · exact s2.1
        · exact (DotTree.isValid_leaf _ _).2 h3n
      · simp only [List.map_cons, List.map_nil, s1.2, s2.2, DotTree.eval_leaf, List.pairwise_cons,
          List.Pairwise.nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, IsEmpty.forall_iff, forall_const, and_true]
        exact ⟨⟨maskToSet_disjoint_of_and (by decide), maskToSet_disjoint_of_and (by decide)⟩,
          maskToSet_disjoint_of_and (by decide)⟩
    · simp only [DotTree.eval_disjUnion, List.map_cons, List.map_nil, List.foldr_cons,
        List.foldr_nil, Set.union_empty, s1.2, s2.2, DotTree.eval_leaf, ← maskToSet_or]
      congr 1
  exact ⟨hFnt, h6c, h6not, hT1.1, hT1.2, hT2.1, hT2.2, hT1.2 ▸ hT1.1.eval_memDotAlgebra⟩

/-! ### 2. Intersection lattice $L_4$ and isomorphism $L_3 \simeq L_4$ -/

private def mL4 : Fin 9 → ℕ
  | 0 => 255
  | 1 => 77
  | 2 => 43
  | 3 => 23
  | 4 => 129
  | 5 => 9
  | 6 => 5
  | 7 => 3
  | 8 => 1

private theorem mL4_inj : Function.Injective mL4 := by
  intro a b h; fin_cases a <;> fin_cases b <;> revert h <;> decide

private theorem mL4_bnd : ∀ i, mL4 i < 2 ^ 8 := by
  intro i; fin_cases i <;> decide

private theorem mL4_closed : ∀ i j : Fin 9, ∃ r : Fin 9, mL4 r = mL4 i &&& mL4 j := by
  have h : (List.finRange 9).all (fun i ↦ (List.finRange 9).all fun j ↦
      (List.finRange 9).any fun r ↦ mL4 r == (mL4 i &&& mL4 j)) = true := by decide
  intro i j
  have hi := List.all_eq_true.1 h i (List.mem_finRange i)
  have hj := List.all_eq_true.1 hi j (List.mem_finRange j)
  obtain ⟨r, _, hr⟩ := List.any_eq_true.1 hj
  exact ⟨r, eq_of_beq hr⟩

/-- **Example $L_4$** (`preliminaries.tex` `fig:L4`, `conj.tex` `expl:conj-expls`, `fig:T1`,
`fig:Tp1`, `tight.tex`): the 4-set family $\{\{0,2,3,6\}, \{0,1,3,5\}, \{0,1,2,4\}, \{0,7\}\}$ on
`Fin 8` forms a tight intersection lattice with `{0}` cancelling ($\mu(\{0\}, \hat{1}) = 0$),
explicit Möbius values matching `fig:L4`, and both $T_1$ (`fig:T1`) and $T'_1$ (`fig:Tp1`) valid
witnessing trees over $\mathrm{NCI}(L_4)$ evaluating to $\hat{1}_{L_4}$. -/
theorem exampleL4_tight_and_witnesses :
    let S1 : Set (Fin 8) := {0, 2, 3, 6}
    let S2 : Set (Fin 8) := {0, 1, 3, 5}
    let S3 : Set (Fin 8) := {0, 1, 2, 4}
    let S4 : Set (Fin 8) := {0, 7}
    let Sad : Set (Fin 8) := {0, 3}
    let Sac : Set (Fin 8) := {0, 2}
    let Sab : Set (Fin 8) := {0, 1}
    let Sa : Set (Fin 8) := {0}
    let F : Finset (Set (Fin 8)) := {S1, S2, S3, S4}
    let T1 : DotTree (Fin 8) :=
      .disjUnion [.sdiff (.leaf S1) (.leaf Sac), .sdiff (.leaf S2) (.leaf Sad),
        .sdiff (.leaf S3) (.leaf Sab), .leaf S4]
    let Tp1 : DotTree (Fin 8) :=
      .disjUnion [.sdiff (.disjUnion [.sdiff (.disjUnion
        [.sdiff (.leaf S1) (.leaf Sac), .leaf S3]) (.leaf Sab), .leaf S4]) (.leaf Sad),
        .leaf S2]
    IsNonTrivialFamily F ∧ IsTight F ∧ Sa ∈ intersectionLatticeCarrier F ∧ Sa ∉ nci F ∧
      (∀ (h1 : S1 ∈ intersectionLatticeCarrier F) (h2 : S2 ∈ intersectionLatticeCarrier F)
        (h3 : S3 ∈ intersectionLatticeCarrier F) (h4 : S4 ∈ intersectionLatticeCarrier F)
        (h5 : Sad ∈ intersectionLatticeCarrier F) (h6 : Sac ∈ intersectionLatticeCarrier F)
        (h7 : Sab ∈ intersectionLatticeCarrier F) (h8 : Sa ∈ intersectionLatticeCarrier F),
        posetMu (⟨S1, h1⟩ : IntersectionLattice F) ⊤ = -1 ∧
        posetMu (⟨S2, h2⟩ : IntersectionLattice F) ⊤ = -1 ∧
        posetMu (⟨S3, h3⟩ : IntersectionLattice F) ⊤ = -1 ∧
        posetMu (⟨S4, h4⟩ : IntersectionLattice F) ⊤ = -1 ∧
        posetMu (⟨Sad, h5⟩ : IntersectionLattice F) ⊤ = 1 ∧
        posetMu (⟨Sac, h6⟩ : IntersectionLattice F) ⊤ = 1 ∧
        posetMu (⟨Sab, h7⟩ : IntersectionLattice F) ⊤ = 1 ∧
        posetMu (⟨Sa, h8⟩ : IntersectionLattice F) ⊤ = 0) ∧
      T1.IsValid (nci F : Set (Set (Fin 8))) ∧ T1.eval = ⋃₀ (F : Set (Set (Fin 8))) ∧
      Tp1.IsValid (nci F : Set (Set (Fin 8))) ∧ Tp1.eval = ⋃₀ (F : Set (Set (Fin 8))) := by
  intro S1 S2 S3 S4 Sad Sac Sab Sa F T1 Tp1
  have hm1 : maskToSet 8 (mL4 1) = S1 := by
    ext x; simp only [mem_maskToSet, S1, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hm2 : maskToSet 8 (mL4 2) = S2 := by
    ext x; simp only [mem_maskToSet, S2, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hm3 : maskToSet 8 (mL4 3) = S3 := by
    ext x; simp only [mem_maskToSet, S3, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hm4 : maskToSet 8 (mL4 4) = S4 := by
    ext x; simp only [mem_maskToSet, S4, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hm5 : maskToSet 8 (mL4 5) = Sad := by
    ext x; simp only [mem_maskToSet, Sad, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hm6 : maskToSet 8 (mL4 6) = Sac := by
    ext x; simp only [mem_maskToSet, Sac, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hm7 : maskToSet 8 (mL4 7) = Sab := by
    ext x; simp only [mem_maskToSet, Sab, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hm8 : maskToSet 8 (mL4 8) = Sa := by
    ext x; simp only [mem_maskToSet, Sa, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hUnion : ⋃₀ (F : Set (Set (Fin 8))) = maskToSet 8 (mL4 0) := by
    simp only [F, Finset.coe_insert, Finset.coe_singleton, Set.sUnion_insert,
      Set.sUnion_singleton, ← hm1, ← hm2, ← hm3, ← hm4, ← maskToSet_or]
    congr 1
  have hFnt : IsNonTrivialFamily F := by
    refine isNonTrivialFamily_iff.2 ⟨⟨S1, by simp [F]⟩, fun X hX heq ↦ ?_⟩
    rw [hUnion] at heq
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · have : (1 : Fin 8) ∈ S1 := heq ▸ mem_maskToSet.2 (by decide : (mL4 0).testBit 1 = true)
      simp [S1] at this
    · have : (2 : Fin 8) ∈ S2 := heq ▸ mem_maskToSet.2 (by decide : (mL4 0).testBit 2 = true)
      simp [S2] at this
    · have : (3 : Fin 8) ∈ S3 := heq ▸ mem_maskToSet.2 (by decide : (mL4 0).testBit 3 = true)
      simp [S3] at this
    · have : (1 : Fin 8) ∈ S4 := heq ▸ mem_maskToSet.2 (by decide : (mL4 0).testBit 1 = true)
      simp [S4] at this
  have hFsub : ∀ X ∈ F, ∃ i : Fin 9, maskToSet 8 (mL4 i) = X := by
    intro X hX
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · exact ⟨1, hm1⟩
    · exact ⟨2, hm2⟩
    · exact ⟨3, hm3⟩
    · exact ⟨4, hm4⟩
  have h1c : S1 ∈ intersectionLatticeCarrier F :=
    mem_intersectionLatticeCarrier_of_mem (by simp [F])
  have h2c : S2 ∈ intersectionLatticeCarrier F :=
    mem_intersectionLatticeCarrier_of_mem (by simp [F])
  have h3c : S3 ∈ intersectionLatticeCarrier F :=
    mem_intersectionLatticeCarrier_of_mem (by simp [F])
  have h4c : S4 ∈ intersectionLatticeCarrier F :=
    mem_intersectionLatticeCarrier_of_mem (by simp [F])
  have h5c : Sad ∈ intersectionLatticeCarrier F := by
    have heq : S1 ∩ S2 = Sad := by rw [← hm1, ← hm2, ← hm5, ← maskToSet_and]; rfl
    rw [← heq]; exact inter_mem_intersectionLatticeCarrier h1c h2c
  have h6c : Sac ∈ intersectionLatticeCarrier F := by
    have heq : S1 ∩ S3 = Sac := by rw [← hm1, ← hm3, ← hm6, ← maskToSet_and]; rfl
    rw [← heq]; exact inter_mem_intersectionLatticeCarrier h1c h3c
  have h7c : Sab ∈ intersectionLatticeCarrier F := by
    have heq : S2 ∩ S3 = Sab := by rw [← hm2, ← hm3, ← hm7, ← maskToSet_and]; rfl
    rw [← heq]; exact inter_mem_intersectionLatticeCarrier h2c h3c
  have h8c : Sa ∈ intersectionLatticeCarrier F := by
    have heq : S1 ∩ S4 = Sa := by rw [← hm1, ← hm4, ← hm8, ← maskToSet_and]; rfl
    rw [← heq]; exact inter_mem_intersectionLatticeCarrier h1c h4c
  have hreach : ∀ i : Fin 9, maskToSet 8 (mL4 i) ∈ intersectionLatticeCarrier F := by
    intro i; fin_cases i
    · change maskToSet 8 (mL4 0) ∈ _
      rw [← hUnion]; exact sUnion_mem_intersectionLatticeCarrier F
    · exact hm1.symm ▸ h1c
    · exact hm2.symm ▸ h2c
    · exact hm3.symm ▸ h3c
    · exact hm4.symm ▸ h4c
    · exact hm5.symm ▸ h5c
    · exact hm6.symm ▸ h6c
    · exact hm7.symm ▸ h7c
    · exact hm8.symm ▸ h8c
  let e := orderIsoBitPoset mL4 mL4_inj mL4_bnd F 0 hUnion hFsub mL4_closed hreach
  have he_top : e ⊤ = ⟨0⟩ :=
    orderIsoBitPoset_top hUnion hFsub mL4_closed hreach (fun i ↦ by fin_cases i <;> decide)
  have he_idx : ∀ (i : Fin 9) (hi : maskToSet 8 (mL4 i) ∈ intersectionLatticeCarrier F),
      e ⟨maskToSet 8 (mL4 i), hi⟩ = ⟨i⟩ :=
    orderIsoBitPoset_apply_idx hUnion hFsub mL4_closed hreach
  let P := BitPoset mL4 mL4_inj
  let topP : P := ⟨0⟩
  have hmu1 : posetMu (⟨1⟩ : P) topP = -1 := bitPoset_posetMu_eq_neg_one (by decide) (by decide)
  have hmu2 : posetMu (⟨2⟩ : P) topP = -1 := bitPoset_posetMu_eq_neg_one (by decide) (by decide)
  have hmu3 : posetMu (⟨3⟩ : P) topP = -1 := bitPoset_posetMu_eq_neg_one (by decide) (by decide)
  have hmu4 : posetMu (⟨4⟩ : P) topP = -1 := bitPoset_posetMu_eq_neg_one (by decide) (by decide)
  have hmu5 : posetMu (⟨5⟩ : P) topP = 1 := by
    have h := bitPoset_posetMu_eq_neg_sum (x := (⟨5⟩ : P)) (topP := topP)
      (s := {⟨1⟩, ⟨2⟩}) (by decide) (by decide) (by decide)
    rw [h, Finset.sum_pair (by decide), hmu1, hmu2]
    norm_num
  have hmu6 : posetMu (⟨6⟩ : P) topP = 1 := by
    have h := bitPoset_posetMu_eq_neg_sum (x := (⟨6⟩ : P)) (topP := topP)
      (s := {⟨1⟩, ⟨3⟩}) (by decide) (by decide) (by decide)
    rw [h, Finset.sum_pair (by decide), hmu1, hmu3]
    norm_num
  have hmu7 : posetMu (⟨7⟩ : P) topP = 1 := by
    have h := bitPoset_posetMu_eq_neg_sum (x := (⟨7⟩ : P)) (topP := topP)
      (s := {⟨2⟩, ⟨3⟩}) (by decide) (by decide) (by decide)
    rw [h, Finset.sum_pair (by decide), hmu2, hmu3]
    norm_num
  have hmu8 : posetMu (⟨8⟩ : P) topP = 0 := by
    have h := bitPoset_posetMu_eq_neg_sum (x := (⟨8⟩ : P)) (topP := topP)
      (s := {⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩, ⟨6⟩, ⟨7⟩}) (by decide) (by decide) (by decide)
    rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      hmu1, hmu2, hmu3, hmu4, hmu5, hmu6, hmu7]
    norm_num
  have hmu_eq : ∀ (i : Fin 9) (hi : maskToSet 8 (mL4 i) ∈ intersectionLatticeCarrier F),
      posetMu (⟨maskToSet 8 (mL4 i), hi⟩ : IntersectionLattice F) ⊤ = posetMu (⟨i⟩ : P) topP :=
    fun i hi ↦ by rw [← posetMu_orderIso_map e, he_idx i hi, he_top]
  have h8not : Sa ∉ nci F := by
    intro hmem
    obtain ⟨hcar, _, hne⟩ := mem_nci_iff.1 hmem
    rw [← hm8] at hcar
    exact hne (by simpa [hm8] using (hmu_eq 8 hcar).trans hmu8)
  have h_nci : ∀ (i : Fin 9) (hi : maskToSet 8 (mL4 i) ∈ intersectionLatticeCarrier F),
      i ≠ 0 → posetMu (⟨i⟩ : P) topP ≠ 0 → maskToSet 8 (mL4 i) ∈ nci F := by
    intro i hi hne0 hne
    refine mem_nci_iff.2 ⟨hi, fun heq ↦ hne0 ?_, by rwa [hmu_eq i hi]⟩
    have hL : (⟨maskToSet 8 (mL4 i), hi⟩ : IntersectionLattice F) = ⊤ := Subtype.ext heq
    have hR := congrArg e hL
    rw [he_idx i hi, he_top] at hR
    exact congrArg BitPoset.idx hR
  have h1n : maskToSet 8 (mL4 1) ∈ (nci F : Set (Set (Fin 8))) :=
    h_nci 1 (hm1.symm ▸ h1c) (by decide) (by rw [hmu1]; norm_num)
  have h2n : maskToSet 8 (mL4 2) ∈ (nci F : Set (Set (Fin 8))) :=
    h_nci 2 (hm2.symm ▸ h2c) (by decide) (by rw [hmu2]; norm_num)
  have h3n : maskToSet 8 (mL4 3) ∈ (nci F : Set (Set (Fin 8))) :=
    h_nci 3 (hm3.symm ▸ h3c) (by decide) (by rw [hmu3]; norm_num)
  have h4n : maskToSet 8 (mL4 4) ∈ (nci F : Set (Set (Fin 8))) :=
    h_nci 4 (hm4.symm ▸ h4c) (by decide) (by rw [hmu4]; norm_num)
  have h5n : maskToSet 8 (mL4 5) ∈ (nci F : Set (Set (Fin 8))) :=
    h_nci 5 (hm5.symm ▸ h5c) (by decide) (by rw [hmu5]; norm_num)
  have h6n : maskToSet 8 (mL4 6) ∈ (nci F : Set (Set (Fin 8))) :=
    h_nci 6 (hm6.symm ▸ h6c) (by decide) (by rw [hmu6]; norm_num)
  have h7n : maskToSet 8 (mL4 7) ∈ (nci F : Set (Set (Fin 8))) :=
    h_nci 7 (hm7.symm ▸ h7c) (by decide) (by rw [hmu7]; norm_num)
  have htight : IsTight F := by
    let repIdx : Fin 8 → Fin 9
      | 0 => 8 | 1 => 7 | 2 => 6 | 3 => 5 | 4 => 3 | 5 => 2 | 6 => 1 | 7 => 4
    have hmin_pt : ∀ x : Fin 8, minContaining F x = e.symm ⟨repIdx x⟩ := by
      intro x
      have hx : x ∈ ⋃₀ (F : Set (Set (Fin 8))) := by
        rw [hUnion]; simp only [mem_maskToSet]; fin_cases x <;> decide
      apply e.injective
      rw [e.apply_symm_apply]
      have hle : e (minContaining F x) ≤ ⟨repIdx x⟩ := by
        rw [← he_idx (repIdx x) (hreach _)]
        apply e.monotone
        rw [minContaining_le_iff hx]
        change x ∈ maskToSet 8 (mL4 (repIdx x))
        simp only [mem_maskToSet]
        fin_cases x <;> decide
      have hmem_x : x ∈ (minContaining F x).1 := mem_minContaining hx
      have he_eq : maskToSet 8 (mL4 (e (minContaining F x)).idx) = (minContaining F x).1 := by
        rw [← orderIsoBitPoset_symm_val (hbnd := mL4_bnd) hUnion hFsub mL4_closed hreach
          (e (minContaining F x))]
        exact congrArg Subtype.val (e.symm_apply_apply _)
      rw [← he_eq] at hmem_x
      have hmem_bit : (mL4 (e (minContaining F x)).idx).testBit x.1 = true :=
        mem_maskToSet.1 hmem_x
      have hne0 : (e (minContaining F x)).idx ≠ 0 := by
        intro h0
        apply minContaining_ne_top hFnt hx
        apply e.injective
        rw [he_top]
        exact congrArg BitPoset.mk h0
      cases hp : e (minContaining F x) with
      | mk j =>
          rw [hp] at hle hmem_bit hne0
          rw [bitPoset_le_iff] at hle
          dsimp only at hle hmem_bit hne0 ⊢
          fin_cases x <;> fin_cases j <;> revert hle hmem_bit hne0 <;> decide
    rw [isTight_def]
    intro U hUne
    have hne0 : (e U).idx ≠ 0 := fun h0 ↦
      hUne (e.injective (he_top ▸ congrArg BitPoset.mk h0))
    have hcases : ∃ x : Fin 8, repIdx x = (e U).idx := by
      cases hp : e U with
      | mk j =>
          rw [hp] at hne0
          dsimp only at hne0 ⊢
          fin_cases j
          · exact absurd rfl hne0
          · exact ⟨6, rfl⟩
          · exact ⟨5, rfl⟩
          · exact ⟨4, rfl⟩
          · exact ⟨7, rfl⟩
          · exact ⟨3, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨0, rfl⟩
    obtain ⟨x, hrx⟩ := hcases
    have hxU : x ∈ ⋃₀ (F : Set (Set (Fin 8))) := by
      rw [hUnion]; simp only [mem_maskToSet]; fin_cases x <;> decide
    refine ⟨x, mem_minFiber.2 ⟨hxU, ?_⟩, fun y hy ↦ ?_⟩
    · rw [hmin_pt x, hrx, e.symm_apply_apply]
    · have hmy := (mem_minFiber.1 hy).2
      rw [hmin_pt y] at hmy
      have heq := congrArg e hmy
      rw [e.apply_symm_apply] at heq
      have hrx2 : repIdx y = repIdx x := (congrArg BitPoset.idx heq).trans hrx.symm
      fin_cases x <;> fin_cases y <;> revert hrx2 <;> decide
  have hT1 : T1.IsValid (nci F : Set (Set (Fin 8))) ∧ T1.eval = ⋃₀ (F : Set (Set (Fin 8))) := by
    dsimp only [T1]
    rw [← hm1, ← hm6, ← hm2, ← hm5, ← hm3, ← hm7, ← hm4, hUnion]
    have s1 := isValid_sdiff_mask ((DotTree.isValid_leaf _ _).2 h1n)
      (DotTree.eval_leaf _) h6n (by decide)
    have s2 := isValid_sdiff_mask ((DotTree.isValid_leaf _ _).2 h2n)
      (DotTree.eval_leaf _) h5n (by decide)
    have s3 := isValid_sdiff_mask ((DotTree.isValid_leaf _ _).2 h3n)
      (DotTree.eval_leaf _) h7n (by decide)
    refine ⟨?_, ?_⟩
    · rw [DotTree.isValid_disjUnion]
      refine ⟨fun t ht ↦ ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl
        · exact s1.1
        · exact s2.1
        · exact s3.1
        · exact (DotTree.isValid_leaf _ _).2 h4n
      · simp only [List.map_cons, List.map_nil, s1.2, s2.2, s3.2, DotTree.eval_leaf,
          List.pairwise_cons, List.Pairwise.nil, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, forall_const, and_true]
        refine ⟨⟨maskToSet_disjoint_of_and (by decide), maskToSet_disjoint_of_and (by decide),
            maskToSet_disjoint_of_and (by decide)⟩,
          ⟨maskToSet_disjoint_of_and (by decide), maskToSet_disjoint_of_and (by decide)⟩,
          maskToSet_disjoint_of_and (by decide)⟩
    · simp only [DotTree.eval_disjUnion, List.map_cons, List.map_nil, List.foldr_cons,
        List.foldr_nil, Set.union_empty, s1.2, s2.2, s3.2, DotTree.eval_leaf, ← maskToSet_or]
      congr 1
  have hTp1 : Tp1.IsValid (nci F : Set (Set (Fin 8))) ∧
      Tp1.eval = ⋃₀ (F : Set (Set (Fin 8))) := by
    dsimp only [Tp1]
    rw [← hm1, ← hm6, ← hm3, ← hm7, ← hm4, ← hm5, ← hm2, hUnion]
    have s1 := isValid_sdiff_mask_num 72 ((DotTree.isValid_leaf _ _).2 h1n)
      (DotTree.eval_leaf _) h6n (by decide) (by decide)
    have s2 := isValid_pair_mask_num 95 s1.1 s1.2 h3n (by decide) (by decide)
    have s3 := isValid_sdiff_mask_num 92 s2.1 s2.2 h7n (by decide) (by decide)
    have s4 := isValid_pair_mask_num 221 s3.1 s3.2 h4n (by decide) (by decide)
    have s5 := isValid_sdiff_mask_num 212 s4.1 s4.2 h5n (by decide) (by decide)
    have s6 := isValid_pair_mask_num (mL4 0) s5.1 s5.2 h2n (by decide) (by decide)
    exact s6
  have hmus : ∀ (h1 : S1 ∈ intersectionLatticeCarrier F) (h2 : S2 ∈ intersectionLatticeCarrier F)
      (h3 : S3 ∈ intersectionLatticeCarrier F) (h4 : S4 ∈ intersectionLatticeCarrier F)
      (h5 : Sad ∈ intersectionLatticeCarrier F) (h6 : Sac ∈ intersectionLatticeCarrier F)
      (h7 : Sab ∈ intersectionLatticeCarrier F) (h8 : Sa ∈ intersectionLatticeCarrier F),
      posetMu (⟨S1, h1⟩ : IntersectionLattice F) ⊤ = -1 ∧
      posetMu (⟨S2, h2⟩ : IntersectionLattice F) ⊤ = -1 ∧
      posetMu (⟨S3, h3⟩ : IntersectionLattice F) ⊤ = -1 ∧
      posetMu (⟨S4, h4⟩ : IntersectionLattice F) ⊤ = -1 ∧
      posetMu (⟨Sad, h5⟩ : IntersectionLattice F) ⊤ = 1 ∧
      posetMu (⟨Sac, h6⟩ : IntersectionLattice F) ⊤ = 1 ∧
      posetMu (⟨Sab, h7⟩ : IntersectionLattice F) ⊤ = 1 ∧
      posetMu (⟨Sa, h8⟩ : IntersectionLattice F) ⊤ = 0 := by
    intro h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨by simpa [hm1, hmu1] using hmu_eq 1 (hm1.symm ▸ h1),
      by simpa [hm2, hmu2] using hmu_eq 2 (hm2.symm ▸ h2),
      by simpa [hm3, hmu3] using hmu_eq 3 (hm3.symm ▸ h3),
      by simpa [hm4, hmu4] using hmu_eq 4 (hm4.symm ▸ h4),
      by simpa [hm5, hmu5] using hmu_eq 5 (hm5.symm ▸ h5),
      by simpa [hm6, hmu6] using hmu_eq 6 (hm6.symm ▸ h6),
      by simpa [hm7, hmu7] using hmu_eq 7 (hm7.symm ▸ h7),
      by simpa [hm8, hmu8] using hmu_eq 8 (hm8.symm ▸ h8)⟩
  exact ⟨hFnt, htight, h8c, h8not, hmus, hT1.1, hT1.2, hTp1.1, hTp1.2⟩

private def mL3 : Fin 9 → ℕ
  | 0 => 15
  | 1 => 3
  | 2 => 5
  | 3 => 6
  | 4 => 8
  | 5 => 1
  | 6 => 2
  | 7 => 4
  | 8 => 0

private theorem mL3_inj : Function.Injective mL3 := by
  intro a b h; fin_cases a <;> fin_cases b <;> revert h <;> decide

private theorem mL3_bnd : ∀ i, mL3 i < 2 ^ 4 := by
  intro i; fin_cases i <;> decide

private theorem mL3_closed : ∀ i j : Fin 9, ∃ r : Fin 9, mL3 r = mL3 i &&& mL3 j := by
  have h : (List.finRange 9).all (fun i ↦ (List.finRange 9).all fun j ↦
      (List.finRange 9).any fun r ↦ mL3 r == (mL3 i &&& mL3 j)) = true := by decide
  intro i j
  have hi := List.all_eq_true.1 h i (List.mem_finRange i)
  have hj := List.all_eq_true.1 hi j (List.mem_finRange j)
  obtain ⟨r, _, hr⟩ := List.any_eq_true.1 hj
  exact ⟨r, eq_of_beq hr⟩

/-- **Example `tight.tex` lines 111–127 (`L_3 ≃ L_4` and tree `T_2`)**: the intersection
lattices $L_3$ and $L_4$ admit an order isomorphism sending $\{1\} \mapsto \{0,2\}$ and
$\{2\} \mapsto \{0,1\}$, pulling back $T'_1$ yields the valid witnessing tree $T_2$ (`fig:T2`) for
$\hat{1}_{L_3} \in \bullet(\mathrm{NCI}(L_3))$, whereas `{1} ∪̇ {2}` translates along the
isomorphism to the non-disjoint sets `{0,2}` and `{0,1}` in $L_4$. -/
theorem exampleL3_orderIso_L4_and_treeT2 :
    let F3 : Finset (Set (Fin 4)) := {{0, 1}, {0, 2}, {1, 2}, {3}}
    let F4 : Finset (Set (Fin 8)) := {{0, 2, 3, 6}, {0, 1, 3, 5}, {0, 1, 2, 4}, {0, 7}}
    let T2 : DotTree (Fin 4) :=
      .disjUnion [.sdiff (.disjUnion [.sdiff (.disjUnion
        [.sdiff (.leaf {0, 1}) (.leaf {1}), .leaf {1, 2}]) (.leaf {2}), .leaf {3}]) (.leaf {0}),
        .leaf {0, 2}]
    ∃ e : IntersectionLattice F3 ≃o IntersectionLattice F4,
      (∀ (h1 : ({1} : Set (Fin 4)) ∈ intersectionLatticeCarrier F3)
        (h2 : ({2} : Set (Fin 4)) ∈ intersectionLatticeCarrier F3),
        (e ⟨{1}, h1⟩).1 = ({0, 2} : Set (Fin 8)) ∧
        (e ⟨{2}, h2⟩).1 = ({0, 1} : Set (Fin 8))) ∧
      T2.IsValid (nci F3 : Set (Set (Fin 4))) ∧ T2.eval = ⋃₀ (F3 : Set (Set (Fin 4))) ∧
      ¬ Disjoint ({0, 2} : Set (Fin 8)) {0, 1} := by
  intro F3 F4 T2
  have hm1 : maskToSet 4 (mL3 1) = ({0, 1} : Set (Fin 4)) := by
    ext x; simp only [mem_maskToSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hm2 : maskToSet 4 (mL3 2) = ({0, 2} : Set (Fin 4)) := by
    ext x; simp only [mem_maskToSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hm3 : maskToSet 4 (mL3 3) = ({1, 2} : Set (Fin 4)) := by
    ext x; simp only [mem_maskToSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hm4 : maskToSet 4 (mL3 4) = ({3} : Set (Fin 4)) := by
    ext x; simp only [mem_maskToSet, Set.mem_singleton_iff]; fin_cases x <;> decide
  have hm5 : maskToSet 4 (mL3 5) = ({0} : Set (Fin 4)) := by
    ext x; simp only [mem_maskToSet, Set.mem_singleton_iff]; fin_cases x <;> decide
  have hm6 : maskToSet 4 (mL3 6) = ({1} : Set (Fin 4)) := by
    ext x; simp only [mem_maskToSet, Set.mem_singleton_iff]; fin_cases x <;> decide
  have hm7 : maskToSet 4 (mL3 7) = ({2} : Set (Fin 4)) := by
    ext x; simp only [mem_maskToSet, Set.mem_singleton_iff]; fin_cases x <;> decide
  have hm4_1 : maskToSet 8 (mL4 1) = ({0, 2, 3, 6} : Set (Fin 8)) := by
    ext x; simp only [mem_maskToSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hm4_2 : maskToSet 8 (mL4 2) = ({0, 1, 3, 5} : Set (Fin 8)) := by
    ext x; simp only [mem_maskToSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hm4_3 : maskToSet 8 (mL4 3) = ({0, 1, 2, 4} : Set (Fin 8)) := by
    ext x; simp only [mem_maskToSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hm4_4 : maskToSet 8 (mL4 4) = ({0, 7} : Set (Fin 8)) := by
    ext x; simp only [mem_maskToSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hm4_6 : maskToSet 8 (mL4 6) = ({0, 2} : Set (Fin 8)) := by
    ext x; simp only [mem_maskToSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hm4_7 : maskToSet 8 (mL4 7) = ({0, 1} : Set (Fin 8)) := by
    ext x; simp only [mem_maskToSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hF3_eq : F3 = {maskToSet 4 (mL3 1), maskToSet 4 (mL3 2),
      maskToSet 4 (mL3 3), maskToSet 4 (mL3 4)} := by
    rw [hm1, hm2, hm3, hm4]
  have hF4_eq : F4 = {maskToSet 8 (mL4 1), maskToSet 8 (mL4 2),
      maskToSet 8 (mL4 3), maskToSet 8 (mL4 4)} := by
    rw [hm4_1, hm4_2, hm4_3, hm4_4]
  have hU3 : ⋃₀ (F3 : Set (Set (Fin 4))) = maskToSet 4 (mL3 0) := by
    simp only [hF3_eq, Finset.coe_insert, Finset.coe_singleton, Set.sUnion_insert,
      Set.sUnion_singleton, ← maskToSet_or]
    congr 1
  have hU4 : ⋃₀ (F4 : Set (Set (Fin 8))) = maskToSet 8 (mL4 0) := by
    simp only [hF4_eq, Finset.coe_insert, Finset.coe_singleton, Set.sUnion_insert,
      Set.sUnion_singleton, ← maskToSet_or]
    congr 1
  have hF3sub : ∀ X ∈ F3, ∃ i : Fin 9, maskToSet 4 (mL3 i) = X := by
    intro X hX; rw [hF3_eq] at hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
  have hF4sub : ∀ X ∈ F4, ∃ i : Fin 9, maskToSet 8 (mL4 i) = X := by
    intro X hX; rw [hF4_eq] at hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
  have h1c3 : maskToSet 4 (mL3 1) ∈ intersectionLatticeCarrier F3 :=
    mem_intersectionLatticeCarrier_of_mem (by rw [hF3_eq]; simp)
  have h2c3 : maskToSet 4 (mL3 2) ∈ intersectionLatticeCarrier F3 :=
    mem_intersectionLatticeCarrier_of_mem (by rw [hF3_eq]; simp)
  have h3c3 : maskToSet 4 (mL3 3) ∈ intersectionLatticeCarrier F3 :=
    mem_intersectionLatticeCarrier_of_mem (by rw [hF3_eq]; simp)
  have h4c3 : maskToSet 4 (mL3 4) ∈ intersectionLatticeCarrier F3 :=
    mem_intersectionLatticeCarrier_of_mem (by rw [hF3_eq]; simp)
  have h5c3 : maskToSet 4 (mL3 5) ∈ intersectionLatticeCarrier F3 := by
    have heq : maskToSet 4 (mL3 1) ∩ maskToSet 4 (mL3 2) = maskToSet 4 (mL3 5) := by
      rw [← maskToSet_and]; rfl
    rw [← heq]; exact inter_mem_intersectionLatticeCarrier h1c3 h2c3
  have h6c3 : maskToSet 4 (mL3 6) ∈ intersectionLatticeCarrier F3 := by
    have heq : maskToSet 4 (mL3 1) ∩ maskToSet 4 (mL3 3) = maskToSet 4 (mL3 6) := by
      rw [← maskToSet_and]; rfl
    rw [← heq]; exact inter_mem_intersectionLatticeCarrier h1c3 h3c3
  have h7c3 : maskToSet 4 (mL3 7) ∈ intersectionLatticeCarrier F3 := by
    have heq : maskToSet 4 (mL3 2) ∩ maskToSet 4 (mL3 3) = maskToSet 4 (mL3 7) := by
      rw [← maskToSet_and]; rfl
    rw [← heq]; exact inter_mem_intersectionLatticeCarrier h2c3 h3c3
  have h8c3 : maskToSet 4 (mL3 8) ∈ intersectionLatticeCarrier F3 := by
    have heq : maskToSet 4 (mL3 1) ∩ maskToSet 4 (mL3 4) = maskToSet 4 (mL3 8) := by
      rw [← maskToSet_and]; rfl
    rw [← heq]; exact inter_mem_intersectionLatticeCarrier h1c3 h4c3
  have hreach3 : ∀ i : Fin 9, maskToSet 4 (mL3 i) ∈ intersectionLatticeCarrier F3 := by
    intro i; fin_cases i
    · change maskToSet 4 (mL3 0) ∈ _
      rw [← hU3]; exact sUnion_mem_intersectionLatticeCarrier F3
    · exact h1c3
    · exact h2c3
    · exact h3c3
    · exact h4c3
    · exact h5c3
    · exact h6c3
    · exact h7c3
    · exact h8c3
  have h1c4 : maskToSet 8 (mL4 1) ∈ intersectionLatticeCarrier F4 :=
    mem_intersectionLatticeCarrier_of_mem (by rw [hF4_eq]; simp)
  have h2c4 : maskToSet 8 (mL4 2) ∈ intersectionLatticeCarrier F4 :=
    mem_intersectionLatticeCarrier_of_mem (by rw [hF4_eq]; simp)
  have h3c4 : maskToSet 8 (mL4 3) ∈ intersectionLatticeCarrier F4 :=
    mem_intersectionLatticeCarrier_of_mem (by rw [hF4_eq]; simp)
  have h4c4 : maskToSet 8 (mL4 4) ∈ intersectionLatticeCarrier F4 :=
    mem_intersectionLatticeCarrier_of_mem (by rw [hF4_eq]; simp)
  have h5c4 : maskToSet 8 (mL4 5) ∈ intersectionLatticeCarrier F4 := by
    have heq : maskToSet 8 (mL4 1) ∩ maskToSet 8 (mL4 2) = maskToSet 8 (mL4 5) := by
      rw [← maskToSet_and]; rfl
    rw [← heq]; exact inter_mem_intersectionLatticeCarrier h1c4 h2c4
  have h6c4 : maskToSet 8 (mL4 6) ∈ intersectionLatticeCarrier F4 := by
    have heq : maskToSet 8 (mL4 1) ∩ maskToSet 8 (mL4 3) = maskToSet 8 (mL4 6) := by
      rw [← maskToSet_and]; rfl
    rw [← heq]; exact inter_mem_intersectionLatticeCarrier h1c4 h3c4
  have h7c4 : maskToSet 8 (mL4 7) ∈ intersectionLatticeCarrier F4 := by
    have heq : maskToSet 8 (mL4 2) ∩ maskToSet 8 (mL4 3) = maskToSet 8 (mL4 7) := by
      rw [← maskToSet_and]; rfl
    rw [← heq]; exact inter_mem_intersectionLatticeCarrier h2c4 h3c4
  have h8c4 : maskToSet 8 (mL4 8) ∈ intersectionLatticeCarrier F4 := by
    have heq : maskToSet 8 (mL4 1) ∩ maskToSet 8 (mL4 4) = maskToSet 8 (mL4 8) := by
      rw [← maskToSet_and]; rfl
    rw [← heq]; exact inter_mem_intersectionLatticeCarrier h1c4 h4c4
  have hreach4 : ∀ i : Fin 9, maskToSet 8 (mL4 i) ∈ intersectionLatticeCarrier F4 := by
    intro i; fin_cases i
    · change maskToSet 8 (mL4 0) ∈ _
      rw [← hU4]; exact sUnion_mem_intersectionLatticeCarrier F4
    · exact h1c4
    · exact h2c4
    · exact h3c4
    · exact h4c4
    · exact h5c4
    · exact h6c4
    · exact h7c4
    · exact h8c4
  let e3 := orderIsoBitPoset mL3 mL3_inj mL3_bnd F3 0 hU3 hF3sub mL3_closed hreach3
  let e4 := orderIsoBitPoset mL4 mL4_inj mL4_bnd F4 0 hU4 hF4sub mL4_closed hreach4
  let eBit : BitPoset mL3 mL3_inj ≃o BitPoset mL4 mL4_inj :=
    { toFun := fun a ↦ ⟨a.idx⟩
      invFun := fun a ↦ ⟨a.idx⟩
      left_inv := fun ⟨_⟩ ↦ rfl
      right_inv := fun ⟨_⟩ ↦ rfl
      map_rel_iff' := by
        intro a b
        cases a with | mk i => cases b with | mk j =>
        change (mL4 i &&& mL4 j) = mL4 i ↔ (mL3 i &&& mL3 j) = mL3 i
        fin_cases i <;> fin_cases j <;> decide }
  let e34 : IntersectionLattice F3 ≃o IntersectionLattice F4 := (e3.trans eBit).trans e4.symm
  have he3_top : e3 ⊤ = ⟨0⟩ :=
    orderIsoBitPoset_top hU3 hF3sub mL3_closed hreach3 (fun i ↦ by fin_cases i <;> decide)
  have he3_idx : ∀ (i : Fin 9) (hi : maskToSet 4 (mL3 i) ∈ intersectionLatticeCarrier F3),
      e3 ⟨maskToSet 4 (mL3 i), hi⟩ = ⟨i⟩ :=
    orderIsoBitPoset_apply_idx hU3 hF3sub mL3_closed hreach3
  let P3 := BitPoset mL3 mL3_inj
  let topP3 : P3 := ⟨0⟩
  have hmu1 : posetMu (⟨1⟩ : P3) topP3 = -1 := bitPoset_posetMu_eq_neg_one (by decide) (by decide)
  have hmu2 : posetMu (⟨2⟩ : P3) topP3 = -1 := bitPoset_posetMu_eq_neg_one (by decide) (by decide)
  have hmu3 : posetMu (⟨3⟩ : P3) topP3 = -1 := bitPoset_posetMu_eq_neg_one (by decide) (by decide)
  have hmu4 : posetMu (⟨4⟩ : P3) topP3 = -1 := bitPoset_posetMu_eq_neg_one (by decide) (by decide)
  have hmu5 : posetMu (⟨5⟩ : P3) topP3 = 1 := by
    have h := bitPoset_posetMu_eq_neg_sum (x := (⟨5⟩ : P3)) (topP := topP3)
      (s := {⟨1⟩, ⟨2⟩}) (by decide) (by decide) (by decide)
    rw [h, Finset.sum_pair (by decide), hmu1, hmu2]
    norm_num
  have hmu6 : posetMu (⟨6⟩ : P3) topP3 = 1 := by
    have h := bitPoset_posetMu_eq_neg_sum (x := (⟨6⟩ : P3)) (topP := topP3)
      (s := {⟨1⟩, ⟨3⟩}) (by decide) (by decide) (by decide)
    rw [h, Finset.sum_pair (by decide), hmu1, hmu3]
    norm_num
  have hmu7 : posetMu (⟨7⟩ : P3) topP3 = 1 := by
    have h := bitPoset_posetMu_eq_neg_sum (x := (⟨7⟩ : P3)) (topP := topP3)
      (s := {⟨2⟩, ⟨3⟩}) (by decide) (by decide) (by decide)
    rw [h, Finset.sum_pair (by decide), hmu2, hmu3]
    norm_num
  have h_nci : ∀ (i : Fin 9) (hi : maskToSet 4 (mL3 i) ∈ intersectionLatticeCarrier F3),
      i ≠ 0 → posetMu (⟨i⟩ : P3) topP3 ≠ 0 → maskToSet 4 (mL3 i) ∈ nci F3 := by
    intro i hi hne0 hne
    refine mem_nci_iff.2 ⟨hi, fun heq ↦ hne0 ?_, ?_⟩
    · have hL : (⟨maskToSet 4 (mL3 i), hi⟩ : IntersectionLattice F3) = ⊤ := Subtype.ext heq
      have hR := congrArg e3 hL
      rw [he3_idx i hi, he3_top] at hR
      exact congrArg BitPoset.idx hR
    · rw [← posetMu_orderIso_map e3, he3_idx i hi, he3_top]
      exact hne
  have hn1 : maskToSet 4 (mL3 1) ∈ (nci F3 : Set (Set (Fin 4))) :=
    h_nci 1 h1c3 (by decide) (by rw [hmu1]; norm_num)
  have hn2 : maskToSet 4 (mL3 2) ∈ (nci F3 : Set (Set (Fin 4))) :=
    h_nci 2 h2c3 (by decide) (by rw [hmu2]; norm_num)
  have hn3 : maskToSet 4 (mL3 3) ∈ (nci F3 : Set (Set (Fin 4))) :=
    h_nci 3 h3c3 (by decide) (by rw [hmu3]; norm_num)
  have hn4 : maskToSet 4 (mL3 4) ∈ (nci F3 : Set (Set (Fin 4))) :=
    h_nci 4 h4c3 (by decide) (by rw [hmu4]; norm_num)
  have hn5 : maskToSet 4 (mL3 5) ∈ (nci F3 : Set (Set (Fin 4))) :=
    h_nci 5 h5c3 (by decide) (by rw [hmu5]; norm_num)
  have hn6 : maskToSet 4 (mL3 6) ∈ (nci F3 : Set (Set (Fin 4))) :=
    h_nci 6 h6c3 (by decide) (by rw [hmu6]; norm_num)
  have hn7 : maskToSet 4 (mL3 7) ∈ (nci F3 : Set (Set (Fin 4))) :=
    h_nci 7 h7c3 (by decide) (by rw [hmu7]; norm_num)
  have hT2 : T2.IsValid (nci F3 : Set (Set (Fin 4))) ∧
      T2.eval = ⋃₀ (F3 : Set (Set (Fin 4))) := by
    dsimp only [T2]
    rw [← hm1, ← hm2, ← hm3, ← hm4, ← hm5, ← hm6, ← hm7, hU3]
    have s1 := isValid_sdiff_mask_num 1 ((DotTree.isValid_leaf _ _).2 hn1)
      (DotTree.eval_leaf _) hn6 (by decide) (by decide)
    have s2 := isValid_pair_mask_num 7 s1.1 s1.2 hn3 (by decide) (by decide)
    have s3 := isValid_sdiff_mask_num 3 s2.1 s2.2 hn7 (by decide) (by decide)
    have s4 := isValid_pair_mask_num 11 s3.1 s3.2 hn4 (by decide) (by decide)
    have s5 := isValid_sdiff_mask_num 10 s4.1 s4.2 hn5 (by decide) (by decide)
    have s6 := isValid_pair_mask_num (mL3 0) s5.1 s5.2 hn2 (by decide) (by decide)
    exact s6
  have he_map : ∀ (h1 : ({1} : Set (Fin 4)) ∈ intersectionLatticeCarrier F3)
      (h2 : ({2} : Set (Fin 4)) ∈ intersectionLatticeCarrier F3),
      (e34 ⟨{1}, h1⟩).1 = ({0, 2} : Set (Fin 8)) ∧
      (e34 ⟨{2}, h2⟩).1 = ({0, 1} : Set (Fin 8)) := by
    intro h1 h2
    have hm1' : (⟨{1}, h1⟩ : IntersectionLattice F3) = ⟨maskToSet 4 (mL3 6), h6c3⟩ :=
      Subtype.ext hm6.symm
    have hm2' : (⟨{2}, h2⟩ : IntersectionLattice F3) = ⟨maskToSet 4 (mL3 7), h7c3⟩ :=
      Subtype.ext hm7.symm
    constructor
    · rw [hm1']
      change (e4.symm (eBit (e3 ⟨maskToSet 4 (mL3 6), h6c3⟩))).1 = _
      rw [he3_idx 6 h6c3]
      change (e4.symm ⟨6⟩).1 = _
      rw [orderIsoBitPoset_symm_val]
      exact hm4_6
    · rw [hm2']
      change (e4.symm (eBit (e3 ⟨maskToSet 4 (mL3 7), h7c3⟩))).1 = _
      rw [he3_idx 7 h7c3]
      change (e4.symm ⟨7⟩).1 = _
      rw [orderIsoBitPoset_symm_val]
      exact hm4_7
  have hnotdisj : ¬ Disjoint ({0, 2} : Set (Fin 8)) {0, 1} := by
    intro hdisj
    exact Set.disjoint_left.mp hdisj (by simp : (0 : Fin 8) ∈ _) (by simp)
  exact ⟨e34, he_map, hT2.1, hT2.2, hnotdisj⟩

end

end Papers.arxiv_2401_16210
