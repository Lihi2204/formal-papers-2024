module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan D. Farley, Murali K. Srinivasan,
   "Subspaces, subsets, and Motzkin paths", arXiv:2407.06559, https://arxiv.org/abs/2407.06559,
   DOI: https://doi.org/10.1016/j.ejc.2025.104173. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06559.BianeMap
public import Papers.arxiv_2407_06559.MotzkinWeight
public import Papers.arxiv_2407_06559.MultiColumnOps
public import Papers.arxiv_2407_06559.PrimaryCountDown

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Symmetric Boolean Decomposition and Explicit Symmetric Chain Decomposition

Formalization of the symmetric Boolean decomposition (SBD) of `Submodule F (Fin n → F)`,
Theorems 3.13 and 1.2, the poset-theoretic proof of Theorem 1.1, and the explicit symmetric chain
decomposition (SCD) algorithm from Sections 1 and 3 of Jonathan D. Farley and Murali K. Srinivasan,
*"Subspaces, subsets, and Motzkin paths"* (`arXiv:2407.06559`).

## Main declarations

- **Rank function**: `subspaceRank`, `subspaceRank_def`, `isRankFunction_subspaceRank`,
  `subspaceRank_primary`, `card_setCols_eq`, `subspaceRank_insSet_setCols`.
- **Theorem 3.13 and Arbitrary-Field Remark**: `booleanBlock`, `booleanBlock_def`,
  `mem_booleanBlock_iff`, `insSet_le_insSet_iff`, `booleanBlockOrderIso`,
  `isSymmetricBooleanSubset_booleanBlock`, `booleanBlock_disjoint`,
  `mem_booleanBlock_delSet_subsetCols`, `psiPath_eq_of_mem_booleanBlock`,
  `delSet_subsetCols_eq_of_mem_booleanBlock`, `isSymmetricBooleanDecomp_subspace`,
  `mem_psiPath_fiber_iff_existsUnique_booleanBlock`.
- **Theorem 1.2 and poset proof of Theorem 1.1**:
  `main_psiPath_fiber_sbd`, `biUnion_booleanBlock_fiber_eq_filter`,
  `qBinom_eq_sum_motzkinPath_poset`, `qBinom_eq_sum_motzkinPath_poset_ring`,
  `galoisNumber_eq_sum_motzkinPath_poset`, `galoisNumber_eq_sum_motzkinPath_poset_ring`.
- **Explicit SCD & Algorithm**: `subsetOfPi`, `piOfSubset`, `setColsSubsetOrderIso`, `btkChainOf`,
  `chainOfSubspace`, `mem_chainOfSubspace_self`, `chainOfSubspace_eq_of_mem`,
  `isSymmetricChain_chainOfSubspace`, `explicitSCD`, `chainOfSubspace_mem_explicitSCD`,
  `isSymmetricChainDecomp_subspace`, `scdCoverStep`, `scdCoverStep_eq_some_covBy`,
  `scdCoverStep_eq_some_iff`, `scdCoverStep_eq_none_iff_isTop`.
- **Section 4 Open Problem**: `ExplicitSubspaceSjbSupportsScdQuestion`.

## Source correspondence (`bp.tex`)

- Lines 581–584: `main_psiPath_fiber_sbd`,
  `biUnion_booleanBlock_fiber_eq_filter`.
- Lines 552–558: `qBinom_eq_sum_motzkinPath_poset`,
  `galoisNumber_eq_sum_motzkinPath_poset`.
- Lines 1509–1580: `insSet_le_insSet_iff`, `booleanBlockOrderIso`,
  `isSymmetricBooleanSubset_booleanBlock`, `booleanBlock_disjoint`,
  `isSymmetricBooleanDecomp_subspace`.
- Lines 1614–1655 (SCD Algorithm): `chainOfSubspace`, `explicitSCD`,
  `isSymmetricChainDecomp_subspace`, `scdCoverStep`, `scdCoverStep_eq_some_covBy`,
  `scdCoverStep_eq_none_iff_isTop`.
- Lines 1656–1669 (Arbitrary-Field Remark): arbitrary-field validity of `subspaceRank`,
  `booleanBlock`, `isSymmetricBooleanSubset_booleanBlock`, `isSymmetricBooleanDecomp_subspace`,
  `isSymmetricChain_chainOfSubspace`, and `scdCoverStep`.
- Lines 1744–1752 (Section 4): `ExplicitSubspaceSjbSupportsScdQuestion`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_06559

open scoped Finset Matrix

/-! ### Rank Function on Subspaces and Primary Rank Formulas -/

section SubspaceRank

variable {F : Type*} [Field F] {n : ℕ}

/-- Rank function `r(X) = dim_F(X)` on the subspace lattice `Submodule F (Fin n → F)`. -/
noncomputable def subspaceRank (X : Submodule F (Fin n → F)) : ℕ :=
  Module.finrank F X

/-- Definitional unfolding of `subspaceRank`. -/
theorem subspaceRank_def (X : Submodule F (Fin n → F)) :
    subspaceRank X = Module.finrank F X := by
  unfold subspaceRank
  rfl

end SubspaceRank

/-- `subspaceRank` is a rank function of top rank `n` on `Submodule F (Fin n → F)`. -/
theorem isRankFunction_subspaceRank (F : Type*) [Field F] (n : ℕ) :
    IsRankFunction (subspaceRank (F := F) (n := n)) n := by
  refine ⟨fun X ↦ ?_, fun X Y hlt ↦ ?_, fun X Y hcov ↦ ?_⟩
  · rw [subspaceRank_def]
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le X
  · exact Submodule.finrank_lt_finrank_of_lt hlt
  · obtain ⟨v, hvY, hvX⟩ := IsConcreteLE.exists_of_lt hcov.lt
    have hsup_le : X ⊔ F ∙ v ≤ Y :=
      sup_le hcov.le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvY))
    have hlt_sup : X < X ⊔ F ∙ v :=
      lt_of_le_of_ne le_sup_left fun h ↦ hvX (h ▸ Submodule.mem_sup_right
        (Submodule.mem_span_singleton_self v))
    have hsup_eq : X ⊔ F ∙ v = Y := by
      rcases eq_or_lt_of_le hsup_le with heq | hlt
      · exact heq
      · exact absurd hlt (fun hlt' ↦ hcov.2 hlt_sup hlt')
    rw [subspaceRank_def, subspaceRank_def, ← hsup_eq,
      Submodule.finrank_sup_span_singleton hvX]

section SubspaceRankPrimary

variable {F : Type*} [Field F] {n : ℕ}

private lemma subsetCols_eq_empty_of_isPrimary {X : Submodule F (Fin n → F)} (hX : IsPrimary X) :
    subsetCols X = ∅ :=
  (isPrimary_iff_subsetCols_empty X).mp hX

private lemma subset_setCols_sdiff_of_isPrimary {X : Submodule F (Fin n → F)} (hX : IsPrimary X)
    {I : Finset (Fin n)} (hI : I ⊆ setCols X) : I ⊆ setCols X \ subsetCols X := by
  rw [subsetCols_eq_empty_of_isPrimary hX, Finset.sdiff_empty]
  exact hI

/-- For a primary subspace `X`, `subspaceRank X = downCount (psiPath X)`. -/
theorem subspaceRank_primary {X : Submodule F (Fin n → F)} (hX : IsPrimary X) :
    subspaceRank X = downCount (psiPath X) := by
  have hempty : subsetCols X = ∅ := subsetCols_eq_empty_of_isPrimary hX
  have hup : leftPivots X = Finset.univ.filter fun j : Fin n ↦ (psiPath X).step j = .up := by
    ext j
    rw [Finset.mem_filter, psiPath_step, psiStep_eq_up_iff]
    refine ⟨fun hjL ↦ ⟨Finset.mem_univ _, hjL, fun hjR ↦ ?_⟩, fun ⟨_, hjL, _⟩ ↦ hjL⟩
    have hj_sub : j ∈ subsetCols X := by
      rw [subsetCols_eq_inter, Finset.mem_inter]
      exact ⟨hjL, hjR⟩
    rw [hempty] at hj_sub
    exact Finset.notMem_empty j hj_sub
  rw [subspaceRank_def, ← card_leftPivots_eq_finrank X, hup, ← upCount_def, upCount_eq_downCount]

/-- For any subspace `X`, `#(setCols X) = n - 2 * downCount (psiPath X)`. -/
theorem card_setCols_eq (X : Submodule F (Fin n → F)) :
    #(setCols X) = n - 2 * downCount (psiPath X) := by
  have hbal := two_mul_downCount_add_levelCount (psiPath X)
  have heq : setCols X = Finset.univ.filter fun j : Fin n ↦ (psiPath X).step j = .level := by
    ext j
    rw [mem_setCols, Finset.mem_filter, psiPath_step]
    exact ⟨fun h ↦ ⟨Finset.mem_univ _, h⟩, And.right⟩
  have hcard : #(setCols X) = levelCount (psiPath X) := by
    rw [heq, levelCount_def]
  omega

/-- For a primary subspace `X`, `subspaceRank (insSet X (setCols X)) = n - downCount (psiPath X)`.
-/
theorem subspaceRank_insSet_setCols {X : Submodule F (Fin n → F)} (hX : IsPrimary X) :
    subspaceRank (insSet X (setCols X)) = n - downCount (psiPath X) := by
  have hsub := subset_setCols_sdiff_of_isPrimary hX Finset.Subset.rfl
  rw [subspaceRank_def, finrank_insSet hsub, ← subspaceRank_def, subspaceRank_primary hX,
    card_setCols_eq X]
  have h2 := two_mul_downCount_le (psiPath X)
  omega

end SubspaceRankPrimary

/-! ### Theorem 3.13: Symmetric Boolean Decomposition over Arbitrary Fields -/

section Theorem313

variable {F : Type*} [Field F] {n : ℕ}

/-- The Boolean block `{insSet X I | I ⊆ setCols X}` generated by a subspace `X`. -/
noncomputable def booleanBlock (X : Submodule F (Fin n → F)) : Finset (Submodule F (Fin n → F)) :=
  let _ := Classical.decEq (Submodule F (Fin n → F))
  (setCols X).powerset.image (insSet X)

/-- Definitional unfolding of `booleanBlock`. -/
theorem booleanBlock_def (X : Submodule F (Fin n → F)) :
    booleanBlock X =
      let _ := Classical.decEq (Submodule F (Fin n → F))
      (setCols X).powerset.image (insSet X) := by
  unfold booleanBlock
  rfl

/-- Membership characterization for `booleanBlock X`. -/
@[simp] theorem mem_booleanBlock_iff {X Y : Submodule F (Fin n → F)} :
    Y ∈ booleanBlock X ↔ ∃ I ⊆ setCols X, insSet X I = Y := by
  let _ := Classical.decEq (Submodule F (Fin n → F))
  rw [booleanBlock_def]
  simp only [Finset.mem_image, Finset.mem_powerset]

private lemma vecMul_submatrix_cast_eq {s₁ s₂ : ℕ} (hs : s₁ = s₂) (c : Fin s₁ → F)
    (A : Matrix (Fin s₁) (Fin s₁) F) (k : Fin s₂) :
    ((c ∘ Fin.cast hs.symm) ᵥ* (A.submatrix (Fin.cast hs.symm) (Fin.cast hs.symm))) k =
      (c ᵥ* A) (k.cast hs.symm) := by
  subst hs
  rfl

private lemma insA_insSet_of_lt {X : Submodule F (Fin n → F)} {I : Finset (Fin n)} {j : Fin n}
    (hI : I ⊆ setCols X \ subsetCols X) (hlt : ∀ i ∈ I, j < i) (c' : Fin (n - 1 - j.val)) :
    let M := rrefOfSubspace X
    let M' := rrefOfSubspace (insSet X I)
    let N := sectionMatrix M j
    let hm := sectionRows_rrefOfSubspace_insSet_of_lt hI hlt
    let v := vvPhi N.rank (insB M j) ᵥ* smInv (insB M j) (vvPhi N.rank (insB M j))
    insA M' j c' = ∑ s : Fin N.rank, v s *
      M' (((lexBasisRowIdx N s).cast hm.symm).castLE (sectionRows_le M' j)) (tailCol j c') := by
  intro M M' N hm v
  let N' := sectionMatrix M' j
  have hrk := rank_sectionMatrix_rrefOfSubspace_insSet_of_lt hI hlt
  have hb := insB_rrefOfSubspace_insSet_of_lt hI hlt
  have hc : vvPhi N'.rank (insB M' j) = vvPhi N.rank (insB M j) ∘ Fin.cast hrk := by
    rw [hb, vvPhi_cast hrk.symm]
  have hsm : smInv (insB M' j) (vvPhi N'.rank (insB M' j)) =
      (smInv (insB M j) (vvPhi N.rank (insB M j))).submatrix (Fin.cast hrk) (Fin.cast hrk) := by
    rw [hc, hb, smInv_cast hrk.symm]
  have hv' : vvPhi N'.rank (insB M' j) ᵥ* smInv (insB M' j) (vvPhi N'.rank (insB M' j)) =
      v ∘ Fin.cast hrk := by
    ext k
    rw [hsm, hc]
    exact vecMul_submatrix_cast_eq hrk.symm (vvPhi N.rank (insB M j))
      (smInv (insB M j) (vvPhi N.rank (insB M j))) k
  rw [insA_def]
  change ((vvPhi N'.rank (insB M' j) ᵥ* smInv (insB M' j) (vvPhi N'.rank (insB M' j))) ᵥ*
    lexBasisSubmatrix N') c' = _
  rw [hv', Matrix.vecMul, dotProduct]
  refine Fintype.sum_equiv (Fin.castOrderIso hrk).toEquiv _ _ fun t ↦ ?_
  simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Function.comp_apply]
  congr 1
  rw [lexBasisSubmatrix_apply, lexBasisRowIdx_sectionMatrix_rrefOfSubspace_insSet_of_lt hI hlt t]
  rfl

private lemma insSubspace_insSet_le_of_step {X : Submodule F (Fin n → F)}
    {I' J' : Finset (Fin n)} {j : Fin n}
    (hI' : I' ⊆ setCols X \ subsetCols X) (hJ' : J' ⊆ setCols X \ subsetCols X)
    (hltI : ∀ i ∈ I', j < i) (hltJ : ∀ i ∈ J', j < i)
    (hj : j ∈ setCols X \ subsetCols X) (hjI' : j ∉ I') (hjJ' : j ∉ J')
    (hX₁₂ : insSet X I' ≤ insSet X J') :
    insSubspace (insSet X I') j ≤ insSubspace (insSet X J') j := by
  let X₁' := insSet X I'
  let X₂' := insSet X J'
  let M := rrefOfSubspace X
  let M₁' := rrefOfSubspace X₁'
  let M₂' := rrefOfSubspace X₂'
  let N := sectionMatrix M j
  have hj₁ : j ∈ setCols X₁' \ subsetCols X₁' := by
    rw [setCols_insSet hI', subsetCols_insSet hI', Finset.mem_sdiff, Finset.mem_union]
    have hjm := Finset.mem_sdiff.mp hj
    exact ⟨hjm.1, fun h ↦ h.elim hjm.2 hjI'⟩
  have hj₂ : j ∈ setCols X₂' \ subsetCols X₂' := by
    rw [setCols_insSet hJ', subsetCols_insSet hJ', Finset.mem_sdiff, Finset.mem_union]
    have hjm := Finset.mem_sdiff.mp hj
    exact ⟨hjm.1, fun h ↦ h.elim hjm.2 hjJ'⟩
  obtain ⟨hnp₁, hness₁⟩ := (mem_setCols_sdiff_subsetCols_iff_rref X₁' j).mp hj₁
  obtain ⟨hnp₂, hness₂⟩ := (mem_setCols_sdiff_subsetCols_iff_rref X₂' j).mp hj₂
  have hM₂_new : insNewRow M₂' j ∈ insSubspace X₂' j := by
    rw [insSubspace_def]
    let r₀ : Fin (Module.finrank F X₂' + 1) :=
      ⟨sectionRows M₂' j, Nat.lt_succ_of_le (sectionRows_le M₂' j)⟩
    rw [← insMatrix_row_eq (isReducedRowEchelon_rrefOfSubspace X₂')
      (row_ne_zero_rrefOfSubspace X₂') hnp₂ hness₂ (rfl : r₀.val = sectionRows M₂' j)]
    exact Submodule.subset_span ⟨r₀, rfl⟩
  let hm₁ := sectionRows_rrefOfSubspace_insSet_of_lt hI' hltI
  let hm₂ := sectionRows_rrefOfSubspace_insSet_of_lt hJ' hltJ
  let v := vvPhi N.rank (insB M j) ᵥ* smInv (insB M j) (vvPhi N.rank (insB M j))
  let r₁ : Fin N.rank → Fin (Module.finrank F X₁') :=
    fun s ↦ ((lexBasisRowIdx N s).cast hm₁.symm).castLE (sectionRows_le M₁' j)
  let r₂ : Fin N.rank → Fin (Module.finrank F X₂') :=
    fun s ↦ ((lexBasisRowIdx N s).cast hm₂.symm).castLE (sectionRows_le M₂' j)
  let w : Fin n → F := ∑ s : Fin N.rank, v s • (M₂' (r₂ s) - M₁' (r₁ s))
  have hw_mem : w ∈ X₂' := by
    refine Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
    · change M₂' (r₂ s) ∈ X₂'
      rw [← span_range_rrefOfSubspace X₂']
      exact Submodule.subset_span ⟨r₂ s, rfl⟩
    · apply hX₁₂
      change M₁' (r₁ s) ∈ X₁'
      rw [← span_range_rrefOfSubspace X₁']
      exact Submodule.subset_span ⟨r₁ s, rfl⟩
  have hdiff_eq : insNewRow M₂' j - insNewRow M₁' j = w := by
    ext col
    have hle_eq : ∀ (s : Fin N.rank), col ≤ j → M₂' (r₂ s) col = M₁' (r₁ s) col := by
      intro s hcol
      have h1 := rrefOfSubspace_insSet_apply_of_le hI' hltI
        ((lexBasisRowIdx N s).cast hm₁.symm) hcol
      have h2 := rrefOfSubspace_insSet_apply_of_le hJ' hltJ
        ((lexBasisRowIdx N s).cast hm₂.symm) hcol
      change M₁' (r₁ s) col = M _ col at h1
      change M₂' (r₂ s) col = M _ col at h2
      rw [h2, h1]
      rfl
    rcases lt_trichotomy col j with hlt | heq | hgt
    · have hw0 : w col = 0 := by
        simp only [w, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        exact Finset.sum_eq_zero fun s _ ↦ by rw [hle_eq s hlt.le, sub_self, mul_zero]
      rw [Pi.sub_apply, insNewRow_apply_lt M₂' hlt, insNewRow_apply_lt M₁' hlt, sub_zero, hw0]
    · have hw0 : w col = 0 := by
        simp only [w, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        exact Finset.sum_eq_zero fun s _ ↦ by rw [hle_eq s (le_of_eq heq), sub_self, mul_zero]
      rw [Pi.sub_apply, heq, insNewRow_apply_eq, insNewRow_apply_eq, sub_self, ← heq, hw0]
    · obtain ⟨c', rfl⟩ := (lt_iff_exists_tailCol j col).mp hgt
      rw [Pi.sub_apply, insNewRow_apply_tailCol, insNewRow_apply_tailCol,
        insA_insSet_of_lt hJ' hltJ c', insA_insSet_of_lt hI' hltI c']
      simp only [w, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib]
      rfl
  have hM₁_new : insNewRow M₁' j ∈ insSubspace X₂' j := by
    have heq : insNewRow M₁' j = insNewRow M₂' j - (insNewRow M₂' j - insNewRow M₁' j) := by ring
    rw [heq, hdiff_eq]
    exact Submodule.sub_mem _ hM₂_new (le_insSubspace hj₂ hw_mem)
  rw [insSubspace_def]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  have hrow_mem : ∀ r : Fin (Module.finrank F X₁'), M₁' r ∈ X₁' := fun r ↦ by
    have hm : M₁' r ∈ Submodule.span F (Set.range M₁') := Submodule.subset_span ⟨r, rfl⟩
    rw [span_range_rrefOfSubspace X₁'] at hm
    exact hm
  rcases lt_trichotomy i.val (sectionRows M₁' j) with hi | hi | hi
  · rw [insMatrix_row_lt (isReducedRowEchelon_rrefOfSubspace X₁')
      (row_ne_zero_rrefOfSubspace X₁') hnp₁ hness₁ hi]
    refine Submodule.sub_mem _ (le_insSubspace hj₂ (hX₁₂ ?_)) (Submodule.smul_mem _ _ hM₁_new)
    exact hrow_mem _
  · rw [insMatrix_row_eq (isReducedRowEchelon_rrefOfSubspace X₁')
      (row_ne_zero_rrefOfSubspace X₁') hnp₁ hness₁ hi]
    exact hM₁_new
  · rw [insMatrix_row_gt (isReducedRowEchelon_rrefOfSubspace X₁')
      (row_ne_zero_rrefOfSubspace X₁') hnp₁ hness₁ hi]
    refine le_insSubspace hj₂ (hX₁₂ ?_)
    exact hrow_mem _

/-- Order-preserving property of iterated insertion: for a primary subspace `X` and
`I, J ⊆ setCols X`, `insSet X I ≤ insSet X J ↔ I ⊆ J`. -/
theorem insSet_le_insSet_iff {X : Submodule F (Fin n → F)} (hX : IsPrimary X)
    {I J : Finset (Fin n)} (hI : I ⊆ setCols X) (hJ : J ⊆ setCols X) :
    insSet X I ≤ insSet X J ↔ I ⊆ J := by
  constructor
  · intro hle i hiI
    have hL := leftPivots_mono hle
    rw [leftPivots_insSet (subset_setCols_sdiff_of_isPrimary hX hI),
      leftPivots_insSet (subset_setCols_sdiff_of_isPrimary hX hJ)] at hL
    have hi_mem := hL (Finset.mem_union_right _ hiI)
    rcases Finset.mem_union.mp hi_mem with hiL | hiJ
    · exfalso
      have hi_sub : i ∈ subsetCols X := mem_subsetCols.mpr ⟨mem_setCols.mp (hI hiI), hiL⟩
      rw [subsetCols_eq_empty_of_isPrimary hX] at hi_sub
      exact Finset.notMem_empty i hi_sub
    · exact hiJ
  · intro hIJ
    have hmain : ∀ (m : ℕ) (I J : Finset (Fin n)),
        J.card = m → I ⊆ setCols X → J ⊆ setCols X → I ⊆ J → insSet X I ≤ insSet X J := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro I J hm hI' hJ' hIJ'
        rcases J.eq_empty_or_nonempty with rfl | hJne
        · rw [Finset.subset_empty.mp hIJ']
        · let j := J.min' hJne
          let J' := J.erase j
          have hjJ : j ∈ J := J.min'_mem hJne
          have hJ'_sub : J' ⊆ setCols X := (Finset.erase_subset j J).trans hJ'
          have hJ'_card : J'.card < m := hm ▸ Finset.card_erase_lt_of_mem hjJ
          have hj_sdiff : j ∈ setCols X \ subsetCols X :=
            subset_setCols_sdiff_of_isPrimary hX hJ' hjJ
          have hj_J' : j ∉ J' := Finset.notMem_erase j J
          have hJ'_gt : ∀ i ∈ J', j < i := fun i hi ↦
            lt_of_le_of_ne (J.min'_le i (Finset.mem_of_mem_erase hi))
              (Finset.ne_of_mem_erase hi).symm
          have hinsJ : insSet X J = insSubspace (insSet X J') j := insSet_erase_min X hJne
          have hJ'_sdiff := subset_setCols_sdiff_of_isPrimary hX hJ'_sub
          by_cases hjI : j ∈ I
          · let I' := I.erase j
            have hI'_sub_J' : I' ⊆ J' := Finset.erase_subset_erase j hIJ'
            have hI'_sub : I' ⊆ setCols X := (Finset.erase_subset j I).trans hI'
            have hI'_gt : ∀ i ∈ I', j < i := fun i hi ↦ hJ'_gt i (hI'_sub_J' hi)
            have hImin : I.min' ⟨j, hjI⟩ = j :=
              le_antisymm (I.min'_le j hjI) (J.min'_le _ (hIJ' (I.min'_mem ⟨j, hjI⟩)))
            have hinsI : insSet X I = insSubspace (insSet X I') j := by
              rw [insSet_erase_min X ⟨j, hjI⟩, hImin]
            have hX₁₂ : insSet X I' ≤ insSet X J' :=
              ih J'.card hJ'_card I' J' rfl hI'_sub hJ'_sub hI'_sub_J'
            rw [hinsI, hinsJ]
            exact insSubspace_insSet_le_of_step (subset_setCols_sdiff_of_isPrimary hX hI'_sub)
              hJ'_sdiff hI'_gt hJ'_gt hj_sdiff (Finset.notMem_erase j I) hj_J' hX₁₂
          · have hIJ'' : I ⊆ J' := Finset.subset_erase.mpr ⟨hIJ', hjI⟩
            have hle1 : insSet X I ≤ insSet X J' :=
              ih J'.card hJ'_card I J' rfl hI' hJ'_sub hIJ''
            have hj_X₂' : j ∈ setCols (insSet X J') \ subsetCols (insSet X J') := by
              rw [setCols_insSet hJ'_sdiff, subsetCols_insSet hJ'_sdiff, Finset.mem_sdiff,
                Finset.mem_union]
              have hjm := Finset.mem_sdiff.mp hj_sdiff
              exact ⟨hjm.1, fun h ↦ h.elim hjm.2 hj_J'⟩
            rw [hinsJ]
            exact hle1.trans (le_insSubspace hj_X₂')
    exact hmain J.card I J rfl hI hJ hIJ

/-- Canonical order-preserving subset map from `Fin #J → Fin 2` to subsets of `J`. -/
noncomputable def subsetOfPi {n : ℕ} (J : Finset (Fin n)) (u : Fin #J → Fin 2) : Finset (Fin n) :=
  (piFinTwoOrderIsoFinset #J u).map
    ⟨fun i ↦ (J.orderIsoOfFin rfl i).1,
      fun _ _ h ↦ (J.orderIsoOfFin rfl).injective (Subtype.ext h)⟩

/-- Definitional unfolding of `subsetOfPi`. -/
theorem subsetOfPi_def {n : ℕ} (J : Finset (Fin n)) (u : Fin #J → Fin 2) :
    subsetOfPi J u = (piFinTwoOrderIsoFinset #J u).map
      ⟨fun i ↦ (J.orderIsoOfFin rfl i).1,
        fun _ _ h ↦ (J.orderIsoOfFin rfl).injective (Subtype.ext h)⟩ := by
  unfold subsetOfPi
  rfl

/-- Canonical inverse map sending `I : Finset (Fin n)` to its indicator on `Fin #J → Fin 2`. -/
noncomputable def piOfSubset {n : ℕ} (J I : Finset (Fin n)) : Fin #J → Fin 2 :=
  fun i ↦ if (J.orderIsoOfFin rfl i).1 ∈ I then 1 else 0

/-- Definitional unfolding of `piOfSubset`. -/
theorem piOfSubset_def {n : ℕ} (J I : Finset (Fin n)) :
    piOfSubset J I = fun i ↦ if (J.orderIsoOfFin rfl i).1 ∈ I then 1 else 0 := by
  unfold piOfSubset
  rfl

theorem subsetOfPi_subset {n : ℕ} (J : Finset (Fin n)) (u : Fin #J → Fin 2) :
    subsetOfPi J u ⊆ J := by
  intro k hk
  rw [subsetOfPi_def, Finset.mem_map] at hk
  rcases hk with ⟨i, _, rfl⟩
  exact (J.orderIsoOfFin rfl i).2

private lemma mem_piFinTwoOrderIsoFinset {l : ℕ} {u : Fin l → Fin 2} {i : Fin l} :
    i ∈ piFinTwoOrderIsoFinset l u ↔ u i = 1 := by
  change i ∈ Finset.univ.filter (fun j ↦ u j = 1) ↔ u i = 1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem piOfSubset_subsetOfPi {n : ℕ} (J : Finset (Fin n)) (u : Fin #J → Fin 2) :
    piOfSubset J (subsetOfPi J u) = u := by
  funext i
  have hmem : (J.orderIsoOfFin rfl i).1 ∈ subsetOfPi J u ↔ u i = 1 := by
    rw [subsetOfPi_def, Finset.mem_map]
    exact ⟨fun ⟨j, hj, hjeq⟩ ↦ (J.orderIsoOfFin rfl).injective (Subtype.ext hjeq) ▸
      mem_piFinTwoOrderIsoFinset.mp hj,
      fun hi ↦ ⟨i, mem_piFinTwoOrderIsoFinset.mpr hi, rfl⟩⟩
  rw [piOfSubset_def]
  change (if (J.orderIsoOfFin rfl i).1 ∈ subsetOfPi J u then (1 : Fin 2) else 0) = u i
  rw [if_congr hmem rfl rfl]
  have hlt := (u i).isLt
  split_ifs with h
  · exact h.symm
  · have hne : (u i).val ≠ 1 := fun h1 ↦ h (Fin.ext h1)
    exact Fin.ext (by omega)

theorem subsetOfPi_piOfSubset {n : ℕ} {J I : Finset (Fin n)} (hIJ : I ⊆ J) :
    subsetOfPi J (piOfSubset J I) = I := by
  ext k
  rw [subsetOfPi_def, Finset.mem_map]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi1, hik⟩
    change (J.orderIsoOfFin rfl i).1 = k at hik
    rw [mem_piFinTwoOrderIsoFinset, piOfSubset_def] at hi1
    dsimp only at hi1
    rw [← hik]
    by_contra hnot
    rw [ite_eq_right hnot] at hi1
    exact absurd hi1 (by decide)
  · intro hkI
    let i := (J.orderIsoOfFin rfl).symm ⟨k, hIJ hkI⟩
    have hi : (J.orderIsoOfFin rfl i).1 = k :=
      congrArg Subtype.val ((J.orderIsoOfFin rfl).apply_symm_apply ⟨k, hIJ hkI⟩)
    refine ⟨i, ?_, hi⟩
    rw [mem_piFinTwoOrderIsoFinset, piOfSubset_def]
    dsimp only
    rw [hi, ite_eq_left hkI]

/-- Order isomorphism `(Fin #J → Fin 2) ≃o {I : Finset (Fin n) // I ⊆ J}`. -/
noncomputable def setColsSubsetOrderIso {n : ℕ} (J : Finset (Fin n)) :
    (Fin #J → Fin 2) ≃o {I : Finset (Fin n) // I ⊆ J} where
  toFun u := ⟨subsetOfPi J u, subsetOfPi_subset J u⟩
  invFun I := piOfSubset J I.1
  left_inv u := piOfSubset_subsetOfPi J u
  right_inv I := Subtype.ext (subsetOfPi_piOfSubset I.2)
  map_rel_iff' {u v} := by
    change subsetOfPi J u ⊆ subsetOfPi J v ↔ u ≤ v
    rw [subsetOfPi_def, subsetOfPi_def, Finset.map_subset_map,
      (piFinTwoOrderIsoFinset #J).le_iff_le]

/-- Order isomorphism `(booleanBlock X : Set _) ≃o Finset (Fin (#(setCols X)))` for primary `X`.
-/
noncomputable def booleanBlockOrderIso {X : Submodule F (Fin n → F)} (hX : IsPrimary X) :
    (booleanBlock X : Set (Submodule F (Fin n → F))) ≃o Finset (Fin (#(setCols X))) where
  toFun Y := Finset.univ.filter fun i ↦ ((setCols X).orderIsoOfFin rfl i).1 ∈ subsetCols Y.1
  invFun S :=
    ⟨insSet X (S.map ⟨fun i ↦ ((setCols X).orderIsoOfFin rfl i).1,
        fun _ _ h ↦ ((setCols X).orderIsoOfFin rfl).injective (Subtype.ext h)⟩),
      mem_booleanBlock_iff.mpr ⟨_, fun _ hk ↦ by
        rcases Finset.mem_map.mp hk with ⟨i, _, rfl⟩
        exact ((setCols X).orderIsoOfFin rfl i).2, rfl⟩⟩
  left_inv Y := by
    apply Subtype.ext
    obtain ⟨I, hI, hIY⟩ := mem_booleanBlock_iff.mp Y.2
    have hsubY : subsetCols Y.1 = I := by
      rw [← hIY, subsetCols_insSet (subset_setCols_sdiff_of_isPrimary hX hI),
        subsetCols_eq_empty_of_isPrimary hX, Finset.empty_union]
    change insSet X ((Finset.univ.filter fun i ↦ ((setCols X).orderIsoOfFin rfl i).1 ∈
      subsetCols Y.1).map ⟨fun i ↦ ((setCols X).orderIsoOfFin rfl i).1,
        fun _ _ h ↦ ((setCols X).orderIsoOfFin rfl).injective (Subtype.ext h)⟩) = Y.1
    rw [hsubY, ← hIY]
    congr 1
    ext k
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi, hik⟩ ↦ hik ▸ hi, fun hkI ↦ ?_⟩
    let i := ((setCols X).orderIsoOfFin rfl).symm ⟨k, hI hkI⟩
    have hik : ((setCols X).orderIsoOfFin rfl i).1 = k :=
      congrArg Subtype.val (((setCols X).orderIsoOfFin rfl).apply_symm_apply ⟨k, hI hkI⟩)
    exact ⟨i, hik.symm ▸ hkI, hik⟩
  right_inv S := by
    ext i
    let I := S.map ⟨fun j ↦ ((setCols X).orderIsoOfFin rfl j).1,
      fun _ _ h ↦ ((setCols X).orderIsoOfFin rfl).injective (Subtype.ext h)⟩
    have hI : I ⊆ setCols X := fun k hk ↦ by
      rcases Finset.mem_map.mp hk with ⟨j, _, rfl⟩
      exact ((setCols X).orderIsoOfFin rfl j).2
    have hsub : subsetCols (insSet X I) = I := by
      rw [subsetCols_insSet (subset_setCols_sdiff_of_isPrimary hX hI),
        subsetCols_eq_empty_of_isPrimary hX, Finset.empty_union]
    change i ∈ Finset.univ.filter (fun j ↦ ((setCols X).orderIsoOfFin rfl j).1 ∈
      subsetCols (insSet X I)) ↔ i ∈ S
    rw [Finset.mem_filter, hsub]
    refine ⟨fun ⟨_, hi⟩ ↦ ?_, fun hiS ↦ ⟨Finset.mem_univ _, Finset.mem_map.mpr ⟨i, hiS, rfl⟩⟩⟩
    rcases Finset.mem_map.mp hi with ⟨j, hj, hji⟩
    exact (((setCols X).orderIsoOfFin rfl).injective (Subtype.ext hji)) ▸ hj
  map_rel_iff' {Y₁ Y₂} := by
    obtain ⟨I₁, hI₁, hIY₁⟩ := mem_booleanBlock_iff.mp Y₁.2
    obtain ⟨I₂, hI₂, hIY₂⟩ := mem_booleanBlock_iff.mp Y₂.2
    have hsub₁ : subsetCols Y₁.1 = I₁ := by
      rw [← hIY₁, subsetCols_insSet (subset_setCols_sdiff_of_isPrimary hX hI₁),
        subsetCols_eq_empty_of_isPrimary hX, Finset.empty_union]
    have hsub₂ : subsetCols Y₂.1 = I₂ := by
      rw [← hIY₂, subsetCols_insSet (subset_setCols_sdiff_of_isPrimary hX hI₂),
        subsetCols_eq_empty_of_isPrimary hX, Finset.empty_union]
    change (Finset.univ.filter fun i ↦ ((setCols X).orderIsoOfFin rfl i).1 ∈ subsetCols Y₁.1) ⊆
      (Finset.univ.filter fun i ↦ ((setCols X).orderIsoOfFin rfl i).1 ∈ subsetCols Y₂.1) ↔
      Y₁ ≤ Y₂
    have hle_iff : Y₁ ≤ Y₂ ↔ I₁ ⊆ I₂ := by
      change Y₁.1 ≤ Y₂.1 ↔ I₁ ⊆ I₂
      rw [← hIY₁, ← hIY₂, insSet_le_insSet_iff hX hI₁ hI₂]
    rw [hle_iff, Finset.subset_iff]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsub₁, hsub₂]
    refine ⟨fun h k hk ↦ ?_, fun h i hi ↦ h hi⟩
    let i := ((setCols X).orderIsoOfFin rfl).symm ⟨k, hI₁ hk⟩
    have hik : ((setCols X).orderIsoOfFin rfl i).1 = k :=
      congrArg Subtype.val (((setCols X).orderIsoOfFin rfl).apply_symm_apply ⟨k, hI₁ hk⟩)
    exact hik ▸ h (hik.symm ▸ hk)

/-- For any primary subspace `X`, `booleanBlock X` is a symmetric Boolean subset of
`Submodule F (Fin n → F)` with minimum `X` of rank `downCount (psiPath X)` and maximum
`insSet X (setCols X)` of rank `n - downCount (psiPath X)`. -/
theorem isSymmetricBooleanSubset_booleanBlock {X : Submodule F (Fin n → F)} (hX : IsPrimary X) :
    IsSymmetricBooleanSubset (subspaceRank (F := F) (n := n)) n (booleanBlock X) := by
  let z := X
  let z' := insSet X (setCols X)
  have hz : z ∈ booleanBlock X :=
    mem_booleanBlock_iff.mpr ⟨∅, Finset.empty_subset _, insSet_empty X⟩
  have hz' : z' ∈ booleanBlock X := mem_booleanBlock_iff.mpr ⟨setCols X, Finset.Subset.rfl, rfl⟩
  have hmin : ∀ Y ∈ booleanBlock X, z ≤ Y := fun Y hY ↦ by
    obtain ⟨I, hI, rfl⟩ := mem_booleanBlock_iff.mp hY
    exact le_insSet (subset_setCols_sdiff_of_isPrimary hX hI)
  have hmax : ∀ Y ∈ booleanBlock X, Y ≤ z' := fun Y hY ↦ by
    obtain ⟨I, hI, rfl⟩ := mem_booleanBlock_iff.mp hY
    exact (insSet_le_insSet_iff hX hI Finset.Subset.rfl).mpr hI
  have h2 := two_mul_downCount_le (psiPath X)
  have hsum : subspaceRank z' + subspaceRank z = n := by
    rw [subspaceRank_insSet_setCols hX, subspaceRank_primary hX]
    omega
  have hdiff : subspaceRank z' - subspaceRank z = #(setCols X) := by
    rw [subspaceRank_insSet_setCols hX, subspaceRank_primary hX, card_setCols_eq X]
    omega
  let eFin : Fin (#(setCols X)) ≃o Fin (subspaceRank z' - subspaceRank z) :=
    (Fin.castOrderIso hdiff).symm
  let eSet : Finset (Fin (#(setCols X))) ≃o Finset (Fin (subspaceRank z' - subspaceRank z)) :=
    { toFun := fun S ↦ S.map eFin.toEquiv.toEmbedding
      invFun := fun S ↦ S.map eFin.symm.toEquiv.toEmbedding
      left_inv := fun S ↦ by
        ext i
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
        exact ⟨by rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩; rwa [eFin.symm_apply_apply],
          fun hi ↦ ⟨eFin i, ⟨i, hi, rfl⟩, eFin.symm_apply_apply i⟩⟩
      right_inv := fun S ↦ by
        ext i
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
        exact ⟨by rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩; rwa [eFin.apply_symm_apply],
          fun hi ↦ ⟨eFin.symm i, ⟨i, hi, rfl⟩, eFin.apply_symm_apply i⟩⟩
      map_rel_iff' := fun {S₁ S₂} ↦ Finset.map_subset_map }
  exact ⟨z, hz, z', hz', hmin, hmax, hsum, ⟨(booleanBlockOrderIso hX).trans eSet⟩⟩

/-- For any `Y ∈ booleanBlock X` with `X` primary, `psiPath Y = psiPath X`. -/
theorem psiPath_eq_of_mem_booleanBlock {X Y : Submodule F (Fin n → F)} (hX : IsPrimary X)
    (hY : Y ∈ booleanBlock X) : psiPath Y = psiPath X := by
  obtain ⟨I, hI, rfl⟩ := mem_booleanBlock_iff.mp hY
  exact psiPath_insSet (subset_setCols_sdiff_of_isPrimary hX hI)

/-- For any `Y ∈ booleanBlock X` with `X` primary, `delSet Y (subsetCols Y) = X`. -/
theorem delSet_subsetCols_eq_of_mem_booleanBlock {X Y : Submodule F (Fin n → F)} (hX : IsPrimary X)
    (hY : Y ∈ booleanBlock X) : delSet Y (subsetCols Y) = X := by
  obtain ⟨I, hI, rfl⟩ := mem_booleanBlock_iff.mp hY
  have hs := subset_setCols_sdiff_of_isPrimary hX hI
  rw [subsetCols_insSet hs, subsetCols_eq_empty_of_isPrimary hX, Finset.empty_union,
    delSet_insSet hs]

/-- Distinct primary subspaces generate disjoint Boolean blocks. -/
theorem booleanBlock_disjoint {X₁ X₂ : Submodule F (Fin n → F)}
    (hX₁ : IsPrimary X₁) (hX₂ : IsPrimary X₂) (hne : X₁ ≠ X₂) :
    Disjoint (booleanBlock X₁) (booleanBlock X₂) := by
  rw [Finset.disjoint_left]
  intro Y hY₁ hY₂
  apply hne
  rw [← delSet_subsetCols_eq_of_mem_booleanBlock hX₁ hY₁,
    delSet_subsetCols_eq_of_mem_booleanBlock hX₂ hY₂]

/-- Every subspace `Y` belongs to the Boolean block of its primary reduction
`delSet Y (subsetCols Y)`. -/
theorem mem_booleanBlock_delSet_subsetCols (Y : Submodule F (Fin n → F)) :
    Y ∈ booleanBlock (delSet Y (subsetCols Y)) := by
  refine mem_booleanBlock_iff.mpr ⟨subsetCols Y, ?_, insSet_delSet Finset.Subset.rfl⟩
  rw [setCols_delSet Finset.Subset.rfl]
  exact Finset.inter_subset_left

/-- Over any field `F`, `psiPath Y = P` iff `Y` belongs to the Boolean block of a unique primary
subspace `X` with `psiPath X = P`. -/
theorem mem_psiPath_fiber_iff_existsUnique_booleanBlock (P : MotzkinPath n)
    (Y : Submodule F (Fin n → F)) :
    psiPath Y = P ↔
      ∃! X : {X : Submodule F (Fin n → F) // IsPrimary X ∧ psiPath X = P},
        Y ∈ booleanBlock X.1 := by
  constructor
  · intro hYP
    refine ⟨⟨delSet Y (subsetCols Y), isPrimary_delSet_subsetCols Y, ?_⟩,
      mem_booleanBlock_delSet_subsetCols Y, fun X' hYX' ↦ ?_⟩
    · rw [psiPath_delSet Finset.Subset.rfl, hYP]
    · exact Subtype.ext (delSet_subsetCols_eq_of_mem_booleanBlock X'.2.1 hYX').symm
  · rintro ⟨X, hYX, _⟩
    rw [psiPath_eq_of_mem_booleanBlock X.2.1 hYX, X.2.2]

end Theorem313

/-- Over any field `F`, the Boolean blocks `{booleanBlock X | IsPrimary X}` form a symmetric
Boolean decomposition of `Submodule F (Fin n → F)`. -/
theorem isSymmetricBooleanDecomp_subspace (F : Type*) [Field F] (n : ℕ) :
    IsSymmetricBooleanDecomp (subspaceRank (F := F) (n := n)) n
      (fun X : {X : Submodule F (Fin n → F) // IsPrimary X} ↦ booleanBlock X.1) := by
  refine ⟨fun X ↦ isSymmetricBooleanSubset_booleanBlock X.2, fun X₁ X₂ hne ↦ ?_, fun Y ↦ ?_⟩
  · exact booleanBlock_disjoint X₁.2 X₂.2 (fun h ↦ hne (Subtype.ext h))
  · exact ⟨⟨delSet Y (subsetCols Y), isPrimary_delSet_subsetCols Y⟩,
      mem_booleanBlock_delSet_subsetCols Y⟩

/-! ### Theorem 1.2 and Poset-Theoretic Proof of Theorem 1.1 -/

section Theorem12AndTheorem11

/-- For a finite field `F` of order `q = Fintype.card F` and any closed Motzkin path
`P : MotzkinPath n`, the fiber `{Y | psiPath Y = P}` is a disjoint union of
`(q - 1) ^ downCount P * motzkinWeight q P` symmetric Boolean subsets of `Submodule F (Fin n → F)`,
all with minimum rank `downCount P` and maximum rank `n - downCount P`. -/
theorem main_psiPath_fiber_sbd {F : Type*} [Field F] [Fintype F] {n : ℕ} (P : MotzkinPath n) :
    let ι := {X : Submodule F (Fin n → F) // IsPrimary X ∧ psiPath X = P}
    Nat.card ι = (Fintype.card F - 1) ^ downCount P * motzkinWeight (Fintype.card F) P ∧
      (∀ X : ι,
        IsSymmetricBooleanSubset (subspaceRank (F := F) (n := n)) n (booleanBlock X.1) ∧
          IsLeast (booleanBlock X.1 : Set (Submodule F (Fin n → F))) X.1 ∧
          IsGreatest (booleanBlock X.1 : Set (Submodule F (Fin n → F)))
            (insSet X.1 (setCols X.1)) ∧
          subspaceRank X.1 = downCount P ∧
          subspaceRank (insSet X.1 (setCols X.1)) = n - downCount P) ∧
      Pairwise (fun X₁ X₂ : ι ↦ Disjoint (booleanBlock X₁.1) (booleanBlock X₂.1)) ∧
      (∀ Y : Submodule F (Fin n → F), psiPath Y = P ↔ ∃ X : ι, Y ∈ booleanBlock X.1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [natCard_primary_psiPath_eq P, Nat.card_eq_fintype_card]
  · intro X
    refine ⟨isSymmetricBooleanSubset_booleanBlock X.2.1, ?_, ?_, ?_, ?_⟩
    · refine ⟨Finset.mem_coe.mpr
          (mem_booleanBlock_iff.mpr ⟨∅, Finset.empty_subset _, insSet_empty X.1⟩),
        fun Y hY ↦ ?_⟩
      obtain ⟨I, hI, rfl⟩ := mem_booleanBlock_iff.mp (Finset.mem_coe.mp hY)
      exact le_insSet (subset_setCols_sdiff_of_isPrimary X.2.1 hI)
    · refine ⟨Finset.mem_coe.mpr (mem_booleanBlock_iff.mpr ⟨setCols X.1, Finset.Subset.rfl, rfl⟩),
        fun Y hY ↦ ?_⟩
      obtain ⟨I, hI, rfl⟩ := mem_booleanBlock_iff.mp (Finset.mem_coe.mp hY)
      exact (insSet_le_insSet_iff X.2.1 hI Finset.Subset.rfl).mpr hI
    · rw [subspaceRank_primary X.2.1, X.2.2]
    · rw [subspaceRank_insSet_setCols X.2.1, X.2.2]
  · intro X₁ X₂ hne
    exact booleanBlock_disjoint X₁.2.1 X₂.2.1 (fun h ↦ hne (Subtype.ext h))
  · intro Y
    rw [mem_psiPath_fiber_iff_existsUnique_booleanBlock P Y]
    exact ⟨fun ⟨X, hX, _⟩ ↦ ⟨X, hX⟩, fun ⟨X, hX⟩ ↦ ⟨X, hX, fun X' hX' ↦ by
      by_contra hne
      exact Finset.disjoint_left.mp
        (booleanBlock_disjoint X'.2.1 X.2.1 (fun h ↦ hne (Subtype.ext h))) hX' hX⟩⟩

/-- Exact `Finset.biUnion` partition of the fiber `{Y | psiPath Y = P}` into Boolean blocks. -/
theorem biUnion_booleanBlock_fiber_eq_filter {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (P : MotzkinPath n) [DecidableEq (Submodule F (Fin n → F))]
    [Fintype {X : Submodule F (Fin n → F) // IsPrimary X ∧ psiPath X = P}]
    [DecidablePred fun Y : Submodule F (Fin n → F) ↦ psiPath Y = P] :
    (Finset.univ.biUnion
        fun X : {X : Submodule F (Fin n → F) // IsPrimary X ∧ psiPath X = P} ↦
          booleanBlock X.1) =
      Finset.univ.filter (fun Y : Submodule F (Fin n → F) ↦ psiPath Y = P) := by
  ext Y
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  exact (main_psiPath_fiber_sbd P).2.2.2 Y |>.symm

/-- Poset-theoretic expansion of `qBinom (Fintype.card F) n k` as a Motzkin-path binomial sum,
derived directly from `isSymmetricBooleanDecomp_subspace`, `card_rankLayer_eq_sum_sbd`,
`fintypeCard_primary_psiPath_eq`, and `Submodule.card_finrank_eq`. -/
theorem qBinom_eq_sum_motzkinPath_poset {F : Type*} [Field F] [Fintype F] (n k : ℕ) :
    qBinom (Fintype.card F) n k =
      ∑ P : MotzkinPath n, (Fintype.card F - 1) ^ downCount P *
        motzkinWeight (Fintype.card F) P *
        (if downCount P ≤ k then (n - 2 * downCount P).choose (k - downCount P) else 0) := by
  classical
  let ι := {X : Submodule F (Fin n → F) // IsPrimary X}
  let _ : Fintype ι := Fintype.ofFinite ι
  have hlayer : #(Order.rankLayer (subspaceRank (F := F) (n := n)) k) =
      qBinom (Fintype.card F) n k := by
    rw [Order.rankLayer_def]
    simpa [subspaceRank_def, Module.finrank_fin_fun] using
      Submodule.card_finrank_eq (F := F) (V := Fin n → F) k
  have hsbd := card_rankLayer_eq_sum_sbd (isRankFunction_subspaceRank F n)
    (isSymmetricBooleanDecomp_subspace F n) (fun X : ι ↦ X.1)
    (fun X ↦ ⟨mem_booleanBlock_iff.mpr ⟨∅, Finset.empty_subset _, insSet_empty X.1⟩,
      fun Y hY ↦ by
        obtain ⟨I, hI, rfl⟩ := mem_booleanBlock_iff.mp hY
        exact le_insSet (subset_setCols_sdiff_of_isPrimary X.2 hI)⟩) k
  rw [hlayer] at hsbd
  rw [hsbd, ← Finset.sum_fiberwise_of_maps_to (g := fun X : ι ↦ psiPath X.1)
    (t := (Finset.univ : Finset (MotzkinPath n))) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  have hconst : ∀ X ∈ Finset.univ.filter (fun X : ι ↦ psiPath X.1 = P),
      (if subspaceRank X.1 ≤ k then
        (n - 2 * subspaceRank X.1).choose (k - subspaceRank X.1) else 0) =
      (if downCount P ≤ k then (n - 2 * downCount P).choose (k - downCount P) else 0) := by
    intro X hX
    rw [Finset.mem_filter] at hX
    rw [subspaceRank_primary X.2, hX.2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hcnt : #(Finset.univ.filter (fun X : ι ↦ psiPath X.1 = P)) =
      (Fintype.card F - 1) ^ downCount P * motzkinWeight (Fintype.card F) P := by
    let e : ↥(Finset.univ.filter (fun X : ι ↦ psiPath X.1 = P)) ≃
        {X : Submodule F (Fin n → F) // IsPrimary X ∧ psiPath X = P} :=
      { toFun := fun ⟨⟨X, hX⟩, hP⟩ ↦ ⟨X, hX, (Finset.mem_filter.mp hP).2⟩
        invFun := fun ⟨X, hX, hP⟩ ↦ ⟨⟨X, hX⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_coe, Fintype.card_congr e, fintypeCard_primary_psiPath_eq P]
  rw [hcnt]

/-- Ring-valued form of `qBinom_eq_sum_motzkinPath_poset` for `q = (Fintype.card F : R)`. -/
theorem qBinom_eq_sum_motzkinPath_poset_ring {F R : Type*} [Field F] [Fintype F] [CommRing R]
    (n k : ℕ) :
    qBinom (Fintype.card F : R) n k =
      ∑ P : MotzkinPath n, ((Fintype.card F : R) - 1) ^ downCount P *
        motzkinWeight (Fintype.card F : R) P *
        (if downCount P ≤ k then ((n - 2 * downCount P).choose (k - downCount P) : R) else 0) := by
  have hnat := congrArg (Nat.castRingHom R) (qBinom_eq_sum_motzkinPath_poset (F := F) n k)
  have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
  rw [RingHom.map_qBinom, map_sum] at hnat
  simp_rw [map_mul, map_pow, RingHom.map_motzkinWeight] at hnat
  simp only [eq_natCast, Nat.cast_sub h1, Nat.cast_one] at hnat
  convert hnat using 2 with P
  split_ifs <;> simp

/-- **Poset-theoretic proof of the Galois number expansion**: for any finite field `F`,
`galoisNumber (Fintype.card F) n` equals the Motzkin-path power-of-two sum via
`isSymmetricBooleanDecomp_subspace`, `card_eq_sum_pow_sbd`, `fintypeCard_primary_psiPath_eq`,
and `galoisNumber_card_eq_card_submodule`. -/
theorem galoisNumber_eq_sum_motzkinPath_poset {F : Type*} [Field F] [Fintype F] (n : ℕ) :
    galoisNumber (Fintype.card F) n =
      ∑ P : MotzkinPath n, (Fintype.card F - 1) ^ downCount P *
        motzkinWeight (Fintype.card F) P * 2 ^ (n - 2 * downCount P) := by
  classical
  let ι := {X : Submodule F (Fin n → F) // IsPrimary X}
  let _ : Fintype ι := Fintype.ofFinite ι
  have hsum := card_eq_sum_pow_sbd (isSymmetricBooleanDecomp_subspace F n) (fun X : ι ↦ X.1)
    (fun X ↦ ⟨mem_booleanBlock_iff.mpr ⟨∅, Finset.empty_subset _, insSet_empty X.1⟩,
      fun Y hY ↦ by
        obtain ⟨I, hI, rfl⟩ := mem_booleanBlock_iff.mp hY
        exact le_insSet (subset_setCols_sdiff_of_isPrimary X.2 hI)⟩)
  rw [← galoisNumber_card_eq_card_submodule (F := F) n] at hsum
  rw [hsum, ← Finset.sum_fiberwise_of_maps_to (g := fun X : ι ↦ psiPath X.1)
    (t := (Finset.univ : Finset (MotzkinPath n))) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  have hconst : ∀ X ∈ Finset.univ.filter (fun X : ι ↦ psiPath X.1 = P),
      2 ^ (n - 2 * subspaceRank X.1) = 2 ^ (n - 2 * downCount P) := fun X hX ↦ by
    rw [Finset.mem_filter] at hX
    rw [subspaceRank_primary X.2, hX.2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hcnt : #(Finset.univ.filter (fun X : ι ↦ psiPath X.1 = P)) =
      (Fintype.card F - 1) ^ downCount P * motzkinWeight (Fintype.card F) P := by
    let e : ↥(Finset.univ.filter (fun X : ι ↦ psiPath X.1 = P)) ≃
        {X : Submodule F (Fin n → F) // IsPrimary X ∧ psiPath X = P} :=
      { toFun := fun ⟨⟨X, hX⟩, hP⟩ ↦ ⟨X, hX, (Finset.mem_filter.mp hP).2⟩
        invFun := fun ⟨X, hX, hP⟩ ↦ ⟨⟨X, hX⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_coe, Fintype.card_congr e, fintypeCard_primary_psiPath_eq P]
  rw [hcnt]

/-- Ring-valued form of `galoisNumber_eq_sum_motzkinPath_poset` for `q = (Fintype.card F : R)`. -/
theorem galoisNumber_eq_sum_motzkinPath_poset_ring {F R : Type*} [Field F] [Fintype F]
    [CommRing R] (n : ℕ) :
    galoisNumber (Fintype.card F : R) n =
      ∑ P : MotzkinPath n, ((Fintype.card F : R) - 1) ^ downCount P *
        motzkinWeight (Fintype.card F : R) P * (2 : R) ^ (n - 2 * downCount P) := by
  have hnat := congrArg (Nat.castRingHom R) (galoisNumber_eq_sum_motzkinPath_poset (F := F) n)
  have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
  rw [RingHom.map_galoisNumber, map_sum] at hnat
  simp_rw [map_mul, map_pow, RingHom.map_motzkinWeight] at hnat
  simp only [eq_natCast, Nat.cast_sub h1, Nat.cast_one, Nat.cast_ofNat] at hnat
  exact hnat

end Theorem12AndTheorem11

/-! ### Explicit Symmetric Chain Decomposition and SCD Algorithm (`bp.tex` lines 1614–1655) -/

section ExplicitSCDAndAlgorithm

variable {F : Type*} [Field F] {n : ℕ}

/-- The unique chain in `btkChainDecomp l (fun _ ↦ 1)` containing `u : Fin l → Fin 2`. -/
noncomputable def btkChainOf {l : ℕ} (u : Fin l → Fin 2) : Finset (Fin l → Fin 2) := by
  classical
  exact ((isSymmetricChainDecomp_btkChainDecomp l (fun _ ↦ 1)).existsUnique_mem u).choose

theorem btkChainOf_mem_decomp {l : ℕ} (u : Fin l → Fin 2) :
    btkChainOf u ∈ btkChainDecomp l (fun _ ↦ 1) := by
  classical
  exact ((isSymmetricChainDecomp_btkChainDecomp l (fun _ ↦ 1)).existsUnique_mem u).choose_spec.1.1

theorem mem_btkChainOf {l : ℕ} (u : Fin l → Fin 2) : u ∈ btkChainOf u := by
  classical
  exact ((isSymmetricChainDecomp_btkChainDecomp l (fun _ ↦ 1)).existsUnique_mem u).choose_spec.1.2

theorem eq_btkChainOf_of_mem {l : ℕ} {C : Finset (Fin l → Fin 2)}
    (hC : C ∈ btkChainDecomp l (fun _ ↦ 1)) {u : Fin l → Fin 2} (hu : u ∈ C) :
    C = btkChainOf u := by
  classical
  exact ((isSymmetricChainDecomp_btkChainDecomp l (fun _ ↦ 1)).existsUnique_mem u).choose_spec.2
    C ⟨hC, hu⟩

theorem btkChainOf_eq_of_mem {l : ℕ} {u v : Fin l → Fin 2} (hv : v ∈ btkChainOf u) :
    btkChainOf v = btkChainOf u :=
  (eq_btkChainOf_of_mem (btkChainOf_mem_decomp u) hv).symm

/-- Explicit symmetric chain containing `X : Submodule F (Fin n → F)` (over any field `F`),
obtained by transferring `btkChainDecomp (#(setCols X)) (fun _ ↦ 1)` along `insSet X₀`. -/
noncomputable def chainOfSubspace (X : Submodule F (Fin n → F)) :
    Finset (Submodule F (Fin n → F)) :=
  let _ := Classical.decEq (Submodule F (Fin n → F))
  let J := setCols X
  let I := subsetCols X
  let X₀ := delSet X I
  let u := piOfSubset J I
  (btkChainOf u).image fun v ↦ insSet X₀ (subsetOfPi J v)

/-- Definitional unfolding of `chainOfSubspace`. -/
theorem chainOfSubspace_def (X : Submodule F (Fin n → F)) :
    chainOfSubspace X =
      let _ := Classical.decEq (Submodule F (Fin n → F))
      let J := setCols X
      let I := subsetCols X
      let X₀ := delSet X I
      let u := piOfSubset J I
      (btkChainOf u).image fun v ↦ insSet X₀ (subsetOfPi J v) := by
  unfold chainOfSubspace
  rfl

private lemma subsetCols_subset_setCols (X : Submodule F (Fin n → F)) :
    subsetCols X ⊆ setCols X :=
  Finset.inter_subset_left

/-- Membership characterization for `chainOfSubspace X`. -/
theorem mem_chainOfSubspace_iff {X Y : Submodule F (Fin n → F)} :
    Y ∈ chainOfSubspace X ↔ ∃ v ∈ btkChainOf (piOfSubset (setCols X) (subsetCols X)),
      insSet (delSet X (subsetCols X)) (subsetOfPi (setCols X) v) = Y := by
  let _ := Classical.decEq (Submodule F (Fin n → F))
  rw [chainOfSubspace_def]
  simp only [Finset.mem_image]

/-- Every subspace belongs to its own chain `chainOfSubspace X`. -/
theorem mem_chainOfSubspace_self (X : Submodule F (Fin n → F)) : X ∈ chainOfSubspace X := by
  refine mem_chainOfSubspace_iff.mpr ⟨piOfSubset (setCols X) (subsetCols X),
    mem_btkChainOf _, ?_⟩
  rw [subsetOfPi_piOfSubset (subsetCols_subset_setCols X), insSet_delSet Finset.Subset.rfl]

private lemma image_btkChainOf_congr (X₀ : Submodule F (Fin n → F))
    {K₁ K₂ : Finset (Fin n)} (hK : K₁ = K₂) {I₁ I₂ : Finset (Fin n)} (hI : I₁ = I₂) :
    (let _ := Classical.decEq (Submodule F (Fin n → F))
    (btkChainOf (piOfSubset K₁ I₁)).image fun w ↦ insSet X₀ (subsetOfPi K₁ w)) =
    (let _ := Classical.decEq (Submodule F (Fin n → F))
    (btkChainOf (piOfSubset K₂ I₂)).image fun w ↦ insSet X₀ (subsetOfPi K₂ w)) := by
  subst hK hI
  rfl

/-- Every element `Y ∈ chainOfSubspace X` generates the exact same chain. -/
theorem chainOfSubspace_eq_of_mem {X Y : Submodule F (Fin n → F)} (hY : Y ∈ chainOfSubspace X) :
    chainOfSubspace Y = chainOfSubspace X := by
  obtain ⟨v, hv, rfl⟩ := mem_chainOfSubspace_iff.mp hY
  let J := setCols X
  let I := subsetCols X
  let X₀ := delSet X I
  let I' := subsetOfPi J v
  have hX₀ : IsPrimary X₀ := isPrimary_delSet_subsetCols X
  have hset₀ : setCols X₀ = J := setCols_delSet Finset.Subset.rfl
  have hI'J : I' ⊆ J := subsetOfPi_subset J v
  have hI'_sdiff : I' ⊆ setCols X₀ \ subsetCols X₀ :=
    subset_setCols_sdiff_of_isPrimary hX₀ (Finset.Subset.trans hI'J hset₀.symm.subset)
  have hsetY : setCols (insSet X₀ I') = J := (setCols_insSet hI'_sdiff).trans hset₀
  have hsubY : subsetCols (insSet X₀ I') = I' := by
    rw [subsetCols_insSet hI'_sdiff, subsetCols_eq_empty_of_isPrimary hX₀, Finset.empty_union]
  have hdelY : delSet (insSet X₀ I') (subsetCols (insSet X₀ I')) = X₀ := by
    rw [hsubY, delSet_insSet hI'_sdiff]
  rw [chainOfSubspace_def, chainOfSubspace_def]
  dsimp only
  rw [hdelY, image_btkChainOf_congr X₀ hsetY hsubY, piOfSubset_subsetOfPi J v,
    btkChainOf_eq_of_mem hv]

private lemma subspaceRank_insSet_subsetOfPi (X : Submodule F (Fin n → F))
    (v : Fin #(setCols X) → Fin 2) :
    subspaceRank (insSet (delSet X (subsetCols X)) (subsetOfPi (setCols X) v)) =
      downCount (psiPath X) + Order.chainProdRank (fun _ : Fin #(setCols X) ↦ 1) v := by
  have hX₀ := isPrimary_delSet_subsetCols X
  have hset₀ : setCols (delSet X (subsetCols X)) = setCols X := setCols_delSet Finset.Subset.rfl
  have hv_sdiff := subset_setCols_sdiff_of_isPrimary hX₀
    (Finset.Subset.trans (subsetOfPi_subset (setCols X) v) hset₀.symm.subset)
  rw [subspaceRank_def, finrank_insSet hv_sdiff, ← subspaceRank_def,
    subspaceRank_primary hX₀, psiPath_delSet Finset.Subset.rfl, subsetOfPi_def,
    Finset.card_map, card_piFinTwoOrderIsoFinset]

/-- Over any field `F`, `chainOfSubspace X` is a symmetric chain in `Submodule F (Fin n → F)`. -/
theorem isSymmetricChain_chainOfSubspace (X : Submodule F (Fin n → F)) :
    Order.IsSymmetricChain (subspaceRank (F := F) (n := n)) n (chainOfSubspace X) := by
  let J := setCols X
  let I := subsetCols X
  let X₀ := delSet X I
  let u := piOfSubset J I
  let C₀ := btkChainOf u
  have hX₀ : IsPrimary X₀ := isPrimary_delSet_subsetCols X
  have hset₀ : setCols X₀ = J := setCols_delSet Finset.Subset.rfl
  have hC₀ : Order.IsSymmetricChain (Order.chainProdRank fun _ : Fin #J ↦ 1) (∑ _ : Fin #J, 1) C₀ :=
    (isSymmetricChainDecomp_btkChainDecomp #J (fun _ ↦ 1)).isSymmetricChain
      (btkChainOf_mem_decomp u)
  have hsum_J : (∑ _ : Fin #J, (1 : ℕ)) = #J := by simp
  rw [hsum_J] at hC₀
  let r₀ := downCount (psiPath X)
  have hcardJ : #J = n - 2 * r₀ := card_setCols_eq X
  have h2r₀ : 2 * r₀ ≤ n := two_mul_downCount_le (psiPath X)
  let lo₀ := Order.chainMinRank (Order.chainProdRank fun _ : Fin #J ↦ 1) C₀
  have h2lo₀ : 2 * lo₀ ≤ #J := hC₀.two_mul_chainMinRank_le
  have hmap_rank : ∀ v : Fin #J → Fin 2,
      subspaceRank (insSet X₀ (subsetOfPi J v)) =
        r₀ + Order.chainProdRank (fun _ : Fin #J ↦ 1) v := subspaceRank_insSet_subsetOfPi X
  have hmap_le : ∀ v₁ v₂ : Fin #J → Fin 2,
      insSet X₀ (subsetOfPi J v₁) ≤ insSet X₀ (subsetOfPi J v₂) ↔ v₁ ≤ v₂ := fun v₁ v₂ ↦ by
    rw [insSet_le_insSet_iff hX₀
      (Finset.Subset.trans (subsetOfPi_subset J v₁) hset₀.symm.subset)
      (Finset.Subset.trans (subsetOfPi_subset J v₂) hset₀.symm.subset)]
    exact (setColsSubsetOrderIso J).le_iff_le (x := v₁) (y := v₂)
  have hchain : IsChain (· ≤ ·) (chainOfSubspace X : Set (Submodule F (Fin n → F))) := by
    intro Y₁ hY₁ Y₂ hY₂ hne
    obtain ⟨v₁, hv₁, rfl⟩ := mem_chainOfSubspace_iff.mp (Finset.mem_coe.mp hY₁)
    obtain ⟨v₂, hv₂, rfl⟩ := mem_chainOfSubspace_iff.mp (Finset.mem_coe.mp hY₂)
    have hvne : v₁ ≠ v₂ := fun h ↦ hne (congrArg (fun v ↦ insSet X₀ (subsetOfPi J v)) h)
    rcases hC₀.isChain hv₁ hv₂ hvne with hle | hle
    · exact Or.inl ((hmap_le v₁ v₂).mpr hle)
    · exact Or.inr ((hmap_le v₂ v₁).mpr hle)
  have himg : (chainOfSubspace X).image (subspaceRank (F := F) (n := n)) =
      Finset.Icc (lo₀ + r₀) (n - (lo₀ + r₀)) := by
    ext k
    simp only [Finset.mem_image, mem_chainOfSubspace_iff, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      have hmem := hC₀.mem_image_rank_iff.mp (Finset.mem_image_of_mem _ hv)
      rw [hmap_rank v]
      omega
    · rintro ⟨hk₁, hk₂⟩
      have hmem : k - r₀ ∈ C₀.image (Order.chainProdRank fun _ : Fin #J ↦ 1) :=
        hC₀.mem_image_rank_iff.mpr ⟨by omega, by omega⟩
      obtain ⟨v, hv, hvk⟩ := Finset.mem_image.mp hmem
      refine ⟨insSet X₀ (subsetOfPi J v), ⟨v, hv, rfl⟩, ?_⟩
      rw [hmap_rank v, hvk]
      omega
  refine ⟨⟨X, mem_chainOfSubspace_self X⟩, ⟨hchain, ?_, lo₀ + r₀, n - (lo₀ + r₀), himg⟩,
    lo₀ + r₀, by omega, himg⟩
  intro Y₁ _ Y₂ _ hlt
  exact (isRankFunction_subspaceRank F n).lt_of_lt hlt

end ExplicitSCDAndAlgorithm

/-- The explicit symmetric chain decomposition of `Submodule F (Fin n → F)` over a finite field
`F`, obtained as the image of `chainOfSubspace`. -/
noncomputable def explicitSCD (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Finset (Finset (Submodule F (Fin n → F))) :=
  let _ := Classical.decEq (Submodule F (Fin n → F))
  (Finset.univ : Finset (Submodule F (Fin n → F))).image chainOfSubspace

/-- Definitional unfolding of `explicitSCD`. -/
theorem explicitSCD_def (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    explicitSCD F n =
      let _ := Classical.decEq (Submodule F (Fin n → F))
      (Finset.univ : Finset (Submodule F (Fin n → F))).image chainOfSubspace := by
  unfold explicitSCD
  rfl

/-- Every `chainOfSubspace X` belongs to `explicitSCD F n`. -/
theorem chainOfSubspace_mem_explicitSCD {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (X : Submodule F (Fin n → F)) :
    chainOfSubspace X ∈ explicitSCD F n := by
  let _ := Classical.decEq (Submodule F (Fin n → F))
  rw [explicitSCD_def]
  exact Finset.mem_image_of_mem chainOfSubspace (Finset.mem_univ X)

/-- Over any finite field `F`, `explicitSCD F n` is a symmetric chain decomposition of
`Submodule F (Fin n → F)` with respect to `subspaceRank` and top rank `n`. -/
theorem isSymmetricChainDecomp_subspace (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Order.IsSymmetricChainDecomp (subspaceRank (F := F) (n := n)) n (explicitSCD F n) := by
  let _ := Classical.decEq (Submodule F (Fin n → F))
  rw [explicitSCD_def, Order.isSymmetricChainDecomp_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    rw [Finset.mem_image] at hC
    rcases hC with ⟨X, _, rfl⟩
    exact isSymmetricChain_chainOfSubspace X
  · intro C₁ hC₁ C₂ hC₂ hne
    rw [Finset.mem_coe, Finset.mem_image] at hC₁ hC₂
    rcases hC₁ with ⟨X₁, _, rfl⟩
    rcases hC₂ with ⟨X₂, _, rfl⟩
    change Disjoint (chainOfSubspace X₁) (chainOfSubspace X₂)
    rw [Finset.disjoint_left]
    intro Z hZ₁ hZ₂
    apply hne
    rw [← chainOfSubspace_eq_of_mem hZ₁, chainOfSubspace_eq_of_mem hZ₂]
  · ext X
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
    exact ⟨chainOfSubspace X, ⟨X, rfl⟩, mem_chainOfSubspace_self X⟩

section SCDAlgorithm

variable {F : Type*} [Field F] {n : ℕ}

/-- Given `X : Submodule F (Fin n → F)`, compute `J = setCols X = [n] \ (L(X) ∆ R(X))`,
`I = subsetCols X = L(X) ∩ R(X)`, locate `I` inside the transferred symmetric chain decomposition
of `B(J)`, return `none` if `I` is a top element, and otherwise return
`some (insSet (delSet X I) I')` where `I' = insert j I` covers `I`. -/
noncomputable def scdCoverStep (X : Submodule F (Fin n → F)) :
    Option (Submodule F (Fin n → F)) :=
  let J := setCols X
  let I := subsetCols X
  let u := piOfSubset J I
  let C := btkChainOf u
  let next := C.filter fun v ↦
    Order.chainProdRank (fun _ : Fin #J ↦ 1) v =
      Order.chainProdRank (fun _ : Fin #J ↦ 1) u + 1
  let _ := Classical.propDecidable
  if h : next.Nonempty then
    some (insSet (delSet X I) (subsetOfPi J (Classical.choose h)))
  else none

/-- Definitional unfolding of `scdCoverStep`. -/
theorem scdCoverStep_def (X : Submodule F (Fin n → F)) :
    scdCoverStep X =
      let J := setCols X
      let I := subsetCols X
      let u := piOfSubset J I
      let C := btkChainOf u
      let next := C.filter fun v ↦
        Order.chainProdRank (fun _ : Fin #J ↦ 1) v =
          Order.chainProdRank (fun _ : Fin #J ↦ 1) u + 1
      let _ := Classical.propDecidable
      if h : next.Nonempty then
        some (insSet (delSet X I) (subsetOfPi J (Classical.choose h)))
      else none := by
  unfold scdCoverStep
  rfl

private lemma btkChain_unique_succ {l : ℕ} {u v₁ v₂ : Fin l → Fin 2}
    (hv₁ : v₁ ∈ btkChainOf u) (hv₂ : v₂ ∈ btkChainOf u)
    (hr₁ : Order.chainProdRank (fun _ : Fin l ↦ 1) v₁ =
      Order.chainProdRank (fun _ : Fin l ↦ 1) u + 1)
    (hr₂ : Order.chainProdRank (fun _ : Fin l ↦ 1) v₂ =
      Order.chainProdRank (fun _ : Fin l ↦ 1) u + 1) : v₁ = v₂ := by
  have hC := (isSymmetricChainDecomp_btkChainDecomp l (fun _ ↦ 1)).isSymmetricChain
    (btkChainOf_mem_decomp u)
  exact hC.injOn hv₁ hv₂ (hr₁.trans hr₂.symm)

private lemma strictMono_of_covBy {α : Type*} [Preorder α] {h : ℕ} {x : Fin h → α}
    (hcov : ∀ i : Fin h, ∀ hi : i.val + 1 < h, x i ⋖ x ⟨i.val + 1, hi⟩)
    {a b : ℕ} (ha : a < h) (hb : b < h) (hab : a < b) : x ⟨a, ha⟩ < x ⟨b, hb⟩ := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hb' : b < h := Nat.lt_of_succ_lt hb
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hab) with hlt' | rfl
    · exact (ih hb' hlt').trans (hcov ⟨b, hb'⟩ hb).lt
    · exact (hcov ⟨a, ha⟩ hb).lt

private lemma chainProdRank_add_one_of_covBy {l : ℕ} {a b : Fin l → Fin 2} (hab : a ⋖ b) :
    Order.chainProdRank (fun _ : Fin l ↦ 1) b =
      Order.chainProdRank (fun _ : Fin l ↦ 1) a + 1 := by
  rw [Pi.covBy_iff] at hab
  rcases hab with ⟨i, hcov_i, hne⟩
  rw [Order.chainProdRank_def, Order.chainProdRank_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hsum_eq : ∑ j ∈ Finset.univ.erase i, (b j : ℕ) =
      ∑ j ∈ Finset.univ.erase i, (a j : ℕ) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hne j (Finset.mem_erase.mp hj).1]
  rw [hsum_eq]
  have hbi : (b i).val = (a i).val + 1 := by
    have := (a i).isLt; have := (b i).isLt
    have hlt_val : (a i).val < (b i).val := hcov_i.1
    omega
  omega

private lemma btkChain_covBy_iff {l : ℕ} {u v : Fin l → Fin 2}
    (hv : v ∈ btkChainOf u) :
    u ⋖ v ↔
      Order.chainProdRank (fun _ : Fin l ↦ 1) v =
        Order.chainProdRank (fun _ : Fin l ↦ 1) u + 1 := by
  have hC := (isSymmetricChainDecomp_btkChainDecomp l (fun _ ↦ 1)).isSymmetricChain
    (btkChainOf_mem_decomp u)
  have hu : u ∈ btkChainOf u := mem_btkChainOf u
  have hstrict : ∀ a b : Fin l → Fin 2, a < b →
      Order.chainProdRank (fun _ : Fin l ↦ 1) a <
        Order.chainProdRank (fun _ : Fin l ↦ 1) b := fun a b hab ↦
    Order.chainProdRank_strictMono _ hab
  constructor
  · intro huv
    obtain ⟨h, hh, x, hcov, _, hCeq⟩ :=
      (isSymmetricChain_iff_exists_covBy
        ⟨fun x ↦ Order.chainProdRank_le_sum _ x, hstrict,
          fun _ _ hab ↦ chainProdRank_add_one_of_covBy hab⟩).mp hC
    obtain ⟨i, rfl⟩ := Set.mem_range.mp (hCeq ▸ Finset.mem_coe.mpr hu)
    obtain ⟨j, rfl⟩ := Set.mem_range.mp (hCeq ▸ Finset.mem_coe.mpr hv)
    have hr_lt := hstrict _ _ huv.lt
    have hlt_ij : i.val < j.val := by
      by_contra hji
      have hle : x j ≤ x i := by
        rcases Nat.eq_or_lt_of_le (not_lt.mp hji) with heq | hlt
        · exact le_of_eq (congrArg x (Fin.ext heq))
        · exact (strictMono_of_covBy hcov j.isLt i.isLt hlt).le
      exact absurd (Order.chainProdRank_mono _ hle) (not_le.mpr hr_lt)
    have hsucc : j.val = i.val + 1 := by
      by_contra hne
      have hi1 : i.val + 1 < h := by omega
      exact huv.2 (hcov i hi1).lt (strictMono_of_covBy hcov hi1 j.isLt (by omega))
    have hr_x : ∀ (k : ℕ) (hk : k < h),
        Order.chainProdRank (fun _ : Fin l ↦ 1) (x ⟨k, hk⟩) =
          Order.chainProdRank (fun _ : Fin l ↦ 1) (x ⟨0, hh⟩) + k := by
      intro k hk
      induction k with
      | zero => simp
      | succ k' ih =>
        have hk' : k' < h := Nat.lt_of_succ_lt hk
        rw [chainProdRank_add_one_of_covBy (hcov ⟨k', hk'⟩ hk), ih hk', add_assoc]
    have hri := hr_x i.val i.isLt
    have hrj := hr_x j.val j.isLt
    change Order.chainProdRank (fun _ : Fin l ↦ 1) (x i) = _ at hri
    change Order.chainProdRank (fun _ : Fin l ↦ 1) (x j) = _ at hrj
    rw [hrj, hri, hsucc, add_assoc]
  · intro hrk
    have hlt : u < v := by
      rcases hC.isChain hu hv (fun h ↦ by subst h; omega) with hle | hle
      · exact lt_of_le_of_ne hle fun h ↦ by subst h; omega
      · exfalso
        have := Order.chainProdRank_mono (fun _ : Fin l ↦ 1) hle
        omega
    refine ⟨hlt, fun w huw hwv ↦ ?_⟩
    have h1 := hstrict u w huw
    have h2 := hstrict w v hwv
    omega

/-- Exact characterization of `scdCoverStep X = some Y`: `Y ∈ chainOfSubspace X` and `X ⋖ Y`. -/
theorem scdCoverStep_eq_some_iff {X Y : Submodule F (Fin n → F)} :
    scdCoverStep X = some Y ↔ Y ∈ chainOfSubspace X ∧ X ⋖ Y := by
  let J := setCols X
  let I := subsetCols X
  let X₀ := delSet X I
  let u := piOfSubset J I
  let C := btkChainOf u
  let next := C.filter fun v ↦
    Order.chainProdRank (fun _ : Fin #J ↦ 1) v =
      Order.chainProdRank (fun _ : Fin #J ↦ 1) u + 1
  have hX₀ : IsPrimary X₀ := isPrimary_delSet_subsetCols X
  have hset₀ : setCols X₀ = J := setCols_delSet Finset.Subset.rfl
  have hrank : ∀ v : Fin #J → Fin 2,
      subspaceRank (insSet X₀ (subsetOfPi J v)) =
        downCount (psiPath X) + Order.chainProdRank (fun _ : Fin #J ↦ 1) v :=
    subspaceRank_insSet_subsetOfPi X
  have hXeq : insSet X₀ (subsetOfPi J u) = X := by
    rw [subsetOfPi_piOfSubset (subsetCols_subset_setCols X), insSet_delSet Finset.Subset.rfl]
  constructor
  · intro hsome
    rw [scdCoverStep_def] at hsome
    dsimp only at hsome
    split_ifs at hsome with hne
    have hv_eq : insSet X₀ (subsetOfPi J (Classical.choose hne)) = Y := Option.some.inj hsome
    let v := Classical.choose hne
    have hv_mem := Finset.mem_filter.mp (Classical.choose_spec hne)
    have hcov_uv : u ⋖ v := (btkChain_covBy_iff hv_mem.1).mpr hv_mem.2
    have hlt_sub : insSet X₀ (subsetOfPi J u) < insSet X₀ (subsetOfPi J v) := by
      rw [lt_iff_le_and_ne]
      refine ⟨?_, fun heq ↦ ?_⟩
      · rw [insSet_le_insSet_iff hX₀
          (Finset.Subset.trans (subsetOfPi_subset J u) hset₀.symm.subset)
          (Finset.Subset.trans (subsetOfPi_subset J v) hset₀.symm.subset)]
        exact (setColsSubsetOrderIso J).monotone hcov_uv.lt.le
      · have hrk := congrArg (subspaceRank (F := F) (n := n)) heq
        rw [hrank u, hrank v] at hrk
        have h1 : Order.chainProdRank (fun _ : Fin #J ↦ 1) u =
            Order.chainProdRank (fun _ : Fin #J ↦ 1) v := Nat.add_left_cancel hrk
        have h2 : Order.chainProdRank (fun _ : Fin #J ↦ 1) v =
            Order.chainProdRank (fun _ : Fin #J ↦ 1) u + 1 := hv_mem.2
        exact Nat.ne_of_lt (Nat.lt_succ_self _) (h1.trans h2)
    have hrk_sub : subspaceRank (insSet X₀ (subsetOfPi J v)) =
        subspaceRank (insSet X₀ (subsetOfPi J u)) + 1 := by
      rw [hrank u, hrank v, hv_mem.2, add_assoc]
    have hv_eq' : insSet X₀ (subsetOfPi J v) = Y := hv_eq
    rw [hXeq, hv_eq'] at hlt_sub hrk_sub
    exact ⟨hv_eq' ▸ mem_chainOfSubspace_iff.mpr ⟨v, hv_mem.1, rfl⟩,
      (isRankFunction_subspaceRank F n).covBy_iff.mpr ⟨hlt_sub, hrk_sub⟩⟩
  · rintro ⟨hYC, hcov⟩
    obtain ⟨v, hvC, rfl⟩ := mem_chainOfSubspace_iff.mp hYC
    have hrk_cov : subspaceRank (insSet X₀ (subsetOfPi J v)) = subspaceRank X + 1 :=
      (isRankFunction_subspaceRank F n).covBy_iff.mp hcov |>.2
    have hvu : Order.chainProdRank (fun _ : Fin #J ↦ 1) v =
        Order.chainProdRank (fun _ : Fin #J ↦ 1) u + 1 := by
      conv_rhs at hrk_cov => rw [← hXeq]
      rw [hrank v, hrank u] at hrk_cov
      omega
    have hv_next : v ∈ next := Finset.mem_filter.mpr ⟨hvC, hvu⟩
    have hne : next.Nonempty := ⟨v, hv_next⟩
    rw [scdCoverStep_def]
    dsimp only
    split_ifs with hne'
    · congr 2
      have hch := Finset.mem_filter.mp (Classical.choose_spec hne')
      exact congrArg (fun w ↦ subsetOfPi J w) (btkChain_unique_succ hch.1 hvC hch.2 hvu)
    · exact absurd hne hne'

/-- Correctness of `scdCoverStep` on `some Y`: `X ⋖ Y`, `psiPath Y = psiPath X`,
`Y ∈ chainOfSubspace X`, `chainOfSubspace Y = chainOfSubspace X`, and
`Y = insSet (delSet X (subsetCols X)) (insert j (subsetCols X))` for a column
`j ∈ setCols X \ subsetCols X`. -/
theorem scdCoverStep_eq_some_covBy {X Y : Submodule F (Fin n → F)}
    (h : scdCoverStep X = some Y) :
    X ⋖ Y ∧ psiPath Y = psiPath X ∧ Y ∈ chainOfSubspace X ∧
      chainOfSubspace Y = chainOfSubspace X ∧
      ∃ j ∈ setCols X \ subsetCols X,
        Y = insSet (delSet X (subsetCols X)) (insert j (subsetCols X)) := by
  obtain ⟨hYC, hcov⟩ := scdCoverStep_eq_some_iff.mp h
  obtain ⟨v, hvC, hYv⟩ := mem_chainOfSubspace_iff.mp hYC
  let J := setCols X
  let I := subsetCols X
  let X₀ := delSet X I
  let u := piOfSubset J I
  have hX₀ : IsPrimary X₀ := isPrimary_delSet_subsetCols X
  have hset₀ : setCols X₀ = J := setCols_delSet Finset.Subset.rfl
  have hXeq : insSet X₀ (subsetOfPi J u) = X := by
    rw [subsetOfPi_piOfSubset (subsetCols_subset_setCols X), insSet_delSet Finset.Subset.rfl]
  have hrk_cov : subspaceRank Y = subspaceRank X + 1 :=
    (isRankFunction_subspaceRank F n).covBy_iff.mp hcov |>.2
  have hrank := subspaceRank_insSet_subsetOfPi X
  have hrkY :
      subspaceRank Y = downCount (psiPath X) + Order.chainProdRank (fun _ : Fin #J ↦ 1) v := by
    have hr := hrank v
    rwa [hYv] at hr
  have hrkX :
      subspaceRank X = downCount (psiPath X) + Order.chainProdRank (fun _ : Fin #J ↦ 1) u := by
    have hr := hrank u
    rwa [hXeq] at hr
  have hvu : Order.chainProdRank (fun _ : Fin #J ↦ 1) v =
      Order.chainProdRank (fun _ : Fin #J ↦ 1) u + 1 := by
    omega
  have huv_cov : u ⋖ v := (btkChain_covBy_iff hvC).mpr hvu
  have hII'_cov : subsetOfPi J u ⋖ subsetOfPi J v := by
    let e := piFinTwoOrderIsoFinset #J
    have h1 : e u ⋖ e v := ⟨e.strictMono huv_cov.lt, fun S hS1 hS2 ↦ huv_cov.2
      (by simpa [e] using e.symm.strictMono hS1) (by simpa [e] using e.symm.strictMono hS2)⟩
    rcases Finset.covBy_iff_exists_insert.mp h1 with ⟨k, hk, hkv⟩
    let emb : Fin #J ↪ Fin n :=
      ⟨fun i ↦ (J.orderIsoOfFin rfl i).1,
        fun _ _ h' ↦ (J.orderIsoOfFin rfl).injective (Subtype.ext h')⟩
    have hmap : subsetOfPi J v = insert (emb k) (subsetOfPi J u) := by
      rw [subsetOfPi_def, subsetOfPi_def, ← hkv, Finset.map_insert]
    rw [hmap]
    refine Finset.covBy_iff_exists_insert.mpr ⟨emb k, fun hmem ↦ ?_, rfl⟩
    rw [subsetOfPi_def, Finset.mem_map] at hmem
    rcases hmem with ⟨k', hk', hk'eq⟩
    exact hk (emb.injective hk'eq ▸ hk')
  rcases Finset.covBy_iff_exists_insert.mp hII'_cov with ⟨j, hjI, hjv⟩
  rw [subsetOfPi_piOfSubset (subsetCols_subset_setCols X)] at hjv hjI
  have hj_sdiff : j ∈ setCols X \ subsetCols X := by
    refine Finset.mem_sdiff.mpr ⟨subsetOfPi_subset J v ?_, hjI⟩
    rw [← hjv]
    exact Finset.mem_insert_self j _
  have hpsi : psiPath Y = psiPath X := by
    rw [← hYv]
    have hv_sdiff := subset_setCols_sdiff_of_isPrimary hX₀
      (Finset.Subset.trans (subsetOfPi_subset J v) hset₀.symm.subset)
    rw [psiPath_insSet hv_sdiff, psiPath_delSet Finset.Subset.rfl]
  exact ⟨hcov, hpsi, hYC, chainOfSubspace_eq_of_mem hYC, j, hj_sdiff, by rw [← hYv, ← hjv]⟩

/-- Correctness of `scdCoverStep` on `none`: `scdCoverStep X = none` iff `X` is the maximum (top)
element of `chainOfSubspace X`. -/
theorem scdCoverStep_eq_none_iff_isTop (X : Submodule F (Fin n → F)) :
    scdCoverStep X = none ↔ ∀ Y ∈ chainOfSubspace X, Y ≤ X := by
  have hsym := isSymmetricChain_chainOfSubspace X
  have hr := isRankFunction_subspaceRank F n
  obtain ⟨h, hh, x, hcov, _, hCeq⟩ := (isSymmetricChain_iff_exists_covBy hr).mp hsym
  obtain ⟨i, hxi⟩ := Set.mem_range.mp (hCeq ▸ Finset.mem_coe.mpr (mem_chainOfSubspace_self X))
  constructor
  · intro hnone Y hYC
    obtain ⟨j, rfl⟩ := Set.mem_range.mp (hCeq ▸ Finset.mem_coe.mpr hYC)
    rcases le_or_gt j.val i.val with hji | hij
    · rcases eq_or_lt_of_le hji with heq | hlt
      · exact le_of_eq (hxi ▸ congrArg x (Fin.ext heq))
      · exact (hxi ▸ strictMono_of_covBy hcov j.isLt i.isLt hlt).le
    · exfalso
      have hi1 : i.val + 1 < h := by omega
      have hY1 : x ⟨i.val + 1, hi1⟩ ∈ chainOfSubspace X :=
        Finset.mem_coe.mp (hCeq ▸ Set.mem_range_self _)
      have hcov1 : X ⋖ x ⟨i.val + 1, hi1⟩ := hxi ▸ hcov i hi1
      have hsome := scdCoverStep_eq_some_iff.mpr ⟨hY1, hcov1⟩
      rw [hnone] at hsome
      cases hsome
  · intro htop
    by_contra hne
    obtain ⟨Y, hY⟩ := Option.ne_none_iff_exists'.mp hne
    obtain ⟨hYC, hcovY⟩ := scdCoverStep_eq_some_iff.mp hY
    exact absurd (htop Y hYC) (not_le_of_gt hcovY.lt)

end SCDAlgorithm

/-- Whether, for every finite field `K` and dimension `n`, the subspace lattice
`Submodule K (Fin n → K)` admits an orthogonal symmetric Jordan basis supporting
`explicitSCD K n` (with respect to the canonical subspace dimension rank function
`subspaceRank`). Note that this statement existentially quantifies over the orthogonal symmetric
Jordan basis (whereas `[S3]` constructs a specific canonical orthogonal symmetric Jordan basis).
-/
def ExplicitSubspaceSjbSupportsScdQuestion : Prop :=
  ∀ (K : Type*) [Field K] [Fintype K] (n : ℕ),
    let _ : Finite (Submodule K (Fin n → K)) :=
      Finite.of_injective (fun W : Submodule K (Fin n → K) ↦ (W : Set (Fin n → K)))
        SetLike.coe_injective
    let _ : Fintype (Submodule K (Fin n → K)) := Fintype.ofFinite _
    ∃ 𝒥 : Finset (List ((Submodule K (Fin n → K)) →₀ ℂ)),
      IsSymmetricJordanBasis (subspaceRank (F := K) (n := n)) n 𝒥 ∧
      IsOrthogonalJordanBasis 𝒥 ∧
      SjbSupportsScd (subspaceRank (F := K) (n := n)) 𝒥 (explicitSCD K n)

end Papers.arxiv_2407_06559
