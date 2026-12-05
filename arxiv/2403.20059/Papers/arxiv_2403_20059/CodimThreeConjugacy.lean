module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Calderini, Roberto Civino, Riccardo
   Invernizzi, "Optimal s-boxes against alternative operations and linear propagation",
   arXiv:2403.20059 (v1), https://arxiv.org/abs/2403.20059, DOI:
   https://doi.org/10.1016/j.disc.2025.114870. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_20059.CodimThree
public import Papers.arxiv_2403_20059.CodimThreeExamples
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Codimension-Three Conjugacy Classification (`thm:coniugio_n3` & Corollary)

This module formalizes the codimension-three conjugacy classification (`sec5_n3.tex` L104–107 and
L183–217) from Calderini, Civino, and Invernizzi (*Optimal s-boxes against alternative operations
and linear propagation*, `arXiv:2403.20059v1`, Section 5 / Appendix `sec:n3`):

1. **General 6-bit full error-space example (`ex:n6_d3_u3`)**: `ex_n6_d3_u3` shows that every
   operation on $\mathbb{F}_2^6$ with $\dim(W_\circ) = \dim(U_\circ) = 3$ has
   $|H_\circ| = 86016$.
2. **Translation-group conjugacy (`thm:coniugio_n3`)**: `thm_coniugio_n3` proves that for $s \ge 5$
   and $\dim(W_\circ) = \dim(W_\diamond) = s - 3$, $T_\diamond = T_\circ^g$ for some
   $g \in \mathrm{GL}(V, +)$ if and only if $\dim(U_\circ) = \dim(U_\diamond)$.
3. **Automorphism-group conjugacy (`sec5_n3.tex` Corollary)**: `cor_coniugio_n3` proves that
   $H_\diamond = H_\circ^g$ for some $g \in \mathrm{GL}(V, +)$ if and only if
   $\dim(U_\circ) = \dim(U_\diamond)$, via the invariant-hyperplane obstruction distinguishing
   $\dim(U_\circ) = 2$ from $\dim(U_\circ) = 3$.

All results are proved under standard Lean axioms.
-/

public section

open scoped Affine Matrix

namespace Papers.arxiv_2403_20059

section ConjugacyClassification

private lemma zmod2_add_self_cc {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h1 : (1 : ZMod 2) + 1 = 0 := by decide
  calc x + x = ((1 : ZMod 2) + 1) • x := by rw [add_smul, one_smul]
    _ = 0 := by rw [h1, zero_smul]

private lemma zmod2_eq_of_add_eq_zero_cc {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {u v : M} (h : u + v = 0) : v = u := by
  calc v = (u + v) + u := by rw [add_comm u v, add_assoc, zmod2_add_self_cc, add_zero]
    _ = u := by rw [h, zero_add]

private lemma zmod2_cases_cc (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma finrank_map_linearEquiv_cc {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (g : V ≃ₗ[ZMod 2] V) (S : Submodule (ZMod 2) V) :
    Module.finrank (ZMod 2) (Submodule.map g.toLinearMap S) = Module.finrank (ZMod 2) S :=
  LinearEquiv.finrank_eq (Submodule.equivMapOfInjective g.toLinearMap g.injective S).symm

private lemma conjAffineSubgroup_def_cc {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (g : V ≃ₗ[ZMod 2] V) (T : Subgroup (V ≃ᵃ[ZMod 2] V)) :
    conjAffineSubgroup g T = T.map (MulAut.conj g.toAffineEquiv).toMonoidHom := rfl

private lemma conjAffineSubgroup_trans {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (g₁ g₂ : V ≃ₗ[ZMod 2] V) (T : Subgroup (V ≃ᵃ[ZMod 2] V)) :
    conjAffineSubgroup (g₁.trans g₂) T = conjAffineSubgroup g₂ (conjAffineSubgroup g₁ T) := by
  rw [conjAffineSubgroup_def_cc, conjAffineSubgroup_def_cc, conjAffineSubgroup_def_cc]
  ext τ; simp only [Subgroup.mem_map]; constructor
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨g₁.toAffineEquiv * σ * (g₁.toAffineEquiv)⁻¹, ⟨σ, hσ, rfl⟩, ?_⟩
    ext x; simp only [MulEquiv.coe_toMonoidHom]
    rw [conj_toAffineEquiv_apply, conj_toAffineEquiv_apply]
    simp [toAffineEquiv_symm]
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩; refine ⟨σ, hσ, ?_⟩
    ext x; simp only [MulEquiv.coe_toMonoidHom]
    rw [conj_toAffineEquiv_apply, conj_toAffineEquiv_apply, conj_toAffineEquiv_apply]; rfl

private lemma subgroup_eq_of_definingMatrix_eq {n d : ℕ} (hd : d ≤ n)
    {T₁ T₂ : Subgroup (Vec n ≃ᵃ[ZMod 2] Vec n)}
    (hT₁ : IsRegularElemAbelianTwoSubgroup T₁)
    (hT₂ : IsRegularElemAbelianTwoSubgroup T₂)
    (hDual₁ : IsDualTranslationSubgroup hT₁)
    (hDual₂ : IsDualTranslationSubgroup hT₂)
    (hW₁ : weakKeySubspace hT₁ = canonicalWeakKeySubspace n d hd)
    (hW₂ : weakKeySubspace hT₂ = canonicalWeakKeySubspace n d hd)
    (hTheta : definingMatrix hT₁ hd = definingMatrix hT₂ hd) : T₁ = T₂ := by
  have hForm₁ := hasCanonicalBlockForm_of_weakKeySubspace_eq hT₁ hd hDual₁ hW₁
  have hForm₂ := hasCanonicalBlockForm_of_weakKeySubspace_eq hT₂ hd hDual₂ hW₂
  have htrans_eq : ∀ a : Vec n, altTrans hT₁ a = altTrans hT₂ a := by
    intro a; ext x
    have h1 : altTrans hT₁ a x = altLinearPart hT₁ a x + a := by
      rw [← altAdd_def, altAdd_eq_linearPart_add]
    have h2 : altTrans hT₂ a x = altLinearPart hT₂ a x + a := by
      rw [← altAdd_def, altAdd_eq_linearPart_add]
    have hmul : altMul hT₁ x a = altMul hT₂ x a := by
      apply eq_of_mem_canonicalWeakKeySubspace_of_tailVec_eq hd
        (altMul_mem_canonicalWeakKeySubspace hT₁ hd hForm₁ x a)
        (altMul_mem_canonicalWeakKeySubspace hT₂ hd hForm₂ x a)
      ext k
      rw [altMul_tailVec_sum_eq hT₁ hd hForm₁ hDual₁,
        altMul_tailVec_sum_eq hT₂ hd hForm₂ hDual₂, hTheta]
    have hlin : altLinearPart hT₁ a x = altLinearPart hT₂ a x := by
      calc altLinearPart hT₁ a x
          = altMul hT₁ x a + x := by
            rw [altMul_eq_linearPart_add_self, add_assoc, zmod2_add_self_cc, add_zero]
        _ = altMul hT₂ x a + x := by rw [hmul]
        _ = altLinearPart hT₂ a x := by
            rw [altMul_eq_linearPart_add_self, add_assoc, zmod2_add_self_cc, add_zero]
    rw [h1, h2, hlin]
  ext τ; constructor
  · intro hτ; rw [← (altTrans_eq_iff hT₁).mpr ⟨hτ, rfl⟩, htrans_eq]; exact altTrans_mem hT₂ _
  · intro hτ; rw [← (altTrans_eq_iff hT₂).mpr ⟨hτ, rfl⟩, ← htrans_eq]; exact altTrans_mem hT₁ _

private noncomputable def stdCodimThreeTheta (s : ℕ) (hs : 5 ≤ s) (r : ℕ) :
    Matrix (Fin (s - (s - 3))) (Fin (s - (s - 3))) (Vec (s - 3)) :=
  Matrix.of fun i j ↦
    if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then stdBasis (s - 3) ⟨0, by omega⟩
    else if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) then stdBasis (s - 3) ⟨1, by omega⟩
    else if r = 3 ∧ ((i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1)) then
      if h3 : 3 ≤ s - 3 then stdBasis (s - 3) ⟨2, h3⟩ else 0
    else 0

private lemma definingMatrix_conj_blockDiag {s : ℕ} (hs : 5 ≤ s)
    {T : Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
    (hT : IsRegularElemAbelianTwoSubgroup T)
    (hDual : IsDualTranslationSubgroup hT)
    (hW : weakKeySubspace hT = canonicalWeakKeySubspace s (s - 3) (by omega))
    (uA : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2))
    (uD : Matrix.GeneralLinearGroup (Fin (s - 3)) (ZMod 2)) (i j : Fin 3) :
    let u := Classical.choose
      (isUnit_codimThreeBlockMatrix_of_isUnit hs (0 : Matrix (Fin 3) (Fin (s - 3)) (ZMod 2))
        uA.isUnit uD.isUnit)
    let hT' := isRegularElemAbelianTwoSubgroup_conj (rowLinearEquiv u) hT
    codimThreeEntry hs hT' i j =
      Matrix.vecMul
        (∑ k₁ : Fin 3, ∑ k₂ : Fin 3,
          (uA⁻¹.val i k₁ * uA⁻¹.val j k₂) • codimThreeEntry hs hT k₁ k₂)
        uD.val := by
  intro u hT'; have hd : s - 3 ≤ s := by omega
  have hForm := hasCanonicalBlockForm_of_weakKeySubspace_eq hT hd hDual hW
  have hu_eq : u.val = codimThreeBlockMatrix hs uA.val 0 uD.val :=
    Classical.choose_spec (isUnit_codimThreeBlockMatrix_of_isUnit hs 0 uA.isUnit uD.isUnit)
  have huinv_eq : u⁻¹.val = codimThreeBlockMatrix hs uA⁻¹.val 0 uD⁻¹.val :=
    codimThreeBlockMatrix_blockDiag_inv hs uA uD
  rw [codimThreeEntry_tailVec_eq, altMul_conj, rowLinearEquiv_apply, hu_eq,
    tailVec_vecMul_codimThreeBlockMatrix_of_mem_canonical hs uA.val 0 uD.val]
  · ext m; simp only [tailVec_apply, Matrix.vecMul, dotProduct]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have htail_eq :
        altMul hT (rowLinearEquiv u⁻¹ (stdBasis s ⟨j.val, by omega⟩))
          (rowLinearEquiv u⁻¹ (stdBasis s ⟨i.val, by omega⟩))
          ⟨(s - (s - 3)) + l.val, by omega⟩ =
        tailVec hd (altMul hT (rowLinearEquiv u⁻¹ (stdBasis s ⟨j.val, by omega⟩))
          (rowLinearEquiv u⁻¹ (stdBasis s ⟨i.val, by omega⟩))) l :=
      (tailVec_apply hd _ l).symm
    congr 1; rw [rowLinearEquiv_symm u, htail_eq,
      altMul_tailVec_sum_eq hT hd hForm hDual]
    let e3 : Fin 3 ≃ Fin (s - (s - 3)) := finCongr (by omega)
    rw [← Equiv.sum_comp e3]; simp_rw [← Equiv.sum_comp e3]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
    have hj_k₂ : rowLinearEquiv u⁻¹ (stdBasis s ⟨j.val, by omega⟩) ⟨(e3 k₂).val, by omega⟩ =
        uA⁻¹.val j k₂ := by
      rw [rowLinearEquiv_stdBasis, huinv_eq]
      have hj3 : (⟨j.val, by omega⟩ : Fin s).val < 3 := j.isLt
      have hk2 : (e3 k₂).val < 3 := by dsimp [e3]; omega
      simp only [codimThreeBlockMatrix_apply, hj3, hk2, ↓reduceDIte]; rfl
    have hi_k₁ : rowLinearEquiv u⁻¹ (stdBasis s ⟨i.val, by omega⟩) ⟨(e3 k₁).val, by omega⟩ =
        uA⁻¹.val i k₁ := by
      rw [rowLinearEquiv_stdBasis, huinv_eq]
      have hi3 : (⟨i.val, by omega⟩ : Fin s).val < 3 := i.isLt
      have hk1 : (e3 k₁).val < 3 := by dsimp [e3]; omega
      simp only [codimThreeBlockMatrix_apply, hi3, hk1, ↓reduceDIte]; rfl
    have hTheta_eq : definingMatrix hT hd (e3 k₁) (e3 k₂) = codimThreeEntry hs hT k₁ k₂ := by
      rw [codimThreeEntry_def]; rfl
    rw [hj_k₂, hi_k₁, hTheta_eq]; ring
  · rw [mem_canonicalWeakKeySubspace_iff]; intro r hr
    exact altMul_apply_lt_of_hasCanonicalBlockForm hT hd hForm _ _ hr

private lemma exists_conj_stdCodimThreeTheta {s : ℕ} (hs : 5 ≤ s)
    {T : Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
    (hT : IsRegularElemAbelianTwoSubgroup T)
    (hDual : IsDualTranslationSubgroup hT)
    (hW : weakKeySubspace hT = canonicalWeakKeySubspace s (s - 3) (by omega)) :
    ∃ g : Vec s ≃ₗ[ZMod 2] Vec s,
      let hT' := isRegularElemAbelianTwoSubgroup_conj g hT
      weakKeySubspace hT' = canonicalWeakKeySubspace s (s - 3) (by omega) ∧
      definingMatrix hT' (by omega : s - 3 ≤ s) =
        stdCodimThreeTheta s hs (Module.finrank (ZMod 2) (errorSubspace hT)) := by
  have hd : s - 3 ≤ s := by omega
  have hr_cases := prop_errorSubspace_finrank_codimThree hs hT hDual
    (by rw [hW, finrank_canonicalWeakKeySubspace])
  set r := Module.finrank (ZMod 2) (errorSubspace hT)
  have hr_le_d : r ≤ s - 3 := by
    have hle := Submodule.finrank_mono (errorSubspace_le_weakKeySubspace hT hDual)
    rw [hW, finrank_canonicalWeakKeySubspace] at hle; exact hle
  have conj_block : ∀ {T₀ : Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
      (hT₀ : IsRegularElemAbelianTwoSubgroup T₀) (hDual₀ : IsDualTranslationSubgroup hT₀)
      (hW₀ : weakKeySubspace hT₀ = canonicalWeakKeySubspace s (s - 3) hd)
      (uA : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2))
      (uD : Matrix.GeneralLinearGroup (Fin (s - 3)) (ZMod 2)),
      ∃ g₀ : Vec s ≃ₗ[ZMod 2] Vec s,
        let hT₁ := isRegularElemAbelianTwoSubgroup_conj g₀ hT₀
        weakKeySubspace hT₁ = canonicalWeakKeySubspace s (s - 3) hd ∧
        IsDualTranslationSubgroup hT₁ ∧
        ∀ i j : Fin 3, codimThreeEntry hs hT₁ i j =
          Matrix.vecMul (∑ k₁ : Fin 3, ∑ k₂ : Fin 3,
              (uA⁻¹.val i k₁ * uA⁻¹.val j k₂) • codimThreeEntry hs hT₀ k₁ k₂) uD.val := by
    intro T₀ hT₀ hDual₀ hW₀ uA uD
    let u := Classical.choose
      (isUnit_codimThreeBlockMatrix_of_isUnit hs (0 : Matrix (Fin 3) (Fin (s - 3)) (ZMod 2))
        uA.isUnit uD.isUnit)
    have hu_eq : u.val = codimThreeBlockMatrix hs uA.val 0 uD.val :=
      Classical.choose_spec (isUnit_codimThreeBlockMatrix_of_isUnit hs 0 uA.isUnit uD.isUnit)
    refine ⟨rowLinearEquiv u, ?_, isDualTranslationSubgroup_conj (rowLinearEquiv u) hT₀ hDual₀,
      definingMatrix_conj_blockDiag hs hT₀ hDual₀ hW₀ uA uD⟩
    rw [weakKeySubspace_conj (rowLinearEquiv u) hT₀, hW₀]; ext v; rw [Submodule.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩; rw [mem_canonicalWeakKeySubspace_iff] at hw ⊢; intro idx hidx
      have hidx_eq : (⟨(⟨idx.val, by omega⟩ : Fin 3).val, by omega⟩ : Fin s) = idx := rfl
      rw [LinearEquiv.coe_toLinearMap, rowLinearEquiv_apply, hu_eq, ← hidx_eq,
        vecMul_codimThreeBlockMatrix_head]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [hw ⟨k.val, by omega⟩ (by dsimp; omega), zero_mul]
    · intro hv
      refine ⟨(rowLinearEquiv u).symm v, ?_, (rowLinearEquiv u).apply_symm_apply v⟩
      rw [rowLinearEquiv_symm]; rw [mem_canonicalWeakKeySubspace_iff] at hv ⊢; intro idx hidx
      have hidx_eq : (⟨(⟨idx.val, by omega⟩ : Fin 3).val, by omega⟩ : Fin s) = idx := rfl
      rw [rowLinearEquiv_apply, codimThreeBlockMatrix_blockDiag_inv, ← hidx_eq,
        vecMul_codimThreeBlockMatrix_head]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [hv ⟨k.val, by omega⟩ (by dsimp; omega), zero_mul]
  have hTheta_of_entries : ∀ {T₀ : Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
      (hT₀ : IsRegularElemAbelianTwoSubgroup T₀),
      codimThreeEntry hs hT₀ 0 1 = stdBasis (s - 3) ⟨0, by omega⟩ →
      codimThreeEntry hs hT₀ 0 2 = stdBasis (s - 3) ⟨1, by omega⟩ →
      codimThreeEntry hs hT₀ 1 2 =
        (if r = 3 then if h3 : 3 ≤ s - 3 then stdBasis (s - 3) ⟨2, h3⟩ else 0 else 0) →
      definingMatrix hT₀ hd = stdCodimThreeTheta s hs r := by
    intro T₀ hT₀ h01 h02 h12; ext iv jv
    obtain ⟨i, rfl⟩ : ∃ i : Fin 3, codimThreeIdx hs i = iv := ⟨⟨iv.val, by omega⟩, Fin.ext rfl⟩
    obtain ⟨j, rfl⟩ : ∃ j : Fin 3, codimThreeIdx hs j = jv := ⟨⟨jv.val, by omega⟩, Fin.ext rfl⟩
    rw [← codimThreeEntry_def]
    have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
    · rw [codimThreeEntry_diag]; simp [stdCodimThreeTheta]
    · rw [h01]; simp [stdCodimThreeTheta]
    · rw [h02]; simp [stdCodimThreeTheta]
    · rw [codimThreeEntry_symm, h01]; simp [stdCodimThreeTheta]
    · rw [codimThreeEntry_diag]; simp [stdCodimThreeTheta]
    · rw [h12]; simp [stdCodimThreeTheta]
    · rw [codimThreeEntry_symm, h02]; simp [stdCodimThreeTheta]
    · rw [codimThreeEntry_symm, h12]; simp [stdCodimThreeTheta]
    · rw [codimThreeEntry_diag]; simp [stdCodimThreeTheta]
  rcases hr_cases with hr2 | hr3
  · have hfin2 : Module.finrank (ZMod 2) (definingSpan (definingMatrix hT hd)) = 2 := by
      rw [← finrank_errorSubspace_eq_finrank_definingSpan hs hT hDual hW]; exact hr2
    have hex_uA : ∃ uA : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2),
        ∑ k₁ : Fin 3, ∑ k₂ : Fin 3,
          (uA⁻¹.val 1 k₁ * uA⁻¹.val 2 k₂) • codimThreeEntry hs hT k₁ k₂ = 0 := by
      let u := codimThreeEntry hs hT 0 1
      let v := codimThreeEntry hs hT 0 2
      let w := codimThreeEntry hs hT 1 2
      have hsum_f : ∀ M : Matrix (Fin 3) (Fin 3) (ZMod 2),
          (∑ k₁ : Fin 3, ∑ k₂ : Fin 3, (M 1 k₁ * M 2 k₂) • codimThreeEntry hs hT k₁ k₂) =
            (M 1 0 * M 2 1 + M 1 1 * M 2 0) • u +
            (M 1 0 * M 2 2 + M 1 2 * M 2 0) • v +
            (M 1 1 * M 2 2 + M 1 2 * M 2 1) • w := by
        intro M; ext m
        simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          codimThreeEntry_diag, codimThreeEntry_symm hs hT 1 0, codimThreeEntry_symm hs hT 2 0,
          codimThreeEntry_symm hs hT 2 1, Pi.zero_apply]
        change (M 1 0 * M 2 0 * 0 + M 1 0 * M 2 1 * u m + M 1 0 * M 2 2 * v m) +
          (M 1 1 * M 2 0 * u m + M 1 1 * M 2 1 * 0 + M 1 1 * M 2 2 * w m) +
          (M 1 2 * M 2 0 * v m + M 1 2 * M 2 1 * w m + M 1 2 * M 2 2 * 0) = _
        ring
      by_cases hw0 : w = 0
      · exact ⟨1, by rw [hsum_f, inv_one, Units.val_one]; simp [hw0]⟩
      · by_cases hu0 : u = 0
        · let uA : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2) :=
            ⟨!![0, 0, 1; 0, 1, 0; 1, 0, 0], !![0, 0, 1; 0, 1, 0; 1, 0, 0], by decide, by decide⟩
          have huA : uA⁻¹.val = !![0, 0, 1; 0, 1, 0; 1, 0, 0] := rfl
          exact ⟨uA, by rw [hsum_f, huA]; simp [hu0]⟩
        · by_cases hv0 : v = 0
          · let uA : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2) :=
              ⟨!![0, 1, 0; 1, 0, 0; 0, 0, 1], !![0, 1, 0; 1, 0, 0; 0, 0, 1], by decide, by decide⟩
            have huA : uA⁻¹.val = !![0, 1, 0; 1, 0, 0; 0, 0, 1] := rfl
            exact ⟨uA, by rw [hsum_f, huA]; simp [hv0]⟩
          · by_cases huv : u = v
            · let uA : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2) :=
                ⟨!![0, 1, 0; 1, 0, 0; 1, 0, 1], !![0, 1, 0; 1, 0, 0; 0, 1, 1],
                  by decide, by decide⟩
              have huA : uA⁻¹.val = !![0, 1, 0; 1, 0, 0; 0, 1, 1] := rfl
              exact ⟨uA, by rw [hsum_f, huA]; simp [huv, zmod2_add_self_cc]⟩
            · have hspan_uv_le : Submodule.span (ZMod 2) (Set.range ![u, v]) ≤
                  definingSpan (definingMatrix hT hd) := by
                rw [definingSpan_def, Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k
                · exact Submodule.subset_span ⟨(codimThreeIdx hs 0, codimThreeIdx hs 1),
                    (codimThreeEntry_def hs hT 0 1).symm⟩
                · exact Submodule.subset_span ⟨(codimThreeIdx hs 0, codimThreeIdx hs 2),
                    (codimThreeEntry_def hs hT 0 2).symm⟩
              have huv_li : LinearIndependent (ZMod 2) ![u, v] := by
                rw [Fintype.linearIndependent_iff]; intro c hc
                simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
                rcases zmod2_cases_cc (c 0) with hc0 | hc0 <;>
                  rcases zmod2_cases_cc (c 1) with hc1 | hc1
                · intro k; fin_cases k <;> assumption
                · rw [hc0, hc1, zero_smul, one_smul, zero_add] at hc; exact absurd hc hv0
                · rw [hc0, hc1, zero_smul, one_smul, add_zero] at hc; exact absurd hc hu0
                · rw [hc0, hc1, one_smul, one_smul] at hc
                  exact absurd (zmod2_eq_of_add_eq_zero_cc hc).symm huv
              have hspan_eq : Submodule.span (ZMod 2) (Set.range ![u, v]) =
                  definingSpan (definingMatrix hT hd) :=
                Submodule.eq_of_le_of_finrank_eq hspan_uv_le
                  (by rw [finrank_span_eq_card huv_li, Fintype.card_fin, hfin2])
              have hw_mem : w ∈ Submodule.span (ZMod 2) (Set.range ![u, v]) := by
                rw [hspan_eq, definingSpan_def]
                exact Submodule.subset_span ⟨(codimThreeIdx hs 1, codimThreeIdx hs 2),
                  (codimThreeEntry_def hs hT 1 2).symm⟩
              rw [Finsupp.mem_span_range_iff_exists_finsupp] at hw_mem
              rcases hw_mem with ⟨c, hc⟩
              rw [Finsupp.sum_fintype c (fun i a ↦ a • ![u, v] i) (fun _ ↦ zero_smul _ _),
                Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_zero] at hc
              rcases zmod2_cases_cc (c 0) with hc0 | hc0 <;>
                rcases zmod2_cases_cc (c 1) with hc1 | hc1
              · rw [hc0, hc1, zero_smul, zero_smul, zero_add] at hc; exact absurd hc.symm hw0
              · rw [hc0, hc1, zero_smul, one_smul, zero_add] at hc
                let uA : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2) :=
                  ⟨!![1, 0, 0; 1, 0, 1; 0, 1, 0], !![1, 0, 0; 0, 0, 1; 1, 1, 0],
                    by decide, by decide⟩
                have huA : uA⁻¹.val = !![1, 0, 0; 0, 0, 1; 1, 1, 0] := rfl
                exact ⟨uA, by rw [hsum_f, huA]; simp [← hc, zmod2_add_self_cc]⟩
              · rw [hc0, hc1, one_smul, zero_smul, add_zero] at hc
                let uA : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2) :=
                  ⟨!![1, 0, 0; 0, 1, 0; 1, 0, 1], !![1, 0, 0; 0, 1, 0; 1, 0, 1],
                    by decide, by decide⟩
                have huA : uA⁻¹.val = !![1, 0, 0; 0, 1, 0; 1, 0, 1] := rfl
                exact ⟨uA, by rw [hsum_f, huA]; simp [← hc, zmod2_add_self_cc]⟩
              · rw [hc0, hc1, one_smul, one_smul] at hc
                let uA : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2) :=
                  ⟨!![1, 0, 0; 1, 1, 0; 1, 1, 1], !![1, 0, 0; 1, 1, 0; 0, 1, 1],
                    by decide, by decide⟩
                have huA : uA⁻¹.val = !![1, 0, 0; 1, 1, 0; 0, 1, 1] := rfl
                refine ⟨uA, ?_⟩
                rw [hsum_f, huA]
                simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one, mul_zero,
                  add_zero, one_smul]
                rw [← hc, ← add_assoc, add_assoc u v u, add_comm v u, ← add_assoc u u v,
                  zmod2_add_self_cc, zero_add, zmod2_add_self_cc]
    obtain ⟨uA, huA_eq⟩ := hex_uA
    obtain ⟨g₁, hW₁, hDual₁, hent₁⟩ := conj_block hT hDual hW uA 1
    let hT₁ := isRegularElemAbelianTwoSubgroup_conj g₁ hT
    have h12_zero : codimThreeEntry hs hT₁ 1 2 = 0 := by rw [hent₁ 1 2, huA_eq, Matrix.zero_vecMul]
    have hfin2₁ : Module.finrank (ZMod 2) (definingSpan (definingMatrix hT₁ hd)) = 2 := by
      rw [← finrank_errorSubspace_eq_finrank_definingSpan hs hT₁ hDual₁ hW₁, errorSubspace_conj,
        finrank_map_linearEquiv_cc]; exact hr2
    let v₁ : Fin 2 → Vec (s - 3) := ![codimThreeEntry hs hT₁ 0 1, codimThreeEntry hs hT₁ 0 2]
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    have hspan₁ : definingSpan (definingMatrix hT₁ hd) =
        Submodule.span (ZMod 2) (Set.range v₁) := by
      rw [definingSpan_codimThree_eq hs hT₁, h12_zero]; apply le_antisymm
      · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
        rcases hfin3 k with rfl | rfl | rfl
        · exact Submodule.subset_span ⟨0, by simp [v₁]⟩
        · exact Submodule.subset_span ⟨1, by simp [v₁]⟩
        · exact Submodule.zero_mem _
      · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
        rcases hfin2 k with rfl | rfl
        · exact Submodule.subset_span ⟨0, by simp [v₁]⟩
        · exact Submodule.subset_span ⟨1, by simp [v₁]⟩
    have hv₁_li : LinearIndependent (ZMod 2) v₁ := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      simp only [Fin.sum_univ_two] at hc
      have hnot_le1 : ∀ w : Vec (s - 3),
          definingSpan (definingMatrix hT₁ hd) ≤ Submodule.span (ZMod 2) {w} → False := by
        intro w hw; have hle_s := Submodule.finrank_mono hw
        have hle1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {w}) ≤ 1 :=
          (finrank_span_le_card _).trans (by simp)
        omega
      rcases zmod2_cases_cc (c 0) with hc0 | hc0 <;> rcases zmod2_cases_cc (c 1) with hc1 | hc1
      · intro k; rcases hfin2 k with rfl | rfl <;> assumption
      · rw [hc0, hc1, zero_smul, one_smul, zero_add] at hc; exfalso; apply hnot_le1 (v₁ 0)
        rw [hspan₁, Submodule.span_le]
        rintro _ ⟨k, rfl⟩; rcases hfin2 k with rfl | rfl
        · exact Submodule.mem_span_singleton_self _
        · rw [hc]; exact Submodule.zero_mem _
      · rw [hc0, hc1, one_smul, zero_smul, add_zero] at hc; exfalso; apply hnot_le1 (v₁ 1)
        rw [hspan₁, Submodule.span_le]
        rintro _ ⟨k, rfl⟩; rcases hfin2 k with rfl | rfl
        · rw [hc]; exact Submodule.zero_mem _
        · exact Submodule.mem_span_singleton_self _
      · rw [hc0, hc1, one_smul, one_smul] at hc; exfalso; apply hnot_le1 (v₁ 0)
        rw [hspan₁, Submodule.span_le]
        rintro _ ⟨k, rfl⟩; rcases hfin2 k with rfl | rfl
        · exact Submodule.mem_span_singleton_self _
        · rw [zmod2_eq_of_add_eq_zero_cc hc]; exact Submodule.mem_span_singleton_self _
    have hr2_le : 2 ≤ s - 3 := by omega
    obtain ⟨uD, huD⟩ := exists_gl_map_basis_to_stdBasis hr2_le v₁ hv₁_li
    obtain ⟨g₂, hW₂, _, hent₂⟩ := conj_block hT₁ hDual₁ hW₁ 1 uD
    have hsum_id : ∀ (i j : Fin 3),
        (∑ k₁ : Fin 3, ∑ k₂ : Fin 3,
          ((1 : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2))⁻¹.val i k₁ *
            (1 : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2))⁻¹.val j k₂) •
            codimThreeEntry hs hT₁ k₁ k₂) = codimThreeEntry hs hT₁ i j := by
      intro i j; rw [inv_one, Units.val_one]; simp only [Matrix.one_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro k₂ _ hk2; simp [hk2.symm]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro k₁ _ hk1; simp [hk1.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hconj_eq := conjAffineSubgroup_trans g₁ g₂ T
    have hcongr : ∀ {T' : Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
        (hT' : IsRegularElemAbelianTwoSubgroup T'),
        T' = conjAffineSubgroup g₂ (conjAffineSubgroup g₁ T) →
        weakKeySubspace hT' = canonicalWeakKeySubspace s (s - 3) hd ∧
        definingMatrix hT' hd = stdCodimThreeTheta s hs r := by
      rintro _ hT' rfl
      refine ⟨hW₂, hTheta_of_entries _ ?_ ?_ ?_⟩
      · rw [hent₂ 0 1, hsum_id]; exact huD 0
      · rw [hent₂ 0 2, hsum_id]; exact huD 1
      · rw [hent₂ 1 2, hsum_id, h12_zero, Matrix.zero_vecMul]; simp [hr2]
    exact ⟨g₁.trans g₂, hcongr (isRegularElemAbelianTwoSubgroup_conj (g₁.trans g₂) hT) hconj_eq⟩
  · have hr3_eq : r = 3 := hr3
    have hfin3_dim : Module.finrank (ZMod 2) (definingSpan (definingMatrix hT hd)) = 3 := by
      rw [← finrank_errorSubspace_eq_finrank_definingSpan hs hT hDual hW]; exact hr3_eq
    let v : Fin 3 → Vec (s - 3) :=
      ![codimThreeEntry hs hT 0 1, codimThreeEntry hs hT 0 2, codimThreeEntry hs hT 1 2]
    have hspan3 : definingSpan (definingMatrix hT hd) = Submodule.span (ZMod 2) (Set.range v) :=
      definingSpan_codimThree_eq hs hT
    have hv_li : LinearIndependent (ZMod 2) v := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      by_contra hne; push Not at hne; rcases hne with ⟨k₀, hk₀⟩
      have hk₀1 : c k₀ = 1 := (zmod2_cases_cc (c k₀)).resolve_left hk₀
      have hvk₀ : v k₀ ∈ Submodule.span (ZMod 2) (v '' {k | k ≠ k₀}) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)] at hc
        rw [hk₀1, one_smul] at hc; rw [← zmod2_eq_of_add_eq_zero_cc hc]
        exact Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _
          (Submodule.subset_span ⟨k, (Finset.mem_erase.mp hk).1, rfl⟩)
      have hle : definingSpan (definingMatrix hT hd) ≤
          Submodule.span (ZMod 2) (v '' {k | k ≠ k₀}) := by
        rw [hspan3, Submodule.span_le]; rintro _ ⟨k, rfl⟩
        by_cases hkk₀ : k = k₀
        · subst hkk₀; exact hvk₀
        · exact Submodule.subset_span ⟨k, hkk₀, rfl⟩
      have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
      have hcard : (Set.toFinset (v '' {k | k ≠ k₀})).card ≤ 2 := by
        rw [Set.toFinset_image]
        refine Finset.card_image_le.trans ?_
        rcases hfin3 k₀ with rfl | rfl | rfl <;> decide
      have hfin_le := (Submodule.finrank_mono hle).trans ((finrank_span_le_card _).trans hcard)
      omega
    have hr3_le : 3 ≤ s - 3 := by omega
    obtain ⟨uD, huD⟩ := exists_gl_map_basis_to_stdBasis hr3_le v hv_li
    obtain ⟨g₀, hW₁, _, hent⟩ := conj_block hT hDual hW 1 uD
    have hsum_id : ∀ (i j : Fin 3),
        (∑ k₁ : Fin 3, ∑ k₂ : Fin 3,
          ((1 : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2))⁻¹.val i k₁ *
            (1 : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2))⁻¹.val j k₂) •
            codimThreeEntry hs hT k₁ k₂) = codimThreeEntry hs hT i j := by
      intro i j; rw [inv_one, Units.val_one]; simp only [Matrix.one_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro k₂ _ hk2; simp [hk2.symm]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro k₁ _ hk1; simp [hk1.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    refine ⟨g₀, hW₁, hTheta_of_entries _ ?_ ?_ ?_⟩
    · rw [hent 0 1, hsum_id]; exact huD 0
    · rw [hent 0 2, hsum_id]; exact huD 1
    · rw [hent 1 2, hsum_id, ite_eq_left_iff.mpr (fun h ↦ absurd hr3_eq h)]
      simp only [hr3_le, ↓reduceDIte]
      exact huD 2

private lemma exists_conj_canonical_std {s : ℕ} (hs : 5 ≤ s)
    {T : Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
    (hT : IsRegularElemAbelianTwoSubgroup T)
    (hDual : IsDualTranslationSubgroup hT)
    (hW : Module.finrank (ZMod 2) (weakKeySubspace hT) = s - 3) :
    ∃ g : Vec s ≃ₗ[ZMod 2] Vec s,
      let hT' := isRegularElemAbelianTwoSubgroup_conj g hT
      weakKeySubspace hT' = canonicalWeakKeySubspace s (s - 3) (by omega) ∧
      definingMatrix hT' (by omega : s - 3 ≤ s) =
        stdCodimThreeTheta s hs (Module.finrank (ZMod 2) (errorSubspace hT)) := by
  have hd : s - 3 ≤ s := by omega
  obtain ⟨g₁, hW₁⟩ := exists_conj_canonicalWeakKeySubspace hd hT hW
  let hT₁ := isRegularElemAbelianTwoSubgroup_conj g₁ hT
  have hDual₁ := isDualTranslationSubgroup_conj g₁ hT hDual
  obtain ⟨g₂, hW₂, hTheta₂⟩ := exists_conj_stdCodimThreeTheta hs hT₁ hDual₁ hW₁
  have hr_eq : Module.finrank (ZMod 2) (errorSubspace hT₁) =
      Module.finrank (ZMod 2) (errorSubspace hT) := by
    rw [errorSubspace_conj]; exact finrank_map_linearEquiv_cc g₁ _
  have hconj_eq := conjAffineSubgroup_trans g₁ g₂ T
  have hcongr : ∀ {T' : Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
      (hT' : IsRegularElemAbelianTwoSubgroup T'),
      T' = conjAffineSubgroup g₂ (conjAffineSubgroup g₁ T) →
      weakKeySubspace hT' = canonicalWeakKeySubspace s (s - 3) hd ∧
      definingMatrix hT' hd =
        stdCodimThreeTheta s hs (Module.finrank (ZMod 2) (errorSubspace hT)) := by
    rintro _ hT' rfl; rw [← hr_eq]; exact ⟨hW₂, hTheta₂⟩
  exact ⟨g₁.trans g₂, hcongr (isRegularElemAbelianTwoSubgroup_conj (g₁.trans g₂) hT) hconj_eq⟩

/-- Example `ex:n6_d3_u3` (`sec5_n3.tex` L104–107): for `s = 6, d = 3` and any operation
`∘` on `Vec 6` with `dim(W_∘) = 3` and `dim(U_∘) = 3`, `|H_∘| = 168 * 512 = 86016`. -/
theorem ex_n6_d3_u3
    {T : Subgroup (Vec 6 ≃ᵃ[ZMod 2] Vec 6)}
    (hT : IsRegularElemAbelianTwoSubgroup T)
    (hDual : IsDualTranslationSubgroup hT)
    (hW : Module.finrank (ZMod 2) (weakKeySubspace hT) = 3)
    (hU : Module.finrank (ZMod 2) (errorSubspace hT) = 3) :
    Nat.card (altAutGroup hT) = 86016 := by
  obtain ⟨g, hW', hTheta⟩ := exists_conj_canonical_std (by omega : 5 ≤ 6) hT hDual hW
  rw [hU] at hTheta
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hstd_eq : stdCodimThreeTheta 6 (by omega : 5 ≤ 6) 3 = exN6D3U3Theta := by
    ext i j c
    rcases hfin3 i with rfl | rfl | rfl <;>
      rcases hfin3 j with rfl | rfl | rfl <;>
      rcases hfin3 c with rfl | rfl | rfl <;>
      simp [stdCodimThreeTheta, exN6D3U3Theta_apply, stdBasis_apply]
  have hT_eq : conjAffineSubgroup g T =
      subgroupOfDefiningMatrix (by omega : 3 ≤ 6)
        exN6D3U3Theta_diag exN6D3U3Theta_symm exN6D3U3Theta_indep :=
    subgroup_eq_of_definingMatrix_eq (by omega : 3 ≤ 6)
      (isRegularElemAbelianTwoSubgroup_conj g hT)
      (isRegularElemAbelianTwoSubgroup_subgroupOfDefiningMatrix (by omega : 3 ≤ 6)
        exN6D3U3Theta_diag exN6D3U3Theta_symm exN6D3U3Theta_indep)
      (isDualTranslationSubgroup_conj g hT hDual)
      (isDualTranslationSubgroup_subgroupOfDefiningMatrix (by omega : 3 ≤ 6)
        exN6D3U3Theta_diag exN6D3U3Theta_symm exN6D3U3Theta_indep)
      hW' (weakKeySubspace_subgroupOfDefiningMatrix (by omega : 3 ≤ 6)
        exN6D3U3Theta_diag exN6D3U3Theta_symm exN6D3U3Theta_indep)
      (hTheta.trans (hstd_eq.trans
        (definingMatrix_subgroupOfDefiningMatrix (by omega : 3 ≤ 6)
          exN6D3U3Theta_diag exN6D3U3Theta_symm exN6D3U3Theta_indep).symm))
  have hcard_conj : Nat.card (altAutGroup (isRegularElemAbelianTwoSubgroup_conj g hT)) =
      Nat.card (altAutGroup hT) := by
    rw [altAutGroup_conj_eq g hT (isRegularElemAbelianTwoSubgroup_conj g hT) rfl]
    exact Nat.card_congr (Subgroup.equivMapOfInjective _ _ (MulEquiv.injective _)).toEquiv.symm
  rw [← hcard_conj]
  have hsub_card : ∀ {T' : Subgroup (Vec 6 ≃ᵃ[ZMod 2] Vec 6)}
      (hT' : IsRegularElemAbelianTwoSubgroup T'),
      T' = subgroupOfDefiningMatrix (by omega : 3 ≤ 6)
        exN6D3U3Theta_diag exN6D3U3Theta_symm exN6D3U3Theta_indep →
      Nat.card (altAutGroup hT') = 86016 := by
    rintro _ hT' rfl; exact ex_n6_d3_u3_std_card
  exact hsub_card _ hT_eq

/-- Theorem `thm:coniugio_n3` (`sec5_n3.tex` L183–211): for `s ≥ 5` and two operations `∘, ◇` on
`Vec s` with `dim(W_∘) = dim(W_◇) = s - 3`, `T_◇ = T_∘^g` for some `g ∈ GL(Vec s, +)` if and only
if `dim(U_∘) = dim(U_◇)`. -/
theorem thm_coniugio_n3 {s : ℕ} (hs : 5 ≤ s)
    {T₁ T₂ : Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
    (hT₁ : IsRegularElemAbelianTwoSubgroup T₁)
    (hT₂ : IsRegularElemAbelianTwoSubgroup T₂)
    (hDual₁ : IsDualTranslationSubgroup hT₁)
    (hDual₂ : IsDualTranslationSubgroup hT₂)
    (hW₁ : Module.finrank (ZMod 2) (weakKeySubspace hT₁) = s - 3)
    (hW₂ : Module.finrank (ZMod 2) (weakKeySubspace hT₂) = s - 3) :
    (∃ g : Vec s ≃ₗ[ZMod 2] Vec s, T₂ = T₁.map (MulAut.conj g.toAffineEquiv)) ↔
      Module.finrank (ZMod 2) (errorSubspace hT₁) =
        Module.finrank (ZMod 2) (errorSubspace hT₂) := by
  constructor
  · rintro ⟨g, rfl⟩
    change Module.finrank (ZMod 2) (errorSubspace hT₁) =
      Module.finrank (ZMod 2) (errorSubspace (isRegularElemAbelianTwoSubgroup_conj g hT₁))
    rw [errorSubspace_conj]; exact (finrank_map_linearEquiv_cc g _).symm
  · intro hU
    obtain ⟨g₁, hW₁', hTheta₁⟩ := exists_conj_canonical_std hs hT₁ hDual₁ hW₁
    obtain ⟨g₂, hW₂', hTheta₂⟩ := exists_conj_canonical_std hs hT₂ hDual₂ hW₂
    rw [hU] at hTheta₁
    have hT_eq : conjAffineSubgroup g₁ T₁ = conjAffineSubgroup g₂ T₂ :=
      subgroup_eq_of_definingMatrix_eq (by omega : s - 3 ≤ s)
        (isRegularElemAbelianTwoSubgroup_conj g₁ hT₁)
        (isRegularElemAbelianTwoSubgroup_conj g₂ hT₂)
        (isDualTranslationSubgroup_conj g₁ hT₁ hDual₁)
        (isDualTranslationSubgroup_conj g₂ hT₂ hDual₂)
        hW₁' hW₂' (hTheta₁.trans hTheta₂.symm)
    refine ⟨g₁.trans g₂.symm, ?_⟩
    change T₂ = conjAffineSubgroup (g₁.trans g₂.symm) T₁
    rw [conjAffineSubgroup_trans, hT_eq, ← conjAffineSubgroup_trans,
      LinearEquiv.self_trans_symm]
    have hrefl : (LinearEquiv.refl (ZMod 2) (Vec s)).toAffineEquiv = 1 := by ext x; rfl
    rw [conjAffineSubgroup_def_cc, hrefl]; ext τ; simp

private def hasInvariantHyperplane {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (H : Subgroup (V ≃ₗ[ZMod 2] V)) : Prop :=
  ∃ φ : V →ₗ[ZMod 2] ZMod 2, φ ≠ 0 ∧ ∀ f ∈ H, ∀ x : V, φ (f x) = φ x

private lemma hasInvariantHyperplane_conj {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (g : V ≃ₗ[ZMod 2] V) (H : Subgroup (V ≃ₗ[ZMod 2] V)) :
    hasInvariantHyperplane (H.map (MulAut.conj g) : Subgroup (V ≃ₗ[ZMod 2] V)) ↔
      hasInvariantHyperplane H := by
  have hstep : ∀ (e : V ≃ₗ[ZMod 2] V) (K : Subgroup (V ≃ₗ[ZMod 2] V)),
      hasInvariantHyperplane K →
      hasInvariantHyperplane (K.map (MulAut.conj e) : Subgroup (V ≃ₗ[ZMod 2] V)) := by
    rintro e K ⟨φ, hφ_ne, hφ_inv⟩
    refine ⟨φ.comp e.symm.toLinearMap, ?_, ?_⟩
    · intro h0; apply hφ_ne; ext y
      simpa using congrArg (fun ψ : V →ₗ[ZMod 2] ZMod 2 ↦ ψ (e y)) h0
    · rintro _ ⟨f, hf, rfl⟩ x
      have hact : ((MulAut.conj e : (V ≃ₗ[ZMod 2] V) →* (V ≃ₗ[ZMod 2] V)) f) x =
          e (f (e.symm x)) := rfl
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
      rw [hact, e.symm_apply_apply]
      exact hφ_inv f hf (e.symm x)
  constructor
  · intro h
    have hback :
        ((H.map (MulAut.conj g) : Subgroup (V ≃ₗ[ZMod 2] V)).map (MulAut.conj g.symm) :
          Subgroup (V ≃ₗ[ZMod 2] V)) = H := by
      ext f; simp only [Subgroup.mem_map]
      have hact : ∀ (e : V ≃ₗ[ZMod 2] V) (k : V ≃ₗ[ZMod 2] V),
          (↑(MulAut.conj e) : (V ≃ₗ[ZMod 2] V) →* _) k = e * k * e⁻¹ := fun _ _ ↦ rfl
      have hgsym : g.symm = g⁻¹ := rfl
      constructor
      · rintro ⟨_, ⟨f₀, hf₀, rfl⟩, rfl⟩
        rw [hact, hact, hgsym]
        have heq : g⁻¹ * (g * f₀ * g⁻¹) * (g⁻¹)⁻¹ = f₀ := by group
        rwa [heq]
      · intro hf; refine ⟨g * f * g⁻¹, ⟨f, hf, rfl⟩, ?_⟩
        rw [hact, hgsym]; group
    rw [← hback]; exact hstep g.symm _ h
  · exact hstep g H

private lemma gl3_col0_zero_of_compat (A : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (hA : det3 A = 1) (h1 : A 1 0 * A 2 1 + A 1 1 * A 2 0 = 0)
    (h2 : A 1 0 * A 2 2 + A 1 2 * A 2 0 = 0) :
    A 1 0 = 0 ∧ A 2 0 = 0 ∧ A 0 0 = 1 := by
  have hdet_col0 : det3 A = A 0 0 * (A 1 1 * A 2 2 + A 1 2 * A 2 1) +
      A 0 1 * (A 1 0 * A 2 2 + A 1 2 * A 2 0) +
      A 0 2 * (A 1 0 * A 2 1 + A 1 1 * A 2 0) := by
    rw [det3_def]; ring
  rw [h1, h2, mul_zero, mul_zero, add_zero, add_zero] at hdet_col0
  have h10 : A 1 0 = 0 := by
    rcases zmod2_cases_cc (A 1 0) with h | h
    · exact h
    · rcases zmod2_cases_cc (A 2 0) with h' | h'
      · rw [h, h', one_mul, mul_zero, add_zero] at h1 h2
        rw [h1, h2, mul_zero, mul_zero, add_zero, mul_zero] at hdet_col0
        exact absurd (hA.symm.trans hdet_col0) (by decide)
      · rw [h, h', one_mul, mul_one] at h1 h2
        have h21 : A 2 1 = A 1 1 := (zmod2_eq_of_add_eq_zero_cc h1).symm
        have h22 : A 2 2 = A 1 2 := (zmod2_eq_of_add_eq_zero_cc h2).symm
        rw [h21, h22, mul_comm (A 1 2) (A 1 1), zmod2_add_self_cc, mul_zero] at hdet_col0
        exact absurd (hA.symm.trans hdet_col0) (by decide)
  have h20 : A 2 0 = 0 := by
    rcases zmod2_cases_cc (A 2 0) with h | h
    · exact h
    · rw [h10, h, zero_mul, zero_add, mul_one] at h1 h2
      rw [h1, h2, zero_mul, zero_mul, add_zero, mul_zero] at hdet_col0
      exact absurd (hA.symm.trans hdet_col0) (by decide)
  have h00 : A 0 0 = 1 := by
    rcases zmod2_cases_cc (A 0 0) with h | h
    · rw [h, zero_mul] at hdet_col0
      exact absurd (hA.symm.trans hdet_col0) (by decide)
    · exact h
  exact ⟨h10, h20, h00⟩

private lemma hasInvariantHyperplane_std_r2 {s : ℕ} (hs : 5 ≤ s)
    {T : Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
    (hT : IsRegularElemAbelianTwoSubgroup T)
    (hDual : IsDualTranslationSubgroup hT)
    (hW : weakKeySubspace hT = canonicalWeakKeySubspace s (s - 3) (by omega))
    (hTheta : definingMatrix hT (by omega : s - 3 ≤ s) = stdCodimThreeTheta s hs 2) :
    hasInvariantHyperplane (altAutGroup hT) := by
  refine ⟨LinearMap.proj ⟨0, by omega⟩, ?_, ?_⟩
  · intro h0
    have h := congrArg (fun ψ : Vec s →ₗ[ZMod 2] ZMod 2 ↦ ψ (stdBasis s ⟨0, by omega⟩)) h0
    simp at h
  · intro f hf x
    rcases (thm_caratt_ho_n3 hs hT hDual hW f).mp hf with ⟨A, B, D, hA, _, hact, hCompat⟩
    rw [codimThreeCompat_def] at hCompat
    have hc12 := hCompat 1 2 (by decide); rw [hTheta, sum_Ioi_fin3] at hc12
    have hlhs : Matrix.vecMul (stdCodimThreeTheta s hs 2 ⟨(1 : Fin 3).val, by omega⟩
        ⟨(2 : Fin 3).val, by omega⟩) D = 0 := by
      have hz : stdCodimThreeTheta s hs 2 ⟨(1 : Fin 3).val, by omega⟩
          ⟨(2 : Fin 3).val, by omega⟩ = 0 := by simp [stdCodimThreeTheta]
      rw [hz, Matrix.zero_vecMul]
    rw [hlhs] at hc12
    simp only [stdCodimThreeTheta, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      one_ne_zero, zero_ne_one, and_false, and_true, or_self, or_false,
      Nat.reduceEqDiff, false_and, ↓reduceIte, smul_zero, add_zero] at hc12
    have hc_0 := congrFun hc12.symm ⟨0, by omega⟩
    have hc_1 := congrFun hc12.symm ⟨1, by omega⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply, Pi.zero_apply,
      ↓reduceIte, Fin.mk.injEq, zero_ne_one, one_ne_zero, mul_one, mul_zero, add_zero,
      zero_add] at hc_0 hc_1
    have hdet1 : det3 A = 1 :=
      (det_fin_three_eq_det3 A).symm.trans ((isUnit_iff_det_eq_one_zmod2 A).mp hA)
    obtain ⟨hA10, hA20, hA00⟩ := gl3_col0_zero_of_compat A hdet1 hc_0 hc_1
    have hidx0 : (⟨(⟨0, by omega⟩ : Fin 3).val, by omega⟩ : Fin s) = ⟨0, by omega⟩ := rfl
    simp only [LinearMap.proj_apply]; rw [hact, ← hidx0, vecMul_codimThreeBlockMatrix_head]
    simp [Fin.sum_univ_three, hA00, hA10, hA20]

private def extSq3Ext {d : ℕ} (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    Matrix (Fin d) (Fin d) (ZMod 2) :=
  Matrix.of fun l m ↦
    if hl : l.val < 3 then
      if hm : m.val < 3 then exteriorSquare3 A ⟨l.val, hl⟩ ⟨m.val, hm⟩ else 0
    else if l = m then 1 else 0

private lemma isUnit_extSq3Ext {d : ℕ} (hd3 : 3 ≤ d)
    {A : Matrix (Fin 3) (Fin 3) (ZMod 2)} (hA : IsUnit A) :
    IsUnit (extSq3Ext (d := d) A) := by
  rcases hA with ⟨uA, rfl⟩
  have hmul : ∀ X Y : Matrix (Fin 3) (Fin 3) (ZMod 2),
      extSq3Ext (d := d) X * extSq3Ext (d := d) Y = extSq3Ext (d := d) (X * Y) := by
    intro X Y; ext l m; simp only [Matrix.mul_apply, extSq3Ext, Matrix.of_apply]
    have hsplit : ∀ f : Fin d → ZMod 2, ∑ k : Fin d, f k = (∑ a : Fin 3, f ⟨a.val, by omega⟩) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ ¬ k.val < 3), f k := by
      intro f
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin d ↦ k.val < 3) f]
      congr 1; symm
      refine Finset.sum_bij (fun (a : Fin 3) _ ↦ (⟨a.val, by omega⟩ : Fin d)) ?_ ?_ ?_ ?_
      · intro a _; simp
      · intro a₁ _ a₂ _ h; exact Fin.ext (congrArg (Fin.val (n := d)) h)
      · intro k hk; rw [Finset.mem_filter] at hk; exact ⟨⟨k.val, hk.2⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hsplit]; by_cases hl : l.val < 3 <;> by_cases hm : m.val < 3
    · simp only [hl, hm, ↓reduceDIte, Fin.isLt]
      rw [← add_zero (exteriorSquare3 (X * Y) ⟨l.val, hl⟩ ⟨m.val, hm⟩)]
      refine congrArg₂ (· + ·) (by rw [exteriorSquare3_mul, Matrix.mul_apply]) ?_
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_filter] at hk
      have hkm : k ≠ m := fun h ↦ hk.2 (h ▸ hm)
      simp [hk.2, hkm]
    · simp only [hl, hm, ↓reduceDIte, Fin.isLt]
      rw [Finset.sum_eq_zero (fun _ _ ↦ by simp), Finset.sum_eq_zero, add_zero]
      intro k hk; rw [Finset.mem_filter] at hk; simp [hk.2]
    · simp only [hl, hm, ↓reduceDIte, Fin.isLt]
      have hlm : l ≠ m := fun h ↦ hl (h ▸ hm)
      simp only [hlm, ↓reduceIte]
      have hla : ∀ a : Fin 3, l ≠ ⟨a.val, by omega⟩ := fun a h ↦ hl (h ▸ a.isLt)
      rw [← add_zero (0 : ZMod 2)]
      refine congrArg₂ (· + ·) (Finset.sum_eq_zero fun a _ ↦ by simp [hla a])
        (Finset.sum_eq_zero fun k hk ↦ ?_)
      rw [Finset.mem_filter] at hk
      have hkm : k ≠ m := fun h ↦ hk.2 (h ▸ hm)
      simp [hk.2, hkm]
    · simp only [hl, hm, ↓reduceDIte, Fin.isLt]
      have hla : ∀ a : Fin 3, l ≠ ⟨a.val, by omega⟩ := fun a h ↦ hl (h ▸ a.isLt)
      rw [Finset.sum_eq_zero (fun a _ ↦ by simp [hla a]), zero_add]
      by_cases hlm : l = m
      · subst hlm; simp only [↓reduceIte]; rw [Finset.sum_eq_single l]
        · simp [hl]
        · intro k _ hkl; simp [hkl.symm]
        · intro hnot; exact absurd ((Finset.mem_filter (p := fun k : Fin d ↦ ¬ k.val < 3)).mpr
            ⟨Finset.mem_univ _, hl⟩) hnot
      · simp only [hlm, ↓reduceIte]; refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hlk : l = k
        · subst hlk; simp [hlm]
        · simp [hlk]
  have hone : extSq3Ext (d := d) 1 = 1 := by
    ext l m; simp only [extSq3Ext, Matrix.of_apply, Matrix.one_apply, exteriorSquare3_one]
    by_cases hl : l.val < 3 <;> by_cases hm : m.val < 3 <;> by_cases hlm : l = m
    · subst hlm; simp [hl]
    · have hne : (⟨l.val, hl⟩ : Fin 3) ≠ ⟨m.val, hm⟩ := fun h ↦
        hlm (Fin.ext (congrArg (Fin.val (n := 3)) h))
      simp [hl, hm, hlm, hne]
    · subst hlm; omega
    · simp [hl, hm, hlm]
    · subst hlm; omega
    · simp [hl, hlm]
    · subst hlm; simp [hl]
    · simp [hl, hlm]
  refine ⟨⟨extSq3Ext uA.val, extSq3Ext uA⁻¹.val, ?_, ?_⟩, rfl⟩
  · rw [hmul, ← Units.val_mul, mul_inv_cancel, Units.val_one, hone]
  · rw [hmul, ← Units.val_mul, inv_mul_cancel, Units.val_one, hone]

private lemma not_hasInvariantHyperplane_std_r3 {s : ℕ} (hs : 5 ≤ s)
    {T : Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
    (hT : IsRegularElemAbelianTwoSubgroup T)
    (hDual : IsDualTranslationSubgroup hT)
    (hW : weakKeySubspace hT = canonicalWeakKeySubspace s (s - 3) (by omega))
    (hU : Module.finrank (ZMod 2) (errorSubspace hT) = 3)
    (hTheta : definingMatrix hT (by omega : s - 3 ≤ s) = stdCodimThreeTheta s hs 3) :
    ¬ hasInvariantHyperplane (altAutGroup hT) := by
  have hd3 : 3 ≤ s - 3 := by
    have hle := Submodule.finrank_mono (errorSubspace_le_weakKeySubspace hT hDual)
    rw [hW, finrank_canonicalWeakKeySubspace, hU] at hle; exact hle
  rintro ⟨φ, hφ_ne, hφ_inv⟩
  have htail_zero : ∀ m : Fin (s - 3), φ (stdBasis s ⟨3 + m.val, by omega⟩) = 0 := by
    intro m
    let B : Matrix (Fin 3) (Fin (s - 3)) (ZMod 2) :=
      Matrix.of fun r c ↦ if r = 0 ∧ c = m then 1 else 0
    obtain ⟨u, hu⟩ := isUnit_codimThreeBlockMatrix_of_isUnit hs B isUnit_one isUnit_one
    have hcompat : codimThreeCompat hs (definingMatrix hT (by omega : s - 3 ≤ s)) 1 1 := by
      rw [codimThreeCompat_def, hTheta]; intro i j hij
      rw [Matrix.vecMul_one, sum_Ioi_fin3]
      have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
      rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl <;>
        first | exact absurd rfl hij | simp [stdCodimThreeTheta, hd3]
    have hf : rowLinearEquiv u ∈ altAutGroup hT :=
      (rowLinearEquiv_mem_altAutGroup_iff_compat hs hT hDual hW u).mpr
        ⟨1, B, 1, isUnit_one, isUnit_one, hu, hcompat⟩
    have hact : rowLinearEquiv u (stdBasis s ⟨0, by omega⟩) =
        stdBasis s ⟨0, by omega⟩ + stdBasis s ⟨3 + m.val, by omega⟩ := by
      ext idx; rw [rowLinearEquiv_stdBasis, hu, codimThreeBlockMatrix_apply]
      simp only [Nat.zero_lt_succ, ↓reduceDIte, Pi.add_apply, stdBasis_apply, B, Matrix.of_apply]
      by_cases hidx : idx.val < 3
      · simp only [hidx, ↓reduceDIte, Matrix.one_apply, Fin.mk.injEq]
        have hne : idx ≠ ⟨3 + m.val, by omega⟩ := fun h ↦ by
          have := congrArg (Fin.val (n := s)) h; dsimp at this; omega
        simp only [hne, ↓reduceIte, add_zero]
        by_cases h0 : idx.val = 0
        · have hidx0 : idx = ⟨0, by omega⟩ := Fin.ext h0; simp [hidx0]
        · have hidx0 : idx ≠ ⟨0, by omega⟩ := fun h ↦ h0 (congrArg (Fin.val (n := s)) h)
          simp [hidx0, Ne.symm h0]
      · simp only [hidx, ↓reduceDIte]
        have hne0 : idx ≠ ⟨0, by omega⟩ := fun h ↦ hidx (by rw [h]; exact Nat.zero_lt_succ 2)
        simp only [hne0, ↓reduceIte, zero_add]
        by_cases hm : (⟨idx.val - 3, by omega⟩ : Fin (s - 3)) = m
        · have hidxm : idx = ⟨3 + m.val, by omega⟩ := by
            have := congrArg (Fin.val (n := s - 3)) hm; dsimp at this
            exact Fin.ext (by dsimp; omega)
          simp [hidxm]
        · have hidxm : idx ≠ ⟨3 + m.val, by omega⟩ := fun h ↦ by
            have := congrArg (Fin.val (n := s)) h; dsimp at this
            exact hm (Fin.ext (by dsimp; omega))
          simp [hm, hidxm]
    have hinv := hφ_inv (rowLinearEquiv u) hf (stdBasis s ⟨0, by omega⟩)
    rw [hact, map_add] at hinv
    have h0 := congrArg (fun x ↦ x + φ (stdBasis s ⟨0, by omega⟩)) hinv
    rw [add_comm (φ (stdBasis s ⟨0, by omega⟩)), add_assoc, zmod2_add_self_cc, add_zero] at h0
    exact h0
  have hhead_act : ∀ (A : Matrix (Fin 3) (Fin 3) (ZMod 2)), det3 A = 1 →
      φ (∑ k : Fin 3, A 0 k • stdBasis s ⟨k.val, by omega⟩) = φ (stdBasis s ⟨0, by omega⟩) := by
    intro A hdetA
    have hA : IsUnit A :=
      (isUnit_iff_det_eq_one_zmod2 A).mpr ((det_fin_three_eq_det3 A).trans hdetA)
    let D : Matrix (Fin (s - 3)) (Fin (s - 3)) (ZMod 2) := extSq3Ext A
    have hD : IsUnit D := isUnit_extSq3Ext hd3 hA
    obtain ⟨u, hu⟩ := isUnit_codimThreeBlockMatrix_of_isUnit hs 0 hA hD
    have hcompat : codimThreeCompat hs (definingMatrix hT (by omega : s - 3 ≤ s)) A D := by
      rw [codimThreeCompat_def, hTheta]; intro i j hij
      have hrow : ∀ r : Fin 3, Matrix.vecMul (stdBasis (s - 3) ⟨r.val, by omega⟩) D =
            ∑ c : Fin 3, exteriorSquare3 A r c • stdBasis (s - 3) ⟨c.val, by omega⟩ := by
        intro r; ext m
        simp only [Matrix.vecMul, dotProduct, stdBasis_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, D, extSq3Ext, Matrix.of_apply,
          r.isLt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hm : m.val < 3
        · simp only [hm, ↓reduceDIte]; symm; rw [Finset.sum_eq_single ⟨m.val, hm⟩]
          · simp
          · intro c _ hc
            have hne : m ≠ ⟨c.val, by omega⟩ := fun h ↦
              hc (Fin.ext (congrArg (Fin.val (n := s - 3)) h).symm)
            simp [hne]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · simp only [hm, ↓reduceDIte]; symm; refine Finset.sum_eq_zero fun c _ ↦ ?_
          have hne : m ≠ ⟨c.val, by omega⟩ := fun h ↦ hm (by rw [h]; exact c.isLt)
          simp [hne]
      have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
      have hcheck : ∀ (i j : Fin 3) (hij : i ≠ j) (c : Fin 3),
          (∑ c' : Fin 3, exteriorSquare3 A
              (if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 0
               else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 2) c' •
              stdBasis (s - 3) ⟨c'.val, by omega⟩) ⟨c.val, by omega⟩ =
            (∑ k₁ : Fin 3, ∑ k₂ ∈ Finset.Ioi k₁,
              (A i k₁ * A j k₂ + A i k₂ * A j k₁) •
                stdCodimThreeTheta s hs 3 ⟨k₁.val, by omega⟩ ⟨k₂.val, by omega⟩)
              ⟨c.val, by omega⟩ := by
        intro i j hij c
        have hlhs_eval : ∀ (r : Fin 3),
            (∑ c' : Fin 3, exteriorSquare3 A r c' •
              stdBasis (s - 3) ⟨c'.val, by omega⟩) ⟨c.val, by omega⟩ =
              exteriorSquare3 A r c := by
          intro r; rw [Finset.sum_apply, Finset.sum_eq_single c]
          · simp [stdBasis_apply]
          · intro c' _ hc'
            have hne : (⟨c.val, by omega⟩ : Fin (s - 3)) ≠ ⟨c'.val, by omega⟩ := fun h ↦
              hc' (Fin.ext (congrArg (Fin.val (n := s - 3)) h).symm)
            simp [stdBasis_apply, hne]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        have hs01 : stdCodimThreeTheta s hs 3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨c.val, by omega⟩ =
            if c = 0 then 1 else 0 := by
          rcases hfin3 c with rfl | rfl | rfl <;> simp [stdCodimThreeTheta, stdBasis_apply]
        have hs02 : stdCodimThreeTheta s hs 3 ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨c.val, by omega⟩ =
            if c = 1 then 1 else 0 := by
          rcases hfin3 c with rfl | rfl | rfl <;> simp [stdCodimThreeTheta, stdBasis_apply]
        have hs12 : stdCodimThreeTheta s hs 3 ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨c.val, by omega⟩ =
            if c = 2 then 1 else 0 := by
          rcases hfin3 c with rfl | rfl | rfl <;> simp [stdCodimThreeTheta, stdBasis_apply, hd3]
        have hes0 : exteriorSquare3 A 0 c =
            (A 0 0 * A 1 1 + A 0 1 * A 1 0) * (if c = 0 then 1 else 0) +
            (A 0 0 * A 1 2 + A 0 2 * A 1 0) * (if c = 1 then 1 else 0) +
            (A 0 1 * A 1 2 + A 0 2 * A 1 1) * (if c = 2 then 1 else 0) := by
          rcases hfin3 c with rfl | rfl | rfl <;> simp [exteriorSquare3_apply]
        have hes1 : exteriorSquare3 A 1 c =
            (A 0 0 * A 2 1 + A 0 1 * A 2 0) * (if c = 0 then 1 else 0) +
            (A 0 0 * A 2 2 + A 0 2 * A 2 0) * (if c = 1 then 1 else 0) +
            (A 0 1 * A 2 2 + A 0 2 * A 2 1) * (if c = 2 then 1 else 0) := by
          rcases hfin3 c with rfl | rfl | rfl <;> simp [exteriorSquare3_apply]
        have hes2 : exteriorSquare3 A 2 c =
            (A 1 0 * A 2 1 + A 1 1 * A 2 0) * (if c = 0 then 1 else 0) +
            (A 1 0 * A 2 2 + A 1 2 * A 2 0) * (if c = 1 then 1 else 0) +
            (A 1 1 * A 2 2 + A 1 2 * A 2 1) * (if c = 2 then 1 else 0) := by
          rcases hfin3 c with rfl | rfl | rfl <;> simp [exteriorSquare3_apply]
        rw [hlhs_eval, sum_Ioi_fin3, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
          Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
        rw [hs01, hs02, hs12]
        rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
        · exact absurd rfl hij
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h), hes0]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
            ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h), hes1]
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h), hes0]; ring
        · exact absurd rfl hij
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), hes2]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
            ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h), hes1]; ring
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), hes2]; ring
        · exact absurd rfl hij
      have hi_eq : stdCodimThreeTheta s hs 3 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
          stdBasis (s - 3)
            ⟨(if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (0 : Fin 3)
              else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 2).val,
              by omega⟩ := by
        rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl <;>
          first | exact absurd rfl hij | simp [stdCodimThreeTheta, hd3]
      ext m; rw [hi_eq, hrow]
      by_cases hm : m.val < 3
      · have hm_eq : (⟨(⟨m.val, hm⟩ : Fin 3).val, by omega⟩ : Fin (s - 3)) = m := rfl
        rw [← hm_eq]; exact hcheck i j hij ⟨m.val, hm⟩
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply]
        have h0_lhs : ∀ c : Fin 3, m ≠ ⟨c.val, by omega⟩ := fun c h ↦ hm (by rw [h]; exact c.isLt)
        simp only [h0_lhs, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        symm; refine Finset.sum_eq_zero fun k₁ _ ↦ Finset.sum_eq_zero fun k₂ _ ↦ ?_
        have h0_sb : ∀ k : ℕ, (hk : k < 3) → stdBasis (s - 3) ⟨k, by omega⟩ m = 0 :=
          fun k hk ↦ stdBasis_ne _ (fun h ↦ hm (by rw [h]; exact hk))
        have h0_rhs : stdCodimThreeTheta s hs 3 ⟨k₁.val, by omega⟩ ⟨k₂.val, by omega⟩ m = 0 := by
          simp only [stdCodimThreeTheta, Matrix.of_apply, hd3, ↓reduceDIte]
          split_ifs with h1 h2 h3
          · exact h0_sb 0 (by omega)
          · exact h0_sb 1 (by omega)
          · exact h0_sb 2 (by omega)
          · rfl
        rw [h0_rhs, mul_zero]
    have hf : rowLinearEquiv u ∈ altAutGroup hT :=
      (rowLinearEquiv_mem_altAutGroup_iff_compat hs hT hDual hW u).mpr
        ⟨A, 0, D, hA, hD, hu, hcompat⟩
    have hact : rowLinearEquiv u (stdBasis s ⟨0, by omega⟩) =
        ∑ k : Fin 3, A 0 k • stdBasis s ⟨k.val, by omega⟩ := by
      ext idx; rw [rowLinearEquiv_stdBasis, hu, codimThreeBlockMatrix_apply]
      simp only [Nat.zero_lt_succ, ↓reduceDIte, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        stdBasis_apply]
      by_cases hidx : idx.val < 3
      · simp only [hidx, ↓reduceDIte]; symm; rw [Finset.sum_eq_single ⟨idx.val, hidx⟩]
        · simp
        · intro k _ hk
          have hne : idx ≠ ⟨k.val, by omega⟩ :=
            fun h ↦ hk (Fin.ext (congrArg (Fin.val (n := s)) h).symm)
          simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · simp only [hidx, Matrix.zero_apply, ↓reduceDIte]; symm
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : idx ≠ ⟨k.val, by omega⟩ := fun h ↦ hidx (by rw [h]; exact k.isLt)
        simp [hne]
    rw [← hact]; exact hφ_inv (rowLinearEquiv u) hf (stdBasis s ⟨0, by omega⟩)
  have h0eq : (⟨(0 : Fin 3).val, by omega⟩ : Fin s) = ⟨0, by omega⟩ := rfl
  have h1eq : (⟨(1 : Fin 3).val, by omega⟩ : Fin s) = ⟨1, by omega⟩ := rfl
  have h2eq : (⟨(2 : Fin 3).val, by omega⟩ : Fin s) = ⟨2, by omega⟩ := rfl
  have h1 : φ (stdBasis s ⟨1, by omega⟩) = 0 := by
    have h := hhead_act !![1, 1, 0; 0, 1, 0; 0, 0, 1] (by rw [det3_def]; decide)
    simp only [Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_smul, zero_smul, add_zero,
      map_add, h0eq, h1eq] at h
    have h' := congrArg (fun x ↦ φ (stdBasis s ⟨0, by omega⟩) + x) h
    rw [← add_assoc, zmod2_add_self_cc, zero_add] at h'; exact h'
  have h2 : φ (stdBasis s ⟨2, by omega⟩) = 0 := by
    have h := hhead_act !![1, 0, 1; 0, 1, 0; 0, 0, 1] (by rw [det3_def]; decide)
    simp only [Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_smul, zero_smul, add_zero,
      map_add, h0eq, h2eq] at h
    have h' := congrArg (fun x ↦ φ (stdBasis s ⟨0, by omega⟩) + x) h
    rw [← add_assoc, zmod2_add_self_cc, zero_add] at h'; exact h'
  have h0 : φ (stdBasis s ⟨0, by omega⟩) = 0 := by
    have h := hhead_act !![0, 1, 0; 1, 0, 0; 0, 0, 1] (by rw [det3_def]; decide)
    simp only [Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_smul, zero_smul, zero_add,
      add_zero, h1eq] at h
    rw [h1] at h; exact h.symm
  apply hφ_ne; refine LinearMap.ext fun x ↦ ?_
  rw [vec_eq_sum_stdBasis x, map_sum]; refine Finset.sum_eq_zero fun idx _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  by_cases hidx : idx.val < 3
  · rcases idx with ⟨iv, hiv⟩; interval_cases iv
    · simp [h0]
    · simp [h1]
    · simp [h2]
  · let m : Fin (s - 3) := ⟨idx.val - 3, by omega⟩
    have hidx_eq : idx = ⟨3 + m.val, by omega⟩ := Fin.ext (by dsimp [m]; omega)
    rw [hidx_eq, htail_zero m, mul_zero]

/-- Corollary (`sec5_n3.tex` L212–217): for `s ≥ 5` and two operations `∘, ◇` on `Vec s` with
`dim(W_∘) = dim(W_◇) = s - 3`, `H_◇ = H_∘^g` for some `g ∈ GL(Vec s, +)` if and only if
`dim(U_∘) = dim(U_◇)`. -/
theorem cor_coniugio_n3 {s : ℕ} (hs : 5 ≤ s)
    {T₁ T₂ : Subgroup (Vec s ≃ᵃ[ZMod 2] Vec s)}
    (hT₁ : IsRegularElemAbelianTwoSubgroup T₁)
    (hT₂ : IsRegularElemAbelianTwoSubgroup T₂)
    (hDual₁ : IsDualTranslationSubgroup hT₁)
    (hDual₂ : IsDualTranslationSubgroup hT₂)
    (hW₁ : Module.finrank (ZMod 2) (weakKeySubspace hT₁) = s - 3)
    (hW₂ : Module.finrank (ZMod 2) (weakKeySubspace hT₂) = s - 3) :
    (∃ g : Vec s ≃ₗ[ZMod 2] Vec s, altAutGroup hT₂ = (altAutGroup hT₁).map (MulAut.conj g)) ↔
      Module.finrank (ZMod 2) (errorSubspace hT₁) =
        Module.finrank (ZMod 2) (errorSubspace hT₂) := by
  constructor
  · rintro ⟨g, hH⟩
    obtain ⟨g₁, hW₁', hTheta₁⟩ := exists_conj_canonical_std hs hT₁ hDual₁ hW₁
    obtain ⟨g₂, hW₂', hTheta₂⟩ := exists_conj_canonical_std hs hT₂ hDual₂ hW₂
    let hT₁' := isRegularElemAbelianTwoSubgroup_conj g₁ hT₁
    let hT₂' := isRegularElemAbelianTwoSubgroup_conj g₂ hT₂
    have hDual₁' := isDualTranslationSubgroup_conj g₁ hT₁ hDual₁
    have hDual₂' := isDualTranslationSubgroup_conj g₂ hT₂ hDual₂
    have hInv_eq : hasInvariantHyperplane (altAutGroup hT₁') ↔
        hasInvariantHyperplane (altAutGroup hT₂') := by
      rw [altAutGroup_conj_eq g₁ hT₁ hT₁' rfl, altAutGroup_conj_eq g₂ hT₂ hT₂' rfl,
        hasInvariantHyperplane_conj, hasInvariantHyperplane_conj, hH,
        hasInvariantHyperplane_conj]
    have hr₁_eq : Module.finrank (ZMod 2) (errorSubspace hT₁') =
        Module.finrank (ZMod 2) (errorSubspace hT₁) := by
      rw [errorSubspace_conj]; exact finrank_map_linearEquiv_cc g₁ _
    have hr₂_eq : Module.finrank (ZMod 2) (errorSubspace hT₂') =
        Module.finrank (ZMod 2) (errorSubspace hT₂) := by
      rw [errorSubspace_conj]; exact finrank_map_linearEquiv_cc g₂ _
    rcases prop_errorSubspace_finrank_codimThree hs hT₁ hDual₁ hW₁ with hr1 | hr1 <;>
      rcases prop_errorSubspace_finrank_codimThree hs hT₂ hDual₂ hW₂ with hr2 | hr2
    · exact hr1.trans hr2.symm
    · have hTheta₂' : definingMatrix hT₂' (by omega : s - 3 ≤ s) = stdCodimThreeTheta s hs 3 := by
        rw [hTheta₂, hr2]
      have hTheta₁' : definingMatrix hT₁' (by omega : s - 3 ≤ s) = stdCodimThreeTheta s hs 2 := by
        rw [hTheta₁, hr1]
      exfalso
      apply not_hasInvariantHyperplane_std_r3 hs hT₂' hDual₂' hW₂' (hr₂_eq.trans hr2) hTheta₂'
      exact hInv_eq.mp (hasInvariantHyperplane_std_r2 hs hT₁' hDual₁' hW₁' hTheta₁')
    · have hTheta₁' : definingMatrix hT₁' (by omega : s - 3 ≤ s) = stdCodimThreeTheta s hs 3 := by
        rw [hTheta₁, hr1]
      have hTheta₂' : definingMatrix hT₂' (by omega : s - 3 ≤ s) = stdCodimThreeTheta s hs 2 := by
        rw [hTheta₂, hr2]
      exfalso
      apply not_hasInvariantHyperplane_std_r3 hs hT₁' hDual₁' hW₁' (hr₁_eq.trans hr1) hTheta₁'
      exact hInv_eq.mpr (hasInvariantHyperplane_std_r2 hs hT₂' hDual₂' hW₂' hTheta₂')
    · exact hr1.trans hr2.symm
  · intro hU; obtain ⟨g, hConj⟩ := (thm_coniugio_n3 hs hT₁ hT₂ hDual₁ hDual₂ hW₁ hW₂).mpr hU
    exact ⟨g, altAutGroup_conj_eq g hT₁ hT₂ hConj⟩

end ConjugacyClassification

end Papers.arxiv_2403_20059
