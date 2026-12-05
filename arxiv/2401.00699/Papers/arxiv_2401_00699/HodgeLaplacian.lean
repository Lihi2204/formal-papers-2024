module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Euijun Song, "Quantum walk on simplicial
   complexes for simplicial community detection", arXiv:2401.00699 (v1),
   https://arxiv.org/abs/2401.00699v1, DOI: https://doi.org/10.1007/s11128-024-04415-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00699.SimplicialComplex

import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic

/-!
# Higher-Order Hodge Laplacians on Simplicial Complexes

This module formalizes Section 2.2 of Euijun Song (arXiv:2401.00699v1): the upper, lower, and
total Hodge Laplacian matrices `L_n^{up}`, `L_n^{down}`, and `L_n`, their orthogonality
identities `L_n^{up} L_n^{down} = 0` and `L_n^{down} L_n^{up} = 0`, explicit entrywise
formulas, off-diagonal support characterization, and identification with
`AbstractSimplicialComplex.hodgeLaplacian` and the Hodge decomposition.

## Main declarations

* `Papers.arxiv_2401_00699.hodgeUpMatrix`, `Papers.arxiv_2401_00699.hodgeDownMatrix`,
  `Papers.arxiv_2401_00699.hodgeMatrix`: matrix forms of `L_n^{up}`, `L_n^{down}`, and `L_n`.
* `Papers.arxiv_2401_00699.hodgeUpMatrix_mul_hodgeDownMatrix`,
  `Papers.arxiv_2401_00699.hodgeDownMatrix_mul_hodgeUpMatrix`,
  `Papers.arxiv_2401_00699.range_hodgeUpMatrix_le_ker_hodgeDownMatrix`,
  `Papers.arxiv_2401_00699.range_hodgeDownMatrix_le_ker_hodgeUpMatrix`:
  orthogonality and image/kernel inclusions.
* `Papers.arxiv_2401_00699.SameFaceOrient`, `Papers.arxiv_2401_00699.hodgeUpMatrix_apply_eq`,
  `Papers.arxiv_2401_00699.hodgeDownMatrix_apply_eq`,
  `Papers.arxiv_2401_00699.hodgeMatrix_offDiag_ne_zero_iff`:
  explicit entrywise formulas and off-diagonal characterization.
* `Papers.arxiv_2401_00699.hodgeMatrix_eq_inner_hodgeLaplacian`,
  `Papers.arxiv_2401_00699.hodge_decomposition`,
  `Papers.arxiv_2401_00699.harmonic_iso_homology`:
  bridge to `AbstractSimplicialComplex.hodgeLaplacian` and Hodge decomposition.

## Source correspondence

* `Manuscript_QW.tex` (arXiv:2401.00699v1), Section 2.2 (`secbackground`, lines 89-126).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_00699

open AbstractSimplicialComplex Finset
open scoped InnerProductSpace Matrix

section HodgeMatrices

variable {ι : Type*} [LinearOrder ι]

/-- Up-Laplacian matrix `L_n^{up} = B_{n+1} B_{n+1}^T`. -/
@[expose] def hodgeUpMatrix (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (n : ℕ) :
    Matrix (K.RealizationCell n) (K.RealizationCell n) ℝ :=
  let _ := Fintype.ofFinite (K.RealizationCell (n + 1))
  boundaryMatrix K ℝ n * (boundaryMatrix K ℝ n)ᵀ

theorem hodgeUpMatrix_def (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (n : ℕ) [h : Fintype (K.RealizationCell (n + 1))] :
    hodgeUpMatrix K n = boundaryMatrix K ℝ n * (boundaryMatrix K ℝ n)ᵀ := by
  unfold hodgeUpMatrix
  rw [Subsingleton.elim (Fintype.ofFinite (K.RealizationCell (n + 1))) h]

/-- Down-Laplacian matrix `L_n^{down} = B_n^T B_n` (for `n > 0`, and `0` for `n = 0`). -/
@[expose] def hodgeDownMatrix (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] :
    ∀ n : ℕ, Matrix (K.RealizationCell n) (K.RealizationCell n) ℝ
  | 0 => 0
  | m + 1 =>
    let _ := Fintype.ofFinite (K.RealizationCell m)
    (boundaryMatrix K ℝ m)ᵀ * boundaryMatrix K ℝ m

@[simp]
theorem hodgeDownMatrix_zero (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] :
    hodgeDownMatrix K 0 = 0 :=
  rfl

theorem hodgeDownMatrix_succ (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (m : ℕ) [h : Fintype (K.RealizationCell m)] :
    hodgeDownMatrix K (m + 1) = (boundaryMatrix K ℝ m)ᵀ * boundaryMatrix K ℝ m := by
  unfold hodgeDownMatrix
  dsimp only
  rw [Subsingleton.elim (Fintype.ofFinite (K.RealizationCell m)) h]

/-- Hodge Laplacian matrix `L_n` (`L_0^{up}` for `n = 0`, and `L_n^{up} + L_n^{down}` for
`n > 0`). -/
@[expose] def hodgeMatrix (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] :
    ∀ n : ℕ, Matrix (K.RealizationCell n) (K.RealizationCell n) ℝ
  | 0 => hodgeUpMatrix K 0
  | m + 1 => hodgeUpMatrix K (m + 1) + hodgeDownMatrix K (m + 1)

@[simp]
theorem hodgeMatrix_zero (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] :
    hodgeMatrix K 0 = hodgeUpMatrix K 0 :=
  rfl

@[simp]
theorem hodgeMatrix_succ (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (m : ℕ) :
    hodgeMatrix K (m + 1) = hodgeUpMatrix K (m + 1) + hodgeDownMatrix K (m + 1) :=
  rfl

/-- `L_n^{up} L_n^{down} = 0`. -/
theorem hodgeUpMatrix_mul_hodgeDownMatrix (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (n : ℕ) [Fintype (K.RealizationCell n)] :
    hodgeUpMatrix K n * hodgeDownMatrix K n = 0 := by
  cases n with
  | zero => rw [hodgeDownMatrix_zero, Matrix.mul_zero]
  | succ m =>
    let _ := Fintype.ofFinite (K.RealizationCell (m + 2))
    let _ := Fintype.ofFinite (K.RealizationCell m)
    rw [hodgeUpMatrix_def, hodgeDownMatrix_succ]
    have hmul : (boundaryMatrix K ℝ (m + 1))ᵀ * (boundaryMatrix K ℝ m)ᵀ = 0 := by
      rw [← Matrix.transpose_mul, boundaryMatrix_mul_boundaryMatrix K ℝ m, Matrix.transpose_zero]
    calc
      (boundaryMatrix K ℝ (m + 1) * (boundaryMatrix K ℝ (m + 1))ᵀ) *
          ((boundaryMatrix K ℝ m)ᵀ * boundaryMatrix K ℝ m)
          = boundaryMatrix K ℝ (m + 1) *
              ((boundaryMatrix K ℝ (m + 1))ᵀ * (boundaryMatrix K ℝ m)ᵀ) *
              boundaryMatrix K ℝ m := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hmul, Matrix.mul_zero, Matrix.zero_mul]

/-- `L_n^{down} L_n^{up} = 0`. -/
theorem hodgeDownMatrix_mul_hodgeUpMatrix (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (n : ℕ) [Fintype (K.RealizationCell n)] :
    hodgeDownMatrix K n * hodgeUpMatrix K n = 0 := by
  cases n with
  | zero => rw [hodgeDownMatrix_zero, Matrix.zero_mul]
  | succ m =>
    let _ := Fintype.ofFinite (K.RealizationCell (m + 2))
    let _ := Fintype.ofFinite (K.RealizationCell m)
    rw [hodgeUpMatrix_def, hodgeDownMatrix_succ]
    have hmul := boundaryMatrix_mul_boundaryMatrix K ℝ m
    calc
      ((boundaryMatrix K ℝ m)ᵀ * boundaryMatrix K ℝ m) *
          (boundaryMatrix K ℝ (m + 1) * (boundaryMatrix K ℝ (m + 1))ᵀ)
          = (boundaryMatrix K ℝ m)ᵀ *
              (boundaryMatrix K ℝ m * boundaryMatrix K ℝ (m + 1)) *
              (boundaryMatrix K ℝ (m + 1))ᵀ := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hmul, Matrix.mul_zero, Matrix.zero_mul]

/-- `im(L_n^{up}) ⊆ ker(L_n^{down})`. -/
theorem range_hodgeUpMatrix_le_ker_hodgeDownMatrix (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (n : ℕ) [Fintype (K.RealizationCell n)] :
    LinearMap.range (Matrix.mulVecLin (hodgeUpMatrix K n)) ≤
      LinearMap.ker (Matrix.mulVecLin (hodgeDownMatrix K n)) := by
  rintro _ ⟨v, rfl⟩
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
    Matrix.mulVec_mulVec, hodgeDownMatrix_mul_hodgeUpMatrix, Matrix.zero_mulVec]

/-- `im(L_n^{down}) ⊆ ker(L_n^{up})`. -/
theorem range_hodgeDownMatrix_le_ker_hodgeUpMatrix (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (n : ℕ) [Fintype (K.RealizationCell n)] :
    LinearMap.range (Matrix.mulVecLin (hodgeDownMatrix K n)) ≤
      LinearMap.ker (Matrix.mulVecLin (hodgeUpMatrix K n)) := by
  rintro _ ⟨v, rfl⟩
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
    Matrix.mulVec_mulVec, hodgeUpMatrix_mul_hodgeDownMatrix, Matrix.zero_mulVec]

/-- Relative orientation compatibility `Ω(σ) = Ω(σ')` for `(m + 1)`-simplices sharing an
`m`-face: they induce the same sign on their shared `m`-face `τ`. -/
@[expose] def SameFaceOrient (K : AbstractSimplicialComplex ι) (m : ℕ)
    (σ σ' : K.RealizationCell (m + 1)) : Prop :=
  ∃ τ : K.RealizationCell m, τ.1.1 ⊆ σ.1.1 ∧ τ.1.1 ⊆ σ'.1.1 ∧
    boundaryMatrix K ℝ m τ σ = boundaryMatrix K ℝ m τ σ'

private theorem unique_shared_face {K : AbstractSimplicialComplex ι} {m : ℕ}
    {σ σ' : K.RealizationCell (m + 1)} (hne : σ ≠ σ')
    {τ₁ τ₂ : K.RealizationCell m}
    (h1 : τ₁.1.1 ⊆ σ.1.1) (h1' : τ₁.1.1 ⊆ σ'.1.1)
    (h2 : τ₂.1.1 ⊆ σ.1.1) (h2' : τ₂.1.1 ⊆ σ'.1.1) :
    τ₁ = τ₂ := by
  classical
  have hinter_lt : (σ.1.1 ∩ σ'.1.1).card < m + 2 := by
    by_contra hge
    have hle : σ.1.1.card ≤ (σ.1.1 ∩ σ'.1.1).card := by rw [σ.2]; omega
    have heq1 : σ.1.1 ∩ σ'.1.1 = σ.1.1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left hle
    have hsub : σ.1.1 ⊆ σ'.1.1 := heq1 ▸ Finset.inter_subset_right
    exact hne (RealizationCell.ext (Finset.eq_of_subset_of_card_le hsub (by rw [σ.2, σ'.2])))
  have h1_sub : τ₁.1.1 ⊆ σ.1.1 ∩ σ'.1.1 := Finset.subset_inter h1 h1'
  have h2_sub : τ₂.1.1 ⊆ σ.1.1 ∩ σ'.1.1 := Finset.subset_inter h2 h2'
  have h1_eq : τ₁.1.1 = σ.1.1 ∩ σ'.1.1 :=
    Finset.eq_of_subset_of_card_le h1_sub (by rw [τ₁.2]; omega)
  have h2_eq : τ₂.1.1 = σ.1.1 ∩ σ'.1.1 :=
    Finset.eq_of_subset_of_card_le h2_sub (by rw [τ₂.2]; omega)
  exact RealizationCell.ext (h1_eq.trans h2_eq.symm)

private theorem unique_shared_coface {K : AbstractSimplicialComplex ι} {n : ℕ}
    {σ σ' : K.RealizationCell n} (hne : σ ≠ σ')
    {γ₁ γ₂ : K.RealizationCell (n + 1)}
    (h1 : σ.1.1 ⊆ γ₁.1.1) (h1' : σ'.1.1 ⊆ γ₁.1.1)
    (h2 : σ.1.1 ⊆ γ₂.1.1) (h2' : σ'.1.1 ⊆ γ₂.1.1) :
    γ₁ = γ₂ := by
  classical
  have hunion_gt : n + 1 < (σ.1.1 ∪ σ'.1.1).card := by
    by_contra hle
    have heq1 : σ.1.1 = σ.1.1 ∪ σ'.1.1 :=
      Finset.eq_of_subset_of_card_le Finset.subset_union_left (by rw [σ.2]; omega)
    have hsub : σ'.1.1 ⊆ σ.1.1 := heq1 ▸ Finset.subset_union_right
    exact hne (RealizationCell.ext (Finset.eq_of_subset_of_card_le hsub (by rw [σ.2, σ'.2])).symm)
  have h1_sub : σ.1.1 ∪ σ'.1.1 ⊆ γ₁.1.1 := Finset.union_subset h1 h1'
  have h2_sub : σ.1.1 ∪ σ'.1.1 ⊆ γ₂.1.1 := Finset.union_subset h2 h2'
  have h1_eq : σ.1.1 ∪ σ'.1.1 = γ₁.1.1 :=
    Finset.eq_of_subset_of_card_le h1_sub (by rw [γ₁.2]; omega)
  have h2_eq : σ.1.1 ∪ σ'.1.1 = γ₂.1.1 :=
    Finset.eq_of_subset_of_card_le h2_sub (by rw [γ₂.2]; omega)
  exact RealizationCell.ext (h1_eq.symm.trans h2_eq)

private theorem boundaryMatrix_sq_of_subset (K : AbstractSimplicialComplex ι) (n : ℕ)
    (d : K.RealizationCell n) (c : K.RealizationCell (n + 1)) (h : d.1.1 ⊆ c.1.1) :
    boundaryMatrix K ℝ n d c ^ 2 = 1 := by
  obtain ⟨k, rfl⟩ := (c.exists_face_eq_iff_subset d).mpr h
  rw [boundaryMatrix_apply_face, ← pow_mul, mul_comm _ 2, pow_mul]
  norm_num

private theorem boundaryMatrix_mul_of_same_coface (K : AbstractSimplicialComplex ι) (m : ℕ)
    [Finite (K.RealizationCell (m + 1))]
    {σ σ' : K.RealizationCell (m + 1)} (hne : σ ≠ σ')
    {γ : K.RealizationCell (m + 2)} (h1 : σ.1.1 ⊆ γ.1.1) (h2 : σ'.1.1 ⊆ γ.1.1) :
    ∃ τ : K.RealizationCell m, τ.1.1 ⊆ σ.1.1 ∧ τ.1.1 ⊆ σ'.1.1 ∧
      boundaryMatrix K ℝ (m + 1) σ γ * boundaryMatrix K ℝ (m + 1) σ' γ =
        -(boundaryMatrix K ℝ m τ σ * boundaryMatrix K ℝ m τ σ') := by
  classical
  let _ := Fintype.ofFinite (K.RealizationCell (m + 1))
  have hadj : LowerAdj K σ σ' := upperAdj_imp_lowerAdj ⟨hne, γ, h1, h2⟩
  rcases hadj with ⟨_, τ, hτ1, hτ2⟩
  refine ⟨τ, hτ1, hτ2, ?_⟩
  have hzero := congrFun (congrFun (boundaryMatrix_mul_boundaryMatrix K ℝ m) τ) γ
  rw [Matrix.mul_apply, Matrix.zero_apply] at hzero
  have honly : ∀ ρ : K.RealizationCell (m + 1), ρ ≠ σ → ρ ≠ σ' →
      boundaryMatrix K ℝ m τ ρ * boundaryMatrix K ℝ (m + 1) ρ γ = 0 := by
    intro ρ hρ1 hρ2
    by_cases hτρ : τ.1.1 ⊆ ρ.1.1
    · by_cases hργ : ρ.1.1 ⊆ γ.1.1
      · exfalso
        have hτγ : τ.1.1 ⊆ γ.1.1 := hτ1.trans h1
        have hcγ : γ.1.1.card = m + 3 := γ.2
        have hcσ : σ.1.1.card = m + 2 := σ.2
        have hcσ' : σ'.1.1.card = m + 2 := σ'.2
        have hcρ : ρ.1.1.card = m + 2 := ρ.2
        have hcτ : τ.1.1.card = m + 1 := τ.2
        have h1' : (γ.1.1 \ τ.1.1).card = 2 := by
          rw [Finset.card_sdiff_of_subset hτγ, hcγ, hcτ]; omega
        have hsub_s : (σ.1.1 \ τ.1.1).card = 1 := by
          rw [Finset.card_sdiff_of_subset hτ1, hcσ, hcτ]; omega
        have hsub_s' : (σ'.1.1 \ τ.1.1).card = 1 := by
          rw [Finset.card_sdiff_of_subset hτ2, hcσ', hcτ]; omega
        have hsub_r : (ρ.1.1 \ τ.1.1).card = 1 := by
          rw [Finset.card_sdiff_of_subset hτρ, hcρ, hcτ]; omega
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hsub_s
        obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hsub_s'
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsub_r
        have ha_mem : a ∈ γ.1.1 \ τ.1.1 := by
          have : a ∈ σ.1.1 \ τ.1.1 := ha ▸ Finset.mem_singleton_self a
          exact Finset.sdiff_subset_sdiff h1 Subset.rfl this
        have hb_mem : b ∈ γ.1.1 \ τ.1.1 := by
          have : b ∈ σ'.1.1 \ τ.1.1 := hb ▸ Finset.mem_singleton_self b
          exact Finset.sdiff_subset_sdiff h2 Subset.rfl this
        have hx_mem : x ∈ γ.1.1 \ τ.1.1 := by
          have : x ∈ ρ.1.1 \ τ.1.1 := hx ▸ Finset.mem_singleton_self x
          exact Finset.sdiff_subset_sdiff hργ Subset.rfl this
        have hab : a ≠ b := by
          intro hab_eq
          apply hne
          apply RealizationCell.ext
          rw [← Finset.sdiff_union_of_subset hτ1, ← Finset.sdiff_union_of_subset hτ2,
            ha, hb, hab_eq]
        have hpair : γ.1.1 \ τ.1.1 = {a, b} := by
          symm
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact ha_mem
            · rw [Finset.mem_singleton.mp hz']; exact hb_mem
          · rw [Finset.card_pair hab, h1']
        have hx_ab : x = a ∨ x = b := by
          have hx' : x ∈ ({a, b} : Finset ι) := hpair ▸ hx_mem
          simpa using hx'
        rcases hx_ab with rfl | rfl
        · apply hρ1
          apply RealizationCell.ext
          rw [← Finset.sdiff_union_of_subset hτρ, ← Finset.sdiff_union_of_subset hτ1, hx, ha]
        · apply hρ2
          apply RealizationCell.ext
          rw [← Finset.sdiff_union_of_subset hτρ, ← Finset.sdiff_union_of_subset hτ2, hx, hb]
      · rw [boundaryMatrix_apply_of_not_subset K ℝ (m + 1) γ ρ hργ, mul_zero]
    · rw [boundaryMatrix_apply_of_not_subset K ℝ m ρ τ hτρ, zero_mul]
  have hsum2 :
      ∑ ρ : K.RealizationCell (m + 1),
        boundaryMatrix K ℝ m τ ρ * boundaryMatrix K ℝ (m + 1) ρ γ =
      boundaryMatrix K ℝ m τ σ * boundaryMatrix K ℝ (m + 1) σ γ +
        boundaryMatrix K ℝ m τ σ' * boundaryMatrix K ℝ (m + 1) σ' γ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σ)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ σ'⟩)]
    have hrest :
        ∑ ρ ∈ (Finset.univ.erase σ).erase σ',
          boundaryMatrix K ℝ m τ ρ * boundaryMatrix K ℝ (m + 1) ρ γ = 0 := by
      refine Finset.sum_eq_zero fun ρ hρ ↦ ?_
      have hρ2 : ρ ≠ σ' := (Finset.mem_erase.mp hρ).1
      have hρ1 : ρ ≠ σ := (Finset.mem_erase.mp (Finset.mem_erase.mp hρ).2).1
      exact honly ρ hρ1 hρ2
    rw [hrest, add_zero]
  rw [hsum2] at hzero
  have h1sq : boundaryMatrix K ℝ m τ σ ^ 2 = 1 := boundaryMatrix_sq_of_subset K m τ σ hτ1
  have h2sq : boundaryMatrix K ℝ m τ σ' ^ 2 = 1 := boundaryMatrix_sq_of_subset K m τ σ' hτ2
  have heq : boundaryMatrix K ℝ m τ σ * boundaryMatrix K ℝ (m + 1) σ γ =
      -(boundaryMatrix K ℝ m τ σ' * boundaryMatrix K ℝ (m + 1) σ' γ) :=
    eq_neg_of_add_eq_zero_left hzero
  have hprod : (boundaryMatrix K ℝ m τ σ * boundaryMatrix K ℝ m τ σ') *
      (boundaryMatrix K ℝ (m + 1) σ γ) =
      -(boundaryMatrix K ℝ (m + 1) σ' γ) := by
    calc (boundaryMatrix K ℝ m τ σ * boundaryMatrix K ℝ m τ σ') *
          boundaryMatrix K ℝ (m + 1) σ γ
        = boundaryMatrix K ℝ m τ σ' *
            (boundaryMatrix K ℝ m τ σ * boundaryMatrix K ℝ (m + 1) σ γ) := by ring
      _ = boundaryMatrix K ℝ m τ σ' *
            -(boundaryMatrix K ℝ m τ σ' * boundaryMatrix K ℝ (m + 1) σ' γ) := by rw [heq]
      _ = -(boundaryMatrix K ℝ m τ σ' ^ 2 * boundaryMatrix K ℝ (m + 1) σ' γ) := by ring
      _ = -(boundaryMatrix K ℝ (m + 1) σ' γ) := by rw [h2sq, one_mul]
  have hg2 : boundaryMatrix K ℝ (m + 1) σ' γ ^ 2 = 1 :=
    boundaryMatrix_sq_of_subset K (m + 1) σ' γ h2
  calc boundaryMatrix K ℝ (m + 1) σ γ * boundaryMatrix K ℝ (m + 1) σ' γ
      = (boundaryMatrix K ℝ m τ σ * boundaryMatrix K ℝ m τ σ') ^ 2 *
          (boundaryMatrix K ℝ (m + 1) σ γ * boundaryMatrix K ℝ (m + 1) σ' γ) := by
        rw [mul_pow, h1sq, h2sq, mul_one, one_mul]
    _ = (boundaryMatrix K ℝ m τ σ * boundaryMatrix K ℝ m τ σ') *
          ((boundaryMatrix K ℝ m τ σ * boundaryMatrix K ℝ m τ σ') *
            boundaryMatrix K ℝ (m + 1) σ γ) * boundaryMatrix K ℝ (m + 1) σ' γ := by ring
    _ = (boundaryMatrix K ℝ m τ σ * boundaryMatrix K ℝ m τ σ') *
          (-(boundaryMatrix K ℝ (m + 1) σ' γ)) * boundaryMatrix K ℝ (m + 1) σ' γ := by
        rw [hprod]
    _ = -(boundaryMatrix K ℝ m τ σ * boundaryMatrix K ℝ m τ σ') *
          (boundaryMatrix K ℝ (m + 1) σ' γ ^ 2) := by ring
    _ = -(boundaryMatrix K ℝ m τ σ * boundaryMatrix K ℝ m τ σ') := by rw [hg2, mul_one]

/-- Entrywise formula for `L_n^{up}` for `n > 0`. -/
theorem hodgeUpMatrix_apply_eq (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (m : ℕ)
    (σ σ' : K.RealizationCell (m + 1)) :
    let _ := Classical.propDecidable
    hodgeUpMatrix K (m + 1) σ σ' =
      if σ = σ' then (K.upDegree (m + 1) σ : ℝ)
      else if UpperAdj K (m + 1) σ σ' then
        if SameFaceOrient K m σ σ' then -1 else 1
      else 0 := by
  classical
  let _ := Fintype.ofFinite (K.RealizationCell (m + 2))
  let _ := Fintype.ofFinite (K.RealizationCell (m + 1))
  rw [hodgeUpMatrix_def, Matrix.mul_apply]
  split_ifs with heq hadj hor
  · subst heq
    simp only [Matrix.transpose_apply, ← sq]
    have hterm : ∀ γ : K.RealizationCell (m + 2),
        boundaryMatrix K ℝ (m + 1) σ γ ^ 2 =
          if σ.1.1 ⊆ γ.1.1 then (1 : ℝ) else 0 := by
      intro γ
      split_ifs with hsub
      · exact boundaryMatrix_sq_of_subset K (m + 1) σ γ hsub
      · rw [boundaryMatrix_apply_of_not_subset K ℝ (m + 1) γ σ hsub, sq, mul_zero]
    simp_rw [hterm, Finset.sum_boole]
    have hcard : ({γ : K.RealizationCell (m + 2) | σ.1.1 ⊆ γ.1.1} :
        Set (K.RealizationCell (m + 2))) =
        ((Finset.univ.filter fun γ : K.RealizationCell (m + 2) ↦ σ.1.1 ⊆ γ.1.1) :
          Finset (K.RealizationCell (m + 2))) := by
      ext γ; simp
    rw [AbstractSimplicialComplex.upDegree_def, hcard, Set.ncard_coe_finset]
  · rcases hadj with ⟨_, γ₀, h1, h2⟩
    rw [Finset.sum_eq_single γ₀]
    · rw [Matrix.transpose_apply]
      obtain ⟨τ, hτ1, hτ2, hmul⟩ := boundaryMatrix_mul_of_same_coface K m heq h1 h2
      rw [hmul]
      rcases hor with ⟨τ', hτ'1, hτ'2, hor_eq⟩
      have hτ_eq : τ' = τ := unique_shared_face heq hτ'1 hτ'2 hτ1 hτ2
      rw [← hτ_eq] at hmul ⊢
      rw [hor_eq, ← sq, boundaryMatrix_sq_of_subset K m τ' σ' hτ'2]
    · intro γ _ hγ
      rw [Matrix.transpose_apply]
      by_cases h1' : σ.1.1 ⊆ γ.1.1
      · by_cases h2' : σ'.1.1 ⊆ γ.1.1
        · exact False.elim (hγ (unique_shared_coface heq h1' h2' h1 h2))
        · rw [boundaryMatrix_apply_of_not_subset K ℝ (m + 1) γ σ' h2', mul_zero]
      · rw [boundaryMatrix_apply_of_not_subset K ℝ (m + 1) γ σ h1', zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · rcases hadj with ⟨_, γ₀, h1, h2⟩
    rw [Finset.sum_eq_single γ₀]
    · rw [Matrix.transpose_apply]
      obtain ⟨τ, hτ1, hτ2, hmul⟩ := boundaryMatrix_mul_of_same_coface K m heq h1 h2
      rw [hmul]
      have h1sq : boundaryMatrix K ℝ m τ σ ^ 2 = 1 := boundaryMatrix_sq_of_subset K m τ σ hτ1
      have h2sq : boundaryMatrix K ℝ m τ σ' ^ 2 = 1 := boundaryMatrix_sq_of_subset K m τ σ' hτ2
      have hpm1 : boundaryMatrix K ℝ m τ σ = 1 ∨ boundaryMatrix K ℝ m τ σ = -1 :=
        sq_eq_one_iff.mp h1sq
      have hpm2 : boundaryMatrix K ℝ m τ σ' = 1 ∨ boundaryMatrix K ℝ m τ σ' = -1 :=
        sq_eq_one_iff.mp h2sq
      have hne_o : boundaryMatrix K ℝ m τ σ ≠ boundaryMatrix K ℝ m τ σ' :=
        fun h ↦ hor ⟨τ, hτ1, hτ2, h⟩
      rcases hpm1 with h_1 | h_1 <;> rcases hpm2 with h_2 | h_2
      · exact (hne_o (h_1.trans h_2.symm)).elim
      · rw [h_1, h_2]; norm_num
      · rw [h_1, h_2]; norm_num
      · exact (hne_o (h_1.trans h_2.symm)).elim
    · intro γ _ hγ
      rw [Matrix.transpose_apply]
      by_cases h1' : σ.1.1 ⊆ γ.1.1
      · by_cases h2' : σ'.1.1 ⊆ γ.1.1
        · exact False.elim (hγ (unique_shared_coface heq h1' h2' h1 h2))
        · rw [boundaryMatrix_apply_of_not_subset K ℝ (m + 1) γ σ' h2', mul_zero]
      · rw [boundaryMatrix_apply_of_not_subset K ℝ (m + 1) γ σ h1', zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · refine Finset.sum_eq_zero fun γ _ ↦ ?_
    rw [Matrix.transpose_apply]
    by_cases h1 : σ.1.1 ⊆ γ.1.1
    · have h2 : ¬ σ'.1.1 ⊆ γ.1.1 := fun h2 ↦ hadj ⟨heq, γ, h1, h2⟩
      rw [boundaryMatrix_apply_of_not_subset K ℝ (m + 1) γ σ' h2, mul_zero]
    · rw [boundaryMatrix_apply_of_not_subset K ℝ (m + 1) γ σ h1, zero_mul]

/-- Entrywise formula for `L_n^{down}` for `n > 0`. -/
theorem hodgeDownMatrix_apply_eq (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (m : ℕ)
    (σ σ' : K.RealizationCell (m + 1)) :
    let _ := Classical.propDecidable
    hodgeDownMatrix K (m + 1) σ σ' =
      if σ = σ' then ((m + 2 : ℕ) : ℝ)
      else if LowerAdj K σ σ' then
        if SameFaceOrient K m σ σ' then 1 else -1
      else 0 := by
  classical
  let _ := Fintype.ofFinite (K.RealizationCell m)
  rw [hodgeDownMatrix_succ, Matrix.mul_apply]
  split_ifs with heq hadj hor
  · subst heq
    simp only [Matrix.transpose_apply, ← sq]
    have hterm : ∀ τ : K.RealizationCell m,
        boundaryMatrix K ℝ m τ σ ^ 2 =
          if τ.1.1 ⊆ σ.1.1 then (1 : ℝ) else 0 := by
      intro τ
      split_ifs with hsub
      · exact boundaryMatrix_sq_of_subset K m τ σ hsub
      · rw [boundaryMatrix_apply_of_not_subset K ℝ m σ τ hsub, sq, mul_zero]
    simp_rw [hterm, Finset.sum_boole]
    have hcard : ({τ : K.RealizationCell m | τ.1.1 ⊆ σ.1.1} :
        Set (K.RealizationCell m)) =
        ((Finset.univ.filter fun τ : K.RealizationCell m ↦ τ.1.1 ⊆ σ.1.1) :
          Finset (K.RealizationCell m)) := by
      ext τ; simp
    have hdeg := lowerDegree_succ K m σ
    change Set.ncard {τ : K.RealizationCell m | τ.1.1 ⊆ σ.1.1} = m + 2 at hdeg
    rw [hcard, Set.ncard_coe_finset] at hdeg
    rw [hdeg]
  · rcases hadj with ⟨_, τ₀, h1, h2⟩
    rw [Finset.sum_eq_single τ₀]
    · rw [Matrix.transpose_apply]
      rcases hor with ⟨τ', hτ'1, hτ'2, hor_eq⟩
      have hτ_eq : τ' = τ₀ := unique_shared_face heq hτ'1 hτ'2 h1 h2
      rw [hτ_eq] at hor_eq
      rw [hor_eq, ← sq, boundaryMatrix_sq_of_subset K m τ₀ σ' h2]
    · intro τ _ hτ
      rw [Matrix.transpose_apply]
      by_cases h1' : τ.1.1 ⊆ σ.1.1
      · by_cases h2' : τ.1.1 ⊆ σ'.1.1
        · exact False.elim (hτ (unique_shared_face heq h1' h2' h1 h2))
        · rw [boundaryMatrix_apply_of_not_subset K ℝ m σ' τ h2', mul_zero]
      · rw [boundaryMatrix_apply_of_not_subset K ℝ m σ τ h1', zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · rcases hadj with ⟨_, τ₀, h1, h2⟩
    rw [Finset.sum_eq_single τ₀]
    · rw [Matrix.transpose_apply]
      have h1sq : boundaryMatrix K ℝ m τ₀ σ ^ 2 = 1 := boundaryMatrix_sq_of_subset K m τ₀ σ h1
      have h2sq : boundaryMatrix K ℝ m τ₀ σ' ^ 2 = 1 := boundaryMatrix_sq_of_subset K m τ₀ σ' h2
      have hpm1 : boundaryMatrix K ℝ m τ₀ σ = 1 ∨ boundaryMatrix K ℝ m τ₀ σ = -1 :=
        sq_eq_one_iff.mp h1sq
      have hpm2 : boundaryMatrix K ℝ m τ₀ σ' = 1 ∨ boundaryMatrix K ℝ m τ₀ σ' = -1 :=
        sq_eq_one_iff.mp h2sq
      have hne_o : boundaryMatrix K ℝ m τ₀ σ ≠ boundaryMatrix K ℝ m τ₀ σ' :=
        fun h ↦ hor ⟨τ₀, h1, h2, h⟩
      rcases hpm1 with h_1 | h_1 <;> rcases hpm2 with h_2 | h_2
      · exact (hne_o (h_1.trans h_2.symm)).elim
      · rw [h_1, h_2]; norm_num
      · rw [h_1, h_2]; norm_num
      · exact (hne_o (h_1.trans h_2.symm)).elim
    · intro τ _ hτ
      rw [Matrix.transpose_apply]
      by_cases h1' : τ.1.1 ⊆ σ.1.1
      · by_cases h2' : τ.1.1 ⊆ σ'.1.1
        · exact False.elim (hτ (unique_shared_face heq h1' h2' h1 h2))
        · rw [boundaryMatrix_apply_of_not_subset K ℝ m σ' τ h2', mul_zero]
      · rw [boundaryMatrix_apply_of_not_subset K ℝ m σ τ h1', zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · refine Finset.sum_eq_zero fun τ _ ↦ ?_
    rw [Matrix.transpose_apply]
    by_cases h1 : τ.1.1 ⊆ σ.1.1
    · have h2 : ¬ τ.1.1 ⊆ σ'.1.1 := fun h2 ↦ hadj ⟨heq, τ, h1, h2⟩
      rw [boundaryMatrix_apply_of_not_subset K ℝ m σ' τ h2, mul_zero]
    · rw [boundaryMatrix_apply_of_not_subset K ℝ m σ τ h1, zero_mul]

/-- For `n > 0`, an off-diagonal entry `L_n(σ, σ')` (`σ ≠ σ'`) of the Hodge Laplacian
is non-zero if and only if `¬(σ \frown σ')` and `σ \smile σ'`. -/
theorem hodgeMatrix_offDiag_ne_zero_iff (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (m : ℕ)
    {σ σ' : K.RealizationCell (m + 1)} (hne : σ ≠ σ') :
    hodgeMatrix K (m + 1) σ σ' ≠ 0 ↔ ¬ UpperAdj K (m + 1) σ σ' ∧ LowerAdj K σ σ' := by
  classical
  have hup := hodgeUpMatrix_apply_eq K m σ σ'
  have hdn := hodgeDownMatrix_apply_eq K m σ σ'
  dsimp only at hup hdn
  rw [hodgeMatrix_succ, Matrix.add_apply, hup, hdn]
  by_cases hu : UpperAdj K (m + 1) σ σ'
  · have hl : LowerAdj K σ σ' := upperAdj_imp_lowerAdj hu
    by_cases ho : SameFaceOrient K m σ σ'
    · simp only [hne, hu, hl, ho, ↓reduceIte, not_true_eq_false, false_and, iff_false]
      norm_num
    · simp only [hne, hu, hl, ho, ↓reduceIte, not_true_eq_false, false_and, iff_false]
      norm_num
  · by_cases hl : LowerAdj K σ σ'
    · by_cases ho : SameFaceOrient K m σ σ'
      · simp only [hne, hu, hl, ho, ↓reduceIte, not_false_eq_true, and_self, iff_true]
        norm_num
      · simp only [hne, hu, hl, ho, ↓reduceIte, not_false_eq_true, and_self, iff_true]
        norm_num
    · simp only [hne, hu, hl, ↓reduceIte, and_false, iff_false]
      norm_num

end HodgeMatrices

section HodgeBridge

variable {ι : Type*} [LinearOrder ι]

private theorem unit_weightedBoundary_inner_hilbertBasis (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (n : ℕ)
    (d : K.RealizationCell n) (c : K.RealizationCell (n + 1)) :
    ⟪K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight n
        (K.hilbertBasis (n + 1) c), K.hilbertBasis n d⟫_ℝ =
      boundaryMatrix K ℝ n d c := by
  classical
  rw [AbstractSimplicialComplex.weightedBoundary_hilbertBasis, sum_inner]
  simp_rw [real_inner_smul_left, AbstractSimplicialComplex.inner_hilbertBasis_right]
  rw [boundaryMatrix_apply]
  by_cases hsub : d.1.1 ⊆ c.1.1
  · obtain ⟨j, rfl⟩ := (c.exists_face_eq_iff_subset d).mpr hsub
    rw [TauCeti.OrderedSimplicialChain.boundaryCell_apply_face, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hne : c.face j ≠ c.face i := fun h ↦ hij (c.face_injective h.symm)
      simp [hne]
    · simp
  · rw [TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℝ c d hsub]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : d ≠ c.face j := fun h ↦ hsub (h ▸ c.face_val_subset j)
    simp [hne]

/-- The matrix `hodgeMatrix K n` agrees with the matrix of
`AbstractSimplicialComplex.hodgeLaplacian` (with unit simplicial weights) in the standard
orthonormal cell basis. -/
theorem hodgeMatrix_eq_inner_hodgeLaplacian (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (n : ℕ)
    (σ σ' : K.RealizationCell n) :
    hodgeMatrix K n σ σ' =
      ⟪K.hodgeLaplacian K.isPositiveSimplicialWeight_unitSimplicialWeight n
          (K.hilbertBasis n σ'), K.hilbertBasis n σ⟫_ℝ := by
  classical
  have h_up : ∀ (k : ℕ) (a b : K.RealizationCell k),
      hodgeUpMatrix K k a b =
        ⟪(K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k ∘L
          ContinuousLinearMap.adjoint
            (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k))
          (K.hilbertBasis k b), K.hilbertBasis k a⟫_ℝ := by
    intro k a b
    let _ := Fintype.ofFinite (K.RealizationCell (k + 1))
    rw [hodgeUpMatrix_def, Matrix.mul_apply, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, tsum_fintype]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [RCLike.inner_apply, starRingEnd_apply, star_trivial,
      ← K.inner_hilbertBasis_left (k + 1) γ _, ← K.inner_hilbertBasis_left (k + 1) γ _,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      unit_weightedBoundary_inner_hilbertBasis, unit_weightedBoundary_inner_hilbertBasis,
      Matrix.transpose_apply, mul_comm]
  cases n with
  | zero =>
    rw [hodgeMatrix_zero, h_up 0 σ σ', K.hodgeLaplacian_zero]
  | succ m =>
    rw [hodgeMatrix_succ, Matrix.add_apply, h_up (m + 1) σ σ', K.hodgeLaplacian_succ,
      add_apply, inner_add_left]
    congr 1
    let _ := Fintype.ofFinite (K.RealizationCell m)
    rw [hodgeDownMatrix_succ, Matrix.mul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left, lp.inner_eq_tsum, tsum_fintype]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [RCLike.inner_apply, starRingEnd_apply, star_trivial,
      ← K.inner_hilbertBasis_right m _ τ, ← K.inner_hilbertBasis_right m _ τ,
      unit_weightedBoundary_inner_hilbertBasis, unit_weightedBoundary_inner_hilbertBasis,
      Matrix.transpose_apply, mul_comm]

/-- Hodge decomposition of simplicial `n`-chains into boundaries, harmonic chains, and
coboundaries (`C_n = im(∂_n^*) ⊕ ker(L_n) ⊕ im(∂_{n+1})`). -/
theorem hodge_decomposition (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (n : ℕ) (x : K.HilbertChain n) :
    ∃! bjc :
      LinearMap.range
          (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight n).toLinearMap ×
        K.harmonicSubspace K.isPositiveSimplicialWeight_unitSimplicialWeight n ×
        LinearMap.range (ContinuousLinearMap.adjoint
          (K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight n)).toLinearMap,
      x = (bjc.1 : K.HilbertChain n) + (bjc.2.1 : K.HilbertChain n) +
        (bjc.2.2 : K.HilbertChain n) :=
  K.existsUnique_hodge_decomposition K.isPositiveSimplicialWeight_unitSimplicialWeight n x

/-- Isomorphism `ker(L_n) ≃ₗ[ℝ] H_n(K; ℝ)` between harmonic chains and real simplicial
homology. -/
def harmonic_iso_homology (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (n : ℕ) :
    K.harmonicSubspace K.isPositiveSimplicialWeight_unitSimplicialWeight n ≃ₗ[ℝ]
      K.SimplicialHomology ℝ n :=
  K.harmonicHomologyEquiv K.isPositiveSimplicialWeight_unitSimplicialWeight n

end HodgeBridge

end Papers.arxiv_2401_00699
