module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad A. Alhejji, "Refining Ky Fan's
   majorization relation with linear programming", arXiv:2410.18254 (v1),
   https://arxiv.org/abs/2410.18254v1, DOI: https://doi.org/10.1007/s00023-025-01592-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18254.AlignmentBounds
public import Papers.arxiv_2410_18254.LinearProgram
public import Papers.arxiv_2410_18254.TensorGeometry

/-!
# Separable Ky Fan Majorization for Tensor-Product Sums

Proof of the main separable Ky Fan majorization theorem (`thm: sep Fan majorization`,
`eq: sep Fan majorization relations`) from Mohammad A. Alhejji, "Refining Ky Fan's majorization
relation with linear programming", `arXiv:2410.18254v1` (2025), formalized under standard Lean
axioms.

## Main declarations

- `alignedPolyhedron_tensor_subset`: polyhedral inclusion
  `P_1^{(k)}(V_•(B₁ ⊗ C₁), V_•(B₂ ⊗ C₂)) ⊆ P_1^{(k)}(V_•(B₁^↓ ⊗ C₁^↓), V_•(B₂^↓ ⊗ C₂^↓))`.
- `lpBound_tensor_le`: LP optimal value bound
  `u_k(B₁ ⊗ C₁, B₂ ⊗ C₂) ≤ u_k(B₁^↓ ⊗ C₁^↓, B₂^↓ ⊗ C₂^↓)`.
- `sep_fan_majorization_reindex`: reindexed separable Ky Fan majorization on `Fin (dB * dC)`.
- `sep_fan_majorization`: separable Ky Fan majorization
  `B₁ ⊗ C₁ + B₂ ⊗ C₂ ⪯ B₁^↓ ⊗ C₁^↓ + B₂^↓ ⊗ C₂^↓` on `Fin dB × Fin dC`
  (`thm: sep Fan majorization`, `eq: sep Fan majorization relations`).
- `exists_sep_fan_majorization_nontrivial`: explicit non-commuting positive semidefinite witness on
  `Fin 2 × Fin 2` verifying joint non-vacuity of the theorem hypotheses.

## Source correspondence

Corresponds to `main.tex` Sections 1 and 4 (`arXiv:2410.18254v1`):
- `thm: sep Fan majorization`, `eq: sep Fan majorization relations` (L134-141, L538-542).
- `Proof of Thm. sep Fan majorization` (L732-748).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_18254

open scoped ComplexOrder InnerProductSpace Kronecker Matrix

/-! ### 1. Tensor Polyhedral Inclusion, LP Bound Monotonicity, and Separable Majorization -/

section SeparableFanMajorization

/-- Inclusion of alignment polyhedra `P_1^{(k)}(V_•(B₁ ⊗ C₁), V_•(B₂ ⊗ C₂)) ⊆
P_1^{(k)}(V_•(B₁^↓ ⊗ C₁^↓), V_•(B₂^↓ ⊗ C₂^↓))` along the canonical downward-closed spectral
orderings `prodSpectralEquiv` (`main.tex:734-736`). -/
theorem alignedPolyhedron_tensor_subset {dB dC : ℕ}
    {B₁ B₂ : Matrix (Fin dB) (Fin dB) ℂ} {C₁ C₂ : Matrix (Fin dC) (Fin dC) ℂ}
    (hB₁ : B₁.PosSemidef) (hB₂ : B₂.PosSemidef)
    (hC₁ : C₁.PosSemidef) (hC₂ : C₂.PosSemidef)
    (VB₁ : SpectralFlag hB₁.isHermitian) (VC₁ : SpectralFlag hC₁.isHermitian)
    (VB₂ : SpectralFlag hB₂.isHermitian) (VC₂ : SpectralFlag hC₂.isHermitian) (k : ℕ) :
    alignedPolyhedron
        (tensorSpectralFlag VB₁ VC₁
          (prodSpectralEquiv (sortedEigenvalues hB₁.isHermitian)
            (sortedEigenvalues hC₁.isHermitian)) (antitone_prodSpectralEquiv _ _))
        (tensorSpectralFlag VB₂ VC₂
          (prodSpectralEquiv (sortedEigenvalues hB₂.isHermitian)
            (sortedEigenvalues hC₂.isHermitian)) (antitone_prodSpectralEquiv _ _)) k ⊆
      alignedPolyhedron
        (tensorSpectralFlag (alignmentSpectralFlag hB₁.isHermitian)
          (alignmentSpectralFlag hC₁.isHermitian)
          (prodSpectralEquiv (sortedEigenvalues hB₁.isHermitian)
            (sortedEigenvalues hC₁.isHermitian))
          (antitone_mul_sortedEigenvalues_alignmentMap _ _ (antitone_prodSpectralEquiv _ _)))
        (tensorSpectralFlag (alignmentSpectralFlag hB₂.isHermitian)
          (alignmentSpectralFlag hC₂.isHermitian)
          (prodSpectralEquiv (sortedEigenvalues hB₂.isHermitian)
            (sortedEigenvalues hC₂.isHermitian))
          (antitone_mul_sortedEigenvalues_alignmentMap _ _ (antitone_prodSpectralEquiv _ _)))
        k :=
  alignedPolyhedron_subset_of_alignmentTerm_le _ _ _ _ fun ℓ₁ ℓ₂ _ _ _ _ ↦
    bound_for_alignment_terms_prodSpectralEquiv hB₁ hB₂ hC₁ hC₂ VB₁ VC₁ VB₂ VC₂ k ℓ₁ ℓ₂

/-- Linear programming upper bound monotonicity
`u_k(B₁ ⊗ C₁, B₂ ⊗ C₂) ≤ u_k(B₁^↓ ⊗ C₁^↓, B₂^↓ ⊗ C₂^↓)` for `k ≤ dB * dC`
(`main.tex:737-740`). -/
theorem lpBound_tensor_le {dB dC k : ℕ} (hk : k ≤ dB * dC)
    {B₁ B₂ : Matrix (Fin dB) (Fin dB) ℂ} {C₁ C₂ : Matrix (Fin dC) (Fin dC) ℂ}
    (hB₁ : B₁.PosSemidef) (hB₂ : B₂.PosSemidef)
    (hC₁ : C₁.PosSemidef) (hC₂ : C₂.PosSemidef)
    (VB₁ : SpectralFlag hB₁.isHermitian) (VC₁ : SpectralFlag hC₁.isHermitian)
    (VB₂ : SpectralFlag hB₂.isHermitian) (VC₂ : SpectralFlag hC₂.isHermitian) :
    lpBound
        (tensorSpectralFlag VB₁ VC₁
          (prodSpectralEquiv (sortedEigenvalues hB₁.isHermitian)
            (sortedEigenvalues hC₁.isHermitian)) (antitone_prodSpectralEquiv _ _))
        (tensorSpectralFlag VB₂ VC₂
          (prodSpectralEquiv (sortedEigenvalues hB₂.isHermitian)
            (sortedEigenvalues hC₂.isHermitian)) (antitone_prodSpectralEquiv _ _)) k ≤
      lpBound
        (tensorSpectralFlag (alignmentSpectralFlag hB₁.isHermitian)
          (alignmentSpectralFlag hC₁.isHermitian)
          (prodSpectralEquiv (sortedEigenvalues hB₁.isHermitian)
            (sortedEigenvalues hC₁.isHermitian))
          (antitone_mul_sortedEigenvalues_alignmentMap _ _ (antitone_prodSpectralEquiv _ _)))
        (tensorSpectralFlag (alignmentSpectralFlag hB₂.isHermitian)
          (alignmentSpectralFlag hC₂.isHermitian)
          (prodSpectralEquiv (sortedEigenvalues hB₂.isHermitian)
            (sortedEigenvalues hC₂.isHermitian))
          (antitone_mul_sortedEigenvalues_alignmentMap _ _ (antitone_prodSpectralEquiv _ _)))
        k :=
  lpBound_le_of_alignmentTerm_le _ _ _ _ hk
    (sortedEigenvalues_reindex_kronecker_alignmentMap hB₁ hC₁).symm
    (sortedEigenvalues_reindex_kronecker_alignmentMap hB₂ hC₂).symm
    fun ℓ₁ ℓ₂ _ _ _ _ ↦
      bound_for_alignment_terms_prodSpectralEquiv hB₁ hB₂ hC₁ hC₂ VB₁ VC₁ VB₂ VC₂ k ℓ₁ ℓ₂

private lemma reindex_alignmentMap_kronecker_eq_diagonal {dB dC : ℕ}
    {B : Matrix (Fin dB) (Fin dB) ℂ} {C : Matrix (Fin dC) (Fin dC) ℂ}
    (hB : B.IsHermitian) (hC : C.IsHermitian) :
    (alignmentMap B ⊗ₖ alignmentMap C).reindex finProdFinEquiv finProdFinEquiv =
      Matrix.diagonal fun t : Fin (dB * dC) ↦
        ((sortedEigenvalues hB (finProdFinEquiv.symm t).1 *
          sortedEigenvalues hC (finProdFinEquiv.symm t).2 : ℝ) : ℂ) := by
  ext t s
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.diagonal_apply]
  by_cases hts : t = s
  · subst hts
    simp [alignmentMap_of_isHermitian hB, alignmentMap_of_isHermitian hC, Complex.ofReal_mul]
  · have hne : finProdFinEquiv.symm t ≠ finProdFinEquiv.symm s :=
      fun h ↦ hts (finProdFinEquiv.symm.injective h)
    have hcases : (finProdFinEquiv.symm t).1 ≠ (finProdFinEquiv.symm s).1 ∨
        (finProdFinEquiv.symm t).2 ≠ (finProdFinEquiv.symm s).2 := by
      by_contra h
      push Not at h
      exact hne (Prod.ext h.1 h.2)
    rcases hcases with h1 | h2
    · simp only [hts, ↓reduceIte, mul_eq_zero]
      exact Or.inl (alignmentMap_apply_ne hB h1)
    · simp only [hts, ↓reduceIte, mul_eq_zero]
      exact Or.inr (alignmentMap_apply_ne hC h2)

/-- Reindexed separable Ky Fan majorization on `Fin (dB * dC)`: for positive semidefinite
`B₁, B₂` on `ℂ^{dB}` and `C₁, C₂` on `ℂ^{dC}`,
`(B₁ ⊗ C₁ + B₂ ⊗ C₂).reindex ⪯ (B₁^↓ ⊗ C₁^↓ + B₂^↓ ⊗ C₂^↓).reindex`. -/
theorem sep_fan_majorization_reindex {dB dC : ℕ}
    {B₁ B₂ : Matrix (Fin dB) (Fin dB) ℂ} {C₁ C₂ : Matrix (Fin dC) (Fin dC) ℂ}
    (hB₁ : B₁.PosSemidef) (hB₂ : B₂.PosSemidef)
    (hC₁ : C₁.PosSemidef) (hC₂ : C₂.PosSemidef) :
    IsMatrixMajorizedBy
      ((B₁ ⊗ₖ C₁ + B₂ ⊗ₖ C₂).reindex finProdFinEquiv finProdFinEquiv)
      ((alignmentMap B₁ ⊗ₖ alignmentMap C₁ + alignmentMap B₂ ⊗ₖ alignmentMap C₂).reindex
        finProdFinEquiv finProdFinEquiv) := by
  let A₁ := (B₁ ⊗ₖ C₁).reindex finProdFinEquiv finProdFinEquiv
  let A₂ := (B₂ ⊗ₖ C₂).reindex finProdFinEquiv finProdFinEquiv
  let D₁ := (alignmentMap B₁ ⊗ₖ alignmentMap C₁).reindex finProdFinEquiv finProdFinEquiv
  let D₂ := (alignmentMap B₂ ⊗ₖ alignmentMap C₂).reindex finProdFinEquiv finProdFinEquiv
  have hA₁ : A₁.IsHermitian := isHermitian_reindex_kronecker hB₁.isHermitian hC₁.isHermitian
  have hA₂ : A₂.IsHermitian := isHermitian_reindex_kronecker hB₂.isHermitian hC₂.isHermitian
  have hD₁ : D₁.IsHermitian :=
    isHermitian_reindex_kronecker (isHermitian_alignmentMap B₁) (isHermitian_alignmentMap C₁)
  have hD₂ : D₂.IsHermitian :=
    isHermitian_reindex_kronecker (isHermitian_alignmentMap B₂) (isHermitian_alignmentMap C₂)
  have hL_eq : (B₁ ⊗ₖ C₁ + B₂ ⊗ₖ C₂).reindex finProdFinEquiv finProdFinEquiv = A₁ + A₂ := by
    ext; rfl
  have hR_eq : (alignmentMap B₁ ⊗ₖ alignmentMap C₁ + alignmentMap B₂ ⊗ₖ alignmentMap C₂).reindex
      finProdFinEquiv finProdFinEquiv = D₁ + D₂ := by
    ext; rfl
  rw [hL_eq, hR_eq, isMatrixMajorizedBy_iff_kyFanSum (hA₁.add hA₂) (hD₁.add hD₂)]
  let VB₁ := SpectralFlag.canonical hB₁.isHermitian
  let VC₁ := SpectralFlag.canonical hC₁.isHermitian
  let VB₂ := SpectralFlag.canonical hB₂.isHermitian
  let VC₂ := SpectralFlag.canonical hC₂.isHermitian
  let V₁ := tensorSpectralFlag VB₁ VC₁
    (prodSpectralEquiv (sortedEigenvalues hB₁.isHermitian) (sortedEigenvalues hC₁.isHermitian))
    (antitone_prodSpectralEquiv _ _)
  let V₂ := tensorSpectralFlag VB₂ VC₂
    (prodSpectralEquiv (sortedEigenvalues hB₂.isHermitian) (sortedEigenvalues hC₂.isHermitian))
    (antitone_prodSpectralEquiv _ _)
  let W₁ := tensorSpectralFlag (alignmentSpectralFlag hB₁.isHermitian)
    (alignmentSpectralFlag hC₁.isHermitian)
    (prodSpectralEquiv (sortedEigenvalues hB₁.isHermitian) (sortedEigenvalues hC₁.isHermitian))
    (antitone_mul_sortedEigenvalues_alignmentMap _ _ (antitone_prodSpectralEquiv _ _))
  let W₂ := tensorSpectralFlag (alignmentSpectralFlag hB₂.isHermitian)
    (alignmentSpectralFlag hC₂.isHermitian)
    (prodSpectralEquiv (sortedEigenvalues hB₂.isHermitian) (sortedEigenvalues hC₂.isHermitian))
    (antitone_mul_sortedEigenvalues_alignmentMap _ _ (antitone_prodSpectralEquiv _ _))
  have hsim : ∃ (U : Matrix (Fin (dB * dC)) (Fin (dB * dC)) ℂ) (μ₁ μ₂ : Fin (dB * dC) → ℝ),
      U ∈ Matrix.unitaryGroup (Fin (dB * dC)) ℂ ∧
      D₁ = U * Matrix.diagonal (fun i ↦ (μ₁ i : ℂ)) * Uᴴ ∧
      D₂ = U * Matrix.diagonal (fun i ↦ (μ₂ i : ℂ)) * Uᴴ := by
    refine ⟨1,
      (fun t ↦ sortedEigenvalues hB₁.isHermitian (finProdFinEquiv.symm t).1 *
        sortedEigenvalues hC₁.isHermitian (finProdFinEquiv.symm t).2),
      (fun t ↦ sortedEigenvalues hB₂.isHermitian (finProdFinEquiv.symm t).1 *
        sortedEigenvalues hC₂.isHermitian (finProdFinEquiv.symm t).2),
      one_mem _, ?_, ?_⟩
    · rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      exact reindex_alignmentMap_kronecker_eq_diagonal hB₁.isHermitian hC₁.isHermitian
    · rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      exact reindex_alignmentMap_kronecker_eq_diagonal hB₂.isHermitian hC₂.isHermitian
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · calc opKyFanSum k (hA₁.add hA₂)
        ≤ lpBound V₁ V₂ k := linear_programming_bound V₁ V₂ hk
      _ ≤ lpBound W₁ W₂ k := lpBound_tensor_le hk hB₁ hB₂ hC₁ hC₂ VB₁ VC₁ VB₂ VC₂
      _ = opKyFanSum k (hD₁.add hD₂) := tightness_for_diagonal_operators hD₁ hD₂ hsim W₁ W₂ hk
  · rw [opKyFanSum_eq_re_trace le_rfl (hA₁.add hA₂),
      opKyFanSum_eq_re_trace le_rfl (hD₁.add hD₂), Matrix.trace_add, Matrix.trace_add,
      map_add, map_add, ← sum_sortedEigenvalues_eq_re_trace hA₁,
      ← sum_sortedEigenvalues_eq_re_trace hA₂, ← sum_sortedEigenvalues_eq_re_trace hD₁,
      ← sum_sortedEigenvalues_eq_re_trace hD₂,
      sortedEigenvalues_reindex_kronecker_alignmentMap hB₁ hC₁,
      sortedEigenvalues_reindex_kronecker_alignmentMap hB₂ hC₂]

/-- Separable Ky Fan majorization (`thm: sep Fan majorization`,
`eq: sep Fan majorization relations`, `main.tex:134-141, 732-748`): for positive semidefinite
operators `B₁, B₂` on `ℂ^{dB}` and `C₁, C₂` on `ℂ^{dC}`,
`B₁ ⊗ C₁ + B₂ ⊗ C₂ ⪯ B₁^↓ ⊗ C₁^↓ + B₂^↓ ⊗ C₂^↓`. -/
theorem sep_fan_majorization {dB dC : ℕ}
    {B₁ B₂ : Matrix (Fin dB) (Fin dB) ℂ} {C₁ C₂ : Matrix (Fin dC) (Fin dC) ℂ}
    (hB₁ : B₁.PosSemidef) (hB₂ : B₂.PosSemidef)
    (hC₁ : C₁.PosSemidef) (hC₂ : C₂.PosSemidef) :
    IsMatrixMajorizedBy
      (B₁ ⊗ₖ C₁ + B₂ ⊗ₖ C₂)
      (alignmentMap B₁ ⊗ₖ alignmentMap C₁ + alignmentMap B₂ ⊗ₖ alignmentMap C₂) :=
  (isMatrixMajorizedBy_reindex_iff finProdFinEquiv _ _).mp
    (sep_fan_majorization_reindex hB₁ hB₂ hC₁ hC₂)

/-- Concrete non-degenerate joint satisfiability check for `sep_fan_majorization` using
non-commuting positive semidefinite matrices on `ℂ²`. -/
theorem exists_sep_fan_majorization_nontrivial :
    ∃ B₁ B₂ C₁ C₂ : Matrix (Fin 2) (Fin 2) ℂ,
      B₁.PosSemidef ∧ B₂.PosSemidef ∧ C₁.PosSemidef ∧ C₂.PosSemidef ∧
      B₁ * B₂ ≠ B₂ * B₁ ∧ C₁ * C₂ ≠ C₂ * C₁ ∧
      IsMatrixMajorizedBy
        (B₁ ⊗ₖ C₁ + B₂ ⊗ₖ C₂)
        (alignmentMap B₁ ⊗ₖ alignmentMap C₁ + alignmentMap B₂ ⊗ₖ alignmentMap C₂) := by
  let B₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![((2 : ℝ) : ℂ), ((1 : ℝ) : ℂ)]
  let C₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![((3 : ℝ) : ℂ), ((1 : ℝ) : ℂ)]
  let v : Fin 2 → ℂ := ![1, 1]
  let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec v (star v)
  have hB₁ : B₁.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by
    fin_cases i <;> exact RCLike.ofReal_nonneg.mpr (by norm_num)
  have hC₁ : C₁.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by
    fin_cases i <;> exact RCLike.ofReal_nonneg.mpr (by norm_num)
  have hP : P.PosSemidef := by
    have h : P = Matrix.replicateCol (Fin 1) v * (Matrix.replicateCol (Fin 1) v)ᴴ := by
      ext i j; simp [P, Matrix.mul_apply, Matrix.vecMulVec_apply]
    rw [h]; exact Matrix.posSemidef_self_mul_conjTranspose _
  have hcommB : B₁ * P ≠ P * B₁ := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    dsimp only [B₁] at h01
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h01
    simp only [P, v, Matrix.vecMulVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul] at h01
    norm_num at h01
  have hcommC : C₁ * P ≠ P * C₁ := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    dsimp only [C₁] at h01
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h01
    simp only [P, v, Matrix.vecMulVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul] at h01
    norm_num at h01
  exact ⟨B₁, P, C₁, P, hB₁, hP, hC₁, hP, hcommB, hcommC, sep_fan_majorization hB₁ hP hC₁ hP⟩

end SeparableFanMajorization

end Papers.arxiv_2410_18254
