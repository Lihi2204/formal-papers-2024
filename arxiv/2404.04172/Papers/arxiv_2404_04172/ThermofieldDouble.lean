module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghoon Kim, Tomotaka Kuwahara, Keiji
   Saito, "Thermal Area Law in Long-Range Interacting Systems", arXiv:2404.04172 (v3),
   https://arxiv.org/abs/2404.04172, DOI: https://doi.org/10.1103/PhysRevLett.134.020402.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04172.AreaLaw

import PaperLib.InformationTheory.QuantumEntropy.StrongSubadditivity

/-!
# Thermofield Double State and Entanglement-Entropy Mutual-Information Bound (`TFDEE`, L519–530)

This module formalizes the thermofield double (TFD) state vector `|TFD⟩`, its pure density matrix
`|TFD⟩⟨TFD|` on the doubled Hilbert space, marginal reductions to `ρ_β` and `ρ_βᵀ`, and the
bipartite mutual-information upper bounds $\mathcal{I}_{\rho_\beta}(A : B) \le \mathcal{E}$ and
$\mathcal{I}_{\rho_\beta}(A : B) \le 2 \mathcal{E}$ (`TFDEE`, `Thermal_area_main.tex:519–530`)
via weak monotonicity (`PaperLib.InformationTheory.QuantumEntropy.StrongSubadditivity`), using
only standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2404.04172».tfdVec`, `tfdState`, `tfdBipartiteState`, `tfdEntanglementEntropy`:
  thermofield double state and its entanglement entropy across `(A_L, A_R) | (B_L, B_R)`.
- `Papers.«arxiv-2404.04172».isDensityMatrix_tfdState`, `vonNeumannEntropy_tfdState`,
  `partialTraceRight_tfdState`, `partialTraceLeft_tfdState`: density-matrix, purity, and
  marginal properties of `tfdState`.
- `Papers.«arxiv-2404.04172».bipartiteMutualInfo_le_tfdEntanglementEntropy`,
  `bipartiteMutualInfo_le_two_mul_tfdEntanglementEntropy`: TFD entanglement bounds on the
  quantum mutual information.

## Source correspondence

`Thermal_area_main.tex` (`v3`):
- Thermofield double state and mutual-information bound (`TFDEE`, lines 519–530):
  `tfdVec`, `tfdState`, `tfdBipartiteState`, `tfdEntanglementEntropy`,
  `bipartiteMutualInfo_le_two_mul_tfdEntanglementEntropy`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_04172

open Matrix
open scoped Kronecker

private def tfdEquiv {L S : Type*} [DecidableEq L] {Λ A B : Finset L}
    (hAB : Disjoint A B) (hUnion : A ∪ B = Λ) :
    ((A → S) × (A → S)) × ((B → S) × (B → S)) ≃ (Λ → S) × (Λ → S) :=
  (Equiv.prodProdProdComm (A → S) (A → S) (B → S) (B → S)).trans
    ((bipartiteEquiv hAB hUnion).symm.prodCongr (bipartiteEquiv hAB hUnion).symm)

/-- Thermofield double state vector `|TFD⟩` in `(Λ → S) × (Λ → S) → ℂ` (`L521–524`), with
amplitudes `(√ρ_β)_{σ, τ}` where `ρ_β = gibbsDensity H β⁻¹`. -/
def tfdVec {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] {Λ : Finset L}
    (H : Matrix (Λ → S) (Λ → S) ℂ) (β : ℝ) : (Λ → S) × (Λ → S) → ℂ :=
  fun p ↦ cfc Real.sqrt (Matrix.gibbsDensity H β⁻¹) p.1 p.2

theorem tfdVec_def {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] {Λ : Finset L}
    (H : Matrix (Λ → S) (Λ → S) ℂ) (β : ℝ) :
    tfdVec H β = fun p ↦ cfc Real.sqrt (Matrix.gibbsDensity H β⁻¹) p.1 p.2 := by rfl

/-- Pure density matrix `|TFD⟩⟨TFD|` on `(Λ → S) × (Λ → S)`. -/
def tfdState {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] {Λ : Finset L}
    (H : Matrix (Λ → S) (Λ → S) ℂ) (β : ℝ) :
    Matrix ((Λ → S) × (Λ → S)) ((Λ → S) × (Λ → S)) ℂ :=
  Matrix.pureVecDensity (tfdVec H β)

theorem tfdState_def {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] {Λ : Finset L}
    (H : Matrix (Λ → S) (Λ → S) ℂ) (β : ℝ) :
    tfdState H β = Matrix.pureVecDensity (tfdVec H β) := by rfl

/-- TFD density matrix reindexed onto the doubled bipartition `(A_L × A_R) × (B_L × B_R)`. -/
def tfdBipartiteState {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {Λ A B : Finset L} (hAB : Disjoint A B) (hUnion : A ∪ B = Λ)
    (H : Matrix (Λ → S) (Λ → S) ℂ) (β : ℝ) :
    Matrix (((A → S) × (A → S)) × ((B → S) × (B → S)))
      (((A → S) × (A → S)) × ((B → S) × (B → S))) ℂ :=
  (tfdState H β).submatrix (tfdEquiv hAB hUnion) (tfdEquiv hAB hUnion)

/-- Entanglement entropy $\mathcal{E} = S(\sigma_{A_L, A_R})$ of the TFD state across the
bipartition `(A_L, A_R) | (B_L, B_R)` (`TFDEE`, `Thermal_area_main.tex:526–528`). -/
def tfdEntanglementEntropy {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {Λ A B : Finset L} (hAB : Disjoint A B) (hUnion : A ∪ B = Λ)
    (H : Matrix (Λ → S) (Λ → S) ℂ) (β : ℝ) : ℝ :=
  (tfdBipartiteState hAB hUnion H β).partialTraceRight.vonNeumannEntropy

private lemma cfc_sqrt_gibbsDensity_isHermitian {L S : Type*} [DecidableEq L] [Fintype S]
    [DecidableEq S] {Λ : Finset L} (H : Matrix (Λ → S) (Λ → S) ℂ) (β : ℝ) :
    (cfc Real.sqrt (Matrix.gibbsDensity H β⁻¹)).IsHermitian :=
  isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.sqrt _)

private lemma cfc_sqrt_gibbsDensity_mul_self {L S : Type*} [DecidableEq L] [Fintype S]
    [DecidableEq S] [Nonempty S] {Λ : Finset L} {H : Matrix (Λ → S) (Λ → S) ℂ} (hH : H.IsHermitian)
    (β : ℝ) :
    cfc Real.sqrt (Matrix.gibbsDensity H β⁻¹) *
        cfc Real.sqrt (Matrix.gibbsDensity H β⁻¹) =
      Matrix.gibbsDensity H β⁻¹ := by
  let ρ := Matrix.gibbsDensity H β⁻¹
  have hρ := hH.isDensityMatrix_gibbsDensity β⁻¹
  have hfin := ρ.finite_real_spectrum
  rw [← cfc_mul _ _ ρ (hfin.continuousOn _) (hfin.continuousOn _)]
  refine (cfc_congr fun x hx ↦ ?_).trans (cfc_id' ℝ ρ hρ.isHermitian.isSelfAdjoint)
  rw [hρ.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact Real.mul_self_sqrt (hρ.posSemidef.eigenvalues_nonneg i)

theorem sum_norm_sq_tfdVec {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    [Nonempty S] {Λ : Finset L} {H : Matrix (Λ → S) (Λ → S) ℂ} (hH : H.IsHermitian)
    (β : ℝ) :
    ∑ p : (Λ → S) × (Λ → S), ‖tfdVec H β p‖ ^ 2 = 1 := by
  let M := cfc Real.sqrt (Matrix.gibbsDensity H β⁻¹)
  have hMh := cfc_sqrt_gibbsDensity_isHermitian H β
  have hMM := cfc_sqrt_gibbsDensity_mul_self hH β
  have htr : (((tfdVec H β |> pureVecDensity).trace : ℂ)) = 1 := by
    have htr' : (pureVecDensity (tfdVec H β)).trace = (M * M).trace := by
      simp only [trace, diag_apply, pureVecDensity_apply, Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
      have hconj : star (M σ τ) = M τ σ := by
        simpa [conjTranspose_apply] using congrFun (congrFun hMh.eq τ) σ
      simp [tfdVec_def, M, hconj]
    rw [htr', hMM, (hH.isDensityMatrix_gibbsDensity β⁻¹).trace]
  rw [trace_pureVecDensity] at htr
  exact Complex.ofReal_injective htr

theorem isDensityMatrix_tfdState {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    [Nonempty S] {Λ : Finset L} {H : Matrix (Λ → S) (Λ → S) ℂ} (hH : H.IsHermitian)
    (β : ℝ) :
    (tfdState H β).IsDensityMatrix :=
  isDensityMatrix_pureVecDensity (sum_norm_sq_tfdVec hH β)

theorem tfdState_mul_self {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    [Nonempty S] {Λ : Finset L} {H : Matrix (Λ → S) (Λ → S) ℂ} (hH : H.IsHermitian)
    (β : ℝ) :
    tfdState H β * tfdState H β = tfdState H β :=
  pureVecDensity_mul_self_of_norm_eq_one (sum_norm_sq_tfdVec hH β)

theorem vonNeumannEntropy_tfdState {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    [Nonempty S] {Λ : Finset L} {H : Matrix (Λ → S) (Λ → S) ℂ} (hH : H.IsHermitian)
    (β : ℝ) :
    (tfdState H β).vonNeumannEntropy = 0 :=
  vonNeumannEntropy_pureVecDensity (sum_norm_sq_tfdVec hH β)

private lemma unflattenBipartite_tfdVec {L S : Type*} [DecidableEq L] [Fintype S]
    [DecidableEq S] {Λ : Finset L} (H : Matrix (Λ → S) (Λ → S) ℂ) (β : ℝ) :
    unflattenBipartite (tfdVec H β) = cfc Real.sqrt (Matrix.gibbsDensity H β⁻¹) := by
  ext σ τ
  rw [unflattenBipartite_apply, tfdVec_def]

theorem partialTraceRight_tfdState {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    [Nonempty S] {Λ : Finset L} {H : Matrix (Λ → S) (Λ → S) ℂ} (hH : H.IsHermitian)
    (β : ℝ) :
    (tfdState H β).partialTraceRight = Matrix.gibbsDensity H β⁻¹ := by
  rw [tfdState_def, partialTraceRight_pureVecDensity, unflattenBipartite_tfdVec,
    (cfc_sqrt_gibbsDensity_isHermitian H β).eq, cfc_sqrt_gibbsDensity_mul_self hH β]

theorem partialTraceLeft_tfdState {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    [Nonempty S] {Λ : Finset L} {H : Matrix (Λ → S) (Λ → S) ℂ} (hH : H.IsHermitian)
    (β : ℝ) :
    (tfdState H β).partialTraceLeft = (Matrix.gibbsDensity H β⁻¹)ᵀ := by
  rw [tfdState_def, partialTraceLeft_pureVecDensity, unflattenBipartite_tfdVec,
    (cfc_sqrt_gibbsDensity_isHermitian H β).eq, cfc_sqrt_gibbsDensity_mul_self hH β]

/-- Tight TFD mutual-information bound via weak monotonicity: `I_{ρ_β}(A : B) ≤ E`. -/
theorem bipartiteMutualInfo_le_tfdEntanglementEntropy {L S : Type*} [DecidableEq L]
    [Fintype S] [DecidableEq S] [Nonempty S] {Λ A B : Finset L} (hAB : Disjoint A B)
    (hUnion : A ∪ B = Λ) {H : Matrix (Λ → S) (Λ → S) ℂ} (hH : H.IsHermitian) (β : ℝ) :
    bipartiteMutualInfo hAB hUnion (Matrix.gibbsDensity H β⁻¹) ≤
      tfdEntanglementEntropy hAB hUnion H β := by
  let e := bipartiteEquiv (S := S) hAB hUnion
  let e4 : ((B → S) × (A → S) × (A → S)) × (B → S) ≃ (Λ → S) × (Λ → S) :=
    { toFun := fun p ↦ (e.symm (p.1.2.1, p.1.1), e.symm (p.1.2.2, p.2))
      invFun := fun q ↦ (((e q.1).2, (e q.1).1, (e q.2).1), (e q.2).2)
      left_inv := fun p ↦ by simp
      right_inv := fun q ↦ by simp }
  let ρ4 := (tfdState H β).submatrix e4 e4
  have hρ4 : ρ4.IsDensityMatrix := (isDensityMatrix_submatrix_equiv e4).mpr
    (isDensityMatrix_tfdState hH β)
  let ρ3 : Matrix ((B → S) × (A → S) × (A → S)) ((B → S) × (A → S) × (A → S)) ℂ :=
    ρ4.partialTraceRight
  have hρ3 : ρ3.IsDensityMatrix := hρ4.partialTraceRight
  have hwm := hρ3.weakMonotonicity
  let ρbp := bipartiteDensity hAB hUnion (Matrix.gibbsDensity H β⁻¹)
  have hB : ρ3.partialTraceRight = ρbp.partialTraceLeft := by
    ext b₁ b₂
    simp only [ρ3, ρ4, ρbp, bipartiteDensity_def, partialTraceRight_apply, partialTraceLeft_apply,
      submatrix_apply, Fintype.sum_prod_type]
    have hsum : ∀ a : A → S,
        ∑ x : A → S, ∑ y : B → S,
          tfdState H β (e.symm (a, b₁), e.symm (x, y)) (e.symm (a, b₂), e.symm (x, y)) =
          Matrix.gibbsDensity H β⁻¹ (e.symm (a, b₁)) (e.symm (a, b₂)) := fun a ↦ by
      have h1 := congrFun (congrFun (partialTraceRight_tfdState hH β) (e.symm (a, b₁)))
        (e.symm (a, b₂))
      rw [partialTraceRight_apply] at h1
      rw [← h1, ← Equiv.sum_comp e.symm fun p ↦
        tfdState H β (e.symm (a, b₁), p) (e.symm (a, b₂), p), Fintype.sum_prod_type]
    simp only [e4, Equiv.coe_fn_mk, hsum]
    rfl
  have hA : ρ3.partialTraceLeft.partialTraceLeft = (ρbp.partialTraceRight)ᵀ := by
    ext a₁ a₂
    simp only [ρ3, ρ4, ρbp, bipartiteDensity_def, partialTraceLeft_apply, partialTraceRight_apply,
      submatrix_apply, transpose_apply, e4, Equiv.coe_fn_mk]
    have hsum : ∀ b' : B → S,
        ∑ x : B → S, ∑ y : A → S,
          tfdState H β (e.symm (y, x), e.symm (a₁, b')) (e.symm (y, x), e.symm (a₂, b')) =
          Matrix.gibbsDensity H β⁻¹ (e.symm (a₂, b')) (e.symm (a₁, b')) := fun b' ↦ by
      have h1 := congrFun (congrFun (partialTraceLeft_tfdState hH β) (e.symm (a₁, b')))
        (e.symm (a₂, b'))
      rw [partialTraceLeft_apply, transpose_apply] at h1
      rw [← h1, ← Equiv.sum_comp e.symm fun p ↦
        tfdState H β (p, e.symm (a₁, b')) (p, e.symm (a₂, b')), Fintype.sum_prod_type,
        Finset.sum_comm]
    calc ∑ x : A → S, ∑ y : B → S, ∑ b' : B → S,
          tfdState H β (e.symm (x, y), e.symm (a₁, b')) (e.symm (x, y), e.symm (a₂, b'))
        = ∑ y : B → S, ∑ x : A → S, ∑ b' : B → S,
          tfdState H β (e.symm (x, y), e.symm (a₁, b')) (e.symm (x, y), e.symm (a₂, b')) :=
            Finset.sum_comm
      _ = ∑ y : B → S, ∑ b' : B → S, ∑ x : A → S,
          tfdState H β (e.symm (x, y), e.symm (a₁, b')) (e.symm (x, y), e.symm (a₂, b')) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ b' : B → S, ∑ y : B → S, ∑ x : A → S,
          tfdState H β (e.symm (x, y), e.symm (a₁, b')) (e.symm (x, y), e.symm (a₂, b')) :=
            Finset.sum_comm
      _ = ∑ b' : B → S, Matrix.gibbsDensity H β⁻¹ (e.symm (a₂, b')) (e.symm (a₁, b')) :=
            Finset.sum_congr rfl fun b' _ ↦ hsum b'
  have hAB_mat :
      (ρ3.submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)).partialTraceRight =
      ρbp.submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
    ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
    simp only [ρ3, ρ4, ρbp, bipartiteDensity_def, partialTraceRight_apply, submatrix_apply,
      Equiv.prodAssoc_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, e4, Equiv.coe_fn_mk]
    have h1 := congrFun (congrFun (partialTraceRight_tfdState hH β) (e.symm (a₁, b₁)))
      (e.symm (a₂, b₂))
    rw [partialTraceRight_apply] at h1
    rw [← h1, ← Equiv.sum_comp e.symm fun p ↦
      tfdState H β (e.symm (a₁, b₁), p) (e.symm (a₂, b₂), p), Fintype.sum_prod_type]
  have hBC_mat :
      ρ3.partialTraceLeft = (tfdBipartiteState hAB hUnion H β).partialTraceRight := by
    ext ⟨a₁, r₁⟩ ⟨a₂, r₂⟩
    simp only [ρ3, ρ4, tfdBipartiteState, partialTraceLeft_apply, partialTraceRight_apply,
      submatrix_apply, Fintype.sum_prod_type, e4, tfdEquiv, Equiv.coe_fn_mk,
      Equiv.trans_apply, Equiv.prodProdProdComm_apply, Equiv.prodCongr_apply, Prod.map_apply]
    rfl
  have hρbp_A : (ρbp.partialTraceRight).IsHermitian :=
    ((isDensityMatrix_bipartiteDensity hAB hUnion).mpr
      (hH.isDensityMatrix_gibbsDensity β⁻¹)).partialTraceRight.isHermitian
  rw [hB, hA, hAB_mat, hBC_mat, hρbp_A.vonNeumannEntropy_transpose,
    vonNeumannEntropy_submatrix_equiv] at hwm
  rw [bipartiteMutualInfo_def, quantumMutualInfo_def]
  change ρbp.partialTraceRight.vonNeumannEntropy + ρbp.partialTraceLeft.vonNeumannEntropy -
      ρbp.vonNeumannEntropy ≤ (tfdBipartiteState hAB hUnion H β).partialTraceRight.vonNeumannEntropy
  linarith

/-- TFD entanglement entropy upper bound (`TFDEE`, `Thermal_area_main.tex:565`):
$\mathcal{I}_{\rho_\beta}(A : B) \le 2\mathcal{E}$. -/
theorem bipartiteMutualInfo_le_two_mul_tfdEntanglementEntropy {L S : Type*} [DecidableEq L]
    [Fintype S] [DecidableEq S] [Nonempty S] {Λ A B : Finset L} (hAB : Disjoint A B)
    (hUnion : A ∪ B = Λ) {H : Matrix (Λ → S) (Λ → S) ℂ} (hH : H.IsHermitian) (β : ℝ) :
    bipartiteMutualInfo hAB hUnion (Matrix.gibbsDensity H β⁻¹) ≤
      2 * tfdEntanglementEntropy hAB hUnion H β := by
  have h1 := bipartiteMutualInfo_le_tfdEntanglementEntropy hAB hUnion hH β
  have hE : 0 ≤ tfdEntanglementEntropy hAB hUnion H β := by
    rw [tfdEntanglementEntropy]
    exact ((isDensityMatrix_submatrix_equiv (tfdEquiv hAB hUnion)).mpr
      (isDensityMatrix_tfdState hH β)).partialTraceRight.vonNeumannEntropy_nonneg
  linarith

end Papers.arxiv_2404_04172
